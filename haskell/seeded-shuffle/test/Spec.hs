-- | Tests of the package. Each names the guarantees it demonstrates.
module Main (main) where

import Control.Monad.Trans.State.Strict (State, evalState, state)
import Data.Bits (shiftR, xor)
import Data.List (elemIndex, permutations, sort)
import Data.Maybe (mapMaybe)
import Data.Word (Word64, Word8)
import SeededShuffle
import SeededShuffle.SplitMix
import Test.Hspec
import Test.Hspec.QuickCheck (modifyMaxSuccess, prop)
import Test.QuickCheck hiding (replay, shuffle)

main :: IO ()
main = hspec . modifyMaxSuccess (const 1000) $ do
  describe "the generator" $ do
    it "gives the words of SplitMix64" $
      words' 3 (Generator 0) `shouldBe` [0xe220a8397b1dcdaf, 0x6e789e6aa1b965f4, 0x06c45d188009454f]

    prop "SAFE-2: below ends, as the state visits every word and mix loses none" $ \word ->
      odd gamma .&&. unmix (mix word) === word

    prop "SAFE-1, SAFE-2: below returns the first accepted word, under the bound" $
      forAll bounds $ \bound seed stream ->
        let generator = start seed stream
            accepted = mapMaybe (accept bound) (words' 200 generator)
         in within 1000000 $
              [fst (below bound generator)] === take 1 accepted
                .&&. (bound == 0 || fst (below bound generator) < bound)

  describe "the draws are unbiased" $ do
    -- Spec: "`below` is unbiased: the words it accepts divide evenly among the results."
    -- Why: equal likelihood needs uniform draws; this tries the rejection rule on every input of a small width.
    it "SHUFFLE-3: accepts each result equally often, over every bound and word of 8 bits" $
      [ bound
      | bound <- [1 .. maxBound :: Word8]
      , let results = sort (mapMaybe (accept bound) [minBound .. maxBound])
            copies = length results `div` fromIntegral bound
      , results /= concatMap (replicate copies) [0 .. bound - 1]
      ]
        `shouldBe` []

    -- Spec: "`below` is unbiased: the words it accepts divide evenly among the results."
    -- Why: the program draws from 64-bit words, where the 8-bit trial does not reach.
    prop "SHUFFLE-3: accepts a run of 64-bit words that the bound divides" $
      forAll (bounds `suchThat` (> 0)) $ \bound word ->
        let rejected = 2 ^ (64 :: Int) `mod` toInteger bound
         in (2 ^ (64 :: Int) - rejected) `mod` toInteger bound === 0
              .&&. accept bound word
                === (if toInteger word < rejected then Nothing else Just (word `mod` bound))
              .&&. accept bound (fromInteger rejected - 1)
                === (if rejected == 0 then Just (maxBound `mod` bound) else Nothing)

  describe "every ordering of positions comes from one sequence of draws" $ do
    -- Spec: "for `n` positions, each sequence of draws, the `i`th under `n - i`, gives a different ordering, so all `n!` orderings come from exactly one sequence;"
    -- Why: every ordering is reached, once for each sequence of draws, only if this holds.
    it "SHUFFLE-3: each ordering comes from one sequence of draws, up to 8 positions" $
      sequence_
        [ sort (shuffleWith (\bound -> [0 .. bound - 1]) positions)
            `shouldBe` sort (permutations positions)
        | count <- [0 .. 8 :: Int]
        , let positions = [0 .. count - 1]
        ]

    -- Spec: "for `n` positions, each sequence of draws, the `i`th under `n - i`, gives a different ordering, so all `n!` orderings come from exactly one sequence;"
    -- Why: the count of sequences is n! only if the bounds are these.
    prop "SHUFFLE-3: asks for the ith draw under n - i" $ \(items :: [Int]) ->
      fst (shuffleWith (\bound -> ([bound], 0)) items) === [length items, length items - 1 .. 1]

    -- Spec: "for `n` positions, each sequence of draws, the `i`th under `n - i`, gives a different ordering, so all `n!` orderings come from exactly one sequence;"
    -- Why: beyond 8 positions sequences cannot all be tried; recovering the draws shows they stay distinct.
    prop "SHUFFLE-3: gives the draws back from the ordering, so no two sequences share one" $
      forAll (chooseInt (0, 100)) $ \count ->
        forAll (traverse (\bound -> chooseInt (0, bound - 1)) [count, count - 1 .. 1]) $ \draws ->
          let ordering = evalState (shuffleWith replay [0 .. count - 1]) draws
           in drawsOf [0 .. count - 1] ordering === Just draws

  describe "a shuffle" $ do
    -- Spec: "A shuffle lists exactly the cards it was given, each as often."
    -- Why: a game must be played with the deck asked for.
    prop "SHUFFLE-1: lists exactly the items it was given, each as often" $
      \seed stream (items :: [Int]) -> sort (shuffle seed stream items) === sort items

    -- Spec: "A shuffle lists exactly the cards it was given, each as often."
    -- Why: it must hold for every draw the swapping could be given, not only those a seed yields.
    prop "SAFE-1, SHUFFLE-1: keeps the items whatever the draws, in range or not" $
      \(draws :: [Int]) (items :: [Int]) ->
        let shuffled = evalState (shuffleWith replay items) draws
         in sort shuffled === sort items

    -- Spec: "A shuffle depends only on the cards, the seed and the stream."
    -- Why: any game can be replayed only if nothing else reaches the shuffle. The type rules that out too: the function is pure, in a module that Safe Haskell keeps from unsafePerformIO.
    prop "SHUFFLE-2: depends only on the items, the seed and the stream" $
      \seed stream (items :: [Int]) ->
        let draws = draw (start seed stream) [length items, length items - 1 .. 1]
            draw _ [] = []
            draw generator (bound : bounds') =
              let (k, generator') = below (fromIntegral bound) generator
               in fromIntegral k : draw generator' bounds'
         in shuffle seed stream items === evalState (shuffleWith replay items) draws

    -- Spec: "Which positions move depends only on the seed, the stream and the number of cards, never on which cards they are."
    -- Why: a shuffle that read the cards could favour some of them. The type says so too: it works for any type of item, so cannot read one.
    prop "SHUFFLE-4: moves positions the same way whatever the items are" $
      \seed stream (pairs :: [(Int, Char)]) ->
        let (lefts, rights) = unzip pairs
         in unzip (shuffle seed stream pairs)
              === (shuffle seed stream lefts, shuffle seed stream rights)

-- | Bounds, half of them near those that reject the most words.
bounds :: Gen Word64
bounds =
  oneof
    [ arbitrary
    , arbitrarySizedBoundedIntegral
    , (2 ^ (63 :: Int) +) <$> arbitrarySizedNatural
    , choose (2 ^ (63 :: Int), maxBound)
    ]

words' :: Int -> Generator -> [Word64]
words' 0 _ = []
words' count generator = word : words' (count - 1) generator'
  where
    (word, generator') = next generator

-- | The inverse of 'mix': the multipliers' inverses modulo 2^64, in reverse.
unmix :: Word64 -> Word64
unmix z0 = unshift 30 z2
  where
    z1 = unshift 31 z0 * 0x319642b2d24d8ec3
    z2 = unshift 27 z1 * 0x96de1b173f119089
    unshift by z = z `xor` (z `shiftR` by) `xor` (z `shiftR` (2 * by))

-- | Hands out the given draws in turn, then zeros.
replay :: Int -> State [Int] Int
replay _ = state $ \case
  draw : rest -> (draw, rest)
  [] -> (0, [])

-- | The draws that shuffle distinct positions into the ordering.
drawsOf :: [Int] -> [Int] -> Maybe [Int]
drawsOf [] [] = Just []
drawsOf (here : rest) (wanted : later)
  | here == wanted = (0 :) <$> drawsOf rest later
  | otherwise = do
      k <- elemIndex wanted rest
      let (front, back) = splitAt k rest
      (k + 1 :) <$> drawsOf (front ++ here : drop 1 back) later
drawsOf _ _ = Nothing
