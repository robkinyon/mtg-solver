module Utilities {
  // Return the lower or higher operand, respectively.
  function Min(a: int, b: int): (result: int)
    ensures result == (if a <= b then a else b)
  { if a <= b then a else b }

  function Max(a: int, b: int): (result: int)
    ensures result == (if a >= b then a else b)
  { if a >= b then a else b }
}
