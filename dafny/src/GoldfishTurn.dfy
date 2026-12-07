module GoldfishTurnKernel {
  datatype State = State(
    handMountains: nat,
    handBolts: nat,
    mountains: nat,
    mana: nat,
    life: nat,
    turn: nat
  )

  function BoltDamage(): nat { 3 }

  method BeginTurn(state: State)
      returns (next: State)
    ensures next.turn == state.turn + 1
    ensures next.mana == next.mountains
    ensures next.life == state.life
    ensures next.handMountains == (if state.handMountains > 0 then state.handMountains - 1 else 0)
    ensures next.handBolts == state.handBolts
    ensures next.mountains == state.mountains + (if state.handMountains > 0 then 1 else 0)
  {
    var handMountains := state.handMountains;
    var handBolts := state.handBolts;
    var mountains := state.mountains;

    if handMountains > 0 {
      handMountains := handMountains - 1;
      mountains := mountains + 1;
    }

    next := State(
      handMountains,
      handBolts,
      mountains,
      mountains,
      state.life,
      state.turn + 1
    );
  }

  method CastAllBolts(state: State)
      returns (next: State)
    requires state.mana <= state.mountains
    ensures next.turn == state.turn
    ensures next.mountains == state.mountains
    ensures next.handMountains == state.handMountains
    ensures next.handBolts <= state.handBolts
    ensures state.mana == 0 ==> next.life == state.life
    ensures state.mana == 0 ==> next.mana == 0
    ensures state.mana == 1 && state.handBolts > 0 ==>
      next.mana == 0
    ensures state.mana == 1 && state.handBolts == 1 ==>
      next.handBolts == 0
    ensures state.mana == 1 && state.handBolts > 0 ==>
      next.life == (if state.life <= BoltDamage() then 0 else state.life - BoltDamage())
    ensures next.mana <= state.mountains
    ensures next.mana <= state.mana
    ensures next.life <= state.life
  {
    if state.mana == 0 {
      next := state;
    } else if state.mana == 1 && state.handBolts > 0 {
      next := State(
        state.handMountains,
        state.handBolts - 1,
        state.mountains,
        0,
        if state.life <= BoltDamage() then 0 else state.life - BoltDamage(),
        state.turn
      );
    } else {
      var handBolts: nat := state.handBolts;
      var mana: nat := state.mana;
      var life: nat := state.life;

      while handBolts > 0 && mana > 0
        decreases handBolts
        invariant mana <= state.mana
        invariant life <= state.life
      {
        handBolts := handBolts - 1;
        mana := mana - 1;
        life := if life <= BoltDamage() then 0 else life - BoltDamage();
      }

      next := State(
        state.handMountains,
        handBolts,
        state.mountains,
        mana,
        life,
        state.turn
      );
    }
  }

  method RunTurn(state: State)
      returns (next: State)
    ensures next.turn == state.turn + 1
    ensures next.life <= state.life
    ensures next.mana <= next.mountains
    ensures next.handBolts <= state.handBolts
    ensures next.mountains == state.mountains + (if state.handMountains > 0 then 1 else 0)
  {
    var afterBeginning := BeginTurn(state);
    next := CastAllBolts(afterBeginning);
  }

  method OneMountainAndOneBoltTest()
  {
    var initial := State(1, 1, 0, 0, 7, 0);
    var afterBeginning := BeginTurn(initial);
    assert afterBeginning.mountains == 1;
    assert afterBeginning.mana == 1;

    var next := CastAllBolts(afterBeginning);

    assert next.turn == 1;
    assert next.mountains == 1;
    assert next.mana == 0;
    assert next.life == 4;
  }

  method BoltCannotCastBeforeLandTest()
  {
    var initial := State(0, 1, 0, 0, 7, 0);
    var afterBeginning := BeginTurn(initial);
    assert afterBeginning.mana == 0;

    var next := CastAllBolts(afterBeginning);

    assert next.turn == 1;
    assert next.mana == 0;
    assert next.life == 7;
  }
}
