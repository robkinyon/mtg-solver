import Lean

/-! Fails if any constant of the named modules depends on an axiom outside the allowed three.
Unfinished and natively decided proofs both show up as such axioms. -/

open Lean

def allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Lists each constant declared in `module` with an axiom it must not use. -/
def audit (module : Name) : CoreM (Array String) := do
  let env ← getEnv
  let some index := env.getModuleIdx? module | throwError "module {module} was not imported"
  let mut found := #[]
  for constant in env.header.moduleData[index.toNat]!.constNames do
    for used in ← collectAxioms constant do
      unless allowed.contains used do
        found := found.push s!"{module}: {constant} depends on {used}"
  return found

def main (modules : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let mut found := #[]
  -- One environment per module: two programs' `main` cannot be imported together.
  for module in modules.map String.toName do
    let env ← importModules #[{ module }] {}
    let (more, _) ← (audit module).toIO { fileName := "audit", fileMap := default } { env }
    found := found ++ more
  found.forM IO.eprintln
  IO.println s!"Axiom audit: {modules.length} modules, {found.size} disallowed uses"
  return if found.isEmpty then 0 else 1
