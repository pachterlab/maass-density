import Lean

/-!
Run with `lake env lean --run CheckDependencies.lean` after `lake build`.
Follow project declarations in the compiled types and proof terms. Check
the two direct reductions and the independent arithmetic limit separately.
The kernel checks and #print axioms reports are part of the ordinary build.
-/

open Lean

private def localName (n : Name) : Bool :=
  (`Maass).isPrefixOf n || n.toString.startsWith "_private.Maass."

private def dependencies (env : Environment) (root : Name) : IO NameSet := do
  let mut seen : NameSet := {}
  let mut pending := [root]
  while !pending.isEmpty do
    let n := pending.head!
    pending := pending.tail!
    if seen.contains n then continue
    seen := seen.insert n
    let some info := env.find? n | throw <| IO.userError s!"Missing declaration {n}"
    for next in info.getUsedConstantsAsSet do
      if localName next then pending := next :: pending
  return seen

private def check (env : Environment) (root : Name) (required excluded : List Name) :
    IO Unit := do
  let used ← dependencies env root
  for n in required do
    unless used.contains n do throw <| IO.userError s!"{root} does not use {n}"
  for n in excluded do
    unless env.contains n do throw <| IO.userError s!"Unknown exclusion {n}"
    if used.contains n then throw <| IO.userError s!"{root} still depends on {n}"
  IO.println s!"Passed {root}"

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `Maass.TracePowers}] {}
  let direct := [`Maass.Density.prime_eisenstein, `Maass.Dirichlet.twisted_mean,
    `Maass.Dirichlet.mean_square, `Maass.OneLine.reciprocal_bound,
    `Maass.Density.PaleyWiener.strip_bounds]
  let oldRoute := [`Maass.Density.RightDensity, `Maass.Density.Ingham,
    `Maass.Density.FullZetaFormula, `Maass.Density.ShiftedFormulaBound]
  let spectral := [`Maass.Density.Spectrum, `Maass.Density.Discrete,
    `Maass.Density.PrimePowerKuznetsov, `Maass.Density.HeckeFormula]
  check env `Maass.Density.arithmetic_side direct (oldRoute ++ spectral)
  check env `Maass.Density.harmonic_one_level (direct ++ spectral)
    (`Maass.Density.LocalFactors :: oldRoute)
  check env `Maass.Density.two_power_density
    (`Maass.Density.AllPowersFormula :: `Maass.Density.TraceFormula :: direct)
    (`Maass.Density.PrimePowerKuznetsov :: oldRoute)
