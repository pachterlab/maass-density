import Lean

/-!
Run with `lake env lean --run CheckDependencies.lean` after `lake build`.
Follow project and Spectra declarations in the compiled types and proofs.
Check each density reduction and the independent arithmetic limit separately.
The kernel checks and #print axioms reports are part of the ordinary build.
-/

open Lean

private def localName (n : Name) : Bool :=
  (`Maass).isPrefixOf n || n.toString.startsWith "_private.Maass." ||
  (`Spectra).isPrefixOf n || n.toString.startsWith "_private.Spectra."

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
  let env ← importModules #[{module := `Maass.Cuspidal}] {}
  let direct := [`Maass.Density.prime_eisenstein, `Maass.Dirichlet.twisted_mean,
    `Maass.Dirichlet.mean_square, `Maass.OneLine.reciprocal_bound,
    `Maass.Density.PaleyWiener.strip_bounds]
  let oldRoute := [`Maass.Density.RightDensity, `Maass.Density.Ingham,
    `Maass.Density.FullZetaFormula, `Maass.Density.ShiftedFormulaBound]
  let spectral := [`Maass.Density.Spectrum, `Maass.Density.Discrete,
    `Maass.Density.PrimePowerKuznetsov, `Maass.Density.HeckeFormula]
  let kernel := `Spectra.CompactOperator.isCompactOperator_integralOperator
  let basis := `Maass.Density.Cuspidal.KernelModel.basis
  check env basis [kernel, `Maass.Density.Cuspidal.joint_dense, `Maass.Density.Cuspidal.enumerate,
    `Maass.Density.Cuspidal.finite_large, `Maass.Density.Cuspidal.escapes,
    `Maass.Density.Cuspidal.Realizes.discrete]
    [`Maass.Density.PrimePowerKuznetsov, `Maass.Density.HeckeFormula]
  check env `Maass.Density.Cuspidal.KernelModel.harmonic
    (basis :: kernel :: `Maass.Density.harmonic_one_level :: direct) oldRoute
  check env `Maass.Density.arithmetic_side direct (kernel :: oldRoute ++ spectral)
  check env `Maass.Density.harmonic_one_level (direct ++ spectral)
    (`Maass.Density.LocalFactors :: oldRoute)
  check env `Maass.Density.two_power_density
    (`Maass.Density.AllPowersFormula :: `Maass.Density.TraceFormula :: direct)
    (`Maass.Density.PrimePowerKuznetsov :: oldRoute)
