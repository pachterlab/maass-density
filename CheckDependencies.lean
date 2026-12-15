import Lean

/-!
Run with `lake env lean --run CheckDependencies.lean` after `lake build`.
Follow project and Spectra declarations in the compiled types and proofs.
Check the explicit formula, each density reduction and the independent
arithmetic limit separately. Also inspect transitive axioms in the compiled modules.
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

private def verify (env : Environment) (root : Name) : IO Unit := do
  let (axs, _) ← (collectAxioms (m := CoreM) root).toIO
    { fileName := "CheckDependencies.lean", fileMap := default } { env }
  unless axs.size == 3 && [``propext, ``Classical.choice, ``Quot.sound].all axs.contains do
    throw <| IO.userError s!"Unexpected axioms for {root}: {axs}"

private def check (env : Environment) (root : Name) (required excluded : List Name) :
    IO Unit := do
  verify env root
  let used ← dependencies env root
  for n in required do
    unless used.contains n do throw <| IO.userError s!"{root} does not use {n}"
  for n in excluded do
    unless env.contains n do throw <| IO.userError s!"Unknown exclusion {n}"
    if used.contains n then throw <| IO.userError s!"{root} still depends on {n}"
  IO.println s!"Passed {root}"

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `Maass.FubiniK}] {}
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
  let zeros := `Maass.Density.Explicit.ZeroList.hasSum
  let formula := `Maass.Density.Explicit.HeckeData.formula
  let contour := [`Maass.Contour.ResidueTheoremInRectangle,
    `Maass.Contour.Zeta23.Analytic.rectangleIntegral'_mul_logDeriv,
    `Maass.Density.Explicit.ZeroList.rectangle, `Maass.Density.Explicit.ZeroList.summable,
    `Maass.Density.Explicit.horizontal_limit, `Maass.Density.Explicit.reflect_edge]
  let arch := [`Maass.Psi.hasSum_digamma_of_re_pos, `Maass.Psi.uniform,
    `Maass.Density.Explicit.rem_shift, `Maass.Density.Explicit.arch_bound,
    `Maass.Density.Explicit.main_integral]
  let euler := [`Maass.Density.Explicit.integrate_frequency,
    `Maass.Density.Explicit.Absolute.integrate_series, `Maass.Density.Explicit.local_sum,
    `Maass.Density.Explicit.euler_integral]
  check env zeros contour (oldRoute ++ spectral)
  check env formula (zeros :: `Maass.Density.Explicit.HeckeData.per_form :: arch ++ euler)
    (basis :: `Maass.Density.PrimePowerKuznetsov :: `Maass.Density.Discrete :: oldRoute)
  check env `Maass.Density.Cuspidal.KernelModel.from_completion
    (basis :: kernel :: formula :: `Maass.Density.Explicit.HeckeData.harmonic ::
      `Maass.Density.harmonic_one_level :: direct ++ spectral ++ contour ++ arch ++ euler)
    (`Maass.Density.LocalFactors :: oldRoute)
  let mellin := [`Maass.MellinK.besselK_mellin, `Maass.MellinK.mode_mellin,
    `Maass.MellinK.scaled_norm, `Maass.MellinK.Expansion.mellin_eq,
    `Maass.Density.Explicit.factor_facts, `Maass.Density.Explicit.Profile.origin,
    `Maass.Density.Explicit.Profile.entire, `Maass.Density.Explicit.Profile.symmetry,
    `Maass.Density.Explicit.Profile.strip, `Maass.Density.Explicit.Profile.derivative]
  check env `Maass.MellinK.Expansion.mellin_eq
    [`Maass.MellinK.besselK_mellin, `Maass.MellinK.scaled_norm] (oldRoute ++ spectral)
  check env `Maass.Density.Cuspidal.KernelModel.from_mellin
    (`Maass.Density.Cuspidal.KernelModel.from_completion ::
     `Maass.Density.Explicit.MellinData.hecke :: formula :: zeros :: basis :: mellin)
    (`Maass.Density.LocalFactors :: oldRoute)
  let cells := [`Maass.Kuz.cell, `Maass.Kuz.mat_unique, `Maass.Kuz.perm,
    `Maass.Kuz.automorphic, `Maass.Kuz.chart_invariant, `Maass.Kuz.boundary_null,
    `Maass.Kuz.tile_disjoint, `Maass.Kuz.tiles_ae, `Maass.Kuz.fundamental,
    `Maass.Kuz.Tiling.integral, `Maass.Kuz.unfold_quotient, `Maass.Kuz.quotient_pair]
  let orbit := [`Maass.Kuz.rep_frac, `Maass.Kuz.phase_eq, `Maass.Kuz.translate,
    `Maass.Kuz.period, `Maass.Kuz.shell_fourier, `Maass.Kuz.first_coeff,
    `Maass.Kuz.geometric, `Maass.Kuz.geomTerm_eq]
  let approx := [`Maass.Kuz.profile_limit, `Maass.Kuz.trunc_pair,
    `Maass.Kuz.trunc_diag, `Maass.Kuz.product_bound, `Maass.Kuz.trunc_hat,
    `Maass.Kuz.weighted_int, `Maass.MellinK.besselK_mellin]
  let limits := [`Maass.Kuz.PairLimit.geo, `Maass.Kuz.LocalTest.cauchy,
    `Maass.Kuz.Resolution.bound, `Maass.Kuz.Resolution.strong,
    `Maass.Kuz.coord_limit, `Maass.Kuz.spectral, `Maass.Kuz.limit_identity,
    `Maass.Kuz.modeIntegral_eq, `Maass.Kuz.divisorWave_eq, `Maass.Kloosterman.bound]
  let assembly := [`Maass.Kuz.vector_pair, `Maass.Kuz.unfold_wave, `Maass.Kuz.probe_eq,
    `Maass.Kuz.mean_zero, `Maass.Kuz.lift_mem, `Maass.Kuz.Plancherel.resolution,
    `Maass.Kuz.Transforms.localFormula, `Maass.Kuz.kuznetsov]
  let spectralInputs := [`Maass.Kuz.Resolution, `Maass.Kuz.Plancherel, `Maass.Kuz.Transforms]
  check env `Maass.Kuz.vector_pair cells (spectralInputs ++ spectral)
  check env `Maass.Kuz.geometric orbit (spectralInputs ++ spectral)
  check env `Maass.Kuz.Transforms.localFormula approx
    (`Maass.Kuz.Resolution :: `Maass.Kuz.Plancherel :: spectral)
  check env `Maass.Kuz.preKuznetsov (`Maass.Kuz.spectral :: orbit)
    [`Maass.Density.PrimePowerKuznetsov, `Maass.Kuz.Transforms]
  check env `Maass.Kuz.profile_kuznetsov (orbit ++ limits ++ approx)
    [`Maass.Density.PrimePowerKuznetsov, `Maass.Kuz.Transforms]
  let kuz := `Maass.Kuz.Plancherel.kuznetsov
  check env kuz (cells ++ orbit ++ limits ++ approx ++ assembly ++ spectralInputs)
    (formula :: basis :: `Maass.Density.HeckeFormula :: oldRoute)
  check env `Maass.Density.Cuspidal.KernelModel.from_plancherel
    (kuz :: basis :: formula :: `Maass.Density.Cuspidal.KernelModel.from_mellin ::
      assembly ++ cells ++ orbit ++ limits ++ approx ++ mellin ++ direct)
    (`Maass.Density.LocalFactors :: oldRoute)
  check env `Maass.Kuz.signed_factor
    [`Maass.Kuz.signed_factor_eq, `Maass.Density.root_real, `Maass.Kuz.factor_smooth,
      `Maass.Kuz.factor_even, `Maass.Kuz.scale_density, `Maass.Density.integrand_int]
    (`Maass.Kuz.InversePair :: spectralInputs ++ spectral)
  check env `Maass.Kuz.one_profile
    [`Maass.Kuz.signed_factor, `Maass.Kuz.InversePair.parseval,
      `Maass.Kuz.InversePair.transforms, `Maass.Kuz.cosineKernel_eq]
    (`Maass.Kuz.Plancherel :: `Maass.Kuz.Resolution :: spectral)
  let shift := [`Maass.Kuz.exp_change, `Maass.Kuz.schlafli, `Maass.Kuz.sch_integrable,
    `Maass.Kuz.sch_tails, `Maass.Density.contour, `Maass.Kuz.wave_bound,
    `Maass.Kuz.spectral_decay, `Maass.Kuz.wave_joint]
  let fubini := [`Maass.Kuz.vertical_int, `Maass.Kuz.tail_integral, `Maass.Kuz.mixed_int]
  check env `Maass.Kuz.inverse_converges
    (`Maass.Kuz.signed_factor_eq :: `Maass.Kuz.synthesis_int :: shift)
    (`Maass.Kuz.InversePair :: `Maass.Kuz.LocalInversion :: spectralInputs ++ spectral)
  check env `Maass.Kuz.diagonal_of_inverse
    (`Maass.Kuz.InversePair.parseval :: fubini ++ shift)
    (`Maass.Kuz.LocalInversion :: spectralInputs ++ spectral)
  check env `Maass.Density.Cuspidal.KernelModel.from_inversion
    (`Maass.Density.Cuspidal.KernelModel.from_plancherel ::
      `Maass.Kuz.transforms_of_inversion :: `Maass.Kuz.one_profile ::
      `Maass.Kuz.signed_factor :: kuz :: basis :: formula :: fubini ++ shift)
    (`Maass.Density.LocalFactors :: oldRoute)
