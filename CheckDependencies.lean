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

/- Each root has its own traversal and its own axiom check. Cache only
the direct project references of a declaration in the fixed environment. -/
private abbrev Edges := IO.Ref (Std.HashMap Name (List Name))

private def children (env : Environment) (edges : Edges) (n : Name) : IO (List Name) := do
  if let some known := (← edges.get)[n]? then return known
  let some info := env.find? n | throw <| IO.userError s!"Missing declaration {n}"
  let mut names := []
  for next in info.getUsedConstantsAsSet do
    if localName next then names := next :: names
  edges.modify fun cache => cache.insert n names
  return names

private def dependencies (env : Environment) (edges : Edges) (root : Name) : IO NameSet := do
  let mut seen : NameSet := {}
  let mut pending := [root]
  while !pending.isEmpty do
    let n := pending.head!
    pending := pending.tail!
    if seen.contains n then continue
    seen := seen.insert n
    pending := (← children env edges n) ++ pending
  return seen

private def verify (env : Environment) (root : Name) : IO Unit := do
  let (axs, _) ← (collectAxioms (m := CoreM) root).toIO
    { fileName := "CheckDependencies.lean", fileMap := default } { env }
  unless axs.size == 3 && [``propext, ``Classical.choice, ``Quot.sound].all axs.contains do
    throw <| IO.userError s!"Unexpected axioms for {root}: {axs}"

private def checkRoot (edges : Edges) (env : Environment) (root : Name) (required excluded : List Name) :
    IO Unit := do
  verify env root
  let used ← dependencies env edges root
  for n in required do
    unless used.contains n do throw <| IO.userError s!"{root} does not use {n}"
  for n in excluded do
    unless env.contains n do throw <| IO.userError s!"Unknown exclusion {n}"
    if used.contains n then throw <| IO.userError s!"{root} still depends on {n}"
  IO.println s!"Passed {root}"
  (← IO.getStdout).flush

-- The list of checks elaborates to nested monadic binds.
set_option maxRecDepth 8192 in
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `Maass.ScalarParseval}, {module := `Maass.FirstMode},
    {module := `Maass.GaussianCommutation}, {module := `Maass.Unconditional}] {}
  let edges : Edges ← IO.mkRef {}
  let check := checkRoot edges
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
  let contourK := [`Maass.Kuz.wave_split, `Maass.Kuz.branchK_diff, `Maass.Kuz.branchK_shift,
    `Maass.Kuz.branchK_bound, `Maass.Kuz.amplitude_diff, `Maass.Kuz.amplitude_real,
    `Maass.Kuz.amplitude_bound, `Maass.Kuz.integrandK_shift, `Maass.Kuz.inverse_shift,
    `Maass.Kuz.inverse_bound, `Maass.Density.contour]
  check env `Maass.Kuz.inverse_profile
    (`Maass.Kuz.inverse_cont :: `Maass.Kuz.inverse_converges :: contourK ++ shift)
    (`Maass.Kuz.KernelIdentities :: `Maass.Kuz.LocalInversion :: spectralInputs ++ spectral)
  check env `Maass.Density.Cuspidal.KernelModel.from_identities
    (`Maass.Density.Cuspidal.KernelModel.from_inversion :: `Maass.Kuz.inversion_of_identities ::
      `Maass.Kuz.inverse_profile :: kuz :: basis :: formula :: contourK ++ fubini ++ shift)
    (`Maass.Density.LocalFactors :: oldRoute)
  let inverse := [`Maass.Kuz.logistic_beta, `Maass.Kuz.logistic_reflection,
    `Maass.Kuz.gap_transform, `Maass.Kuz.laplaceTerm_int, `Maass.Kuz.laplace_transform,
    `Maass.Kuz.crossK_int, `Maass.Kuz.crossK_integral, `Maass.Kuz.abelK_deriv,
    `Maass.Kuz.abelK_zero, `Maass.Kuz.abel_eq_cosine, `Maass.Kuz.abel_joint,
    `Maass.Kuz.hat_abel, `Maass.Kuz.cosine_fourier, `Maass.Kuz.fourier_twice_scaled,
    `Maass.Kuz.forward_of_profile, `Maass.Kuz.inverse_profile]
  let noOrbital := [`Maass.Kuz.OrbitalFor, `Maass.Kuz.KernelIdentities,
    `Maass.Kuz.LocalInversion, `Maass.Kuz.inverseOrbit] ++ spectralInputs ++ spectral
  check env `Maass.Kuz.forward_inverse (inverse ++ contourK) (`Maass.Kuz.InversePair :: noOrbital)
  check env `Maass.Kuz.window_pair
    (`Maass.Kuz.forward_inverse :: `Maass.Kuz.InversePair.parseval :: inverse ++ fubini) noOrbital
  let localProof := [`Maass.Kuz.identities_of_orbital, `Maass.Kuz.forward_inverse,
    `Maass.Kuz.inversion_of_identities, `Maass.Kuz.transforms_of_inversion]
  check env `Maass.Kuz.Plancherel.from_orbital
    (kuz :: localProof ++ inverse ++ contourK ++ fubini ++ orbit)
    (formula :: basis :: oldRoute)
  check env `Maass.Density.Cuspidal.KernelModel.from_orbital
    (`Maass.Density.Cuspidal.KernelModel.from_identities :: basis :: formula ::
      kuz :: localProof ++ inverse ++ contourK ++ fubini ++ orbit ++ direct)
    (`Maass.Density.LocalFactors :: oldRoute)
  check env `Maass.Kuz.macdonald
    [`Maass.Kuz.mac_joint, `Maass.Kuz.mac_integral, `Maass.Kuz.mac_split,
      `Maass.Kuz.shear_int, `Maass.Kuz.wave_integral, `Maass.Kuz.exp_change]
    (`Maass.Kuz.forward_inverse :: noOrbital)
  check env `Maass.Kuz.heat_geometry [`Maass.Kuz.gaussian_phase] noOrbital
  check env `Maass.Kuz.gaussian_macPair
    [`Maass.Kuz.macdonald, `Maass.Kuz.macTest_int, `Maass.Kuz.macMix_int,
      `Maass.Kuz.macPair_eq, `Maass.Kuz.window_pair, `Maass.Kuz.forward_inverse,
      `Maass.Kuz.gaussian_window, `Maass.Kuz.heat_wave, `Maass.Kuz.heat_cos,
      `Maass.Kuz.cosine_interchange] noOrbital
  let geometricHeat := [`Maass.Kuz.integral_sq_full, `Maass.Kuz.orbitHeat_swap,
    `Maass.Kuz.orbitScaled_int, `Maass.Kuz.heat_geometry, `Maass.Kuz.orbitHeat_reduce]
  check env `Maass.Kuz.orbitHeat_reduce geometricHeat
    (`Maass.Kuz.macdonald :: `Maass.Kuz.gaussian_window :: noOrbital)
  let uniqueness := [`Maass.Kuz.lap_analytic, `Maass.Kuz.lap_fourier, `Maass.Kuz.lap_unique,
    `Maass.Kuz.gaussian_unique]
  check env `Maass.Kuz.gaussian_unique uniqueness
    (`Maass.Kuz.heat_geometry :: `Maass.Kuz.gaussian_macPair :: noOrbital)
  let windowProof := [`Maass.Kuz.gaussian_pair, `Maass.Kuz.gaussian_macPair,
    `Maass.Kuz.macdonald, `Maass.Kuz.forward_inverse, `Maass.Kuz.pair_ready,
    `Maass.Kuz.local_ready, `Maass.Kuz.orbital_window] ++ geometricHeat ++ uniqueness
  check env `Maass.Kuz.orbital_window windowProof (spectralInputs ++ spectral)
  check env `Maass.Kuz.window_transforms (windowProof ++ localProof ++ inverse)
    (`Maass.Kuz.Plancherel :: `Maass.Kuz.Resolution :: spectral)
  let windowKuz := `Maass.Kuz.Plancherel.window_kuznetsov
  check env windowKuz (kuz :: `Maass.Kuz.window_transforms :: windowProof ++ cells ++ orbit ++ limits)
    (formula :: basis :: oldRoute)
  check env `Maass.Density.Cuspidal.KernelModel.spectral_density
    (windowKuz :: basis :: formula :: `Maass.Density.Cuspidal.KernelModel.from_mellin ::
      windowProof ++ localProof ++ inverse ++ contourK ++ shift ++ fubini ++ direct ++ mellin)
    (`Maass.Density.LocalFactors :: oldRoute)
  let extraction := [`Maass.Kuz.Wave.expands.coeff, `Maass.Kuz.mode_orthogonal,
    `Maass.Kuz.fourierMode_summable, `Maass.Kuz.waveK_mode_le]
  let modes := `Maass.Kuz.waveK_real :: extraction
  let eisen := [`Maass.Kuz.divisorRatio_prime, `Maass.Kuz.divisorRatio_le] ++ modes
  let cuspCoeff := `Maass.Kuz.Wave.CuspExpansion.coeff
  let eisCoeff := `Maass.Kuz.Wave.EisensteinExpansion.coeff
  let densityFactor := [`Maass.Kuz.completedZeta_norm, `Maass.Kuz.arch_gamma_half]
  check env `Maass.Kuz.eisAmp_sq densityFactor (spectralInputs ++ spectral)
  check env eisCoeff eisen (spectralInputs ++ spectral)
  check env cuspCoeff modes spectralInputs
  check env `Maass.Kuz.heightTests_dense [`Maass.Kuz.heightCut_tendsto] (spectralInputs ++ spectral)
  let extension := [`Maass.Kuz.heightTests_dense, `Maass.Kuz.probeMap,
    `Maass.Kuz.Wave.probe_integrable, `Maass.Kuz.ScalarParseval.contraction,
    `Maass.Kuz.ScalarParseval.transform_eq, `Maass.Kuz.ScalarParseval.full_norm]
  let construct := `Maass.Kuz.ScalarParseval.plancherel
  check env construct
    (cuspCoeff :: eisCoeff :: `Maass.Kuz.eisAmp_sq :: `Maass.Kuz.constantVector_inner ::
      extension ++ eisen ++ densityFactor)
    [windowKuz, kuz, `Maass.Kuz.Resolution, basis, formula]
  let scalarKuz := `Maass.Kuz.ScalarParseval.window_kuznetsov
  check env scalarKuz (construct :: windowKuz :: extension ++ windowProof)
    (formula :: basis :: oldRoute)
  check env `Maass.Density.Cuspidal.KernelModel.scalar_density
    (scalarKuz :: construct :: basis :: formula :: cuspCoeff :: eisCoeff ::
      extension ++ windowProof ++ mellin ++ direct)
    (`Maass.Density.LocalFactors :: oldRoute)
  let zeroMode := [`Maass.Kuz.incomplete_finite, `Maass.Kuz.incomplete_mem,
    `Maass.Kuz.unfold_incomplete, `Maass.Kuz.vanishing_height_test,
    `Maass.Kuz.Wave.constant_cont, `Maass.Kuz.levelCusp_iff]
  check env `Maass.Kuz.incomplete_height [`Maass.Kuz.incomplete_finite]
    (spectralInputs ++ spectral)
  check env `Maass.Kuz.levelCusp_iff_zero zeroMode (spectralInputs ++ spectral)
  check env `Maass.Kuz.inclusion_cuspidal
    (`Maass.Kuz.levelCusp_iff_zero :: `Maass.Kuz.Wave.CuspExpansion.zero :: extraction ++ zeroMode)
    (`Maass.Kuz.ScalarParseval :: spectralInputs)
  let odd := [`Maass.Kuz.mirror_preserving, `Maass.Kuz.incomplete_even,
    `Maass.Kuz.odd_mem_levelCusp, `Maass.Kuz.halfBand_pos, `Maass.Kuz.oddBand_orthogonal,
    `Maass.Kuz.cuspBand_independent, `Maass.Kuz.quotientArea_finite]
  check env `Maass.Kuz.levelCusp_infinite odd (kernel :: basis :: spectralInputs ++ spectral)
  check env `Maass.Kuz.cuspOperator_basis
    (`Maass.Kuz.levelCusp_infinite :: basis :: kernel :: odd)
    (formula :: `Maass.Kuz.ScalarParseval :: spectralInputs)

  let noSpectral := spectralInputs ++ spectral
  let gram := `Maass.Kuz.Gram.Matches.decompose
  check env gram [`Maass.Kuz.Gram.Matches.inner, `Maass.Kuz.Gram.Matches.residual] noSpectral
  check env `Maass.Kuz.rawPacket_total [`Maass.Kuz.no_residual, `Maass.Kuz.test_of_log] noSpectral
  check env `Maass.Kuz.phaseE_eq [`Maass.Kuz.completed_conj_one] noSpectral
  let span := `Maass.Kuz.packet_span
  check env span [`Maass.Kuz.rawPacket_total, `Maass.Kuz.scattering_sq] noSpectral
  let weak := `Maass.Kuz.weak_unique
  check env weak [`Maass.Kuz.shift_smooth, `Maass.Kuz.fourier_no_exponential,
    `Maass.Kuz.fourier_unique_ae, `Maass.Kuz.weak_zero] noSpectral
  let recovery := [weak, span, `Maass.Kuz.Gram.Matches.image_inner, `Maass.Kuz.packet_inner]
  check env `Maass.Kuz.IncompleteGram.square recovery noSpectral
  let split := `Maass.Kuz.packet_unfold
  check env split (gram :: `Maass.Kuz.IncompleteGram.recover :: recovery) noSpectral
  let packetKuz := `Maass.Kuz.packet_kuznetsov
  let noGlobal := [`Maass.Kuz.Plancherel, `Maass.Kuz.ScalarParseval,
    `Maass.Kuz.Wave.EisensteinExpansion]
  check env packetKuz
    (split :: gram :: cuspCoeff :: `Maass.Kuz.kuznetsov :: `Maass.Kuz.window_transforms ::
      recovery ++ windowProof ++ cells ++ orbit ++ limits)
    (formula :: basis :: noGlobal ++ oldRoute)
  check env `Maass.Kuz.packet_density
    (packetKuz :: `Maass.Kuz.cuspModel :: `Maass.Kuz.levelCusp_infinite :: basis :: formula ::
      `Maass.Density.Cuspidal.KernelModel.from_mellin :: mellin ++ direct)
    (`Maass.Density.LocalFactors :: noGlobal ++ oldRoute)

  let seriesInputs := noGlobal ++ noSpectral ++ [`Maass.Kuz.IncompleteGram, `Maass.Kuz.PrimePairings]
  let iw := [`Maass.Kuz.incomplete_automorphic, `Maass.Kuz.incomplete_box,
    `Maass.Kuz.incompleteFn_cont, `Maass.Kuz.incompleteWave]
  check env `Maass.Kuz.incomplete_inner (`Maass.Kuz.unfold_incomplete :: iw) seriesInputs
  check env `Maass.Kuz.incomplete_vector (`Maass.Kuz.unfold_wave :: iw) seriesInputs
  check env `Maass.Kuz.incomplete_fourier
    (`Maass.Kuz.arc_decomposition :: `Maass.Kuz.arcShell_fourier ::
      `Maass.Kuz.arc_vanish :: `Maass.Kuz.period :: iw) seriesInputs
  check env `Maass.Kuz.ramFactor_eq
    [`Maass.Kuz.ram_divisors, `Maass.Kuz.ram_moebius, `Maass.Kuz.ram_zero_series,
     `Maass.Kuz.ram_series, `Maass.Kloosterman.orthogonal] seriesInputs
  check env `Maass.Kuz.ram_reflection [`Maass.Kuz.phaseE_eq] seriesInputs
  check env `Maass.Kuz.ram_prime_factor [`Maass.Kuz.divisorRatio_prime] seriesInputs
  check env `Maass.Kuz.archMode_eq
    [`Maass.Kuz.horKernel_int, `Maass.Kuz.gaussian_phase, `Maass.Kuz.horizontal_laplace,
     `Maass.Kuz.horizontal_zero, `Maass.Kuz.horizontal_pos, `Maass.MellinK.besselK] seriesInputs
  check env `Maass.Kuz.eisMode_zero [`Maass.Kuz.ram_reflection] seriesInputs
  check env `Maass.Kuz.eisMode_prime [`Maass.Kuz.ram_prime_factor, `Maass.Kuz.waveK_reflect] seriesInputs
  check env `Maass.Kuz.arcMode_line
    [`Maass.Kuz.arc_inverted, `Maass.Kuz.SmoothHeight.mellinLine_inv,
     `Maass.Kuz.archMode_eq, `Maass.Kuz.lineOrbit_int] seriesInputs
  check env `Maass.Kuz.lineMode_int
    [`Maass.Kuz.lineTermRam_int, `Maass.Kuz.line_arch_int, `Maass.Kuz.ramFactor_eq] seriesInputs
  check env `Maass.Kuz.incomplete_mellin
    [`Maass.Kuz.arcMode_line, `Maass.Kuz.incomplete_fourier, `Maass.Kuz.lineTermRam_int,
     `Maass.Kuz.ramFactor_eq, `Maass.Kuz.ram_real, `Maass.Kuz.eisMode] seriesInputs
  check env `Maass.Kuz.reciprocal_strip
    [`Maass.Kuz.lower_in_strip, `Maass.OneLine.poly_shift, `Maass.OneLine.product] seriesInputs
  check env `Maass.Kuz.heightTransform_decay
    [`Maass.Kuz.laplace_rapid, `Maass.Density.laplace_parts] seriesInputs
  let boundary := [`Maass.Kuz.reciprocal_strip, `Maass.Kuz.heightTransform_decay,
    `Maass.Kuz.horizontal_bound, `Maass.Kuz.lineMode_bound, `Maass.Kuz.besselK_cont,
    `Maass.Kuz.lineMode_limit, `Maass.Kuz.incomplete_mellin]
  check env `Maass.Kuz.critical_mode boundary seriesInputs
  let primePair := `Maass.Kuz.prime_pairings
  check env primePair
    (`Maass.Kuz.critical_mode :: `Maass.Kuz.mixKernel_int :: `Maass.Kuz.eisMode_prime ::
      `Maass.Kuz.incomplete_vector :: `Maass.Kuz.critical_bound :: boundary)
    (`Maass.Kuz.IncompleteGram :: noGlobal ++ noSpectral)
  check env `Maass.Kuz.gram_kuznetsov
    (primePair :: packetKuz :: gram :: split :: boundary ++ recovery)
    (formula :: basis :: noGlobal ++ oldRoute)
  check env `Maass.Kuz.gram_density
    (primePair :: `Maass.Kuz.packet_density :: packetKuz :: basis :: formula :: boundary ++ direct)
    (`Maass.Density.LocalFactors :: noGlobal ++ oldRoute)

  let residue := `Maass.Kuz.zero_residue
  check env residue [`Maass.Kuz.xi2_two, `Maass.Kuz.scatter_residue,
    `Maass.Kuz.heightTransform_one] seriesInputs
  let rectangle := `Maass.Kuz.zero_rectangle
  check env rectangle [`Maass.Kuz.zeroIntegrand_near, `Maass.Kuz.zeroNumerator_diff,
    `Maass.Contour.Zeta23.Analytic.residueTheorem_finset] seriesInputs
  let growth := `Maass.Kuz.scatter_bound
  check env growth [`Maass.Kuz.completed_strip, `Maass.Kuz.reciprocal_gamma_strip,
    `Maass.Kuz.reciprocal_strip] seriesInputs
  check env `Maass.Kuz.edge_limit [growth, `Maass.Kuz.damp_suppression,
    `Maass.Kuz.heightTransform_decay] seriesInputs
  let shift := [`Maass.Kuz.critical_zero, `Maass.Kuz.incomplete_mellin,
    `Maass.Kuz.scatter_boundary, `Maass.Kuz.edge_limit, `Maass.Kuz.damped_limit,
    `Maass.Kuz.zero_vertical, rectangle, residue, growth]
  check env `Maass.Kuz.critical_zero shift.tail seriesInputs
  let pairing := `Maass.Kuz.incomplete_gram
  check env pairing
    (`Maass.Kuz.inverse_ae :: `Maass.Kuz.extend_surface :: `Maass.Kuz.smooth_profiles ::
      `Maass.Kuz.incomplete_inner :: `Maass.Kuz.scattering_symm :: shift)
    (`Maass.Kuz.PrimePairings :: noGlobal ++ noSpectral)
  check env `Maass.Kuz.cuspidal_kuznetsov
    (primePair :: pairing :: packetKuz :: gram :: split :: boundary ++ recovery ++ shift)
    (formula :: basis :: noGlobal ++ oldRoute)
  check env `Maass.Kuz.cuspidal_density
    (primePair :: pairing :: `Maass.Kuz.packet_density :: packetKuz :: basis :: formula ::
      boundary ++ direct ++ shift)
    (`Maass.Density.LocalFactors :: noGlobal ++ oldRoute)

  let row := `Maass.Kuz.heckeRow_mode
  let modesH := `Maass.Kuz.hecke_modes
  let firstH := `Maass.Kuz.hecke_first
  let besselH := `Maass.Kuz.HeckeEigen.bessel
  check env row [`Maass.Kuz.heckeRow_fourier, `Maass.Kuz.fourierCoeff_stretch,
    `Maass.Kuz.phase_nontrivial, `Maass.Kuz.periodic_stretch] seriesInputs
  check env modesH [row, `Maass.Kuz.Wave.periodic, `Maass.Kuz.fourierCoeff_sum] seriesInputs
  check env `Maass.Kuz.hecke_zero [modesH] seriesInputs
  check env besselH [firstH, modesH, row, `Maass.Kuz.HeckeEigen.mode] seriesInputs
  let noExpansion := [`Maass.Kuz.CuspModes, `Maass.Kuz.Wave.CuspExpansion,
    `Maass.Kuz.packet_kuznetsov] ++ noGlobal ++ oldRoute
  let firstKuz := `Maass.Kuz.first_kuznetsov
  check env firstKuz [primePair, pairing, besselH, `Maass.Kuz.FirstModes.probe_eq,
    `Maass.Kuz.window_transforms, `Maass.Kuz.kuznetsov] (basis :: formula :: noExpansion)
  check env `Maass.Kuz.first_density
    (firstKuz :: besselH :: primePair :: pairing :: basis :: formula :: direct) noExpansion
  let law := `Maass.Kuz.JointHecke.law
  check env law [firstH, modesH, `Maass.Kuz.mode_normalization, `Maass.Kuz.mode_height] seriesInputs
  let recurrence := `Maass.Kuz.HeckeLaw.recurrence
  check env recurrence [`Maass.Kuz.prime_pairs, `Maass.Kuz.HeckeLaw.prime] seriesInputs
  let mean := [`Maass.Kuz.JointHecke.square_series, `Maass.Kuz.weighted_bessel,
    `Maass.Kuz.bessel_sum, `Maass.Kuz.mode_orthogonal, `Maass.Kuz.JointHecke.scale,
    `Maass.Kuz.JointHecke.lower, `Maass.Kuz.weight_pos]
  let absolute := `Maass.Kuz.JointHecke.absolute
  check env absolute (firstH :: mean) seriesInputs
  let inverseEuler := `Maass.Kuz.HeckeLaw.euler_inverse
  check env inverseEuler [recurrence, `Maass.Kuz.HeckeLaw.coprime, `Maass.Kuz.HeckeLaw.local_product,
    `Maass.Kuz.tail_product] seriesInputs
  let firstNZ := `Maass.Kuz.JointHecke.first_nonzero
  check env firstNZ [firstH, `Maass.Kuz.Wave.parity.unique, `Maass.Kuz.levelCusp_iff_zero] seriesInputs
  check env `Maass.Kuz.CuspEigen.profile
    (firstNZ :: absolute :: law :: inverseEuler :: `Maass.Kuz.JointHecke.nonzero :: mean) seriesInputs
  let primeAbs := `Maass.Kuz.PrimeLog.prime_absolute
  let primeLog := `Maass.Kuz.PrimeLog.euler
  check env primeAbs [`Maass.Kuz.PrimeLog.leading_sum, `Maass.Kuz.PrimeLog.shifted_sum,
    `Maass.Kuz.PrimeLog.log_majorant] seriesInputs
  check env primeLog [inverseEuler, `Maass.Kuz.PrimeLog.uniform_factors,
    `Maass.Kuz.PrimeLog.atom_local_sum, `Maass.Kuz.PrimeLog.inverse_logDeriv] seriesInputs
  let disk := `Maass.Kuz.Growth.completed_disk
  check env disk [`Maass.Kuz.Growth.factor_lower, `Maass.Kuz.Growth.factor_upper,
    `Maass.Kuz.Growth.strip_mass, `Maass.Kuz.Growth.inv_bound, `Maass.Kuz.bounded_mellin] seriesInputs
  let localCount := `Maass.Kuz.Growth.local_bound
  let localDer := `Maass.Kuz.Growth.local_derivative
  check env localDer [localCount, `Maass.Kuz.Growth.remove_factors,
    `Maass.Kuz.Growth.log_factors, `Maass.Kuz.Growth.local_log] seriesInputs
  let heights := `Maass.Kuz.Growth.good_heights
  check env heights [disk, localDer, `Maass.Kuz.Growth.avoid_grid] seriesInputs
  let infinitelyMany := `Maass.Kuz.Growth.infinite_zeros
  check env infinitelyMany [primeAbs, primeLog, disk, localDer, `Maass.Psi.uniform,
    `Maass.Contour.Zeta23.Analytic.rectangleIntegral'_mul_logDeriv,
    `Maass.Kuz.Growth.Control.contour_value, `Maass.Kuz.Growth.vertical_lower] seriesInputs
  let zeroList := `Maass.Kuz.Growth.zero_list
  check env zeroList [infinitelyMany, `Maass.Kuz.Growth.Control.cover,
    `Maass.Kuz.Growth.Control.enumerate, `Maass.Kuz.Growth.fiber] seriesInputs
  check env `Maass.Kuz.profile_zeros [heights, zeroList, primeLog, primeAbs]
    (basis :: formula :: noExpansion)
  check env `Maass.Kuz.profile_density
    (firstKuz :: primePair :: pairing :: basis :: formula :: law :: firstNZ :: heights ::
      zeroList :: primeLog :: primeAbs :: direct) noExpansion
  let axisSeries := `Maass.Kuz.Axis.majorant
  let axisRec := `Maass.Kuz.Axis.reconstruct
  let axisProfile := `Maass.Kuz.Axis.profile
  check env axisSeries [`Maass.Kuz.Axis.wave_major, `Maass.Kuz.Axis.mode_power] seriesInputs
  check env axisRec [axisSeries, besselH, `Maass.Kuz.Axis.pair_mode,
    `Maass.Kuz.Wave.parity.coeff, `Maass.Kuz.levelCusp_iff_zero] seriesInputs
  check env axisProfile [axisRec, absolute, inverseEuler, `Maass.Kuz.Axis.decay,
    `Maass.Kuz.Axis.axis_limit, `Maass.Kuz.Axis.modular, `Maass.Kuz.Axis.expansion] seriesInputs
  check env `Maass.Kuz.mode_density
    (firstKuz :: primePair :: pairing :: basis :: formula :: law :: firstNZ :: heights ::
      zeroList :: primeLog :: primeAbs :: axisProfile :: absolute :: direct) noExpansion
  let stripBudget := `Maass.Kuz.StripWeight.modes_int_le
  check env stripBudget [`Maass.Kuz.StripWeight.major_sum, `Maass.Kuz.StripWeight.strip_integrable,
    `Maass.Kuz.StripWeight.bessel, `Maass.Kuz.fundamental] seriesInputs
  let unboundedRight := `Maass.Kuz.StripWeight.right
  check env unboundedRight [stripBudget, `Maass.Kuz.JointHecke.scale]
    (absolute :: `Maass.Kuz.CuspEigen :: seriesInputs)
  let geoBound := `Maass.Kuz.GeometricMode.bound
  check env geoBound [unboundedRight, firstNZ, besselH, `Maass.Kuz.Wave.reduce,
    `Maass.Kuz.StripWeight.uniform_coeff] (absolute :: `Maass.Kuz.CuspEigen :: seriesInputs)
  check env `Maass.Kuz.geometric_density
    (geoBound :: firstKuz :: basis :: formula :: heights :: zeroList :: axisProfile :: direct)
    noExpansion
  let eigenBound := `Maass.Kuz.CuspEigen.polynomial
  let escape := `Maass.Kuz.Escape.escapes
  let basisDiscrete := `Maass.Kuz.ModeBasis.discrete
  let basisTrace := `Maass.Kuz.ModeBasis.trace_formula
  let family := `Maass.Kuz.Joint.Family.basis
  let separated := [basis, `Maass.Density.Cuspidal.Realizes.discrete,
    `Maass.Kuz.cuspModel, `Maass.Kuz.geometric_density, `Maass.Kuz.mode_density]
  check env eigenBound [`Maass.Kuz.triangle_le, `Maass.Kuz.hecke_le] seriesInputs
  check env `Maass.Kuz.FirstBound.norm_bound [eigenBound, geoBound,
    `Maass.Kuz.FirstBound.positive, `Maass.Kuz.Wave.reduce] seriesInputs
  check env escape [`Maass.Kuz.Escape.continuous_hat, `Maass.Kuz.Escape.detects,
    `Maass.Kuz.vanishing_height_test, `Maass.Kuz.FirstModes.probe_eq] (separated ++ noExpansion)
  check env basisDiscrete [escape, geoBound, eigenBound, `Maass.Kuz.FirstBound.norm_bound]
    (separated ++ noExpansion)
  check env basisTrace [basisDiscrete, firstKuz, primePair, pairing] (formula :: separated ++ noExpansion)
  check env `Maass.Kuz.ModeBasis.density
    (basisTrace :: formula :: zeroList :: heights :: axisProfile :: direct) (separated ++ noExpansion)
  check env family [`Maass.Kuz.Joint.Family.dense, `Maass.Kuz.Joint.Family.contains,
    `Maass.Kuz.Joint.Family.countable, `Maass.Density.Cuspidal.finite_large] (spectral ++ separated)
  check env `Maass.Kuz.Joint.of_kernels [kernel, `Maass.Kuz.cuspOperator] (spectral ++ separated)
  check env `Maass.Kuz.Joint.mode_basis [family, `Maass.Kuz.levelCusp_infinite]
    (spectral ++ separated)
  let reflect := `Maass.Kuz.cuspReflection_symmetric
  check env reflect [`Maass.Kuz.mirror_preserving, `Maass.Kuz.incomplete_even,
    `Maass.Kuz.reflection_sq] seriesInputs
  check env `Maass.Kuz.Wave.reflection_parity [`Maass.Kuz.quotient_ext, `Maass.Kuz.tiles_ae,
    `Maass.Kuz.Wave.mirror_automorphic] seriesInputs
  check env `Maass.Kuz.Joint.with_reflection [family, `Maass.Kuz.Wave.reflection_parity,
    `Maass.Kuz.Joint.mode_basis] (spectral ++ separated)
  let autoSum := `Maass.Kuz.heckeValue_auto
  let moveFlip := `Maass.Kuz.Tri.move_flip
  let firstMarginal := `Maass.Kuz.Tri.fst_preserving
  let secondMarginal := `Maass.Kuz.Tri.snd_preserving
  let cuspAction := `Maass.Kuz.Tri.cuspHecke_ae
  check env autoSum [`Maass.Kuz.Tri.reduce, `Maass.Kuz.Tri.unique,
    `Maass.Kuz.Tri.perm_act, `Maass.Kuz.Wave.automorphic] seriesInputs
  check env moveFlip [`Maass.Kuz.Tri.matrix_flip, `Maass.Kuz.Tri.move_rel] seriesInputs
  check env firstMarginal [`Maass.Kuz.Tri.sheet_fst, `Maass.Kuz.Tri.two_signs,
    `Maass.Kuz.tiles_ae] seriesInputs
  check env secondMarginal [firstMarginal, moveFlip, `Maass.Kuz.Tri.total_swap,
    `Maass.Kuz.Tri.move_preserving] seriesInputs
  check env `Maass.Kuz.Tri.cuspHecke_symmetric [firstMarginal, secondMarginal,
    `Maass.Kuz.Tri.average_symmetric] seriesInputs
  check env `Maass.Kuz.Tri.operator_ae [`Maass.Kuz.Tri.summand_L2,
    `Maass.Kuz.Tri.sheet_integral, `Maass.Kuz.Tri.total_integral, secondMarginal] seriesInputs
  check env cuspAction [autoSum, `Maass.Kuz.Tri.operator_ae, `Maass.Kuz.hecke_zero,
    `Maass.Kuz.levelCusp_iff_zero] seriesInputs
  check env `Maass.Kuz.Joint.with_operators [cuspAction, family, `Maass.Kuz.Wave.joint_ae,
    `Maass.Kuz.Joint.with_reflection] (spectral ++ separated)
  let product := `Maass.Kuz.Products.compose
  let commuting := `Maass.Kuz.Tri.HasWave.commute
  let reflectionComm := `Maass.Kuz.Tri.HasWave.reflect_commute
  let smoothFull := `Maass.Kuz.Joint.Smoothing.full
  check env product [`Maass.Kuz.Products.partition, `Maass.Kuz.Products.correction,
    `Maass.Kuz.Products.coprime_row, `Maass.Kuz.Products.divisible_row,
    `Maass.Kuz.Products.join, `Maass.Kuz.Products.scale_cancel] seriesInputs
  check env commuting [product, cuspAction, `Maass.Kuz.Tri.commute_of_primes,
    `Maass.Kuz.Tri.HasWave.recurrence] seriesInputs
  check env reflectionComm [`Maass.Kuz.Tri.row_neg, cuspAction,
    `Maass.Kuz.Tri.reflected_ae] seriesInputs
  check env smoothFull [commuting, reflectionComm, reflect,
    `Maass.Kuz.Tri.cuspHecke_symmetric, `Maass.Kuz.Joint.Smoothing.ext] seriesInputs
  check env `Maass.Kuz.Joint.Smoothing.modes [smoothFull, `Maass.Kuz.Joint.Smoothing.eigen_wave,
    `Maass.Kuz.Joint.with_operators, family] (spectral ++ separated)
  let gap := `Maass.Kuz.Gap.spectral_gap
  let compareK := `Maass.Kuz.Gap.Decaying.bound
  let uniqueness := `Maass.Kuz.Gap.Decaying.proportional
  let besselODE := `Maass.Kuz.Schlafli.K_ode
  let firstODE := `Maass.Kuz.Gap.ModeEquation.first_mode
  check env `Maass.Kuz.Gap.not_fast [`Maass.Kuz.Gap.contraction, `Maass.Kuz.Gap.weight_sum,
    `Maass.Kuz.Gap.bounded, `Maass.Kuz.Wave.reduce, `Maass.Kuz.levelCusp_iff_zero] seriesInputs
  check env compareK [`Maass.Kuz.Gap.barrier_second, `Maass.Kuz.Gap.maximum,
    `Maass.Kuz.Gap.nonpositive_second] seriesInputs
  check env gap [compareK, `Maass.Kuz.Gap.not_fast, `Maass.Kuz.Gap.ModeEquation.fast]
    (smoothFull :: besselODE :: seriesInputs)
  check env uniqueness [`Maass.Kuz.Gap.Decaying.zero_of_tail_root,
    `Maass.Kuz.Gap.Decaying.zero_of_zero_data] (gap :: seriesInputs)
  check env besselODE [`Maass.Kuz.Schlafli.integral_first, `Maass.Kuz.Schlafli.integral_second,
    `Maass.Kuz.Schlafli.dx_primitive, `Maass.Kuz.Schlafli.K_limit, `Maass.Kuz.wave_integral]
    (gap :: seriesInputs)
  check env firstODE [gap, uniqueness, besselODE, `Maass.Kuz.Escape.detects] seriesInputs
  check env `Maass.Kuz.Joint.Smoothing.of_equations [firstODE, smoothFull, family,
    `Maass.Kuz.Joint.Smoothing.modes] (spectral ++ separated)
  let rescale := `Maass.Kuz.Joint.Smoothing.equations
  check env rescale [`Maass.Kuz.Gap.mode_hecke, `Maass.Kuz.Gap.mode_negative,
    `Maass.Kuz.Gap.Decaying.translate, cuspAction, `Maass.Kuz.hecke_first,
    `Maass.Kuz.Tri.reflected_ae] seriesInputs
  check env `Maass.Kuz.Joint.Smoothing.of_first [rescale, firstODE, gap,
    `Maass.Kuz.Joint.Smoothing.of_equations, smoothFull, family] (spectral ++ separated)
  let radialL := `Maass.Kuz.Radial.L_swap
  let decay := `Maass.Kuz.Radial.Eigen.decaying
  let admissible := `Maass.Kuz.Radial.admissible
  check env radialL [`Maass.Kuz.Radial.identity, `Maass.Kuz.Radial.bounds,
    `Maass.Kuz.Radial.integral_diff, `Maass.Kuz.Radial.diff₂] seriesInputs
  check env decay [radialL, `Maass.Kuz.Radial.Eigen.equation, `Maass.Kuz.Radial.conj_deriv,
    `Maass.Kuz.Radial.transform_limit] (gap :: besselODE :: seriesInputs)
  check env admissible [`Maass.Kuz.Radial.mean_integrable, `Maass.Kuz.Radial.energy_bound,
    `Maass.Kuz.StripWeight.bessel, `Maass.Kuz.StripWeight.chart_estimate] seriesInputs
  check env `Maass.Kuz.Joint.Smoothing.of_transform [admissible, decay, gap, firstODE, rescale,
    `Maass.Kuz.Joint.Smoothing.of_first, `Maass.Kuz.Joint.Smoothing.real_eigen, family]
    (spectral ++ separated)
  let horizontalGaussian := `Maass.Kuz.Radial.horizontal
  check env horizontalGaussian [`Maass.Kuz.Radial.gaussian_fourier, `Maass.Kuz.Radial.weight_eq,
    `Maass.Kuz.gaussian_phase] seriesInputs
  let convergence := `Maass.Kuz.Radial.abs_integrable
  let convolution := `Maass.Kuz.Radial.transform_convolution
  check env convergence [`Maass.Kuz.Radial.integral_norm, `Maass.Kuz.Radial.mass_bound,
    `Maass.Kuz.Radial.gaussian_mass, `Maass.Kuz.Radial.mean_integrable] seriesInputs
  check env convolution [convergence, `Maass.Kuz.Radial.shift_period,
    `Maass.Kuz.Radial.shift_mode, `Maass.Kuz.Radial.slice, horizontalGaussian] seriesInputs
  check env `Maass.Kuz.Joint.Smoothing.of_gaussian [convolution,
    `Maass.Kuz.Radial.eigen_convolution, `Maass.Kuz.Joint.Smoothing.of_transform,
    admissible, decay, gap, firstODE, family] (spectral ++ separated)
  let compactEval := `Maass.Kuz.SquareCompact.compact_of_eval
  let waveBound := `Maass.Kuz.Cancellation.wave_bound
  let gaussianCompact := `Maass.Kuz.Cancellation.compact
  check env compactEval [`Maass.Kuz.SquareCompact.eval_bound,
    `Maass.Kuz.SquareCompact.compact_of_summable, `Maass.Kuz.SquareCompact.norm_sum] seriesInputs
  check env waveBound [`Maass.Kuz.Cancellation.strip_mean, `Maass.Kuz.Cancellation.point_bound,
    `Maass.Kuz.Cancellation.symmetric_block, `Maass.Kuz.levelCusp_iff_zero, convergence] seriesInputs
  check env gaussianCompact [compactEval, waveBound, `Maass.Kuz.Cancellation.compact_of_square,
    `Maass.Kuz.Cancellation.compact_of_wave] seriesInputs
  check env `Maass.Kuz.Joint.GaussianFamily.basis [gaussianCompact,
    `Maass.Kuz.Joint.Smoothing.of_gaussian, convolution, decay, gap, family] (spectral ++ separated)
  let affine := `Maass.Kuz.Covariance.Matches.moved_ae
  let radialHecke := `Maass.Kuz.Joint.RadialFamily.hecke
  let radialReflection := `Maass.Kuz.Joint.RadialFamily.reflection
  let pairSwap := `Maass.Kuz.Radial.Compose.commute
  let radialCommute := `Maass.Kuz.Joint.RadialFamily.commute
  check env affine [`Maass.Kuz.Covariance.change_density,
    `Maass.Kuz.Covariance.change_measure, convergence] seriesInputs
  check env radialHecke [affine, `Maass.Kuz.Covariance.Matches.hecke,
    `Maass.Kuz.Joint.RadialFamily.extend, cuspAction] seriesInputs
  check env radialReflection [affine, `Maass.Kuz.Covariance.Matches.reflect,
    `Maass.Kuz.Joint.RadialFamily.extend, `Maass.Kuz.Tri.reflected_ae] seriesInputs
  check env pairSwap [`Maass.Kuz.Radial.Compose.invariant, `Maass.Kuz.Radial.Compose.kernel,
    `Maass.Kuz.Radial.Compose.pair_int, `Maass.Kuz.Radial.mean_integrable] seriesInputs
  check env radialCommute [pairSwap, convolution, radialHecke, radialReflection,
    `Maass.Kuz.Joint.RadialFamily.circle_unique] seriesInputs
  check env `Maass.Kuz.Joint.RadialFamily.basis [radialCommute, gaussianCompact,
    `Maass.Kuz.Joint.GaussianFamily.basis, decay, gap, family] (spectral ++ separated)
  let unfoldGaussian := `Maass.Kuz.Automorphic.swap
  let gaussianMass := `Maass.Kuz.Hyperbolic.mass_pos
  let surfaceSymmetry := `Maass.Kuz.Hyperbolic.symmetric
  let surfaceIntegral := `Maass.Kuz.Hyperbolic.smooth_rep
  let surfaceWave := `Maass.Kuz.Hyperbolic.wave_ae
  let surfaceFormula := `Maass.Kuz.Hyperbolic.gaussian_formula
  check env unfoldGaussian [`Maass.Kuz.Automorphic.unfold_nonneg,
    `Maass.Kuz.Tri.two_signs] seriesInputs
  check env gaussianMass [`Maass.Kuz.Hyperbolic.K_integrable, `Maass.Kuz.LogArea.integrable_iff,
    `Maass.Kuz.LogArea.preserving, `Maass.Kuz.Hyperbolic.K_log] seriesInputs
  check env surfaceSymmetry [unfoldGaussian, gaussianMass, `Maass.Kuz.Hyperbolic.K_mass,
    `Maass.Kuz.Hyperbolic.swap_preserving, `Maass.Kuz.Hyperbolic.fst_preserving,
    `Maass.Kuz.Hyperbolic.snd_preserving] seriesInputs
  check env surfaceIntegral [`Maass.Kuz.Hyperbolic.pairing, `Maass.Kuz.Hyperbolic.indicator_test,
    `Maass.Kuz.Automorphic.proj_meas] seriesInputs
  check env surfaceWave [`Maass.Kuz.Hyperbolic.smooth_cont, `Maass.Kuz.Hyperbolic.local_bound,
    `Maass.Kuz.Hyperbolic.represents] seriesInputs
  check env surfaceFormula [`Maass.Kuz.Automorphic.up_wave, `Maass.Kuz.LogArea.integral,
    `Maass.Kuz.Hyperbolic.K_log] seriesInputs
  let liftMean := `Maass.Kuz.Hyperbolic.cusp_mean
  let keepsCusp := `Maass.Kuz.Hyperbolic.invariant_cusp
  let cuspGaussian := `Maass.Kuz.Hyperbolic.cuspAction
  check env liftMean [`Maass.Kuz.Hyperbolic.height_test, `Maass.Kuz.Hyperbolic.constant_local,
    `Maass.Kuz.incomplete_finite, `Maass.Kuz.levelCusp_iff] seriesInputs
  check env keepsCusp [liftMean, surfaceWave, `Maass.Kuz.Hyperbolic.row_int,
    `Maass.Kuz.Hyperbolic.abs_cont, `Maass.Kuz.Radial.shift_period,
    `Maass.Kuz.levelCusp_iff_zero] seriesInputs
  check env cuspGaussian [keepsCusp, surfaceFormula, surfaceWave] seriesInputs
  check env `Maass.Kuz.Hyperbolic.cuspSymmetric [keepsCusp, surfaceSymmetry] seriesInputs
  check env `Maass.Kuz.Hyperbolic.cuspRegular [keepsCusp, surfaceWave] seriesInputs
  let concentrates := `Maass.Kuz.Hyperbolic.concentration
  let approximate := `Maass.Kuz.Hyperbolic.approximate
  let separatesSurface := `Maass.Kuz.Hyperbolic.separates
  let levelBasis := `Maass.Kuz.Hyperbolic.basis
  let levelKuz := `Maass.Kuz.levelOne_kuznetsov
  let mainDensity := `Maass.Kuz.harmonic_one_level_density
  check env concentrates [`Maass.Kuz.Hyperbolic.inner_lower, `Maass.Kuz.Hyperbolic.ratio_decay,
    `Maass.Kuz.Hyperbolic.innerMass_pos] seriesInputs
  check env approximate [concentrates, `Maass.Kuz.Hyperbolic.normalized_estimate,
    `Maass.Kuz.Hyperbolic.section_int] seriesInputs
  check env separatesSurface [approximate, surfaceSymmetry, `Maass.Kuz.Hyperbolic.weak_test,
    `Maass.Kuz.Hyperbolic.pairing, `Maass.Kuz.Hyperbolic.proj_cont] seriesInputs
  check env levelBasis [separatesSurface, keepsCusp, cuspGaussian, radialCommute,
    gaussianCompact, gap, family, `Maass.Kuz.Joint.RadialFamily.basis] (spectral ++ separated)
  check env levelKuz [levelBasis, basisTrace, firstKuz, primePair, pairing,
    `Maass.Kuz.window_transforms] (formula :: separated ++ noExpansion)
  check env mainDensity
    (levelKuz :: levelBasis :: basisTrace :: `Maass.Kuz.ModeBasis.density :: formula ::
     zeroList :: heights :: axisProfile :: direct) (separated ++ noExpansion)
