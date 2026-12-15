import conjectures.bench_plain_1.g_bdcbaf0c_von_mises_six_bounds
import conjectures.bench_plain_1.g_bdcbaf0c_von_mises_torus

/-!
Analytic verification of the six-label scalar window inequality (W₆) of doc-7jg Theorem 4
for every `κ ≥ 2/3` (the sharp right-endpoint threshold), together with the downstream
`P3 6 k`, `P2 6 k`, `Part A`, and torus `Part A` corollaries.

The proof uses the exact right-endpoint identity `ψ(π - 2σ)/ψ(σ) = 2c exp(-κ(2c - 1)(c + 1))`
for `c = cos σ > 1/2`, a small-`σ` MVT cutoff, and the tilted one-dimensional slice
`H_L(y) = ψ(y) + ψ(L + 3y/2) - ψ(L - y/2)`, which has no interior local minimum because
`H_L''(y) < 0` at every critical point `H_L'(y) = 0`.
-/
noncomputable section
open Real Set
namespace Minilab.Conjectures.VonMisesCircle.Separation
open Variation

/-! ### One-dimensional interior-minimum exclusion -/

private theorem secant_win {f d : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hd : ∀ x ∈ Icc a b, HasDerivAt f (d x) x) :
    ∃ ξ ∈ Ioo a b, f b - f a = d ξ * (b - a) := by
  have hc : ContinuousOn f (Icc a b) := fun x hx => (hd x hx).continuousAt.continuousWithinAt
  have hf : DifferentiableOn ℝ f (Ioo a b) := fun x hx =>
    (hd x ⟨hx.1.le, hx.2.le⟩).differentiableAt.differentiableWithinAt
  obtain ⟨ξ, hξ, he⟩ := exists_deriv_eq_slope f hab hc hf
  rw [(hd ξ ⟨hξ.1.le, hξ.2.le⟩).deriv] at he
  exact ⟨ξ, hξ, ((eq_div_iff (sub_ne_zero.mpr hab.ne')).mp he).symm⟩

private theorem pos_of_no_interior_min {H H' H'' : ℝ → ℝ} {y0 y1 : ℝ} (h01 : y0 < y1)
    (h1 : ∀ y ∈ Icc y0 y1, HasDerivAt H (H' y) y)
    (h2 : ∀ y ∈ Ioo y0 y1, HasDerivAt H' (H'' y) y)
    (hleft : 0 < H y0) (hright : 0 ≤ H y1)
    (hcrit : ∀ y ∈ Ioo y0 y1, H' y = 0 → H'' y < 0) :
    ∀ y ∈ Ico y0 y1, 0 < H y := by
  intro s hs
  by_contra hle
  have hsle : H s ≤ 0 := not_lt.mp hle
  have hcont : ContinuousOn H (Icc y0 y1) := fun y hy => (h1 y hy).continuousAt.continuousWithinAt
  obtain ⟨yStar, hyStar_mem, hyStar_min⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr h01.le) hcont
  have hyStar_le : H yStar ≤ H s := hyStar_min ⟨hs.1, hs.2.le⟩
  have hex : ∃ ym ∈ Ioo y0 y1, IsMinOn H (Icc y0 y1) ym := by
    rcases eq_or_lt_of_le hyStar_mem.2 with hy1 | hylt
    · have h0 : H yStar = 0 := by
        have : 0 ≤ H yStar := hy1 ▸ hright
        linarith
      have hs0 : H s = 0 := by linarith
      have hs_ne : s ≠ y0 := by intro heq; rw [heq] at hs0; linarith
      refine ⟨s, ⟨lt_of_le_of_ne hs.1 hs_ne.symm, hs.2⟩, fun y hy => ?_⟩
      have hle_y : H yStar ≤ H y := hyStar_min hy
      show H s ≤ H y
      linarith
    · have hy_ne : yStar ≠ y0 := by intro heq; rw [heq] at hyStar_le; linarith
      exact ⟨yStar, ⟨lt_of_le_of_ne hyStar_mem.1 hy_ne.symm, hylt⟩, hyStar_min⟩
  obtain ⟨ym, hym, hmin⟩ := hex
  have hloc : IsLocalMin H ym := hmin.isLocalMin (Icc_mem_nhds hym.1 hym.2)
  have hH'0 : H' ym = 0 := hloc.hasDerivAt_eq_zero (h1 ym ⟨hym.1.le, hym.2.le⟩)
  have hH''neg : H'' ym < 0 := hcrit ym hym hH'0
  have htend := (h2 ym hym).tendsto_slope_zero_right
  have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0), t⁻¹ • (H' (ym + t) - H' ym) < 0 :=
    htend.eventually (Iio_mem_nhds hH''neg)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδpos, hδ⟩ := hev
  let ε := min (δ / 2) ((y1 - ym) / 2)
  have hεpos : 0 < ε := lt_min (half_pos hδpos) (half_pos (sub_pos.mpr hym.2))
  have hεlt_δ : ε < δ := (min_le_left _ _).trans_lt (half_lt_self hδpos)
  have hεlt_y1 : ym + ε < y1 := by
    have : ε ≤ (y1 - ym) / 2 := min_le_right _ _
    linarith
  obtain ⟨ξ, hξ, hsec⟩ := secant_win (show ym < ym + ε by linarith) (fun y hy =>
    h1 y ⟨hym.1.le.trans hy.1, hy.2.trans hεlt_y1.le⟩)
  have hdist : dist (ξ - ym) 0 < δ := by
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hξ.1)]
    linarith [hξ.2]
  have hslope := hδ hdist (sub_pos.mpr hξ.1)
  simp only [smul_eq_mul, add_sub_cancel, hH'0, sub_zero] at hslope
  have hH'ξ : H' ξ < 0 := by
    have hinv : 0 < (ξ - ym)⁻¹ := inv_pos.mpr (sub_pos.mpr hξ.1)
    nlinarith
  have hlt : H (ym + ε) < H ym := by nlinarith
  have hge : H ym ≤ H (ym + ε) := hmin ⟨by linarith [hym.1], hεlt_y1.le⟩
  linarith

/-! ### Inflection bound, right endpoint, and MVT cutoff -/

theorem t0_le_pi_div_three {k t : ℝ} (hk : 2 / 3 ≤ k) (ht : t ∈ Ioo 0 (π / 2))
    (he : k * sin t ^ 2 = cos t) : t ≤ π / 3 := by
  by_contra hgt
  have hlt : π / 3 < t := not_le.mp hgt
  have hcos : cos t < 1 / 2 := by
    rw [← cos_pi_div_three]
    exact cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith [ht.2, pi_pos]) hlt
  have hsin : √3 / 2 < sin t := by
    rw [← sin_pi_div_three]
    exact sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [pi_pos]) ht.2.le hlt
  have hsin2 : 3 / 4 < sin t ^ 2 := by
    have h1 : (√3 / 2) ^ 2 < sin t ^ 2 := by nlinarith [sqrt_nonneg 3]
    have h2 : (√3 / 2) ^ 2 = 3 / 4 := by rw [div_pow, sq_sqrt (by norm_num)]; norm_num
    linarith
  nlinarith

/-- Exact right-endpoint inequality `ψ(π - 2σ) < ψ(σ)` for all `κ ≥ 2/3` and `σ ∈ (0, π/3)`. -/
theorem six_right_endpoint {k s : ℝ} (hk : 2 / 3 ≤ k) (hs : s ∈ Ioo 0 (π / 3)) :
    repulsion k (π - 2 * s) < repulsion k s := by
  have hkpos : 0 < k := by linarith
  have hsin_pos : 0 < sin s := sin_pos_of_pos_of_lt_pi hs.1 (by linarith [hs.2, pi_pos])
  have hc_gt : 1 / 2 < cos s := by
    rw [← cos_pi_div_three]
    exact cos_lt_cos_of_nonneg_of_le_pi hs.1.le (by linarith [pi_pos]) hs.2
  let c := cos s
  have hsin_ep : sin (π - 2 * s) = 2 * c * sin s := by
    rw [sin_pi_sub, sin_two_mul]; ring
  have hcos_ep : cos (π - 2 * s) = 1 - 2 * c ^ 2 := by
    rw [cos_pi_sub, cos_two_mul]; ring
  have hdiff : cos (π - 2 * s) - cos s = -((2 * c - 1) * (c + 1)) := by
    rw [hcos_ep]; ring
  have hk_exp : 2 * c - 1 < k * ((2 * c - 1) * (c + 1)) := by
    have h1 : 0 < 2 * c - 1 := by dsimp only [c]; linarith
    have h2 : 3 / 2 < c + 1 := by dsimp only [c]; linarith
    have h3 : (3 / 2 : ℝ) * (2 * c - 1) < (2 * c - 1) * (c + 1) := by nlinarith
    nlinarith
  have hexp_lt : exp (k * cos (π - 2 * s)) < exp (k * cos s) * exp (-(2 * c - 1)) := by
    rw [← exp_add]
    apply exp_lt_exp.mpr
    linarith [show k * cos (π - 2 * s) - k * cos s = -(k * ((2 * c - 1) * (c + 1))) by
      rw [← mul_sub, hdiff]; ring]
  have h2c_le : 2 * c ≤ exp (2 * c - 1) := by
    have := add_one_le_exp (2 * c - 1)
    linarith
  have hprod_le : 2 * c * exp (-(2 * c - 1)) ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_right h2c_le (exp_pos (-(2 * c - 1))).le
    rw [← exp_add, add_neg_cancel, exp_zero] at h1
    exact h1
  rw [repulsion_eq, repulsion_eq, hsin_ep]
  have hfac : 0 < k * (2 * c * sin s) := by
    have : 0 < c := by dsimp only [c]; linarith
    positivity
  calc
    k * (2 * c * sin s) * exp (k * cos (π - 2 * s))
        < k * (2 * c * sin s) * (exp (k * cos s) * exp (-(2 * c - 1))) :=
          mul_lt_mul_of_pos_left hexp_lt hfac
    _ = (2 * c * exp (-(2 * c - 1))) * (k * sin s * exp (k * cos s)) := by ring
    _ ≤ 1 * (k * sin s * exp (k * cos s)) :=
          mul_le_mul_of_nonneg_right hprod_le (by positivity)
    _ = k * sin s * exp (k * cos s) := one_mul _

private theorem repulsionD (k x : ℝ) : HasDerivAt (repulsion k) (-curvature k x) x := by
  have h : HasDerivAt (fun i => -force k i) (-curvature k x) x := (forceD k x).fun_neg
  have heq : (fun i => -force k i) = repulsion k := by funext i; rfl
  rwa [heq] at h

private theorem slice_hasDerivAt (k L y : ℝ) :
    HasDerivAt
      (fun x => repulsion k x + repulsion k (L + (3 / 2 : ℝ) * x) - repulsion k (L - (1 / 2 : ℝ) * x))
      (-curvature k y - (3 / 2 : ℝ) * curvature k (L + (3 / 2 : ℝ) * y) -
        (1 / 2 : ℝ) * curvature k (L - (1 / 2 : ℝ) * y)) y := by
  have h1 : HasDerivAt (repulsion k) (-curvature k y) y := repulsionD k y
  have hgb : HasDerivAt (fun x => L + (3 / 2 : ℝ) * x) (3 / 2 : ℝ) y := by
    simpa using ((hasDerivAt_id' y).const_mul (3 / 2 : ℝ)).const_add L
  have hga : HasDerivAt (fun x => L - (1 / 2 : ℝ) * x) (-(1 / 2 : ℝ)) y := by
    simpa using ((hasDerivAt_id' y).const_mul (1 / 2 : ℝ)).const_sub L
  have h2 : HasDerivAt (fun x => repulsion k (L + (3 / 2 : ℝ) * x))
      (-(curvature k (L + (3 / 2 : ℝ) * y) * (3 / 2 : ℝ))) y := by
    simpa only [Function.comp_def, repulsion] using ((forceD k (L + (3 / 2 : ℝ) * y)).comp y hgb).fun_neg
  have h3 : HasDerivAt (fun x => repulsion k (L - (1 / 2 : ℝ) * x))
      (-(curvature k (L - (1 / 2 : ℝ) * y) * -(1 / 2 : ℝ))) y := by
    simpa only [Function.comp_def, repulsion] using ((forceD k (L - (1 / 2 : ℝ) * y)).comp y hga).fun_neg
  convert (h1.fun_add h2).fun_sub h3 using 1; ring

private theorem slice_hasDerivAt2 (k L y : ℝ) :
    HasDerivAt
      (fun x => -curvature k x - (3 / 2 : ℝ) * curvature k (L + (3 / 2 : ℝ) * x) -
        (1 / 2 : ℝ) * curvature k (L - (1 / 2 : ℝ) * x))
      (-(k * sin y * exp (k * cos y) * (1 + 3 * k * cos y - k ^ 2 * sin y ^ 2)) -
        9 / 4 * (k * sin (L + (3 / 2 : ℝ) * y) * exp (k * cos (L + (3 / 2 : ℝ) * y)) *
          (1 + 3 * k * cos (L + (3 / 2 : ℝ) * y) - k ^ 2 * sin (L + (3 / 2 : ℝ) * y) ^ 2)) +
        1 / 4 * (k * sin (L - (1 / 2 : ℝ) * y) * exp (k * cos (L - (1 / 2 : ℝ) * y)) *
          (1 + 3 * k * cos (L - (1 / 2 : ℝ) * y) - k ^ 2 * sin (L - (1 / 2 : ℝ) * y) ^ 2))) y := by
  have h1 := (curvD k y).fun_neg
  have hgb : HasDerivAt (fun x => L + (3 / 2 : ℝ) * x) (3 / 2 : ℝ) y := by
    simpa using ((hasDerivAt_id' y).const_mul (3 / 2 : ℝ)).const_add L
  have hga : HasDerivAt (fun x => L - (1 / 2 : ℝ) * x) (-(1 / 2 : ℝ)) y := by
    simpa using ((hasDerivAt_id' y).const_mul (1 / 2 : ℝ)).const_sub L
  have h2c : HasDerivAt (fun x => curvature k (L + (3 / 2 : ℝ) * x))
      (k * sin (L + (3 / 2 : ℝ) * y) * exp (k * cos (L + (3 / 2 : ℝ) * y)) *
        (1 + 3 * k * cos (L + (3 / 2 : ℝ) * y) - k ^ 2 * sin (L + (3 / 2 : ℝ) * y) ^ 2) * (3 / 2 : ℝ)) y := by
    simpa only [Function.comp_def] using (curvD k (L + (3 / 2 : ℝ) * y)).comp y hgb
  have h3c : HasDerivAt (fun x => curvature k (L - (1 / 2 : ℝ) * x))
      (k * sin (L - (1 / 2 : ℝ) * y) * exp (k * cos (L - (1 / 2 : ℝ) * y)) *
        (1 + 3 * k * cos (L - (1 / 2 : ℝ) * y) - k ^ 2 * sin (L - (1 / 2 : ℝ) * y) ^ 2) * -(1 / 2 : ℝ)) y := by
    simpa only [Function.comp_def] using (curvD k (L - (1 / 2 : ℝ) * y)).comp y hga
  have h2 := h2c.const_mul (3 / 2 : ℝ)
  have h3 := h3c.const_mul (1 / 2 : ℝ)
  convert (h1.fun_sub h2).fun_sub h3 using 1; ring

private theorem curv_neg_of_lt_inflection {k t x : ℝ} (hk : 0 < k) (ht : t ∈ Ioo 0 (π / 2))
    (he : k * sin t ^ 2 = cos t) (hx0 : 0 ≤ x) (hxt : x < t) : curvature k x < 0 := by
  have h0 : curvature k x = k * (k * sin x ^ 2 - cos x) * exp (k * cos x) := by
    unfold curvature; ring
  rw [h0]
  have hcos_gt : cos t < cos x :=
    cos_lt_cos_of_nonneg_of_le_pi hx0 (by linarith [ht.2, pi_pos]) hxt
  have hsin_lt : sin x < sin t :=
    sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [hx0, pi_pos]) ht.2.le hxt
  have hsin_nn : 0 ≤ sin x := sin_nonneg_of_mem_Icc ⟨hx0, by linarith [hxt, ht.2, pi_pos]⟩
  have hsin2 : sin x ^ 2 < sin t ^ 2 := by nlinarith
  have hfac : k * sin x ^ 2 - cos x < 0 := by nlinarith [he]
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hk hfac) (exp_pos _)

theorem mvt_window_six {k s a : ℝ} (hk : 2 / 3 ≤ k) (hs : s ∈ Ioo 0 (π / 3))
    (hu : k * (1 - cos s) ≤ uA (1 / k)) :
    repulsion k a - repulsion k (a + 2 * s) < repulsion k s := by
  have hkpos : 0 < k := by linarith
  have hepos : 0 < 1 / k := one_div_pos.mpr hkpos
  have he32 : 1 / k ≤ 3 / 2 := by rw [div_le_iff₀ hkpos]; linarith
  have hd : ∀ x ∈ Icc a (a + 2 * s), HasDerivAt (repulsion k) (-curvature k x) x :=
    fun x _ => repulsionD k x
  obtain ⟨ξ, _, hsec⟩ := secant_win (show a < a + 2 * s by linarith [hs.1]) hd
  have hcurv : curvature k ξ ≤ (4463 / 10000 : ℝ) * (k * exp k) := by
    rw [curvHat_eq hkpos ξ]
    have huξ : 0 ≤ k * (1 - cos ξ) := mul_nonneg hkpos.le (sub_nonneg.mpr (cos_le_one ξ))
    have hle := curvHat_le_M2 hepos.le he32 huξ
    have hke : 0 ≤ k * exp k := by positivity
    linarith [mul_le_mul_of_nonneg_left hle hke]
  have hdiff : repulsion k a - repulsion k (a + 2 * s) ≤ 2 * (4463 / 10000 : ℝ) * (k * exp k * s) := by
    have heq : repulsion k a - repulsion k (a + 2 * s) = curvature k ξ * (2 * s) := by linarith
    rw [heq]
    nlinarith [hs.1]
  have hsin_div : 1 - (37 / 100 : ℝ) * (1 / k) * uA (1 / k) ≤ sin s / s := by
    have h1 := sin_div_ge hs.1 hs.2.le
    have h2 : 1 - cos s = (1 / k) * (k * (1 - cos s)) := by field_simp [hkpos.ne']
    rw [h2] at h1
    have h3 : (1 / k) * (k * (1 - cos s)) ≤ (1 / k) * uA (1 / k) :=
      mul_le_mul_of_nonneg_left hu hepos.le
    linarith
  have hexp_s : exp (-(uA (1 / k))) ≤ exp (-(k * (1 - cos s))) :=
    exp_le_exp.mpr (neg_le_neg hu)
  have hmvt_lt := uA_mvt_bound hepos.le he32
  have h1pos : 0 < 1 - (37 / 100 : ℝ) * (1 / k) * uA (1 / k) := by
    have hdA : 0 < 1 + (38 / 100 : ℝ) * (1 / k) := by linarith
    unfold uA; rw [sub_pos, mul_div_assoc', div_lt_one hdA]; nlinarith
  have hprod : 2 * (4463 / 10000 : ℝ) < (sin s / s) * exp (-(k * (1 - cos s))) :=
    hmvt_lt.trans_le (mul_le_mul hsin_div hexp_s (exp_pos _).le (h1pos.le.trans hsin_div))
  have hrep : repulsion k s = (sin s / s) * exp (-(k * (1 - cos s))) * (k * exp k * s) := by
    rw [repulsion_eq]
    have hexp_eq : exp (-(k * (1 - cos s))) * exp k = exp (k * cos s) := by
      rw [← exp_add]; congr 1; ring
    have hsin_eq : sin s / s * s = sin s := div_mul_cancel₀ _ hs.1.ne'
    calc
      k * sin s * exp (k * cos s)
          = k * (sin s / s * s) * (exp (-(k * (1 - cos s))) * exp k) := by rw [hsin_eq, hexp_eq]
      _ = (sin s / s) * exp (-(k * (1 - cos s))) * (k * exp k * s) := by ring
  rw [hrep]
  exact hdiff.trans_lt (mul_lt_mul_of_pos_right hprod (mul_pos (mul_pos hkpos (exp_pos k)) hs.1))

/-! ### Main six-label window theorem (W₆) for all `κ ≥ 2/3` -/

private theorem window_six_eq (s : ℝ) : (((6 : ℕ) : ℝ) - 2) * s / 2 = 2 * s := by norm_num; ring

private theorem rep_mono_anti_six {k t : ℝ} (hk : 0 < k) (ht : t ∈ Ioo 0 (π / 2))
    (he : k * sin t ^ 2 = cos t) :
    StrictMonoOn (repulsion k) (Icc 0 t) ∧ StrictAntiOn (repulsion k) (Icc t π) := by
  obtain ⟨t', ht', he', hmono, hanti⟩ := inflection hk
  obtain rfl := unique_inflection hk ht ht' he he'
  exact ⟨hmono, hanti⟩

private theorem rep_le_at_inflection {k t x : ℝ} (hk : 0 < k) (ht : t ∈ Ioo 0 (π / 2))
    (he : k * sin t ^ 2 = cos t) (hx : x ∈ Icc 0 π) : repulsion k x ≤ repulsion k t := by
  obtain ⟨hmono, hanti⟩ := rep_mono_anti_six hk ht he
  by_cases hxt : x ≤ t
  · rcases hxt.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact (hmono ⟨hx.1, hxt⟩ ⟨ht.1.le, le_rfl⟩ hlt).le
  · exact (hanti ⟨le_rfl, by linarith [ht.2, pi_pos]⟩ ⟨le_of_not_ge hxt, hx.2⟩ (not_le.mp hxt)).le

/-- The scalar window inequality (W₆) of doc-7jg Theorem 4 holds for all `κ ≥ 2/3`. -/
theorem six_windows {k t : ℝ} (hk : 2 / 3 ≤ k) (ht : t ∈ Ioo 0 (π / 2))
    (he : k * sin t ^ 2 = cos t) : WindowTest 6 k t := by
  have hkpos : 0 < k := by linarith
  have hepos : 0 < 1 / k := one_div_pos.mpr hkpos
  have he32 : 1 / k ≤ 3 / 2 := by rw [div_le_iff₀ hkpos]; linarith
  have ht_le : t ≤ π / 3 := t0_le_pi_div_three hk ht he
  have hct_ge : 1 / 2 ≤ cos t := by
    rcases ht_le.eq_or_lt with rfl | hlt
    · rw [cos_pi_div_three]
    · rw [← cos_pi_div_three]
      exact (cos_lt_cos_of_nonneg_of_le_pi ht.1.le (by linarith [pi_pos]) hlt).le
  have hct_lt : cos t < 1 := by
    rw [← cos_zero]
    exact cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [ht.2, pi_pos]) ht.1
  have hct_pos : 0 < cos t := by linarith
  have he_eq : 1 / k = (1 - cos t ^ 2) / cos t := by
    rw [← Real.sin_sq]
    have hsin2 : 0 < sin t ^ 2 := sq_pos_of_pos (sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, pi_pos]))
    field_simp [hkpos.ne', hct_pos.ne']
    linarith [he]
  have hu0_eq : k * (1 - cos t) = cos t / (1 + cos t) := by
    have h1c : (0 : ℝ) < 1 + cos t := by linarith
    have hk_eq : k = cos t / (1 - cos t ^ 2) := by
      rw [← Real.sin_sq]
      have hsin2 : sin t ^ 2 ≠ 0 := (sq_pos_of_pos (sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, pi_pos]))).ne'
      exact eq_div_of_mul_eq hsin2 he
    rw [hk_eq]
    have h1c2 : 1 - cos t ^ 2 ≠ 0 := by nlinarith
    field_simp [h1c.ne', h1c2]; ring
  obtain ⟨hmono, _⟩ := rep_mono_anti_six hkpos ht he
  intro s hs hsl a ha
  rw [window_six_eq] at ha ⊢
  have hst : s < t := (lt_min_iff.mp hsl).1
  have hspi : s < π / 3 := hst.trans_le ht_le
  -- Free case 1: `a ≤ s`
  by_cases has : a ≤ s
  · have hpa : repulsion k a ≤ repulsion k s := by
      rcases has.eq_or_lt with rfl | hlt
      · exact le_rfl
      · exact (hmono ⟨ha.1, has.trans hst.le⟩ ⟨hs.le, hst.le⟩ hlt).le
    have hpb : 0 < repulsion k (a + 2 * s) := by
      rw [repulsion_eq]
      have hsin : 0 < sin (a + 2 * s) :=
        sin_pos_of_pos_of_lt_pi (by linarith [ha.1]) (by linarith [hspi])
      positivity
    linarith
  have hsa : s < a := not_le.mp has
  -- Free case 2: right endpoint `a = π - 2 * s`
  by_cases ha_ep : a = π - 2 * s
  · subst ha_ep
    have hpi : repulsion k (π - 2 * s + 2 * s) = 0 := by
      rw [sub_add_cancel, repulsion_eq, sin_pi, mul_zero, zero_mul]
    rw [hpi, sub_zero]
    exact six_right_endpoint hk ⟨hs, hspi⟩
  have ha_lt : a < π - 2 * s := lt_of_le_of_ne ha.2 ha_ep
  -- Free case 3: small `σ` MVT cutoff `k * (1 - cos s) ≤ uA (1 / k)`
  by_cases hu_mvt : k * (1 - cos s) ≤ uA (1 / k)
  · exact mvt_window_six hk ⟨hs, hspi⟩ hu_mvt
  have hu_gt : uA (1 / k) < k * (1 - cos s) := not_le.mp hu_mvt
  -- Main interior case: tilted slice `H_L(y) = ψ(y) + ψ(L + 3y/2) - ψ(L - y/2)`
  let L := a + s / 2
  let y0 := arccos (1 - (1 / k) * uA (1 / k))
  let y1 := min t (min (2 / 3 * L) (2 / 3 * (π - L)))
  have huA_pos : 0 < uA (1 / k) := by unfold uA; positivity
  have heuA_lt1 : (1 / k) * uA (1 / k) < 1 - cos s := by
    have := mul_lt_mul_of_pos_left hu_gt hepos
    rwa [← mul_assoc, one_div_mul_cancel hkpos.ne', one_mul] at this
  have hcos_y0 : cos y0 = 1 - (1 / k) * uA (1 / k) := by
    dsimp only [y0]
    apply cos_arccos
    · have : -1 ≤ cos s := neg_one_le_cos s
      linarith
    · linarith [mul_pos hepos huA_pos]
  have hy0_pos : 0 < y0 := by
    dsimp only [y0]
    rw [arccos_pos]
    have : 1 - (1 / k) * uA (1 / k) < 1 := by linarith [mul_pos hepos huA_pos]
    have : cos s < 1 - (1 / k) * uA (1 / k) := by linarith
    have : 0 < cos s := by
      have : 1 / 2 < cos s := by
        rw [← cos_pi_div_three]
        exact cos_lt_cos_of_nonneg_of_le_pi hs.le (by linarith [pi_pos]) hspi
      linarith
    linarith
  have hy0_lt_s : y0 < s := by
    have hcos_lt : cos s < cos y0 := by rw [hcos_y0]; linarith
    have hy0_le_pi : y0 ≤ π := arccos_le_pi _
    by_contra hge
    have hs_le : s ≤ y0 := not_lt.mp hge
    rcases hs_le.eq_or_lt with rfl | hlt
    · exact lt_irrefl _ hcos_lt
    · exact (cos_lt_cos_of_nonneg_of_le_pi hs.le hy0_le_pi hlt).not_gt hcos_lt
  have hs_lt_y1 : s < y1 := by
    dsimp only [y1]
    exact lt_min hst (lt_min (by dsimp only [L]; linarith) (by dsimp only [L]; linarith))
  have hy1_le_t : y1 ≤ t := min_le_left _ _
  have hy1_le_L : y1 ≤ 2 / 3 * L := (min_le_right _ _).trans (min_le_left _ _)
  have hy1_le_piL : y1 ≤ 2 / 3 * (π - L) := (min_le_right _ _).trans (min_le_right _ _)
  let H := fun y => repulsion k y + repulsion k (L + 3 / 2 * y) - repulsion k (L - 1 / 2 * y)
  let H' := fun y => -curvature k y - 3 / 2 * curvature k (L + 3 / 2 * y) -
    1 / 2 * curvature k (L - 1 / 2 * y)
  let H'' := fun y =>
    -(k * sin y * exp (k * cos y) * (1 + 3 * k * cos y - k ^ 2 * sin y ^ 2)) -
    9 / 4 * (k * sin (L + 3 / 2 * y) * exp (k * cos (L + 3 / 2 * y)) *
      (1 + 3 * k * cos (L + 3 / 2 * y) - k ^ 2 * sin (L + 3 / 2 * y) ^ 2)) +
    1 / 4 * (k * sin (L - 1 / 2 * y) * exp (k * cos (L - 1 / 2 * y)) *
      (1 + 3 * k * cos (L - 1 / 2 * y) - k ^ 2 * sin (L - 1 / 2 * y) ^ 2))
  have hH1 : ∀ y ∈ Icc y0 y1, HasDerivAt H (H' y) y := fun y _ => slice_hasDerivAt k L y
  have hH2 : ∀ y ∈ Ioo y0 y1, HasDerivAt H' (H'' y) y := fun y _ => slice_hasDerivAt2 k L y
  have hleft : 0 < H y0 := by
    have hku0 : k * (1 - cos y0) ≤ uA (1 / k) := by
      rw [hcos_y0]; field_simp [hkpos.ne']; linarith
    have hm := mvt_window_six (a := L - 1 / 2 * y0) hk
      ⟨hy0_pos, hy0_lt_s.trans hspi⟩ hku0
    have harg : L - 1 / 2 * y0 + 2 * y0 = L + 3 / 2 * y0 := by ring
    rw [harg] at hm
    dsimp only [H]; linarith
  have hright : 0 ≤ H y1 := by
    have hy1_pos : 0 < y1 := hy0_pos.trans (hy0_lt_s.trans hs_lt_y1)
    have ha1_ge : y1 ≤ L - 1 / 2 * y1 := by linarith [hy1_le_L]
    have hb1_le : L + 3 / 2 * y1 ≤ π := by linarith [hy1_le_piL]
    have ha1_mem : L - 1 / 2 * y1 ∈ Icc 0 π := ⟨by linarith, by linarith⟩
    have hb1_mem : L + 3 / 2 * y1 ∈ Icc 0 π := ⟨by linarith, hb1_le⟩
    have hrep_b : 0 ≤ repulsion k (L + 3 / 2 * y1) := by
      rw [repulsion_eq]
      exact mul_nonneg (mul_nonneg hkpos.le (sin_nonneg_of_mem_Icc hb1_mem)) (exp_pos _).le
    have hmin_cases : y1 = t ∨ y1 = 2 / 3 * L ∨ y1 = 2 / 3 * (π - L) := by
      dsimp only [y1]
      rcases min_choice t (min (2 / 3 * L) (2 / 3 * (π - L))) with h1 | h1
      · exact Or.inl h1
      · rcases min_choice (2 / 3 * L) (2 / 3 * (π - L)) with h2 | h2
        · exact Or.inr (Or.inl (h1.trans h2))
        · exact Or.inr (Or.inr (h1.trans h2))
    rcases hmin_cases with hyt | hyL | hypiL
    · have hle := rep_le_at_inflection hkpos ht he ha1_mem
      rw [← hyt] at hle
      dsimp only [H]; linarith
    · have ha1_eq : L - 1 / 2 * y1 = y1 := by linarith
      dsimp only [H]; rw [ha1_eq]; linarith
    · have hb1_eq : L + 3 / 2 * y1 = π := by linarith
      have ha1_eq : L - 1 / 2 * y1 = π - 2 * y1 := by linarith
      have hpi0 : repulsion k π = 0 := by rw [repulsion_eq, sin_pi, mul_zero, zero_mul]
      dsimp only [H]; rw [hb1_eq, ha1_eq, hpi0, add_zero]
      rcases (hy1_le_t.trans ht_le).eq_or_lt with hpi3 | hlt_pi3
      · rw [hpi3]
        have hsub : π - 2 * (π / 3) = π / 3 := by ring
        rw [hsub, sub_self]
      · exact (sub_pos.mpr (six_right_endpoint hk ⟨hy1_pos, hlt_pi3⟩)).le
  have hcrit : ∀ y ∈ Ioo y0 y1, H' y = 0 → H'' y < 0 := by
    intro y hy hH'y
    have hy_pos : 0 < y := hy0_pos.trans hy.1
    have hy_lt_t : y < t := hy.2.trans_le hy1_le_t
    have hay_gt : y < L - 1 / 2 * y := by linarith [hy.2, hy1_le_L]
    have hby_lt : L + 3 / 2 * y < π := by linarith [hy.2, hy1_le_piL]
    have hy_mem : y ∈ Icc 0 π := ⟨hy_pos.le, by linarith [hy_lt_t, ht.2, pi_pos]⟩
    have hay_mem : L - 1 / 2 * y ∈ Icc 0 π := ⟨by linarith, by linarith⟩
    have hby_mem : L + 3 / 2 * y ∈ Icc 0 π := ⟨by linarith, hby_lt.le⟩
    have hH''_eq : H'' y = -(k * √k * exp k) *
        (thirdHat (k * (1 - cos y)) (1 / k) +
          (9 / 4 : ℝ) * thirdHat (k * (1 - cos (L + 3 / 2 * y))) (1 / k) -
          (1 / 4 : ℝ) * thirdHat (k * (1 - cos (L - 1 / 2 * y))) (1 / k)) := by
      dsimp only [H'']
      rw [thirdHat_eq hkpos hy_mem, thirdHat_eq hkpos hby_mem, thirdHat_eq hkpos hay_mem]
      ring
    rw [hH''_eq]
    have huyA : uA (1 / k) ≤ k * (1 - cos y) := by
      have hcos : cos y < cos y0 := cos_lt_cos_of_nonneg_of_le_pi hy0_pos.le hy_mem.2 hy.1
      rw [hcos_y0] at hcos
      have h1 : (1 / k) * uA (1 / k) < 1 - cos y := by linarith
      have := mul_lt_mul_of_pos_left h1 hkpos
      rw [← mul_assoc, mul_one_div_cancel hkpos.ne', one_mul] at this
      exact this.le
    have huy0 : k * (1 - cos y) ≤ cos t / (1 + cos t) := by
      rw [← hu0_eq]
      have hcos := cos_lt_cos_of_nonneg_of_le_pi hy_pos.le (by linarith [ht.2, pi_pos]) hy_lt_t
      exact mul_le_mul_of_nonneg_left (by linarith) hkpos.le
    have hua0 : 0 ≤ k * (1 - cos (L - 1 / 2 * y)) :=
      mul_nonneg hkpos.le (sub_nonneg.mpr (cos_le_one _))
    have hua2 : (1 / k) * (k * (1 - cos (L - 1 / 2 * y))) ≤ 2 := by
      rw [← mul_assoc, one_div_mul_cancel hkpos.ne', one_mul]
      linarith [neg_one_le_cos (L - 1 / 2 * y)]
    have hub0 : 0 ≤ k * (1 - cos (L + 3 / 2 * y)) :=
      mul_nonneg hkpos.le (sub_nonneg.mpr (cos_le_one _))
    have hub2 : (1 / k) * (k * (1 - cos (L + 3 / 2 * y))) ≤ 2 := by
      rw [← mul_assoc, one_div_mul_cancel hkpos.ne', one_mul]
      linarith [neg_one_le_cos (L + 3 / 2 * y)]
    have hcase : cos t / (1 + cos t) ≤ k * (1 - cos (L - 1 / 2 * y)) ∨
        uB (1 / k) ≤ k * (1 - cos y) := by
      by_cases hat : t ≤ L - 1 / 2 * y
      · left
        rw [← hu0_eq]
        rcases hat.eq_or_lt with rfl | hlt
        · exact le_rfl
        · have hcos := cos_lt_cos_of_nonneg_of_le_pi ht.1.le hay_mem.2 hlt
          exact mul_le_mul_of_nonneg_left (by linarith) hkpos.le
      · right
        have hay_lt_t : L - 1 / 2 * y < t := not_le.mp hat
        have hcurv_a_neg : curvature k (L - 1 / 2 * y) < 0 :=
          curv_neg_of_lt_inflection hkpos ht he hay_mem.1 hay_lt_t
        have hcurv_b_le : curvHat (k * (1 - cos (L + 3 / 2 * y))) (1 / k) ≤ 4463 / 10000 :=
          curvHat_le_M2 hepos.le he32 hub0
        have hcurv_y_eq : -curvature k y =
            3 / 2 * curvature k (L + 3 / 2 * y) + 1 / 2 * curvature k (L - 1 / 2 * y) := by
          dsimp only [H'] at hH'y; linarith
        have hcurv_y_lt : -curvature k y < (3 / 2 : ℝ) * (4463 / 10000) * (k * exp k) := by
          have hb_le : curvature k (L + 3 / 2 * y) ≤ (4463 / 10000 : ℝ) * (k * exp k) := by
            rw [curvHat_eq hkpos]
            have hke : 0 ≤ k * exp k := by positivity
            linarith [mul_le_mul_of_nonneg_left hcurv_b_le hke]
          linarith
        have hhat_y : -curvHat (k * (1 - cos y)) (1 / k) < (3 / 2 : ℝ) * (4463 / 10000) := by
          rw [curvHat_eq hkpos y] at hcurv_y_lt
          have hke : 0 < k * exp k := by positivity
          have hmul : k * exp k * (-curvHat (k * (1 - cos y)) (1 / k)) <
              k * exp k * ((3 / 2 : ℝ) * (4463 / 10000)) := by linarith
          exact lt_of_mul_lt_mul_left hmul hke.le
        have hhat_uB := uB_crit_bound hepos.le he32
        have hlt_curv : curvHat (uB (1 / k)) (1 / k) < curvHat (k * (1 - cos y)) (1 / k) := by
          linarith
        by_contra hlt_u
        have hy_lt_uB : k * (1 - cos y) < uB (1 / k) := not_le.mp hlt_u
        have huB_le_u0 : uB (1 / k) ≤ cos t / (1 + cos t) := by
          have huB_small : uB (1 / k) ≤ 1215 / 10000 := by
            unfold uB; rw [div_le_iff₀ (by linarith : (0 : ℝ) < 1 + 1 / k / 3)]; linarith
          have hu0_ge : 1 / 3 ≤ cos t / (1 + cos t) := by
            rw [le_div_iff₀ (by linarith : (0 : ℝ) < 1 + cos t)]; linarith
          linarith
        have hmono_u := curvHat_strictMono_le_u0 hct_ge hct_lt
          (mul_nonneg hkpos.le (sub_nonneg.mpr (cos_le_one y))) hy_lt_uB
          (by exact huB_le_u0)
        rw [← he_eq] at hmono_u
        linarith
    have hpos_slice := thirdHat_slice_pos hct_ge hct_lt
      (by rw [← he_eq]; exact huyA) huy0 hua0
      (by rw [← he_eq]; exact hua2) hub0 (by rw [← he_eq]; exact hub2)
      (by rw [← he_eq]; exact hcase)
    rw [← he_eq] at hpos_slice
    have hfac : 0 < k * √k * exp k := by positivity
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hfac) hpos_slice
  have hHs : 0 < H s :=
    pos_of_no_interior_min (hy0_lt_s.trans hs_lt_y1) hH1 hH2 hleft hright hcrit s
      ⟨hy0_lt_s.le, hs_lt_y1⟩
  have hHs_eq : H s = repulsion k s + repulsion k (a + 2 * s) - repulsion k a := by
    have hb_eq : L + 3 / 2 * s = a + 2 * s := by dsimp only [L]; ring
    have ha_eq : L - 1 / 2 * s = a := by dsimp only [L]; ring
    dsimp only [H]
    rw [hb_eq, ha_eq]
  linarith

/-! ### Downstream P3, P2, Part A, and torus consequences for `n = 6` and `κ ≥ 2/3` -/

theorem p3_six_high {k : ℝ} (hk : 2 / 3 ≤ k) : P3 6 k := by
  have hkpos : 0 < k := by linarith
  obtain ⟨t, ht, he, _, _⟩ := inflection hkpos
  exact p3_of_windows (by decide) hkpos ht he (six_windows hk ht he)

theorem p2_six_high {k : ℝ} (hk : 2 / 3 ≤ k) : P2 6 k := by
  have hkpos : 0 < k := by linarith
  obtain ⟨t, ht, he, _, _⟩ := inflection hkpos
  exact six_of_windows (by linarith) ht he (six_windows hk ht he)

theorem part_a_six_high {k : ℝ} (hk : 2 / 3 ≤ k) :
    ∀ x : Fin 6 → ℝ, IsLocalMin (energy 6 k) x → IsEquispacedRotation 6 x :=
  part_a_of_p2 (p2_six_high hk)

theorem part_a_six_torus_high {k : ℝ} (hk : 2 / 3 ≤ k) (z : Fin 6 → Angle)
    (hm : IsLocalMin (torusEnergy k) z) : torusRegular z :=
  part_a_torus_of_p2 (p2_six_high hk) z hm

#print axioms t0_le_pi_div_three
#print axioms six_right_endpoint
#print axioms mvt_window_six
#print axioms six_windows
#print axioms p3_six_high
#print axioms p2_six_high
#print axioms part_a_six_high
#print axioms part_a_six_torus_high
end Minilab.Conjectures.VonMisesCircle.Separation
