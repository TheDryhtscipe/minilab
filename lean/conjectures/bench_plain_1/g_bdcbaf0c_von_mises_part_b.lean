import Mathlib

/-!
Part (b) of the von Mises circle conjecture (bead minilab-55285a, child minilab-6b6d72):
unconditional proof for all `0 < kappa`, `2 ≤ n`, and `1 ≤ r ≤ n - 1`.

`besselI` and `modeSum` are copied verbatim from `g_bdcbaf0c_von_mises_circle.lean`.

Proof outline. Let `k t = exp (κ cos t)` and `g = -k''`.
1. Regime A (`cos (2π/n) < κ sin² (2π/n)`, covering `n ≤ 4` and `κ > n² / 32`):
   Fourier inversion of `-k''` on `AddCircle (2π)` gives the Poisson identity
   `modeSum n κ r - modeSum n κ 0 = (1/n) Σ_{j<n} k''(2πj/n) (1 - cos (2πrj/n))`,
   and `k'' > 0` on `[2π/n, 2π - 2π/n]`.
2. Regime B (`5 ≤ n` and `κ ≤ n² / 32`):
   Integration by parts gives the Bessel recurrence and a 2D-to-1D shift-and-swap proof gives
   the Turán inequality `I_{m-1} I_{m+1} < I_m²`, yielding tight ratio bounds for `I_{m+1}/I_m`.
   Hence `m ↦ m² I_m(κ)` is discretely convex for integers `m ≥ 4` when `0 < κ ≤ m² / 8`.
   Folding `modeSum` around multiples of `n` yields `modeSum n κ r - modeSum n κ 0 ≥ s² I_s(κ) > 0`.
3. Stitching `n ≤ 4`, Regime A, and Regime B via `cos x ≤ 1 - x²/2 + x⁴/24` and `x - x³/6 < sin x`
   gives `modeSum_sub_modeSum_zero_pos_all` with no extra hypotheses.
-/

namespace Minilab.Conjectures.VonMisesCircle

noncomputable def besselI (m : ℤ) (kappa : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) *
    ∫ t in (0 : ℝ)..(2 * Real.pi), Real.exp (kappa * Real.cos t) * Real.cos ((m : ℝ) * t)

noncomputable def modeSum (n : ℕ) (kappa : ℝ) (r : ℕ) : ℝ :=
  ∑' m : ℤ, if m % (n : ℤ) = (r : ℤ) % (n : ℤ) then (m : ℝ) ^ 2 * besselI m kappa else 0

open Real

/-- `k(t) = exp(κ cos t)` -/
noncomputable def kfun (kappa : ℝ) : ℝ → ℝ := fun t => Real.exp (kappa * Real.cos t)

/-- the `j`-th derivative of `k`. -/
noncomputable def psi (kappa : ℝ) (j : ℕ) : ℝ → ℝ := iteratedDeriv j (kfun kappa)

theorem kfun_contDiff (kappa : ℝ) : ContDiff ℝ ⊤ (kfun kappa) := by
  unfold kfun; fun_prop

theorem psi_hasDerivAt (kappa : ℝ) (j : ℕ) (t : ℝ) :
    HasDerivAt (psi kappa j) (psi kappa (j + 1) t) t := by
  have hd : Differentiable ℝ (psi kappa j) :=
    (kfun_contDiff kappa).differentiable_iteratedDeriv j (by exact_mod_cast WithTop.coe_lt_top _)
  unfold psi
  rw [iteratedDeriv_succ]
  exact (hd t).hasDerivAt

theorem psi_continuous (kappa : ℝ) (j : ℕ) : Continuous (psi kappa j) :=
  (kfun_contDiff kappa).continuous_iteratedDeriv j (by exact_mod_cast le_top)

theorem psi_periodic (kappa : ℝ) (j : ℕ) (t : ℝ) :
    psi kappa j (t + 2 * π) = psi kappa j t := by
  have hk : (fun z => kfun kappa (z + 2 * π)) = kfun kappa := by
    funext z; simp [kfun, Real.cos_add_two_pi]
  have := iteratedDeriv_comp_add_const j (kfun kappa) (2 * π)
  rw [hk] at this
  exact (congrFun this t).symm

theorem psi_zero (kappa : ℝ) : psi kappa 0 = kfun kappa := by
  simp [psi]

theorem psi_two (kappa : ℝ) (t : ℝ) :
    psi kappa 2 t = kappa * Real.exp (kappa * Real.cos t) *
      (kappa * Real.sin t ^ 2 - Real.cos t) := by
  have h1 : ∀ s, HasDerivAt (kfun kappa)
      (Real.exp (kappa * Real.cos s) * (kappa * -Real.sin s)) s := by
    intro s
    exact ((Real.hasDerivAt_cos s).const_mul kappa).exp
  have d1 : deriv (kfun kappa) = fun s => Real.exp (kappa * Real.cos s) * (kappa * -Real.sin s) :=
    funext fun s => (h1 s).deriv
  have h2 : HasDerivAt (fun s => Real.exp (kappa * Real.cos s) * (kappa * -Real.sin s))
      (Real.exp (kappa * Real.cos t) * (kappa * -Real.sin t) * (kappa * -Real.sin t) +
        Real.exp (kappa * Real.cos t) * (kappa * -Real.cos t)) t :=
    (h1 t).mul (((Real.hasDerivAt_sin t).neg).const_mul kappa)
  have : psi kappa 2 = deriv (deriv (kfun kappa)) := by
    simp [psi, iteratedDeriv_succ]
  rw [this, d1, h2.deriv]
  ring


noncomputable def Psi (kappa : ℝ) (j : ℕ) : ℝ → ℂ := fun t => ((psi kappa j t : ℝ) : ℂ)

theorem Psi_hasDerivAt (kappa : ℝ) (j : ℕ) (t : ℝ) :
    HasDerivAt (Psi kappa j) (Psi kappa (j + 1) t) t :=
  (psi_hasDerivAt kappa j t).ofReal_comp

theorem Psi_continuous (kappa : ℝ) (j : ℕ) : Continuous (Psi kappa j) :=
  Complex.continuous_ofReal.comp (psi_continuous kappa j)

theorem coeff_succ (kappa : ℝ) (j : ℕ) (hab : (0 : ℝ) < 0 + 2 * π) (m : ℤ) :
    fourierCoeffOn hab (Psi kappa (j + 1)) m =
      (Complex.I * m) * fourierCoeffOn hab (Psi kappa j) m := by
  have hper : Psi kappa j (0 + 2 * π) = Psi kappa j 0 := by
    simp only [Psi]; rw [psi_periodic]
  by_cases hm : m = 0
  · subst hm
    rw [fourierCoeffOn_eq_integral]
    simp only [neg_zero, fourier_zero, one_smul, Int.cast_zero, mul_zero, zero_mul]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := Psi kappa j)
      (fun x _ => Psi_hasDerivAt kappa j x) ((Psi_continuous kappa _).intervalIntegrable _ _)]
    rw [hper, sub_self, smul_zero]
  · have h := fourierCoeffOn_of_hasDerivAt hab hm (f := Psi kappa j) (f' := Psi kappa (j + 1))
      (fun x _ => Psi_hasDerivAt kappa j x) ((Psi_continuous kappa _).intervalIntegrable _ _)
    rw [hper, sub_self, mul_zero, zero_sub] at h
    rw [h]
    have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp
    push_cast
    ring_nf

theorem coeff_iter (kappa : ℝ) (j : ℕ) (hab : (0 : ℝ) < 0 + 2 * π) (m : ℤ) :
    fourierCoeffOn hab (Psi kappa j) m =
      (Complex.I * m) ^ j * fourierCoeffOn hab (Psi kappa 0) m := by
  induction j with
  | zero => simp
  | succ j ih => rw [coeff_succ, ih]; ring


theorem coeff_re (kappa : ℝ) (hab : (0 : ℝ) < 0 + 2 * π) (m : ℤ) :
    (fourierCoeffOn hab (Psi kappa 0) m).re = besselI m kappa := by
  rw [fourierCoeffOn_eq_integral, Complex.smul_re]
  have hint : IntervalIntegrable (fun x : ℝ =>
      fourier (-m) (x : AddCircle (0 + 2 * π - 0)) • Psi kappa 0 x) MeasureTheory.volume 0
        (0 + 2 * π) := by
    have : Fact (0 < 0 + 2 * π - 0) := ⟨by linarith⟩
    exact (((map_continuous (fourier (-m))).comp (AddCircle.continuous_mk' _)).smul
      (Psi_continuous kappa 0)).intervalIntegrable _ _
  have := intervalIntegral.intervalIntegral_re hint
  simp only [RCLike.re_to_complex] at this
  rw [← this]
  have hpt : ∀ x : ℝ, (fourier (-m) (x : AddCircle (0 + 2 * π - 0)) • Psi kappa 0 x).re =
      Real.exp (kappa * Real.cos x) * Real.cos ((m : ℝ) * x) := by
    intro x
    rw [fourier_coe_apply, smul_eq_mul]
    have : 2 * (π : ℂ) * Complex.I * ((-m : ℤ) : ℂ) * (x : ℂ) / ((0 + 2 * π - 0 : ℝ) : ℂ) =
        ((-((m : ℝ) * x) : ℝ) : ℂ) * Complex.I := by
      have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      push_cast
      field_simp
      ring
    rw [this, Psi, psi_zero, Complex.re_mul_ofReal, Complex.exp_ofReal_mul_I_re, Real.cos_neg,
      kfun]
    ring
  simp_rw [hpt]
  simp only [besselI, zero_add, sub_zero, smul_eq_mul]


theorem coeff_bound (kappa : ℝ) (j : ℕ) (hab : (0 : ℝ) < 0 + 2 * π) :
    ∃ C : ℝ, ∀ m : ℤ, ‖fourierCoeffOn hab (Psi kappa j) m‖ ≤ C := by
  obtain ⟨C0, hC0⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 0 + 2 * π)).exists_bound_of_continuousOn
    (Psi_continuous kappa j).continuousOn
  refine ⟨(1 / (0 + 2 * π - 0)) * (C0 * |0 + 2 * π - 0|), fun m => ?_⟩
  rw [fourierCoeffOn_eq_integral, norm_smul]
  have hpos : (0 : ℝ) < 0 + 2 * π - 0 := by linarith
  rw [Real.norm_of_nonneg (by positivity)]
  gcongr
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x hx
  rw [norm_smul]
  have : Fact (0 < 0 + 2 * π - 0) := ⟨hpos⟩
  rw [fourier_coe_apply, Complex.norm_exp]
  have hre : (2 * (π : ℂ) * Complex.I * ((-m : ℤ) : ℂ) * (x : ℂ) / ((0 + 2 * π - 0 : ℝ) : ℂ)).re
      = 0 := by
    rw [Complex.div_ofReal_re]; simp
  rw [hre, Real.exp_zero, one_mul]
  rw [Set.uIoc_of_le (by linarith)] at hx
  exact hC0 x (Set.Ioc_subset_Icc_self hx)

/-- `g = -k''`, as a complex-valued function. -/
noncomputable def Gfun (kappa : ℝ) : ℝ → ℂ := fun t => (-1 : ℂ) * Psi kappa 2 t

theorem Gcoeff (kappa : ℝ) (hab : (0 : ℝ) < 0 + 2 * π) (m : ℤ) :
    fourierCoeffOn hab (Gfun kappa) m = (m : ℂ) ^ 2 * fourierCoeffOn hab (Psi kappa 0) m := by
  unfold Gfun
  rw [fourierCoeffOn.const_mul, coeff_iter]
  ring_nf
  rw [Complex.I_sq]
  ring

theorem Gcoeff_summable (kappa : ℝ) (hab : (0 : ℝ) < 0 + 2 * π) :
    Summable (fourierCoeffOn hab (Gfun kappa)) := by
  obtain ⟨C, hC⟩ := coeff_bound kappa 4 hab
  refine Summable.of_norm_bounded (g := fun m : ℤ => C * (1 / (m : ℝ) ^ 2))
    ((Real.summable_one_div_int_pow.2 (by norm_num)).mul_left C) (fun m => ?_)
  have h4 := hC m
  rw [coeff_iter] at h4
  rw [Gcoeff, norm_mul]
  rw [norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast] at h4
  rw [norm_pow, Complex.norm_intCast]
  set a := ‖fourierCoeffOn hab (Psi kappa 0) m‖
  have ha : 0 ≤ a := norm_nonneg _
  have hx : |(m : ℝ)| ^ 2 = (m : ℝ) ^ 2 := sq_abs _
  rw [hx]
  have h4' : (m : ℝ) ^ 2 * ((m : ℝ) ^ 2 * a) ≤ C := by
    have : |(m : ℝ)| ^ 4 = (m : ℝ) ^ 2 * (m : ℝ) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs]; ring
    rw [this] at h4; linarith [h4]
  rcases eq_or_ne (m : ℝ) 0 with h0 | h0
  · rw [h0]; simp
  · have hp : 0 < (m : ℝ) ^ 2 := by positivity
    rw [mul_one_div, le_div_iff₀ hp]
    linarith

theorem cos_le_cos_window {a t : ℝ} (ha0 : 0 < a) (h1 : a ≤ t)
    (h2 : t ≤ 2 * π - a) : Real.cos t ≤ Real.cos a := by
  rcases le_total t π with ht | ht
  · exact Real.cos_le_cos_of_nonneg_of_le_pi ha0.le ht h1
  · have : Real.cos t = Real.cos (2 * π - t) := by
      rw [Real.cos_sub, Real.cos_two_pi, Real.sin_two_pi]; ring
    rw [this]
    exact Real.cos_le_cos_of_nonneg_of_le_pi ha0.le (by linarith) (by linarith)

theorem curv_pos (n : ℕ) (kappa : ℝ) (h1 : 0 < kappa) (h2 : 2 ≤ n)
    (hA : Real.cos (2 * Real.pi / n) < kappa * Real.sin (2 * Real.pi / n) ^ 2)
    {t : ℝ} (ht1 : 2 * π / n ≤ t) (ht2 : t ≤ 2 * π - 2 * π / n) :
    0 < kappa * Real.sin t ^ 2 - Real.cos t := by
  have hn : (2 : ℝ) ≤ n := by exact_mod_cast h2
  have ha0 : 0 < 2 * π / n := by positivity
  have haπ : 2 * π / n ≤ π := by
    rw [div_le_iff₀ (by linarith)]; nlinarith [Real.pi_pos]
  have hs := Real.sin_sq_add_cos_sq t
  have hsa := Real.sin_sq_add_cos_sq (2 * π / n)
  rcases le_or_gt (Real.cos t) 0 with hc | hc
  · rcases lt_or_eq_of_le hc with hc | hc
    · nlinarith [sq_nonneg (Real.sin t)]
    · rw [hc] at hs ⊢; nlinarith
  · have hle := cos_le_cos_window ha0 ht1 ht2
    nlinarith [mul_le_mul hle hle hc.le (hc.le.trans hle)]

theorem one_sub_cos_pos (n r : ℕ) (hr1 : 1 ≤ r) (hr2 : r ≤ n - 1) :
    0 < 1 - Real.cos ((r : ℝ) * (2 * π * (1 : ℕ) / n)) := by
  have hn : 1 ≤ n - 1 := le_trans hr1 hr2
  have hrn : (r : ℝ) < n := by
    have : r < n := by omega
    exact_mod_cast this
  have hr0 : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  have hnpos : (0 : ℝ) < n := by linarith
  set x := (r : ℝ) * (2 * π * ((1 : ℕ) : ℝ) / n) with hx
  have hx0 : 0 < x := by rw [hx]; push_cast; positivity
  have hx2 : x < 2 * π := by
    rw [hx]; push_cast
    rw [mul_div_assoc', div_lt_iff₀ hnpos]; nlinarith [Real.pi_pos]
  have hne : Real.cos x ≠ 1 := by
    intro h
    have := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [Real.pi_pos]) hx2).1 h
    linarith
  have := Real.cos_le_one x
  exact sub_pos.2 (lt_of_le_of_ne this hne)

theorem root_sum (n : ℕ) (hn : 0 < n) (p : ℤ) :
    ∑ j ∈ Finset.range n, Complex.exp (2 * π * Complex.I * p * j / n) =
      if (n : ℤ) ∣ p then (n : ℂ) else 0 := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  set ζ := Complex.exp (2 * π * Complex.I * p / n) with hζ
  have hpow : ∀ j : ℕ, Complex.exp (2 * π * Complex.I * p * j / n) = ζ ^ j := by
    intro j
    rw [hζ, ← Complex.exp_natCast_mul]; congr 1; ring
  simp_rw [hpow]
  have hζn : ζ ^ n = 1 := by
    rw [hζ, ← Complex.exp_natCast_mul]
    have : (n : ℂ) * (2 * π * Complex.I * p / n) = (p : ℂ) * (2 * π * Complex.I) := by
      field_simp
    rw [this, Complex.exp_int_mul_two_pi_mul_I]
  split_ifs with hd
  · obtain ⟨q, hq⟩ := hd
    have : ζ = 1 := by
      rw [hζ, hq]; push_cast
      have : 2 * π * Complex.I * ((n : ℂ) * q) / n = (q : ℂ) * (2 * π * Complex.I) := by
        field_simp
      rw [this, Complex.exp_int_mul_two_pi_mul_I]
    simp [this]
  · have hne : ζ ≠ 1 := by
      intro h
      rw [hζ, Complex.exp_eq_one_iff] at h
      obtain ⟨q, hq⟩ := h
      apply hd
      refine ⟨q, ?_⟩
      have hπ : (2 * π * Complex.I) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have : (p : ℂ) = n * q := by
        field_simp at hq
        have := hq
        linear_combination (exp := 1) this
      exact_mod_cast this
    rw [geom_sum_eq hne, hζn]; simp


theorem Gfun_periodic (kappa : ℝ) : Gfun kappa 0 = Gfun kappa (0 + 2 * π) := by
  simp only [Gfun, Psi]; rw [psi_periodic]

theorem Gfun_continuous (kappa : ℝ) : Continuous (Gfun kappa) :=
  continuous_const.mul (Psi_continuous kappa 2)

theorem exp_combine (n : ℕ) (hn : 0 < n) (m : ℤ) (r j : ℕ) :
    (fourier m ((2 * π * (j : ℝ) / n : ℝ) : AddCircle (2 * π)) : ℂ) *
        Complex.exp (((-((r : ℝ) * (2 * π * (j : ℝ) / n)) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (2 * π * Complex.I * ((m - r : ℤ) : ℂ) * j / n) := by
  have : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
  rw [fourier_coe_apply, ← Complex.exp_add]
  congr 1
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  push_cast
  field_simp
  ring

theorem dvd_iff_emod (n : ℕ) (m : ℤ) (r : ℕ) :
    (n : ℤ) ∣ m - r ↔ m % (n : ℤ) = (r : ℤ) % (n : ℤ) := by
  rw [← Int.modEq_iff_dvd]; exact eq_comm

theorem poisson (n : ℕ) (hn : 0 < n) (kappa : ℝ) (r : ℕ) :
    HasSum (fun m : ℤ =>
        if m % (n : ℤ) = (r : ℤ) % (n : ℤ) then (m : ℝ) ^ 2 * besselI m kappa else 0)
      ((1 / (n : ℝ)) * ∑ j ∈ Finset.range n,
        (-psi kappa 2 (2 * π * (j : ℝ) / n)) * Real.cos ((r : ℝ) * (2 * π * (j : ℝ) / n))) := by
  have hT : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
  set hab : (0 : ℝ) < 0 + 2 * π := lt_add_of_pos_right 0 hT.out
  let F : C(AddCircle (2 * π), ℂ) :=
    ⟨AddCircle.liftIco (2 * π) 0 (Gfun kappa),
      AddCircle.liftIco_continuous (Gfun_periodic kappa) (Gfun_continuous kappa).continuousOn⟩
  have hFc : fourierCoeff F = fourierCoeffOn hab (Gfun kappa) := by
    funext m; exact fourierCoeff_liftIco_eq (Gfun kappa) m
  have hsum : Summable (fourierCoeff F) := by rw [hFc]; exact Gcoeff_summable kappa hab
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  -- sample points
  let x : ℕ → ℝ := fun j => 2 * π * (j : ℝ) / n
  let e : ℕ → ℂ := fun j => Complex.exp ((((-((r : ℝ) * x j)) : ℝ) : ℂ) * Complex.I)
  have hj : ∀ j ∈ Finset.range n, HasSum
      (fun m : ℤ => fourierCoeffOn hab (Gfun kappa) m * fourier m (x j : AddCircle (2 * π)) * e j)
      (Gfun kappa (x j) * e j) := by
    intro j hjn
    have h := has_pointwise_sum_fourier_series_of_summable hsum (x j : AddCircle (2 * π))
    rw [hFc] at h
    have hx : x j ∈ Set.Ico (0 : ℝ) (0 + 2 * π) := by
      have hjn' : (j : ℝ) < n := by exact_mod_cast Finset.mem_range.1 hjn
      constructor
      · positivity
      · simp only [x, zero_add]
        rw [div_lt_iff₀ hnR]; nlinarith [Real.pi_pos]
    have hFx : F (x j : AddCircle (2 * π)) = Gfun kappa (x j) := by
      show AddCircle.liftIco (2 * π) 0 (Gfun kappa) (x j : AddCircle (2 * π)) = _
      exact AddCircle.liftIco_coe_apply hx
    rw [hFx] at h
    simpa [smul_eq_mul] using h.mul_right (e j)
  have hall := hasSum_sum hj
  have hrw : ∀ m : ℤ, (∑ j ∈ Finset.range n,
      fourierCoeffOn hab (Gfun kappa) m * fourier m (x j : AddCircle (2 * π)) * e j) =
      fourierCoeffOn hab (Gfun kappa) m * (if (n : ℤ) ∣ m - r then (n : ℂ) else 0) := by
    intro m
    rw [← root_sum n hn (m - r), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc]
    congr 1
    exact exp_combine n hn m r j
  simp_rw [hrw] at hall
  have hre := Complex.hasSum_re hall
  have hre2 := hre.mul_left (1 / (n : ℝ))
  convert hre2 using 1
  · funext m
    by_cases hd : (n : ℤ) ∣ m - r
    · rw [ite_eq_left ((dvd_iff_emod n m r).1 hd), ite_eq_left hd, Gcoeff]
      have : ((m : ℂ) ^ 2 * fourierCoeffOn hab (Psi kappa 0) m * (n : ℂ)) =
          (((m : ℝ) ^ 2 * (n : ℝ) : ℝ) : ℂ) * fourierCoeffOn hab (Psi kappa 0) m := by
        push_cast; ring
      rw [this, Complex.re_ofReal_mul, coeff_re]
      field_simp
    · rw [ite_eq_right (fun h => hd ((dvd_iff_emod n m r).2 h)), ite_eq_right hd]; simp
  · congr 1
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Gfun, Psi, e]
    rw [show ((-1 : ℂ) * ((psi kappa 2 (x j) : ℝ) : ℂ)) = ((-psi kappa 2 (x j) : ℝ) : ℂ) by
      push_cast; ring]
    rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_neg]

theorem modeSum_eq (n : ℕ) (hn : 0 < n) (kappa : ℝ) (r : ℕ) :
    modeSum n kappa r = (1 / (n : ℝ)) * ∑ j ∈ Finset.range n,
        (-psi kappa 2 (2 * π * (j : ℝ) / n)) * Real.cos ((r : ℝ) * (2 * π * (j : ℝ) / n)) :=
  (poisson n hn kappa r).tsum_eq

theorem modeSum_sub_modeSum_zero_pos (n : ℕ) (kappa : ℝ) (h1 : 0 < kappa) (h2 : 2 ≤ n)
    (hA : Real.cos (2 * Real.pi / n) < kappa * Real.sin (2 * Real.pi / n) ^ 2)
    (r : ℕ) (hr1 : 1 ≤ r) (hr2 : r ≤ n - 1) :
    0 < modeSum n kappa r - modeSum n kappa 0 := by
  have hn : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  rw [modeSum_eq n hn, modeSum_eq n hn, ← mul_sub, ← Finset.sum_sub_distrib]
  apply mul_pos (by positivity)
  have hterm : ∀ j ∈ Finset.range n,
      (-psi kappa 2 (2 * π * (j : ℝ) / n)) * Real.cos ((r : ℝ) * (2 * π * (j : ℝ) / n)) -
        (-psi kappa 2 (2 * π * (j : ℝ) / n)) * Real.cos (((0 : ℕ) : ℝ) * (2 * π * (j : ℝ) / n)) =
      psi kappa 2 (2 * π * (j : ℝ) / n) * (1 - Real.cos ((r : ℝ) * (2 * π * (j : ℝ) / n))) := by
    intro j _
    simp only [Nat.cast_zero, zero_mul, Real.cos_zero]; ring
  rw [Finset.sum_congr rfl hterm]
  have hpsi : ∀ j : ℕ, 1 ≤ j → j ≤ n - 1 → 0 < psi kappa 2 (2 * π * (j : ℝ) / n) := by
    intro j hj1 hj2
    rw [psi_two]
    have hj1' : (1 : ℝ) ≤ j := by exact_mod_cast hj1
    have hj2' : (j : ℝ) ≤ n - 1 := by
      have : j + 1 ≤ n := by omega
      have : ((j + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast this
      push_cast at this; linarith
    have hc := curv_pos n kappa h1 h2 hA (t := 2 * π * (j : ℝ) / n)
      (by
        apply div_le_div_of_nonneg_right _ hnR.le
        nlinarith [Real.pi_pos])
      (by
        rw [show 2 * π - 2 * π / n = 2 * π * ((n : ℝ) - 1) / n by field_simp]
        apply div_le_div_of_nonneg_right _ hnR.le
        nlinarith [Real.pi_pos])
    have := Real.exp_pos (kappa * Real.cos (2 * π * (j : ℝ) / n))
    positivity
  apply Finset.sum_pos'
  · intro j hj
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · subst h0; simp
    · have hjn : j ≤ n - 1 := by have := Finset.mem_range.1 hj; omega
      exact mul_nonneg (hpsi j hpos hjn).le (sub_nonneg.2 (Real.cos_le_one _))
  · refine ⟨1, Finset.mem_range.2 (by omega), ?_⟩
    exact mul_pos (hpsi 1 le_rfl (by omega)) (one_sub_cos_pos n r hr1 hr2)

/-- For `n = 2, 3, 4` the hypothesis `hA` always holds, because `cos (2π/n) ≤ 0`. -/
theorem hA_of_le_four (n : ℕ) (kappa : ℝ) (h1 : 0 < kappa) (h2 : 2 ≤ n) (h4 : n ≤ 4) :
    Real.cos (2 * Real.pi / n) < kappa * Real.sin (2 * Real.pi / n) ^ 2 := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast h2
  have hn4 : (n : ℝ) ≤ 4 := by exact_mod_cast h4
  have hnpos : (0 : ℝ) < n := by linarith
  have hlo : π / 2 ≤ 2 * π / n := by
    rw [le_div_iff₀ hnpos]; nlinarith [Real.pi_pos]
  have hhi : 2 * π / n ≤ π + π / 2 := by
    rw [div_le_iff₀ hnpos]; nlinarith [Real.pi_pos]
  have hc := Real.cos_nonpos_of_pi_div_two_le_of_le hlo hhi
  have hs := Real.sin_sq_add_cos_sq (2 * π / n)
  rcases lt_or_eq_of_le hc with hc | hc
  · nlinarith [sq_nonneg (Real.sin (2 * π / n))]
  · rw [hc] at hs ⊢; nlinarith

/-- The theorem for `n = 2, 3, 4`, with no extra hypothesis. -/
theorem modeSum_sub_modeSum_zero_pos_of_le_four (n : ℕ) (kappa : ℝ) (h1 : 0 < kappa)
    (h2 : 2 ≤ n) (h4 : n ≤ 4) (r : ℕ) (hr1 : 1 ≤ r) (hr2 : r ≤ n - 1) :
    0 < modeSum n kappa r - modeSum n kappa 0 :=
  modeSum_sub_modeSum_zero_pos n kappa h1 h2 (hA_of_le_four n kappa h1 h2 h4) r hr1 hr2

/-!
### Regime B: `5 ≤ n` and `kappa ≤ n^2 / 32`
-/

section RegimeB

open MeasureTheory

theorem intervalIntegral_swap {f : ℝ → ℝ → ℝ} {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hf : Continuous (Function.uncurry f)) :
    (∫ x in a..b, ∫ y in c..d, f x y) = ∫ y in c..d, ∫ x in a..b, f x y := by
  simp only [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  apply MeasureTheory.integral_integral_swap
  have h1 : IntegrableOn (Function.uncurry f) (Set.Icc a b ×ˢ Set.Icc c d) (volume.prod volume) :=
    hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [MeasureTheory.Measure.prod_restrict]
  exact h1.mono_set (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)

private theorem intervalIntegral_periodic_shift {f : ℝ → ℝ}
    (hf : Function.Periodic f (2 * π)) (a : ℝ) :
    ∫ t in (0 : ℝ)..(2 * π), f (t + a) = ∫ t in (0 : ℝ)..(2 * π), f t := by
  have hcomp := intervalIntegral.integral_comp_add_right f a (a := 0) (b := 2 * π)
  rw [zero_add, add_comm (2 * π) a] at hcomp
  rw [hcomp]
  simpa only [zero_add] using hf.intervalIntegral_add_eq a 0

theorem besselI_neg_idx (m : ℤ) (kappa : ℝ) : besselI (-m) kappa = besselI m kappa := by
  unfold besselI
  refine congrArg ((1 / (2 * π)) * ·) (intervalIntegral.integral_congr fun t _ => ?_)
  push_cast
  rw [neg_mul, Real.cos_neg]

theorem besselI_even_neg_kappa (m : ℤ) (kappa : ℝ) :
    besselI (2 * m) (-kappa) = besselI (2 * m) kappa := by
  unfold besselI
  refine congrArg ((1 / (2 * π)) * ·) ?_
  have hper : Function.Periodic (fun t : ℝ =>
      Real.exp (-kappa * Real.cos t) * Real.cos (((2 * m : ℤ) : ℝ) * t)) (2 * π) := by
    intro t
    dsimp only
    have h2 : ((2 * m : ℤ) : ℝ) * (t + 2 * π) =
        ((2 * m : ℤ) : ℝ) * t + ((2 * m : ℤ) : ℝ) * (2 * π) := by ring
    rw [Real.cos_add_two_pi, h2, Real.cos_add_int_mul_two_pi]
  rw [← intervalIntegral_periodic_shift hper π]
  refine intervalIntegral.integral_congr fun t _ => ?_
  have hc1 : Real.cos (t + π) = -Real.cos t := Real.cos_add_pi t
  have hc2 : Real.cos (((2 * m : ℤ) : ℝ) * (t + π)) = Real.cos (((2 * m : ℤ) : ℝ) * t) := by
    have hmul : ((2 * m : ℤ) : ℝ) * (t + π) = ((2 * m : ℤ) : ℝ) * t + (m : ℝ) * (2 * π) := by
      push_cast; ring
    rw [hmul, Real.cos_add_int_mul_two_pi]
  rw [hc1, hc2]
  ring_nf

theorem integral_cexp_I_mul_int (p : ℤ) :
    ∫ t in (0 : ℝ)..(2 * π), Complex.exp (Complex.I * (p : ℂ) * (t : ℂ)) =
      if p = 0 then (2 * π : ℂ) else 0 := by
  split_ifs with hp
  · subst hp; simp
  · have hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ =>
        Complex.exp (Complex.I * (p : ℂ) * (s : ℂ)) / (Complex.I * (p : ℂ)))
        (Complex.exp (Complex.I * (p : ℂ) * (t : ℂ))) t := by
      intro t
      have h1 : HasDerivAt (fun s : ℝ => Complex.I * (p : ℂ) * (s : ℂ))
          (Complex.I * (p : ℂ)) t := by
        simpa using (Complex.ofRealCLM.hasDerivAt.const_mul (Complex.I * (p : ℂ)))
      have hp' : (Complex.I * (p : ℂ)) ≠ 0 :=
        mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.2 hp)
      simpa [mul_div_cancel_right₀ _ hp'] using (h1.cexp.div_const (Complex.I * (p : ℂ)))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    have hper : Complex.exp (Complex.I * (p : ℂ) * (2 * (π : ℂ))) = 1 := by
      rw [show Complex.I * (p : ℂ) * (2 * (π : ℂ)) = (p : ℂ) * (2 * π * Complex.I) by ring]
      exact Complex.exp_int_mul_two_pi_mul_I p
    push_cast
    rw [hper]
    simp

theorem cos_pow_mul_cos_integral_eq (k m : ℕ) :
    ∫ t in (0 : ℝ)..(2 * π), Real.cos t ^ k * Real.cos ((m : ℝ) * t) =
      (1 / (2 : ℝ) ^ (k + 1)) * ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) *
        ((if (2 * (j : ℤ) - (k : ℤ) + (m : ℤ) = 0) then 2 * π else 0) +
         (if (2 * (j : ℤ) - (k : ℤ) - (m : ℤ) = 0) then 2 * π else 0)) := by
  have hre : ((∫ t in (0 : ℝ)..(2 * π),
      ((Real.cos t ^ k * Real.cos ((m : ℝ) * t) : ℝ) : ℂ))).re =
      ∫ t in (0 : ℝ)..(2 * π), Real.cos t ^ k * Real.cos ((m : ℝ) * t) := by
    have := intervalIntegral.integral_ofReal (μ := volume)
      (f := fun t => Real.cos t ^ k * Real.cos ((m : ℝ) * t)) (a := 0) (b := 2 * π)
    rw [this]; simp
  rw [← hre]
  have hsum_int : ∫ t in (0 : ℝ)..(2 * π),
      ((Real.cos t ^ k * Real.cos ((m : ℝ) * t) : ℝ) : ℂ) =
      (1 / (2 : ℂ) ^ (k + 1)) * ∑ j ∈ Finset.range (k + 1),
        ((k.choose j : ℝ) : ℂ) *
          ((if (2 * (j : ℤ) - (k : ℤ) + (m : ℤ) = 0) then (2 * π : ℂ) else 0) +
           (if (2 * (j : ℤ) - (k : ℤ) - (m : ℤ) = 0) then (2 * π : ℂ) else 0)) := by
    have hint : ∀ p : ℤ, IntervalIntegrable (fun t : ℝ =>
        Complex.exp (Complex.I * (p : ℂ) * (t : ℂ))) volume 0 (2 * π) :=
      fun p => Continuous.intervalIntegrable (by fun_prop) _ _
    have hpt : ∀ t : ℝ, ((Real.cos t ^ k * Real.cos ((m : ℝ) * t) : ℝ) : ℂ) =
        (1 / (2 : ℂ) ^ (k + 1)) * ∑ j ∈ Finset.range (k + 1),
          ((k.choose j : ℝ) : ℂ) *
            (Complex.exp (Complex.I * ((2 * (j : ℤ) - (k : ℤ) + (m : ℤ) : ℤ) : ℂ) * (t : ℂ)) +
             Complex.exp (Complex.I * ((2 * (j : ℤ) - (k : ℤ) - (m : ℤ) : ℤ) : ℂ) * (t : ℂ))) := by
      intro t
      push_cast
      rw [Complex.cos, Complex.cos]
      have hdiv : ((Complex.exp ((t : ℂ) * Complex.I) + Complex.exp (-(t : ℂ) * Complex.I)) / 2) ^ k *
          ((Complex.exp (((m : ℂ) * t) * Complex.I) + Complex.exp (-((m : ℂ) * t) * Complex.I)) / 2) =
          (1 / (2 : ℂ) ^ (k + 1)) *
            ((Complex.exp ((t : ℂ) * Complex.I) + Complex.exp (-(t : ℂ) * Complex.I)) ^ k *
             (Complex.exp (((m : ℂ) * t) * Complex.I) + Complex.exp (-((m : ℂ) * t) * Complex.I))) := by
        rw [div_pow]; ring
      rw [hdiv]
      congr 1
      rw [add_pow, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj_le : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      have hpow1 : Complex.exp ((t : ℂ) * Complex.I) ^ j *
          Complex.exp (-(t : ℂ) * Complex.I) ^ (k - j) * ↑(k.choose j) *
          (Complex.exp (((m : ℂ) * t) * Complex.I) + Complex.exp (-((m : ℂ) * t) * Complex.I)) =
          ((k.choose j : ℝ) : ℂ) *
            (Complex.exp ((t : ℂ) * Complex.I) ^ j * Complex.exp (-(t : ℂ) * Complex.I) ^ (k - j) *
              Complex.exp (((m : ℂ) * t) * Complex.I) +
             Complex.exp ((t : ℂ) * Complex.I) ^ j * Complex.exp (-(t : ℂ) * Complex.I) ^ (k - j) *
              Complex.exp (-((m : ℂ) * t) * Complex.I)) := by
        push_cast; ring
      rw [hpow1]
      congr 1
      rw [← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul]
      congr 1
      · rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1
        push_cast [Nat.cast_sub hj_le]
        ring
      · rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1
        push_cast [Nat.cast_sub hj_le]
        ring
    simp_rw [hpt]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
    · congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add (hint _) (hint _),
        integral_cexp_I_mul_int, integral_cexp_I_mul_int]
    · intro j _
      exact ((hint _).add (hint _)).const_mul _
  rw [hsum_int]
  rw [Complex.mul_re]
  have hc2 : (1 / (2 : ℂ) ^ (k + 1)).re = 1 / (2 : ℝ) ^ (k + 1) := by
    have : (1 / (2 : ℂ) ^ (k + 1)) = ((1 / (2 : ℝ) ^ (k + 1) : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.ofReal_re]
  have hc2_im : (1 / (2 : ℂ) ^ (k + 1)).im = 0 := by
    have : (1 / (2 : ℂ) ^ (k + 1)) = ((1 / (2 : ℝ) ^ (k + 1) : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.ofReal_im]
  rw [hc2, hc2_im, zero_mul, sub_zero]
  congr 1
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  congr 1
  rw [Complex.add_re]
  congr 1 <;> split_ifs <;> simp

theorem cos_pow_mul_cos_integral_nonneg (k m : ℕ) :
    0 ≤ ∫ t in (0 : ℝ)..(2 * π), Real.cos t ^ k * Real.cos ((m : ℝ) * t) := by
  rw [cos_pow_mul_cos_integral_eq]
  apply mul_nonneg (by positivity)
  apply Finset.sum_nonneg
  intro j _
  apply mul_nonneg (Nat.cast_nonneg _)
  apply add_nonneg <;> split_ifs <;> positivity

theorem cos_pow_mul_cos_integral_pos_self (m : ℕ) :
    0 < ∫ t in (0 : ℝ)..(2 * π), Real.cos t ^ m * Real.cos ((m : ℝ) * t) := by
  rw [cos_pow_mul_cos_integral_eq]
  apply mul_pos (by positivity)
  apply Finset.sum_pos'
  · intro j _
    apply mul_nonneg (Nat.cast_nonneg _)
    apply add_nonneg <;> split_ifs <;> positivity
  · refine ⟨m, Finset.mem_range.2 (Nat.lt_succ_self m), ?_⟩
    have hm_choose : (m.choose m : ℝ) = 1 := by simp
    rw [hm_choose, one_mul]
    have hzero : 2 * (m : ℤ) - (m : ℤ) - (m : ℤ) = 0 := by ring
    simp only [hzero, ↓reduceIte]
    have h1 : 0 ≤ (if 2 * (m : ℤ) - (m : ℤ) + (m : ℤ) = 0 then (2 * π : ℝ) else 0) := by
      split_ifs <;> positivity
    linarith [Real.two_pi_pos]

theorem besselI_hasSum (m : ℤ) (kappa : ℝ) :
    HasSum (fun k : ℕ => (1 / (2 * π)) * (kappa ^ k / (k.factorial : ℝ)) *
        ∫ t in (0 : ℝ)..(2 * π), Real.cos t ^ k * Real.cos ((m : ℝ) * t))
      (besselI m kappa) := by
  have hexp : ∀ x : ℝ, HasSum (fun k : ℕ => x ^ k / (k.factorial : ℝ)) (Real.exp x) := fun x => by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    exact (Real.summable_pow_div_factorial x).hasSum
  let F : ℕ → ℝ → ℝ := fun k t =>
    (kappa ^ k / (k.factorial : ℝ)) * (Real.cos t ^ k * Real.cos ((m : ℝ) * t))
  have hsum_int : HasSum (fun k : ℕ => ∫ t in (0 : ℝ)..(2 * π), F k t)
      (∫ t in (0 : ℝ)..(2 * π), Real.exp (kappa * Real.cos t) * Real.cos ((m : ℝ) * t)) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun k _ => |kappa| ^ k / (k.factorial : ℝ)) ?_ ?_ ?_ ?_ ?_
    · intro k; exact (Continuous.aestronglyMeasurable (by fun_prop))
    · intro k
      filter_upwards with t _
      simp only [F, Real.norm_eq_abs, abs_mul, abs_pow, abs_div, Nat.abs_cast]
      have hc1 : |Real.cos t| ≤ 1 := Real.abs_cos_le_one t
      have hc2 : |Real.cos ((m : ℝ) * t)| ≤ 1 := Real.abs_cos_le_one _
      calc |kappa| ^ k / (k.factorial : ℝ) * (|Real.cos t| ^ k * |Real.cos ((m : ℝ) * t)|)
          ≤ |kappa| ^ k / (k.factorial : ℝ) * (1 ^ k * 1) := by gcongr
        _ = |kappa| ^ k / (k.factorial : ℝ) := by simp
    · filter_upwards with _ _
      exact Real.summable_pow_div_factorial |kappa|
    · exact intervalIntegrable_const
    · filter_upwards with t _
      have h1 := (hexp (kappa * Real.cos t)).mul_right (Real.cos ((m : ℝ) * t))
      refine h1.congr_fun (fun k => ?_)
      simp [F, mul_pow]; ring
  have h1 := hsum_int.mul_left (1 / (2 * π))
  refine h1.congr_fun (fun k => ?_)
  simp [F, intervalIntegral.integral_const_mul, mul_assoc]

theorem besselI_nonneg (m : ℤ) {kappa : ℝ} (hk : 0 ≤ kappa) : 0 ≤ besselI m kappa := by
  wlog hm : 0 ≤ m
  · rw [← besselI_neg_idx]
    exact this (-m) hk (by omega)
  lift m to ℕ using hm
  apply (besselI_hasSum (m : ℤ) kappa).nonneg
  intro k
  refine mul_nonneg (mul_nonneg (by positivity) (div_nonneg (pow_nonneg hk k) (Nat.cast_nonneg _))) ?_
  simpa using cos_pow_mul_cos_integral_nonneg k m

theorem besselI_pos (m : ℤ) {kappa : ℝ} (hk : 0 < kappa) : 0 < besselI m kappa := by
  wlog hm : 0 ≤ m
  · rw [← besselI_neg_idx]
    exact this (-m) hk (by omega)
  lift m to ℕ using hm
  have hs := besselI_hasSum (m : ℤ) kappa
  have hle : ∀ k : ℕ, 0 ≤ (1 / (2 * π)) * (kappa ^ k / (k.factorial : ℝ)) *
      ∫ t in (0 : ℝ)..(2 * π), Real.cos t ^ k * Real.cos (((m : ℤ) : ℝ) * t) := by
    intro k
    refine mul_nonneg (mul_nonneg (by positivity) (div_nonneg (pow_nonneg hk.le k) (Nat.cast_nonneg _))) ?_
    simpa using cos_pow_mul_cos_integral_nonneg k m
  have hm_pos : 0 < (1 / (2 * π)) * (kappa ^ m / (m.factorial : ℝ)) *
      ∫ t in (0 : ℝ)..(2 * π), Real.cos t ^ m * Real.cos (((m : ℤ) : ℝ) * t) := by
    refine mul_pos (mul_pos (by positivity) (div_pos (pow_pos hk m) (Nat.cast_pos.2 (Nat.factorial_pos m)))) ?_
    simpa using cos_pow_mul_cos_integral_pos_self m
  exact lt_of_lt_of_le hm_pos ((hs.summable.le_tsum m (fun k _ => hle k)).trans_eq hs.tsum_eq)

theorem besselI_recurrence (m : ℤ) {kappa : ℝ} (hk : kappa ≠ 0) :
    besselI (m - 1) kappa - besselI (m + 1) kappa = (2 * (m : ℝ) / kappa) * besselI m kappa := by
  unfold besselI
  rw [← mul_sub, ← intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have htrig : ∀ t : ℝ,
      Real.exp (kappa * Real.cos t) * Real.cos (((m - 1 : ℤ) : ℝ) * t) -
        Real.exp (kappa * Real.cos t) * Real.cos (((m + 1 : ℤ) : ℝ) * t) =
      2 * (Real.sin t * Real.exp (kappa * Real.cos t)) * Real.sin ((m : ℝ) * t) := by
    intro t
    have e1 : ((m - 1 : ℤ) : ℝ) * t = (m : ℝ) * t - t := by push_cast; ring
    have e2 : ((m + 1 : ℤ) : ℝ) * t = (m : ℝ) * t + t := by push_cast; ring
    rw [e1, e2, Real.cos_sub, Real.cos_add]
    ring
  simp_rw [htrig]
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun t => -(1 / kappa) * Real.exp (kappa * Real.cos t))
    (u' := fun t => Real.sin t * Real.exp (kappa * Real.cos t))
    (v := fun t => Real.sin ((m : ℝ) * t))
    (v' := fun t => (m : ℝ) * Real.cos ((m : ℝ) * t))
    (a := 0) (b := 2 * π)
    (fun t _ => by
      have hd := ((Real.hasDerivAt_cos t).const_mul kappa).exp.const_mul (-(1 / kappa))
      refine hd.congr_deriv ?_
      field_simp [hk])
    (fun t _ => by
      have hd := ((hasDerivAt_id t).const_mul (m : ℝ)).sin
      refine hd.congr_deriv ?_
      simp [mul_comm])
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  have hbdy : -(1 / kappa) * Real.exp (kappa * Real.cos (2 * π)) * Real.sin ((m : ℝ) * (2 * π)) -
      -(1 / kappa) * Real.exp (kappa * Real.cos 0) * Real.sin ((m : ℝ) * 0) = 0 := by
    have hsin : Real.sin ((m : ℝ) * (2 * π)) = 0 := by
      rw [show (m : ℝ) * (2 * π) = 0 + ((m : ℤ) : ℝ) * (2 * π) by ring]
      rw [Real.sin_add_int_mul_two_pi, Real.sin_zero]
    simp [hsin]
  rw [hbdy, zero_sub] at hibp
  have hibp' : ∫ t in (0 : ℝ)..(2 * π),
      (Real.sin t * Real.exp (kappa * Real.cos t)) * Real.sin ((m : ℝ) * t) =
      -∫ t in (0 : ℝ)..(2 * π),
        (-(1 / kappa) * Real.exp (kappa * Real.cos t)) * ((m : ℝ) * Real.cos ((m : ℝ) * t)) := by
    linarith [hibp]
  have hint_eq : ∫ t in (0 : ℝ)..(2 * π),
      2 * (Real.sin t * Real.exp (kappa * Real.cos t)) * Real.sin ((m : ℝ) * t) =
      2 * ∫ t in (0 : ℝ)..(2 * π),
        (Real.sin t * Real.exp (kappa * Real.cos t)) * Real.sin ((m : ℝ) * t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => by ring
  rw [hint_eq, hibp']
  have hint_rhs : ∫ t in (0 : ℝ)..(2 * π),
      (-(1 / kappa) * Real.exp (kappa * Real.cos t)) * ((m : ℝ) * Real.cos ((m : ℝ) * t)) =
      -(m : ℝ) / kappa * ∫ t in (0 : ℝ)..(2 * π),
        Real.exp (kappa * Real.cos t) * Real.cos ((m : ℝ) * t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => by ring
  rw [hint_rhs]
  ring

private lemma besselI_turan_trig (A B X Y : ℝ) :
    Real.cos (A + B) * Real.cos (A - B) -
      (Real.cos ((A + B) - (X + Y)) * Real.cos ((A - B) + (X - Y)) +
       Real.cos ((A + B) + (X + Y)) * Real.cos ((A - B) - (X - Y))) / 2 =
    Real.sin Y ^ 2 * Real.cos (A + A) + Real.sin X ^ 2 * Real.cos (B + B) := by
  have hprod_id : ∀ a1 b1 a2 b2 : ℝ,
      (Real.cos (a1 - b1) * Real.cos (a2 + b2) +
       Real.cos (a1 + b1) * Real.cos (a2 - b2)) / 2 =
      Real.cos a1 * Real.cos a2 * Real.cos b1 * Real.cos b2 -
        Real.sin a1 * Real.sin a2 * Real.sin b1 * Real.sin b2 := by
    intro a1 b1 a2 b2
    rw [Real.cos_sub, Real.cos_add, Real.cos_add, Real.cos_sub]; ring
  rw [hprod_id (A + B) (X + Y) (A - B) (X - Y)]
  have hcs1 : Real.cos (A + B) * Real.cos (A - B) =
      Real.cos A ^ 2 * Real.cos B ^ 2 - Real.sin A ^ 2 * Real.sin B ^ 2 := by
    rw [Real.cos_add, Real.cos_sub]; ring
  have hcs2 : Real.cos (X + Y) * Real.cos (X - Y) =
      Real.cos X ^ 2 * Real.cos Y ^ 2 - Real.sin X ^ 2 * Real.sin Y ^ 2 := by
    rw [Real.cos_add, Real.cos_sub]; ring
  have hss1 : Real.sin (A + B) * Real.sin (A - B) =
      Real.sin A ^ 2 * Real.cos B ^ 2 - Real.cos A ^ 2 * Real.sin B ^ 2 := by
    rw [Real.sin_add, Real.sin_sub]; ring
  have hss2 : Real.sin (X + Y) * Real.sin (X - Y) =
      Real.sin X ^ 2 * Real.cos Y ^ 2 - Real.cos X ^ 2 * Real.sin Y ^ 2 := by
    rw [Real.sin_add, Real.sin_sub]; ring
  rw [show Real.cos (A + B) * Real.cos (A - B) * Real.cos (X + Y) * Real.cos (X - Y) =
      (Real.cos (A + B) * Real.cos (A - B)) * (Real.cos (X + Y) * Real.cos (X - Y)) by ring,
    show Real.sin (A + B) * Real.sin (A - B) * Real.sin (X + Y) * Real.sin (X - Y) =
      (Real.sin (A + B) * Real.sin (A - B)) * (Real.sin (X + Y) * Real.sin (X - Y)) by ring]
  rw [hcs1, hcs2, hss1, hss2,
    show Real.cos (A + A) = 1 - 2 * Real.sin A ^ 2 by
      rw [Real.cos_add]; nlinarith [Real.sin_sq_add_cos_sq A],
    show Real.cos (B + B) = 1 - 2 * Real.sin B ^ 2 by
      rw [Real.cos_add]; nlinarith [Real.sin_sq_add_cos_sq B]]
  rw [Real.cos_sq' A, Real.cos_sq' B, Real.cos_sq' X, Real.cos_sq' Y]
  ring

theorem besselI_turan (m : ℕ) {kappa : ℝ} (hk : 0 < kappa) :
    besselI ((m : ℤ) - 1) kappa * besselI ((m : ℤ) + 1) kappa < besselI m kappa ^ 2 := by
  let F : ℝ → ℝ → ℝ := fun x y =>
    Real.exp (kappa * (Real.cos x + Real.cos y)) *
      (Real.cos ((m : ℝ) * x) * Real.cos ((m : ℝ) * y) -
        (Real.cos (((m : ℤ) - 1 : ℝ) * x) * Real.cos (((m : ℤ) + 1 : ℝ) * y) +
         Real.cos (((m : ℤ) + 1 : ℝ) * x) * Real.cos (((m : ℤ) - 1 : ℝ) * y)) / 2)
  have hsub : besselI m kappa ^ 2 - besselI ((m : ℤ) - 1) kappa * besselI ((m : ℤ) + 1) kappa =
      (1 / (4 * π ^ 2)) * ∫ y in (0 : ℝ)..(2 * π), ∫ x in (0 : ℝ)..(2 * π), F x y := by
    have hprod : ∀ (a b : ℤ), besselI a kappa * besselI b kappa =
        (1 / (4 * π ^ 2)) * ∫ y in (0 : ℝ)..(2 * π), ∫ x in (0 : ℝ)..(2 * π),
          Real.exp (kappa * (Real.cos x + Real.cos y)) *
            (Real.cos ((a : ℝ) * x) * Real.cos ((b : ℝ) * y)) := by
      intro a b
      unfold besselI
      have hmul : ((1 / (2 * π)) * ∫ x in (0 : ℝ)..(2 * π),
            Real.exp (kappa * Real.cos x) * Real.cos ((a : ℝ) * x)) *
          ((1 / (2 * π)) * ∫ y in (0 : ℝ)..(2 * π),
            Real.exp (kappa * Real.cos y) * Real.cos ((b : ℝ) * y)) =
          (1 / (4 * π ^ 2)) * ∫ y in (0 : ℝ)..(2 * π),
            (Real.exp (kappa * Real.cos y) * Real.cos ((b : ℝ) * y)) *
            ∫ x in (0 : ℝ)..(2 * π), Real.exp (kappa * Real.cos x) * Real.cos ((a : ℝ) * x) := by
        rw [intervalIntegral.integral_mul_const]; ring
      rw [hmul]
      congr 1
      refine intervalIntegral.integral_congr fun y _ => ?_
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ => ?_
      rw [mul_add, Real.exp_add]; ring
    have hp1 := hprod m m
    have hp2 := hprod ((m : ℤ) - 1) ((m : ℤ) + 1)
    have hp3 := hprod ((m : ℤ) + 1) ((m : ℤ) - 1)
    have hswap : besselI ((m : ℤ) - 1) kappa * besselI ((m : ℤ) + 1) kappa =
        (besselI ((m : ℤ) - 1) kappa * besselI ((m : ℤ) + 1) kappa +
         besselI ((m : ℤ) + 1) kappa * besselI ((m : ℤ) - 1) kappa) / 2 := by ring
    rw [sq, hp1, hswap, hp2, hp3]
    have hint_f : ∀ (a b : ℤ), Continuous (Function.uncurry fun y x : ℝ =>
        Real.exp (kappa * (Real.cos x + Real.cos y)) *
          (Real.cos ((a : ℝ) * x) * Real.cos ((b : ℝ) * y))) := fun a b => by
      change Continuous fun p : ℝ × ℝ =>
        Real.exp (kappa * (Real.cos p.2 + Real.cos p.1)) *
          (Real.cos ((a : ℝ) * p.2) * Real.cos ((b : ℝ) * p.1))
      fun_prop
    have hint_y : ∀ (a b : ℤ), IntervalIntegrable (fun y : ℝ => ∫ x in (0 : ℝ)..(2 * π),
        Real.exp (kappa * (Real.cos x + Real.cos y)) *
          (Real.cos ((a : ℝ) * x) * Real.cos ((b : ℝ) * y))) volume 0 (2 * π) := fun a b => by
      have hcont : Continuous (fun y : ℝ => ∫ x in (0 : ℝ)..(2 * π),
          Real.exp (kappa * (Real.cos x + Real.cos y)) *
            (Real.cos ((a : ℝ) * x) * Real.cos ((b : ℝ) * y))) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (hint_f a b) 0 (2 * π)
      exact hcont.intervalIntegrable _ _
    have hint_x : ∀ (a b : ℤ) (y : ℝ), IntervalIntegrable (fun x : ℝ =>
        Real.exp (kappa * (Real.cos x + Real.cos y)) *
          (Real.cos ((a : ℝ) * x) * Real.cos ((b : ℝ) * y))) volume 0 (2 * π) :=
      fun a b y => Continuous.intervalIntegrable (by fun_prop) _ _
    set I0 := ∫ y in (0 : ℝ)..(2 * π), ∫ x in (0 : ℝ)..(2 * π),
      Real.exp (kappa * (Real.cos x + Real.cos y)) *
        (Real.cos (((m : ℤ) : ℝ) * x) * Real.cos (((m : ℤ) : ℝ) * y))
    set I1 := ∫ y in (0 : ℝ)..(2 * π), ∫ x in (0 : ℝ)..(2 * π),
      Real.exp (kappa * (Real.cos x + Real.cos y)) *
        (Real.cos (((m : ℤ) - 1 : ℤ) * x) * Real.cos (((m : ℤ) + 1 : ℤ) * y))
    set I2 := ∫ y in (0 : ℝ)..(2 * π), ∫ x in (0 : ℝ)..(2 * π),
      Real.exp (kappa * (Real.cos x + Real.cos y)) *
        (Real.cos (((m : ℤ) + 1 : ℤ) * x) * Real.cos (((m : ℤ) - 1 : ℤ) * y))
    rw [show (1 / (4 * π ^ 2)) * I0 - ((1 / (4 * π ^ 2)) * I1 + (1 / (4 * π ^ 2)) * I2) / 2 =
        (1 / (4 * π ^ 2)) * (I0 - (I1 + I2) / 2) by ring]
    refine congrArg ((1 / (4 * π ^ 2)) * ·) ?_
    have hI12 : (I1 + I2) / 2 = ∫ y in (0 : ℝ)..(2 * π), ∫ x in (0 : ℝ)..(2 * π),
        Real.exp (kappa * (Real.cos x + Real.cos y)) *
          (Real.cos (((m : ℤ) - 1 : ℝ) * x) * Real.cos (((m : ℤ) + 1 : ℝ) * y) +
           Real.cos (((m : ℤ) + 1 : ℝ) * x) * Real.cos (((m : ℤ) - 1 : ℝ) * y)) / 2 := by
      dsimp only [I1, I2]
      rw [← intervalIntegral.integral_add (hint_y _ _) (hint_y _ _), ← intervalIntegral.integral_div]
      refine intervalIntegral.integral_congr fun y _ => ?_
      rw [← intervalIntegral.integral_add (hint_x _ _ y) (hint_x _ _ y), ← intervalIntegral.integral_div]
      refine intervalIntegral.integral_congr fun x _ => ?_
      push_cast; ring
    rw [hI12]
    dsimp only [I0]
    rw [← intervalIntegral.integral_sub (hint_y m m) ?_]
    · refine intervalIntegral.integral_congr fun y _ => ?_
      rw [← intervalIntegral.integral_sub (hint_x m m y) ?_]
      · refine intervalIntegral.integral_congr fun x _ => ?_
        dsimp only [F]; push_cast; ring
      · exact Continuous.intervalIntegrable (by fun_prop) _ _
    · have hc : Continuous (Function.uncurry fun y x : ℝ =>
          Real.exp (kappa * (Real.cos x + Real.cos y)) *
            (Real.cos (((m : ℤ) - 1 : ℝ) * x) * Real.cos (((m : ℤ) + 1 : ℝ) * y) +
             Real.cos (((m : ℤ) + 1 : ℝ) * x) * Real.cos (((m : ℤ) - 1 : ℝ) * y)) / 2) := by
        change Continuous fun p : ℝ × ℝ =>
          Real.exp (kappa * (Real.cos p.2 + Real.cos p.1)) *
            (Real.cos (((m : ℤ) - 1 : ℝ) * p.2) * Real.cos (((m : ℤ) + 1 : ℝ) * p.1) +
             Real.cos (((m : ℤ) + 1 : ℝ) * p.2) * Real.cos (((m : ℤ) - 1 : ℝ) * p.1)) / 2
        fun_prop
      exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc 0 (2 * π)).intervalIntegrable _ _
  have hshift1 : ∫ y in (0 : ℝ)..(2 * π), ∫ x in (0 : ℝ)..(2 * π), F x y =
      ∫ y in (0 : ℝ)..(2 * π), ∫ w in (0 : ℝ)..(2 * π), F (w + y) y := by
    refine intervalIntegral.integral_congr fun y _ => ?_
    have hper_x : Function.Periodic (fun x => F x y) (2 * π) := by
      intro x
      dsimp only [F]
      have h1 : (m : ℝ) * (x + 2 * π) = (m : ℝ) * x + (m : ℝ) * (2 * π) := by ring
      have h2 : (((m : ℤ) - 1 : ℝ)) * (x + 2 * π) =
          (((m : ℤ) - 1 : ℝ)) * x + (((m : ℤ) - 1 : ℤ) : ℝ) * (2 * π) := by push_cast; ring
      have h3 : (((m : ℤ) + 1 : ℝ)) * (x + 2 * π) =
          (((m : ℤ) + 1 : ℝ)) * x + (((m : ℤ) + 1 : ℤ) : ℝ) * (2 * π) := by push_cast; ring
      rw [Real.cos_add_two_pi, h1, h2, h3]
      simp only [show (m : ℝ) * (2 * π) = ((m : ℤ) : ℝ) * (2 * π) by push_cast; rfl,
        Real.cos_add_int_mul_two_pi]
    exact (intervalIntegral_periodic_shift hper_x y).symm
  have hFcont : Continuous (Function.uncurry fun y w : ℝ => F (w + y) y) := by
    dsimp [Function.uncurry, F]; fun_prop
  have hswap := intervalIntegral_swap (hab := Real.two_pi_pos.le) (hcd := Real.two_pi_pos.le) hFcont
  have hshift2 : ∫ w in (0 : ℝ)..(2 * π), ∫ y in (0 : ℝ)..(2 * π), F (w + y) y =
      ∫ w in (0 : ℝ)..(2 * π), ∫ u in (0 : ℝ)..(2 * π), F (u + w / 2) (u - w / 2) := by
    refine intervalIntegral.integral_congr fun w _ => ?_
    have hper_y : Function.Periodic (fun y => F (w + y) y) (2 * π) := by
      intro y
      dsimp only [F]
      have h0 : w + (y + 2 * π) = (w + y) + 2 * π := by ring
      have h1 : (m : ℝ) * ((w + y) + 2 * π) = (m : ℝ) * (w + y) + ((m : ℤ) : ℝ) * (2 * π) := by
        push_cast; ring
      have h1' : (m : ℝ) * (y + 2 * π) = (m : ℝ) * y + ((m : ℤ) : ℝ) * (2 * π) := by
        push_cast; ring
      have h2 : (((m : ℤ) - 1 : ℝ)) * ((w + y) + 2 * π) =
          (((m : ℤ) - 1 : ℝ)) * (w + y) + (((m : ℤ) - 1 : ℤ) : ℝ) * (2 * π) := by push_cast; ring
      have h2' : (((m : ℤ) - 1 : ℝ)) * (y + 2 * π) =
          (((m : ℤ) - 1 : ℝ)) * y + (((m : ℤ) - 1 : ℤ) : ℝ) * (2 * π) := by push_cast; ring
      have h3 : (((m : ℤ) + 1 : ℝ)) * ((w + y) + 2 * π) =
          (((m : ℤ) + 1 : ℝ)) * (w + y) + (((m : ℤ) + 1 : ℤ) : ℝ) * (2 * π) := by push_cast; ring
      have h3' : (((m : ℤ) + 1 : ℝ)) * (y + 2 * π) =
          (((m : ℤ) + 1 : ℝ)) * y + (((m : ℤ) + 1 : ℤ) : ℝ) * (2 * π) := by push_cast; ring
      rw [h0, Real.cos_add_two_pi, Real.cos_add_two_pi, h1, h1', h2, h2', h3, h3',
        Real.cos_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi,
        Real.cos_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi,
        Real.cos_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]
    rw [← intervalIntegral_periodic_shift hper_y (-w / 2)]
    refine intervalIntegral.integral_congr fun u _ => ?_
    rw [show w + (u + -w / 2) = u + w / 2 by ring, show u + -w / 2 = u - w / 2 by ring]
  let G1 : ℝ → ℝ → ℝ := fun w u =>
    Real.exp (2 * kappa * Real.cos (w / 2) * Real.cos u) *
      (Real.sin (w / 2) ^ 2 * Real.cos (((2 * (m : ℤ) : ℤ) : ℝ) * u))
  let G2 : ℝ → ℝ → ℝ := fun w u =>
    Real.exp (2 * kappa * Real.cos u * Real.cos (w / 2)) *
      (Real.sin u ^ 2 * Real.cos ((m : ℝ) * w))
  have htrig : ∀ w u : ℝ, F (u + w / 2) (u - w / 2) = G1 w u + G2 w u := by
    intro w u
    dsimp only [F, G1, G2]
    have hexp_eq : Real.exp (kappa * (Real.cos (u + w / 2) + Real.cos (u - w / 2))) =
        Real.exp (2 * kappa * Real.cos u * Real.cos (w / 2)) :=
      congrArg Real.exp (by rw [Real.cos_add, Real.cos_sub]; ring)
    have hexp_eq' : Real.exp (2 * kappa * Real.cos (w / 2) * Real.cos u) =
        Real.exp (2 * kappa * Real.cos u * Real.cos (w / 2)) :=
      congrArg Real.exp (by ring)
    rw [hexp_eq, hexp_eq', ← mul_add]
    refine congrArg (Real.exp (2 * kappa * Real.cos u * Real.cos (w / 2)) * ·) ?_
    set A := (m : ℝ) * u
    set B := (m : ℝ) * (w / 2)
    set X := u
    set Y := w / 2
    have e1 : (m : ℝ) * (u + w / 2) = A + B := by dsimp [A, B]; ring
    have e2 : (m : ℝ) * (u - w / 2) = A - B := by dsimp [A, B]; ring
    have e3 : (((m : ℤ) - 1 : ℝ)) * (u + w / 2) = (A + B) - (X + Y) := by
      dsimp [A, B, X, Y]; push_cast; ring
    have e4 : (((m : ℤ) + 1 : ℝ)) * (u - w / 2) = (A - B) + (X - Y) := by
      dsimp [A, B, X, Y]; push_cast; ring
    have e5 : (((m : ℤ) + 1 : ℝ)) * (u + w / 2) = (A + B) + (X + Y) := by
      dsimp [A, B, X, Y]; push_cast; ring
    have e6 : (((m : ℤ) - 1 : ℝ)) * (u - w / 2) = (A - B) - (X - Y) := by
      dsimp [A, B, X, Y]; push_cast; ring
    have e7 : (((2 * (m : ℤ) : ℤ) : ℝ)) * u = A + A := by
      dsimp [A]; push_cast; ring
    have e8 : (m : ℝ) * w = B + B := by dsimp [B]; ring
    rw [e1, e2, e3, e4, e5, e6, e7, e8]
    exact besselI_turan_trig A B X Y
  have hG1cont : Continuous (Function.uncurry G1) := by
    change Continuous fun p : ℝ × ℝ =>
      Real.exp (2 * kappa * Real.cos (p.1 / 2) * Real.cos p.2) *
        (Real.sin (p.1 / 2) ^ 2 * Real.cos (((2 * (m : ℤ) : ℤ) : ℝ) * p.2))
    fun_prop
  have hG2cont : Continuous (Function.uncurry G2) := by
    change Continuous fun p : ℝ × ℝ =>
      Real.exp (2 * kappa * Real.cos p.2 * Real.cos (p.1 / 2)) *
        (Real.sin p.2 ^ 2 * Real.cos ((m : ℝ) * p.1))
    fun_prop
  have hI1_pos : 0 < ∫ w in (0 : ℝ)..(2 * π), ∫ u in (0 : ℝ)..(2 * π), G1 w u := by
    have hG1_eq : ∀ w : ℝ, ∫ u in (0 : ℝ)..(2 * π), G1 w u =
        2 * π * Real.sin (w / 2) ^ 2 * besselI (2 * (m : ℤ)) (2 * kappa * Real.cos (w / 2)) := by
      intro w
      dsimp only [G1]
      have hmul1 : ∀ u : ℝ,
          Real.exp (2 * kappa * Real.cos (w / 2) * Real.cos u) *
            (Real.sin (w / 2) ^ 2 * Real.cos (((2 * (m : ℤ) : ℤ) : ℝ) * u)) =
          Real.sin (w / 2) ^ 2 *
            (Real.exp ((2 * kappa * Real.cos (w / 2)) * Real.cos u) *
              Real.cos (((2 * (m : ℤ) : ℤ) : ℝ) * u)) := fun u => by ring
      simp_rw [hmul1, intervalIntegral.integral_const_mul]
      unfold besselI
      have hpi : (2 * π) ≠ 0 := Real.two_pi_pos.ne'
      field_simp [hpi]
    simp_rw [hG1_eq]
    have hb_nonneg : ∀ z : ℝ, 0 ≤ besselI (2 * (m : ℤ)) z := fun z => by
      by_cases hz : 0 ≤ z
      · exact besselI_nonneg _ hz
      · rw [← besselI_even_neg_kappa]
        exact besselI_nonneg _ (by linarith)
    refine intervalIntegral.integral_pos Real.two_pi_pos ?_ ?_ ⟨π / 2, ?_, ?_⟩
    · exact Continuous.continuousOn (by unfold besselI; fun_prop)
    · intro w _
      exact mul_nonneg (mul_nonneg Real.two_pi_pos.le (sq_nonneg _)) (hb_nonneg _)
    · constructor <;> linarith [Real.pi_pos]
    · have hsin_pos : 0 < Real.sin ((π / 2) / 2) ^ 2 := by
        apply sq_pos_of_pos
        apply Real.sin_pos_of_pos_of_lt_pi <;> linarith [Real.pi_pos]
      have hcos_pos : 0 < 2 * kappa * Real.cos ((π / 2) / 2) := by
        apply mul_pos (by linarith)
        apply Real.cos_pos_of_mem_Ioo
        constructor <;> linarith [Real.pi_pos]
      exact mul_pos (mul_pos Real.two_pi_pos hsin_pos) (besselI_pos _ hcos_pos)
  have hI2_nonneg : 0 ≤ ∫ w in (0 : ℝ)..(2 * π), ∫ u in (0 : ℝ)..(2 * π), G2 w u := by
    rw [intervalIntegral_swap Real.two_pi_pos.le Real.two_pi_pos.le hG2cont]
    refine intervalIntegral.integral_nonneg Real.two_pi_pos.le fun u _ => ?_
    have hinner : ∫ w in (0 : ℝ)..(2 * π), G2 w u =
        Real.sin u ^ 2 * ∫ w in (0 : ℝ)..(2 * π),
          Real.exp (2 * kappa * Real.cos u * Real.cos (w / 2)) * Real.cos ((m : ℝ) * w) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun w _ => by dsimp only [G2]; ring
    rw [hinner]
    refine mul_nonneg (sq_nonneg _) ?_
    have hscale : ∫ w in (0 : ℝ)..(2 * π),
        Real.exp (2 * kappa * Real.cos u * Real.cos (w / 2)) * Real.cos ((m : ℝ) * w) =
        2 * ∫ v in (0 : ℝ)..π,
          Real.exp ((2 * kappa * Real.cos u) * Real.cos v) *
            Real.cos (((2 * (m : ℤ) : ℤ) : ℝ) * v) := by
      have hcomp := intervalIntegral.integral_comp_div (fun v =>
        Real.exp ((2 * kappa * Real.cos u) * Real.cos v) *
          Real.cos (((2 * (m : ℤ) : ℤ) : ℝ) * v)) (by norm_num : (2 : ℝ) ≠ 0)
        (a := 0) (b := 2 * π)
      simp only [zero_div, show 2 * π / 2 = π by ring, smul_eq_mul] at hcomp
      rw [← hcomp]
      refine intervalIntegral.integral_congr fun w _ => ?_
      congr 2; push_cast; ring
    have hfold : 2 * ∫ v in (0 : ℝ)..π,
        Real.exp ((2 * kappa * Real.cos u) * Real.cos v) *
          Real.cos (((2 * (m : ℤ) : ℤ) : ℝ) * v) =
        ∫ v in (0 : ℝ)..(2 * π),
          Real.exp ((2 * kappa * Real.cos u) * Real.cos v) *
            Real.cos (((2 * (m : ℤ) : ℤ) : ℝ) * v) := by
      have hcont_f : Continuous (fun v : ℝ =>
          Real.exp ((2 * kappa * Real.cos u) * Real.cos v) *
            Real.cos (((2 * (m : ℤ) : ℤ) : ℝ) * v)) := by fun_prop
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hcont_f.intervalIntegrable (0 : ℝ) π (μ := volume))
        (hcont_f.intervalIntegrable π (2 * π) (μ := volume))
      have hsym : ∫ v in π..(2 * π),
          Real.exp ((2 * kappa * Real.cos u) * Real.cos v) *
            Real.cos (((2 * (m : ℤ) : ℤ) : ℝ) * v) =
          ∫ v in (0 : ℝ)..π,
            Real.exp ((2 * kappa * Real.cos u) * Real.cos v) *
              Real.cos (((2 * (m : ℤ) : ℤ) : ℝ) * v) := by
        have hcomp := intervalIntegral.integral_comp_sub_left (fun v =>
          Real.exp ((2 * kappa * Real.cos u) * Real.cos v) *
            Real.cos (((2 * (m : ℤ) : ℤ) : ℝ) * v)) (2 * π) (a := 0) (b := π)
        rw [sub_zero, show 2 * π - π = π by ring] at hcomp
        rw [← hcomp]
        refine intervalIntegral.integral_congr fun v _ => ?_
        have hc : Real.cos (2 * π - v) = Real.cos v := Real.cos_two_pi_sub v
        have hm : Real.cos (((2 * (m : ℤ) : ℤ) : ℝ) * (2 * π - v)) =
            Real.cos (((2 * (m : ℤ) : ℤ) : ℝ) * v) := by
          rw [show (((2 * (m : ℤ) : ℤ) : ℝ)) * (2 * π - v) =
              -((((2 * (m : ℤ) : ℤ) : ℝ)) * v) + (((2 * (m : ℤ) : ℤ) : ℝ)) * (2 * π) by ring,
            Real.cos_add_int_mul_two_pi, Real.cos_neg]
        rw [hc, hm]
      linarith
    rw [hscale, hfold]
    have h_eq_bessel : ∫ v in (0 : ℝ)..(2 * π),
        Real.exp ((2 * kappa * Real.cos u) * Real.cos v) *
          Real.cos (((2 * (m : ℤ) : ℤ) : ℝ) * v) =
        2 * π * besselI (2 * (m : ℤ)) (2 * kappa * Real.cos u) := by
      unfold besselI
      have hpi : (2 * π) ≠ 0 := Real.two_pi_pos.ne'
      field_simp [hpi]
    rw [h_eq_bessel]
    refine mul_nonneg Real.two_pi_pos.le ?_
    by_cases hz : 0 ≤ 2 * kappa * Real.cos u
    · exact besselI_nonneg _ hz
    · rw [← besselI_even_neg_kappa]
      exact besselI_nonneg _ (by linarith)
  have hsplit_sum : ∫ w in (0 : ℝ)..(2 * π), ∫ u in (0 : ℝ)..(2 * π), F (u + w / 2) (u - w / 2) =
      (∫ w in (0 : ℝ)..(2 * π), ∫ u in (0 : ℝ)..(2 * π), G1 w u) +
      (∫ w in (0 : ℝ)..(2 * π), ∫ u in (0 : ℝ)..(2 * π), G2 w u) := by
    have hint1 : IntervalIntegrable (fun w => ∫ u in (0 : ℝ)..(2 * π), G1 w u) volume 0 (2 * π) :=
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        hG1cont 0 (2 * π)).intervalIntegrable _ _
    have hint2 : IntervalIntegrable (fun w => ∫ u in (0 : ℝ)..(2 * π), G2 w u) volume 0 (2 * π) :=
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        hG2cont 0 (2 * π)).intervalIntegrable _ _
    rw [← intervalIntegral.integral_add hint1 hint2]
    refine intervalIntegral.integral_congr fun w _ => ?_
    rw [← intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by dsimp only [G1]; fun_prop) _ _)
      (Continuous.intervalIntegrable (by dsimp only [G2]; fun_prop) _ _)]
    exact intervalIntegral.integral_congr fun u _ => htrig w u
  have hpos_tot : 0 < ∫ y in (0 : ℝ)..(2 * π), ∫ x in (0 : ℝ)..(2 * π), F x y := by
    rw [hshift1, hswap, hshift2, hsplit_sum]
    linarith
  have hfinal : 0 < besselI m kappa ^ 2 - besselI ((m : ℤ) - 1) kappa * besselI ((m : ℤ) + 1) kappa := by
    rw [hsub]
    exact mul_pos (by positivity) hpos_tot
  linarith

noncomputable def besselR (m : ℕ) (kappa : ℝ) : ℝ :=
  besselI ((m : ℤ) + 1) kappa / besselI (m : ℤ) kappa

theorem besselR_pos (m : ℕ) {kappa : ℝ} (hk : 0 < kappa) : 0 < besselR m kappa :=
  div_pos (besselI_pos _ hk) (besselI_pos _ hk)

theorem besselR_strict_anti (m : ℕ) {kappa : ℝ} (hk : 0 < kappa) :
    besselR (m + 1) kappa < besselR m kappa := by
  unfold besselR
  rw [div_lt_div_iff₀ (besselI_pos _ hk) (besselI_pos _ hk)]
  have ht := besselI_turan (m + 1) hk
  have h1 : (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) := by push_cast; ring
  have h2 : (((m + 1 : ℕ) : ℤ) + 1) = (((m + 1 : ℕ) : ℤ) + 1) := rfl
  rw [h1] at ht
  push_cast at ht ⊢
  nlinarith [ht]

private theorem quad_root_lt {kappa a r u : ℝ} (hk : 0 < kappa) (ha : 0 ≤ a)
    (hr : 0 < r) (hu : 0 < u)
    (hquad_r : kappa * r ^ 2 + 2 * a * r - kappa < 0)
    (hquad_u : kappa * u ^ 2 + 2 * a * u - kappa = 0) : r < u := by
  have hdiff : (r - u) * (kappa * (r + u) + 2 * a) < 0 := by linarith
  have hpos : 0 < kappa * (r + u) + 2 * a := by positivity
  nlinarith

private theorem quad_root_gt {kappa a r u : ℝ} (hk : 0 < kappa) (ha : 0 ≤ a)
    (hr : 0 < r) (hu : 0 < u)
    (hquad_r : 0 < kappa * r ^ 2 + 2 * a * r - kappa)
    (hquad_u : kappa * u ^ 2 + 2 * a * u - kappa = 0) : u < r := by
  have hdiff : 0 < (r - u) * (kappa * (r + u) + 2 * a) := by linarith
  have hpos : 0 < kappa * (r + u) + 2 * a := by positivity
  nlinarith

theorem besselR_lt (m : ℕ) (hm : 1 ≤ m) {kappa : ℝ} (hk : 0 < kappa) :
    besselR m kappa < kappa / ((m : ℝ) + Real.sqrt ((m : ℝ) ^ 2 + kappa ^ 2)) := by
  set r := besselR m kappa
  have hr : 0 < r := besselR_pos m hk
  obtain ⟨k, hk_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  subst hk_eq
  set r_prev := besselR k kappa
  have hrp : 0 < r_prev := besselR_pos k hk
  have hanti : r < r_prev := besselR_strict_anti k hk
  have hrec := besselI_recurrence ((k + 1 : ℕ) : ℤ) hk.ne'
  have hbm : 0 < besselI ((k + 1 : ℕ) : ℤ) kappa := besselI_pos _ hk
  have hbm_prev : 0 < besselI (k : ℤ) kappa := besselI_pos _ hk
  have hinv : besselI (((k + 1 : ℕ) : ℤ) - 1) kappa / besselI ((k + 1 : ℕ) : ℤ) kappa = 1 / r_prev := by
    have hidx : (((k + 1 : ℕ) : ℤ) - 1) = (k : ℤ) := by push_cast; ring
    rw [hidx]
    dsimp only [r_prev, besselR]
    push_cast
    rw [one_div_div]
  have hr_eq : besselI (((k + 1 : ℕ) : ℤ) + 1) kappa / besselI ((k + 1 : ℕ) : ℤ) kappa = r := rfl
  have hdiv := congrArg (· / besselI ((k + 1 : ℕ) : ℤ) kappa) hrec
  have hrec_div : 1 / r_prev - r = 2 * ((k + 1 : ℕ) : ℝ) / kappa := by
    rw [sub_div, hinv, hr_eq] at hdiv
    rw [hdiv, mul_div_cancel_right₀ _ hbm.ne']
    push_cast; rfl
  have hinv_lt : 1 / r_prev < 1 / r := one_div_lt_one_div_of_lt hr hanti
  have hrec_ineq : 2 * ((k + 1 : ℕ) : ℝ) / kappa < 1 / r - r := by linarith
  have hquad_r : kappa * r ^ 2 + 2 * ((k + 1 : ℕ) : ℝ) * r - kappa < 0 := by
    have hrk : 0 < kappa * r := mul_pos hk hr
    have := (mul_lt_mul_iff_right₀ hrk).2 hrec_ineq
    have h1 : 2 * ((k + 1 : ℕ) : ℝ) / kappa * (kappa * r) = 2 * ((k + 1 : ℕ) : ℝ) * r := by
      field_simp [hk.ne']
    have h2 : (1 / r - r) * (kappa * r) = kappa - kappa * r ^ 2 := by
      field_simp [hr.ne']
    linarith
  set mR : ℝ := ((k + 1 : ℕ) : ℝ)
  set s := Real.sqrt (mR ^ 2 + kappa ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hs_sq : s ^ 2 = mR ^ 2 + kappa ^ 2 := Real.sq_sqrt (by positivity)
  set u := kappa / (mR + s)
  have hms : 0 < mR + s := by positivity
  have hu : 0 < u := div_pos hk hms
  have hquad_u : kappa * u ^ 2 + 2 * mR * u - kappa = 0 := by
    dsimp only [u]
    field_simp [hms.ne']
    ring_nf
    rw [hs_sq]
    ring
  exact quad_root_lt hk (Nat.cast_nonneg _) hr hu hquad_r hquad_u

theorem besselR_gt (m : ℕ) {kappa : ℝ} (hk : 0 < kappa) :
    kappa / (((m : ℝ) + 1) + Real.sqrt (((m : ℝ) + 1) ^ 2 + kappa ^ 2)) < besselR m kappa := by
  set r := besselR m kappa
  have hr : 0 < r := besselR_pos m hk
  set r_next := besselR (m + 1) kappa
  have hanti : r_next < r := besselR_strict_anti m hk
  have hrec := besselI_recurrence ((m + 1 : ℕ) : ℤ) hk.ne'
  have hbm1 : 0 < besselI ((m + 1 : ℕ) : ℤ) kappa := besselI_pos _ hk
  have hinv : besselI (((m + 1 : ℕ) : ℤ) - 1) kappa / besselI ((m + 1 : ℕ) : ℤ) kappa = 1 / r := by
    have hidx : (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) := by push_cast; ring
    rw [hidx]
    dsimp only [r, besselR]
    push_cast
    rw [one_div_div]
  have hrn_eq : besselI (((m + 1 : ℕ) : ℤ) + 1) kappa / besselI ((m + 1 : ℕ) : ℤ) kappa = r_next := by
    dsimp only [r_next, besselR]
  have hdiv := congrArg (· / besselI ((m + 1 : ℕ) : ℤ) kappa) hrec
  have hrec_div : 1 / r - r_next = 2 * ((m + 1 : ℕ) : ℝ) / kappa := by
    rw [sub_div, hinv, hrn_eq] at hdiv
    rw [hdiv, mul_div_cancel_right₀ _ hbm1.ne']
    push_cast; rfl
  have hrec_ineq : 1 / r - r < 2 * ((m + 1 : ℕ) : ℝ) / kappa := by linarith
  have hquad_r : 0 < kappa * r ^ 2 + 2 * ((m + 1 : ℕ) : ℝ) * r - kappa := by
    have hrk : 0 < kappa * r := mul_pos hk hr
    have := (mul_lt_mul_iff_right₀ hrk).2 hrec_ineq
    have h1 : 2 * ((m + 1 : ℕ) : ℝ) / kappa * (kappa * r) = 2 * ((m + 1 : ℕ) : ℝ) * r := by
      field_simp [hk.ne']
    have h2 : (1 / r - r) * (kappa * r) = kappa - kappa * r ^ 2 := by
      field_simp [hr.ne']
    linarith
  set a : ℝ := (m : ℝ) + 1
  set s := Real.sqrt (a ^ 2 + kappa ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hs_sq : s ^ 2 = a ^ 2 + kappa ^ 2 := Real.sq_sqrt (by positivity)
  set u := kappa / (a + s)
  have has : 0 < a + s := by positivity
  have hu : 0 < u := div_pos hk has
  have hquad_u : kappa * u ^ 2 + 2 * a * u - kappa = 0 := by
    dsimp only [u]
    field_simp [has.ne']
    ring_nf
    rw [hs_sq]
    ring
  have ha_eq : ((m + 1 : ℕ) : ℝ) = a := by push_cast; ring
  rw [ha_eq] at hquad_r
  exact quad_root_gt hk (by positivity) hr hu hquad_r hquad_u

noncomputable def fval (kappa : ℝ) (m : ℤ) : ℝ := (m : ℝ) ^ 2 * besselI m kappa

noncomputable def D2f (kappa : ℝ) (m : ℤ) : ℝ :=
  fval kappa (m + 1) - 2 * fval kappa m + fval kappa (m - 1)

noncomputable def gval (m : ℕ) (x : ℝ) : ℝ :=
  ((m : ℝ) + 1) ^ 2 * Real.sqrt (((m : ℝ) + 1) ^ 2 + x ^ 2) +
    ((m : ℝ) - 1) ^ 2 * Real.sqrt (((m : ℝ) - 1) ^ 2 + x ^ 2) -
    2 * (m : ℝ) ^ 2 * x - 6 * (m : ℝ) ^ 2 - 2

private lemma sqrt_tangent_ge (c x x0 : ℝ) (hx0 : 0 < c ^ 2 + x0 ^ 2) :
    Real.sqrt (c ^ 2 + x0 ^ 2) - x0 * (x0 - x) / Real.sqrt (c ^ 2 + x0 ^ 2) ≤
      Real.sqrt (c ^ 2 + x ^ 2) := by
  set s0 := Real.sqrt (c ^ 2 + x0 ^ 2)
  set sx := Real.sqrt (c ^ 2 + x ^ 2)
  have hs0 : 0 < s0 := Real.sqrt_pos.2 hx0
  have hs0_sq : s0 ^ 2 = c ^ 2 + x0 ^ 2 := Real.sq_sqrt hx0.le
  have hsx_sq : sx ^ 2 = c ^ 2 + x ^ 2 := Real.sq_sqrt (by positivity)
  have hsub : s0 - x0 * (x0 - x) / s0 = (c ^ 2 + x * x0) / s0 := by
    field_simp [hs0.ne']
    linarith [hs0_sq]
  rw [hsub, div_le_iff₀ hs0]
  rcases le_or_gt (c ^ 2 + x * x0) 0 with hle | hpos
  · exact hle.trans (mul_nonneg (Real.sqrt_nonneg _) hs0.le)
  · have hcs : (c ^ 2 + x * x0) ^ 2 ≤ (sx * s0) ^ 2 := by
      have hm : (sx * s0) ^ 2 = sx ^ 2 * s0 ^ 2 := by ring
      rw [hm, hsx_sq, hs0_sq]
      nlinarith [sq_nonneg (c * (x - x0))]
    nlinarith [mul_nonneg (Real.sqrt_nonneg (c ^ 2 + x ^ 2)) hs0.le]

private lemma sqrt_one_add_ge_poly (u : ℝ) (hu : 0 ≤ u) :
    1 + u / 2 - u ^ 2 / 8 ≤ Real.sqrt (1 + u) := by
  rcases le_or_gt (1 + u / 2 - u ^ 2 / 8) 0 with hle | hpos
  · exact hle.trans (Real.sqrt_nonneg _)
  · refine Real.le_sqrt_of_sq_le ?_
    have hid : (1 + u) - (1 + u / 2 - u ^ 2 / 8) ^ 2 = u ^ 3 * (8 - u) / 64 := by ring
    have hu8 : u < 8 := by nlinarith [sq_nonneg (u - 4)]
    have hnonneg : 0 ≤ u ^ 3 * (8 - u) / 64 := by positivity
    linarith

private lemma inv_sqrt_one_add_le_poly (u : ℝ) (hu : 0 ≤ u) :
    1 / Real.sqrt (1 + u) ≤ 1 - u / 2 + 3 * u ^ 2 / 8 := by
  have hs : 0 < Real.sqrt (1 + u) := Real.sqrt_pos.2 (by linarith)
  rw [div_le_iff₀ hs]
  have hp_pos : 0 < 1 - u / 2 + 3 * u ^ 2 / 8 := by
    nlinarith [sq_nonneg (u - 2 / 3)]
  have hsq : 1 ≤ (1 + u) * (1 - u / 2 + 3 * u ^ 2 / 8) ^ 2 := by
    have hid : (1 + u) * (1 - u / 2 + 3 * u ^ 2 / 8) ^ 2 - 1 =
        u ^ 3 * ((3 * u - 5 / 2) ^ 2 + 135 / 4) / 64 := by ring
    have hnonneg : 0 ≤ u ^ 3 * ((3 * u - 5 / 2) ^ 2 + 135 / 4) / 64 := by positivity
    linarith
  have hmul : (Real.sqrt (1 + u) * (1 - u / 2 + 3 * u ^ 2 / 8)) ^ 2 =
      (1 + u) * (1 - u / 2 + 3 * u ^ 2 / 8) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by linarith)]
  nlinarith [mul_pos hs hp_pos]

private lemma gval_nonneg_of_lower (m : ℕ) (x : ℝ) (hx : x ≤ (m : ℝ) ^ 2 / 8)
    (Lp Lq : ℝ) (hLp_pos : 0 < Lp) (hLq_pos : 0 < Lq)
    (hLp : Lp ≤ Real.sqrt (((m : ℝ) + 1) ^ 2 + ((m : ℝ) ^ 2 / 8) ^ 2))
    (hLq : Lq ≤ Real.sqrt (((m : ℝ) - 1) ^ 2 + ((m : ℝ) ^ 2 / 8) ^ 2))
    (hval : 0 ≤ ((m : ℝ) + 1) ^ 2 * Lp + ((m : ℝ) - 1) ^ 2 * Lq -
        2 * (m : ℝ) ^ 2 * ((m : ℝ) ^ 2 / 8) - 6 * (m : ℝ) ^ 2 - 2)
    (hslp : 0 ≤ 2 * (m : ℝ) ^ 2 - ((m : ℝ) + 1) ^ 2 * ((m : ℝ) ^ 2 / 8) / Lp -
        ((m : ℝ) - 1) ^ 2 * ((m : ℝ) ^ 2 / 8) / Lq) :
    0 ≤ gval m x := by
  set x0 := (m : ℝ) ^ 2 / 8
  set p := (m : ℝ) + 1
  set q := (m : ℝ) - 1
  set sp := Real.sqrt (p ^ 2 + x0 ^ 2)
  set sq := Real.sqrt (q ^ 2 + x0 ^ 2)
  have htp := sqrt_tangent_ge p x x0 (by positivity)
  have htq := sqrt_tangent_ge q x x0 (Real.sqrt_pos.1 (lt_of_lt_of_le hLq_pos hLq))
  have hdx : 0 ≤ x0 - x := by linarith
  have hx0_nn : 0 ≤ x0 := by positivity
  have hinv_p : x0 * (x0 - x) / sp ≤ x0 * (x0 - x) / Lp :=
    div_le_div_of_nonneg_left (mul_nonneg hx0_nn hdx) hLp_pos hLp
  have hinv_q : x0 * (x0 - x) / sq ≤ x0 * (x0 - x) / Lq :=
    div_le_div_of_nonneg_left (mul_nonneg hx0_nn hdx) hLq_pos hLq
  have hp_sq : p ^ 2 * (Lp - x0 * (x0 - x) / Lp) ≤ p ^ 2 * Real.sqrt (p ^ 2 + x ^ 2) := by
    nlinarith [sq_nonneg p]
  have hq_sq : q ^ 2 * (Lq - x0 * (x0 - x) / Lq) ≤ q ^ 2 * Real.sqrt (q ^ 2 + x ^ 2) := by
    nlinarith [sq_nonneg q]
  unfold gval
  have hid : p ^ 2 * (Lp - x0 * (x0 - x) / Lp) + q ^ 2 * (Lq - x0 * (x0 - x) / Lq) -
      2 * (m : ℝ) ^ 2 * x - 6 * (m : ℝ) ^ 2 - 2 =
      (p ^ 2 * Lp + q ^ 2 * Lq - 2 * (m : ℝ) ^ 2 * x0 - 6 * (m : ℝ) ^ 2 - 2) +
      (2 * (m : ℝ) ^ 2 - p ^ 2 * x0 / Lp - q ^ 2 * x0 / Lq) * (x0 - x) := by ring
  have hmul_slp : 0 ≤ (2 * (m : ℝ) ^ 2 - p ^ 2 * x0 / Lp - q ^ 2 * x0 / Lq) * (x0 - x) :=
    mul_nonneg hslp hdx
  dsimp only [p, q, x0] at hp_sq hq_sq hmul_slp hid hval hslp
  linarith

theorem gval_nonneg (m : ℕ) (hm : 4 ≤ m) {x : ℝ} (hx : x ≤ (m : ℝ) ^ 2 / 8) :
    0 ≤ gval m x := by
  by_cases hm8 : m < 8
  · interval_cases m
    · refine gval_nonneg_of_lower 4 x hx (269 / 50) (18 / 5) (by norm_num) (by norm_num)
        (Real.le_sqrt_of_sq_le (by norm_num)) (Real.le_sqrt_of_sq_le (by norm_num))
        (by norm_num) (by norm_num)
    · refine gval_nonneg_of_lower 5 x hx (169 / 25) (507 / 100) (by norm_num) (by norm_num)
        (Real.le_sqrt_of_sq_le (by norm_num)) (Real.le_sqrt_of_sq_le (by norm_num))
        (by norm_num) (by norm_num)
    · refine gval_nonneg_of_lower 6 x hx (208 / 25) (168 / 25) (by norm_num) (by norm_num)
        (Real.le_sqrt_of_sq_le (by norm_num)) (Real.le_sqrt_of_sq_le (by norm_num))
        (by norm_num) (by norm_num)
    · refine gval_nonneg_of_lower 7 x hx (1007 / 100) (857 / 100) (by norm_num) (by norm_num)
        (Real.le_sqrt_of_sq_le (by norm_num)) (Real.le_sqrt_of_sq_le (by norm_num))
        (by norm_num) (by norm_num)
  · have hm_ge8 : 8 ≤ m := Nat.le_of_not_lt hm8
    obtain ⟨k, hk_eq⟩ := Nat.exists_eq_add_of_le' hm_ge8
    have hmR : (m : ℝ) = (k : ℝ) + 8 := by subst hk_eq; push_cast; ring
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
    set x0 := (m : ℝ) ^ 2 / 8
    have hx0_pos : 0 < x0 := by positivity
    set p := (m : ℝ) + 1
    set q := (m : ℝ) - 1
    set sp := Real.sqrt (p ^ 2 + x0 ^ 2)
    set sq := Real.sqrt (q ^ 2 + x0 ^ 2)
    have hsp_eq : sp = x0 * Real.sqrt (1 + p ^ 2 / x0 ^ 2) := by
      dsimp only [sp]
      rw [show p ^ 2 + x0 ^ 2 = x0 ^ 2 * (1 + p ^ 2 / x0 ^ 2) by field_simp [hx0_pos.ne']; ring,
        Real.sqrt_mul (sq_nonneg x0), Real.sqrt_sq hx0_pos.le]
    have hsq_eq : sq = x0 * Real.sqrt (1 + q ^ 2 / x0 ^ 2) := by
      dsimp only [sq]
      rw [show q ^ 2 + x0 ^ 2 = x0 ^ 2 * (1 + q ^ 2 / x0 ^ 2) by field_simp [hx0_pos.ne']; ring,
        Real.sqrt_mul (sq_nonneg x0), Real.sqrt_sq hx0_pos.le]
    have hsp_lb : x0 * (1 + (p ^ 2 / x0 ^ 2) / 2 - (p ^ 2 / x0 ^ 2) ^ 2 / 8) ≤ sp := by
      rw [hsp_eq]
      exact mul_le_mul_of_nonneg_left (sqrt_one_add_ge_poly _ (by positivity)) hx0_pos.le
    have hsq_lb : x0 * (1 + (q ^ 2 / x0 ^ 2) / 2 - (q ^ 2 / x0 ^ 2) ^ 2 / 8) ≤ sq := by
      rw [hsq_eq]
      exact mul_le_mul_of_nonneg_left (sqrt_one_add_ge_poly _ (by positivity)) hx0_pos.le
    have hsp_inv : x0 / sp ≤ 1 - (p ^ 2 / x0 ^ 2) / 2 + 3 * (p ^ 2 / x0 ^ 2) ^ 2 / 8 := by
      rw [hsp_eq, ← div_div, div_self hx0_pos.ne']
      exact inv_sqrt_one_add_le_poly _ (by positivity)
    have hsq_inv : x0 / sq ≤ 1 - (q ^ 2 / x0 ^ 2) / 2 + 3 * (q ^ 2 / x0 ^ 2) ^ 2 / 8 := by
      rw [hsq_eq, ← div_div, div_self hx0_pos.ne']
      exact inv_sqrt_one_add_le_poly _ (by positivity)
    have hval_poly : 0 ≤ p ^ 2 * (x0 * (1 + (p ^ 2 / x0 ^ 2) / 2 - (p ^ 2 / x0 ^ 2) ^ 2 / 8)) +
        q ^ 2 * (x0 * (1 + (q ^ 2 / x0 ^ 2) / 2 - (q ^ 2 / x0 ^ 2) ^ 2 / 8)) -
        2 * (m : ℝ) ^ 2 * x0 - 6 * (m : ℝ) ^ 2 - 2 := by
      have hm6 : (0 : ℝ) < (m : ℝ) ^ 6 := pow_pos hm_pos 6
      have hclear2 : (p ^ 2 * (x0 * (1 + (p ^ 2 / x0 ^ 2) / 2 - (p ^ 2 / x0 ^ 2) ^ 2 / 8)) +
          q ^ 2 * (x0 * (1 + (q ^ 2 / x0 ^ 2) / 2 - (q ^ 2 / x0 ^ 2) ^ 2 / 8)) -
          2 * (m : ℝ) ^ 2 * x0 - 6 * (m : ℝ) ^ 2 - 2) * (m : ℝ) ^ 6 =
          8298368 + 17680384 * (k : ℝ) + 10740864 * (k : ℝ) ^ 2 + 3227904 * (k : ℝ) ^ 3 +
            564488 * (k : ℝ) ^ 4 + 60576 * (k : ℝ) ^ 5 + 3950 * (k : ℝ) ^ 6 +
            144 * (k : ℝ) ^ 7 + (9 / 4 : ℝ) * (k : ℝ) ^ 8 := by
        dsimp only [p, q, x0]; field_simp [hm_pos.ne']; rw [hmR]; ring
      have hmul_pos : 0 ≤ (p ^ 2 * (x0 * (1 + (p ^ 2 / x0 ^ 2) / 2 - (p ^ 2 / x0 ^ 2) ^ 2 / 8)) +
          q ^ 2 * (x0 * (1 + (q ^ 2 / x0 ^ 2) / 2 - (q ^ 2 / x0 ^ 2) ^ 2 / 8)) -
          2 * (m : ℝ) ^ 2 * x0 - 6 * (m : ℝ) ^ 2 - 2) * (m : ℝ) ^ 6 := by
        rw [hclear2]; positivity
      exact nonneg_of_mul_nonneg_left hmul_pos hm6
    have hslp_poly : 0 ≤ 2 * (m : ℝ) ^ 2 -
        p ^ 2 * (1 - (p ^ 2 / x0 ^ 2) / 2 + 3 * (p ^ 2 / x0 ^ 2) ^ 2 / 8) -
        q ^ 2 * (1 - (q ^ 2 / x0 ^ 2) / 2 + 3 * (q ^ 2 / x0 ^ 2) ^ 2 / 8) := by
      have hm8p : (0 : ℝ) < (m : ℝ) ^ 8 := pow_pos hm_pos 8
      have hclear2 : (2 * (m : ℝ) ^ 2 -
          p ^ 2 * (1 - (p ^ 2 / x0 ^ 2) / 2 + 3 * (p ^ 2 / x0 ^ 2) ^ 2 / 8) -
          q ^ 2 * (1 - (q ^ 2 / x0 ^ 2) / 2 + 3 * (q ^ 2 / x0 ^ 2) ^ 2 / 8)) * (m : ℝ) ^ 8 =
          144110592 + 416727040 * (k : ℝ) + 272215040 * (k : ℝ) ^ 2 +
          84772864 * (k : ℝ) ^ 3 + 15150144 * (k : ℝ) ^ 4 + 1648640 * (k : ℝ) ^ 5 +
          108416 * (k : ℝ) ^ 6 + 3968 * (k : ℝ) ^ 7 + 62 * (k : ℝ) ^ 8 := by
        dsimp only [p, q, x0]; field_simp [hm_pos.ne']; rw [hmR]; ring
      have hmul_pos : 0 ≤ (2 * (m : ℝ) ^ 2 -
          p ^ 2 * (1 - (p ^ 2 / x0 ^ 2) / 2 + 3 * (p ^ 2 / x0 ^ 2) ^ 2 / 8) -
          q ^ 2 * (1 - (q ^ 2 / x0 ^ 2) / 2 + 3 * (q ^ 2 / x0 ^ 2) ^ 2 / 8)) * (m : ℝ) ^ 8 := by
        rw [hclear2]; positivity
      exact nonneg_of_mul_nonneg_left hmul_pos hm8p
    have hval_sp : 0 ≤ p ^ 2 * sp + q ^ 2 * sq - 2 * (m : ℝ) ^ 2 * x0 - 6 * (m : ℝ) ^ 2 - 2 := by
      nlinarith [sq_nonneg p, sq_nonneg q]
    have hslp_sp : 0 ≤ 2 * (m : ℝ) ^ 2 - p ^ 2 * (x0 / sp) - q ^ 2 * (x0 / sq) := by
      nlinarith [sq_nonneg p, sq_nonneg q]
    have htp := sqrt_tangent_ge p x x0 (by positivity)
    have htq := sqrt_tangent_ge q x x0 (add_pos_of_nonneg_of_pos (sq_nonneg q) (sq_pos_of_pos hx0_pos))
    have hdx : 0 ≤ x0 - x := by linarith
    have hid : p ^ 2 * (sp - x0 * (x0 - x) / sp) + q ^ 2 * (sq - x0 * (x0 - x) / sq) -
        2 * (m : ℝ) ^ 2 * x - 6 * (m : ℝ) ^ 2 - 2 =
        (p ^ 2 * sp + q ^ 2 * sq - 2 * (m : ℝ) ^ 2 * x0 - 6 * (m : ℝ) ^ 2 - 2) +
        (2 * (m : ℝ) ^ 2 - p ^ 2 * (x0 / sp) - q ^ 2 * (x0 / sq)) * (x0 - x) := by ring
    have h1 : p ^ 2 * (sp - x0 * (x0 - x) / sp) ≤ p ^ 2 * Real.sqrt (p ^ 2 + x ^ 2) :=
      mul_le_mul_of_nonneg_left htp (sq_nonneg p)
    have h2 : q ^ 2 * (sq - x0 * (x0 - x) / sq) ≤ q ^ 2 * Real.sqrt (q ^ 2 + x ^ 2) :=
      mul_le_mul_of_nonneg_left htq (sq_nonneg q)
    have hmul : 0 ≤ (2 * (m : ℝ) ^ 2 - p ^ 2 * (x0 / sp) - q ^ 2 * (x0 / sq)) * (x0 - x) :=
      mul_nonneg hslp_sp hdx
    unfold gval
    dsimp only [p, q] at h1 h2 hval_sp hmul hid
    linarith

theorem D2_fval_nonneg (kappa : ℝ) (hk : 0 < kappa) (y : ℤ) (hy : 4 ≤ y)
    (hk_le : kappa ≤ (y : ℝ) ^ 2 / 8) : 0 ≤ D2f kappa y := by
  lift y to ℕ using (by omega)
  have hy4 : 4 ≤ y := by exact_mod_cast hy
  have hy_pos : (0 : ℝ) < y := by positivity
  have hbm : 0 < besselI (y : ℤ) kappa := besselI_pos (y : ℤ) hk
  have hb_prev : 0 < besselI ((y - 1 : ℕ) : ℤ) kappa := besselI_pos _ hk
  set p := (y : ℝ) + 1
  set q := (y : ℝ) - 1
  have hy4R : (4 : ℝ) ≤ y := by exact_mod_cast hy4
  have hq_pos : 0 < q := by dsimp only [q]; linarith
  have hgt := besselR_gt y hk
  have hlt := besselR_lt (y - 1) (by omega) hk
  have hy1_eq : ((y - 1 : ℕ) : ℝ) = q := by
    have : 1 ≤ y := by omega
    rw [Nat.cast_sub this]; push_cast; rfl
  rw [hy1_eq] at hlt
  set sp := Real.sqrt (p ^ 2 + kappa ^ 2)
  set sq := Real.sqrt (q ^ 2 + kappa ^ 2)
  have hsp_pos : 0 < sp := Real.sqrt_pos.2 (by positivity)
  have hsq_pos : 0 < sq := Real.sqrt_pos.2 (by positivity)
  have hsp_sq : sp ^ 2 = p ^ 2 + kappa ^ 2 := Real.sq_sqrt (by positivity)
  have hsq_sq : sq ^ 2 = q ^ 2 + kappa ^ 2 := Real.sq_sqrt (by positivity)
  have hRm_lb : (sp - p) / kappa < besselR y kappa := by
    have heq : (sp - p) / kappa = kappa / (p + sp) := by
      have hp_sp : 0 < p + sp := by positivity
      field_simp [hk.ne', hp_sp.ne']
      linear_combination hsp_sq
    linarith
  have hRm_inv_lb : (q + sq) / kappa < 1 / besselR (y - 1) kappa := by
    have hrp_pos : 0 < besselR (y - 1) kappa := besselR_pos (y - 1) hk
    have hq_sq_pos : 0 < q + sq := by positivity
    rw [lt_div_iff₀ hrp_pos, div_mul_eq_mul_div, div_lt_one hk]
    rw [lt_div_iff₀ hq_sq_pos] at hlt
    linarith
  have hD2_eq : D2f kappa (y : ℤ) =
      besselI (y : ℤ) kappa *
        (p ^ 2 * besselR y kappa + q ^ 2 / besselR (y - 1) kappa - 2 * (y : ℝ) ^ 2) := by
    unfold D2f fval besselR
    have hidx1 : ((y : ℤ) - 1) = ((y - 1 : ℕ) : ℤ) := by omega
    have hidx2 : (((y - 1 : ℕ) : ℤ) + 1) = (y : ℤ) := by omega
    rw [hidx1, hidx2]
    dsimp only [p, q]
    have hp_eq : (((y : ℤ) + 1 : ℤ) : ℝ) = (y : ℝ) + 1 := by simp
    have hqm : (((y - 1 : ℕ) : ℤ) : ℝ) = (y : ℝ) - 1 := by simp only [Int.cast_natCast, hy1_eq]; rfl
    rw [hp_eq, hqm, Int.cast_natCast]
    field_simp [hbm.ne', hb_prev.ne']
    ring
  have hg : 0 ≤ gval y kappa := gval_nonneg y hy4 hk_le
  have hg_eq : gval y kappa =
      p ^ 2 * (sp - p) + q ^ 2 * (q + sq) - 2 * (y : ℝ) ^ 2 * kappa := by
    unfold gval
    dsimp only [p, q, sp, sq]
    ring
  have hinner_lt : p ^ 2 * ((sp - p) / kappa) + q ^ 2 * ((q + sq) / kappa) - 2 * (y : ℝ) ^ 2 <
      p ^ 2 * besselR y kappa + q ^ 2 / besselR (y - 1) kappa - 2 * (y : ℝ) ^ 2 := by
    have h1 : p ^ 2 * ((sp - p) / kappa) < p ^ 2 * besselR y kappa :=
      mul_lt_mul_of_pos_left hRm_lb (sq_pos_of_pos (by dsimp only [p]; linarith))
    have h2 : q ^ 2 * ((q + sq) / kappa) < q ^ 2 * (1 / besselR (y - 1) kappa) :=
      mul_lt_mul_of_pos_left hRm_inv_lb (sq_pos_of_pos hq_pos)
    rw [mul_one_div] at h2
    linarith
  have hnonneg_lhs : 0 ≤ p ^ 2 * ((sp - p) / kappa) + q ^ 2 * ((q + sq) / kappa) - 2 * (y : ℝ) ^ 2 := by
    have : (p ^ 2 * ((sp - p) / kappa) + q ^ 2 * ((q + sq) / kappa) - 2 * (y : ℝ) ^ 2) * kappa =
        gval y kappa := by
      rw [hg_eq]; field_simp [hk.ne']
    nlinarith [hg, this, hk]
  rw [hD2_eq]
  exact mul_nonneg hbm.le (le_trans hnonneg_lhs hinner_lt.le)

private lemma second_diff_symm_nonneg (f : ℤ → ℝ) (N : ℤ) (s : ℕ) (hs1 : 1 ≤ s)
    (hD2 : ∀ y : ℤ, N - ((s : ℤ) - 1) ≤ y → 0 ≤ f (y + 1) - 2 * f y + f (y - 1)) :
    0 ≤ f (N + (s : ℤ)) + f (N - (s : ℤ)) - 2 * f N := by
  let B : ℕ → ℝ := fun k => f (N + (k : ℤ)) + f (N - (k : ℤ)) - 2 * f N
  have hD_nonneg : ∀ a : ℕ, a + 1 ≤ s → 0 ≤ B (a + 1) - B a := by
    intro a
    induction a with
    | zero =>
      intro _
      dsimp only [B]; push_cast
      rw [add_zero, sub_zero]
      have := hD2 N (by omega)
      linarith
    | succ a ih =>
      intro ha
      have hprev : 0 ≤ B (a + 1) - B a := ih (by omega)
      have hstep : (B (a + 2) - B (a + 1)) - (B (a + 1) - B a) =
          (f ((N + ((a : ℤ) + 1)) + 1) - 2 * f (N + ((a : ℤ) + 1)) + f ((N + ((a : ℤ) + 1)) - 1)) +
          (f ((N - ((a : ℤ) + 1)) + 1) - 2 * f (N - ((a : ℤ) + 1)) + f ((N - ((a : ℤ) + 1)) - 1)) := by
        dsimp only [B]
        have e1 : N + ((a + 2 : ℕ) : ℤ) = (N + ((a : ℤ) + 1)) + 1 := by push_cast; ring
        have e2 : N - ((a + 2 : ℕ) : ℤ) = (N - ((a : ℤ) + 1)) - 1 := by push_cast; ring
        have e3 : N + ((a + 1 : ℕ) : ℤ) = N + ((a : ℤ) + 1) := by push_cast; ring
        have e4 : N - ((a + 1 : ℕ) : ℤ) = N - ((a : ℤ) + 1) := by push_cast; ring
        have e5 : N + (a : ℤ) = (N + ((a : ℤ) + 1)) - 1 := by ring
        have e6 : N - (a : ℤ) = (N - ((a : ℤ) + 1)) + 1 := by ring
        rw [e1, e2, e3, e4, e5, e6]
        ring
      have h1 := hD2 (N + ((a : ℤ) + 1)) (by omega)
      have h2 := hD2 (N - ((a : ℤ) + 1)) (by omega)
      linarith
  have hB_nonneg : ∀ k : ℕ, k ≤ s → 0 ≤ B k := by
    intro k
    induction k with
    | zero =>
      intro _; dsimp only [B]; push_cast; rw [add_zero, sub_zero]; linarith
    | succ k ih =>
      intro hk
      linarith [ih (by omega), hD_nonneg k hk]
  exact hB_nonneg s le_rfl

private lemma fval_summable (kappa : ℝ) : Summable (fval kappa) := by
  have h := (poisson 1 Nat.one_pos kappa 0).summable
  refine h.congr fun m => ?_
  simp [fval]

private lemma modeSum_symm (n r : ℕ) (hr1 : 1 ≤ r) (hr2 : r ≤ n - 1) (kappa : ℝ) :
    modeSum n kappa (n - r) = modeSum n kappa r := by
  unfold modeSum
  rw [← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun m => ?_
  simp only [Equiv.neg_apply]
  have hiff : (-m) % (n : ℤ) = ((n - r : ℕ) : ℤ) % (n : ℤ) ↔ m % (n : ℤ) = (r : ℤ) % (n : ℤ) := by
    rw [← dvd_iff_emod n (-m) (n - r), ← dvd_iff_emod n m r]
    have hn : (n - r : ℕ) = (n : ℤ) - (r : ℤ) := by omega
    rw [hn]
    constructor <;> intro hd
    · have : m - (r : ℤ) = -(n : ℤ) - (-m - ((n : ℤ) - (r : ℤ))) := by ring
      rw [this]; exact dvd_sub (dvd_neg.2 dvd_rfl) hd
    · have : -m - ((n : ℤ) - (r : ℤ)) = -(n : ℤ) - (m - (r : ℤ)) := by ring
      rw [this]; exact dvd_sub (dvd_neg.2 dvd_rfl) hd
  by_cases hm : m % (n : ℤ) = (r : ℤ) % (n : ℤ)
  · rw [ite_eq_left (hiff.2 hm), ite_eq_left hm]
    push_cast
    rw [besselI_neg_idx]
    ring
  · rw [ite_eq_right (fun h => hm (hiff.1 h)), ite_eq_right hm]

private lemma modeSum_eq_tsum_stride (n s : ℕ) (hn : 0 < n) (hs_lt : s < n) (kappa : ℝ) :
    modeSum n kappa s = ∑' k : ℤ, fval kappa (k * (n : ℤ) + (s : ℤ)) := by
  unfold modeSum
  have hs_mod : (s : ℤ) % (n : ℤ) = (s : ℤ) :=
    Int.emod_eq_of_lt (Nat.cast_nonneg s) (by exact_mod_cast hs_lt)
  let g : ℤ → ℝ := fun m => if m % (n : ℤ) = (s : ℤ) % (n : ℤ) then fval kappa m else 0
  have hg_comp : ∀ k : ℤ, g (k * (n : ℤ) + (s : ℤ)) = fval kappa (k * (n : ℤ) + (s : ℤ)) := by
    intro k
    dsimp only [g]
    have hm : (k * (n : ℤ) + (s : ℤ)) % (n : ℤ) = (s : ℤ) % (n : ℤ) := by
      rw [Int.add_emod, Int.mul_emod_left, zero_add, Int.emod_emod]
    exact ite_eq_left hm
  change ∑' m : ℤ, g m = ∑' k : ℤ, fval kappa (k * (n : ℤ) + (s : ℤ))
  simp_rw [← hg_comp]
  symm
  have hinj : Function.Injective (fun k : ℤ => k * (n : ℤ) + (s : ℤ)) := by
    intro a b hab
    have hnZ : (0 : ℤ) < n := by exact_mod_cast hn
    nlinarith
  refine Function.Injective.tsum_eq hinj ?_
  intro m hm
  simp only [Function.mem_support, ne_eq, g, ite_eq_right_iff, Classical.not_imp] at hm
  refine ⟨m / (n : ℤ), ?_⟩
  dsimp only
  have hdiv := Int.mul_ediv_add_emod m (n : ℤ)
  rw [hm.1, hs_mod, mul_comm] at hdiv
  exact hdiv

private lemma tsum_int_fold {h : ℤ → ℝ} (hs : Summable h) :
    (∑' m : ℤ, h m) = h 0 + ∑' l : ℕ, (h ((l + 1 : ℕ) : ℤ) + h (-((l + 1 : ℕ) : ℤ))) := by
  rw [tsum_int_eq_zero_add_tsum_pnat hs, add_assoc]
  refine congrArg (h 0 + ·) ?_
  have hp1 : Summable (fun p : ℕ+ => h (p : ℤ)) :=
    hs.comp_injective (fun a b hab => by exact_mod_cast hab)
  have hp2 : Summable (fun p : ℕ+ => h (-(p : ℤ))) :=
    hs.comp_injective (fun a b hab => by exact_mod_cast neg_injective hab)
  rw [← hp1.tsum_add hp2, ← Equiv.pnatEquivNat.symm.tsum_eq]
  refine tsum_congr fun l => ?_
  simp [Equiv.pnatEquivNat]

theorem modeSum_sub_modeSum_zero_pos_regimeB (n : ℕ) (kappa : ℝ)
    (hk : 0 < kappa) (hn : 5 ≤ n) (hkB : kappa ≤ (n : ℝ) ^ 2 / 32)
    (r : ℕ) (hr1 : 1 ≤ r) (hr2 : r ≤ n - 1) :
    0 < modeSum n kappa r - modeSum n kappa 0 := by
  wlog hrs : r ≤ n / 2
  · rw [← modeSum_symm n r hr1 hr2 kappa]
    exact this n kappa hk hn hkB (n - r) (by omega) (by omega) (by omega)
  have hn_pos : 0 < n := by omega
  have hr_lt : r < n := by omega
  have hsumm_all : Summable (fval kappa) := fval_summable kappa
  have hinj_s : Function.Injective (fun k : ℤ => k * (n : ℤ) + (r : ℤ)) := by
    intro a b hab
    have hnZ : (0 : ℤ) < n := by exact_mod_cast hn_pos
    nlinarith
  have hinj_0 : Function.Injective (fun k : ℤ => k * (n : ℤ)) := by
    intro a b hab
    have hnZ : (0 : ℤ) < n := by exact_mod_cast hn_pos
    nlinarith
  have hsum_s : Summable (fun k : ℤ => fval kappa (k * (n : ℤ) + (r : ℤ))) :=
    hsumm_all.comp_injective hinj_s
  have hsum_0 : Summable (fun k : ℤ => fval kappa (k * (n : ℤ))) :=
    hsumm_all.comp_injective hinj_0
  rw [modeSum_eq_tsum_stride n r hn_pos hr_lt kappa,
    modeSum_eq_tsum_stride n 0 hn_pos hn_pos kappa]
  simp only [Nat.cast_zero, add_zero]
  have hfs := tsum_int_fold hsum_s
  have hf0 := tsum_int_fold hsum_0
  have hf0_zero : fval kappa (0 * (n : ℤ)) = 0 := by simp [fval]
  have hf_even : ∀ m : ℤ, fval kappa (-m) = fval kappa m := by
    intro m; unfold fval; rw [besselI_neg_idx]; push_cast; ring
  have hfold_s_summ : Summable (fun l : ℕ =>
      fval kappa (((l + 1 : ℕ) : ℤ) * (n : ℤ) + (r : ℤ)) +
        fval kappa (-((l + 1 : ℕ) : ℤ) * (n : ℤ) + (r : ℤ))) := by
    have h1 := hsum_s.comp_injective (fun a b (hab : ((a + 1 : ℕ) : ℤ) = ((b + 1 : ℕ) : ℤ)) => by omega)
    have h2 := hsum_s.comp_injective (fun a b (hab : -((a + 1 : ℕ) : ℤ) = -((b + 1 : ℕ) : ℤ)) => by omega)
    simpa [neg_mul] using h1.add h2
  have hfold_0_summ : Summable (fun l : ℕ =>
      fval kappa (((l + 1 : ℕ) : ℤ) * (n : ℤ)) +
        fval kappa (-((l + 1 : ℕ) : ℤ) * (n : ℤ))) := by
    have h1 := hsum_0.comp_injective (fun a b (hab : ((a + 1 : ℕ) : ℤ) = ((b + 1 : ℕ) : ℤ)) => by omega)
    have h2 := hsum_0.comp_injective (fun a b (hab : -((a + 1 : ℕ) : ℤ) = -((b + 1 : ℕ) : ℤ)) => by omega)
    simpa [neg_mul] using h1.add h2
  have hfs' : (∑' k : ℤ, fval kappa (k * (n : ℤ) + (r : ℤ))) =
      fval kappa (r : ℤ) + ∑' l : ℕ,
        (fval kappa (((l + 1 : ℕ) : ℤ) * (n : ℤ) + (r : ℤ)) +
          fval kappa (((l + 1 : ℕ) : ℤ) * (n : ℤ) - (r : ℤ))) := by
    rw [hfs]
    congr 1
    · simp
    · refine tsum_congr fun l => ?_
      have h1 : (-((l + 1 : ℕ) : ℤ)) * (n : ℤ) + (r : ℤ) =
          -(((l + 1 : ℕ) : ℤ) * (n : ℤ) - (r : ℤ)) := by ring
      rw [h1, hf_even]
  have hf0' : (∑' k : ℤ, fval kappa (k * (n : ℤ))) =
      ∑' l : ℕ, 2 * fval kappa (((l + 1 : ℕ) : ℤ) * (n : ℤ)) := by
    rw [hf0, hf0_zero, zero_add]
    refine tsum_congr fun l => ?_
    have h1 : (-((l + 1 : ℕ) : ℤ)) * (n : ℤ) = -(((l + 1 : ℕ) : ℤ) * (n : ℤ)) := by ring
    rw [h1, hf_even]; ring
  have hfold_s_summ' : Summable (fun l : ℕ =>
      fval kappa (((l + 1 : ℕ) : ℤ) * (n : ℤ) + (r : ℤ)) +
        fval kappa (((l + 1 : ℕ) : ℤ) * (n : ℤ) - (r : ℤ))) := by
    refine hfold_s_summ.congr fun l => ?_
    have h1 : (-((l + 1 : ℕ) : ℤ)) * (n : ℤ) + (r : ℤ) =
        -(((l + 1 : ℕ) : ℤ) * (n : ℤ) - (r : ℤ)) := by ring
    rw [h1, hf_even]
  have hfold_0_summ' : Summable (fun l : ℕ => 2 * fval kappa (((l + 1 : ℕ) : ℤ) * (n : ℤ))) := by
    refine hfold_0_summ.congr fun l => ?_
    have h1 : (-((l + 1 : ℕ) : ℤ)) * (n : ℤ) = -(((l + 1 : ℕ) : ℤ) * (n : ℤ)) := by ring
    rw [h1, hf_even]; ring
  rw [hfs', hf0', add_sub_assoc, ← hfold_s_summ'.tsum_sub hfold_0_summ']
  have htail_nn : 0 ≤ ∑' l : ℕ,
      (fval kappa (((l + 1 : ℕ) : ℤ) * (n : ℤ) + (r : ℤ)) +
        fval kappa (((l + 1 : ℕ) : ℤ) * (n : ℤ) - (r : ℤ)) -
        2 * fval kappa (((l + 1 : ℕ) : ℤ) * (n : ℤ))) := by
    refine tsum_nonneg fun l => ?_
    refine second_diff_symm_nonneg (fval kappa) (((l + 1 : ℕ) : ℤ) * (n : ℤ)) r hr1 fun y hy => ?_
    have hNn : (n : ℤ) ≤ ((l + 1 : ℕ) : ℤ) * (n : ℤ) :=
      le_mul_of_one_le_left (Nat.cast_nonneg n) (by exact_mod_cast Nat.succ_pos l)
    have hy4 : 4 ≤ y := by omega
    have hyn : (n : ℤ) ≤ 2 * (y - 1) := by omega
    have hynR : (n : ℝ) ≤ 2 * ((y : ℝ) - 1) := by exact_mod_cast hyn
    have hk_y : kappa ≤ (y : ℝ) ^ 2 / 8 := by
      have hy_ge1 : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast (by omega : 1 ≤ y)
      nlinarith [sq_nonneg ((y : ℝ) - 1)]
    exact D2_fval_nonneg kappa hk y hy4 hk_y
  have hlead_pos : 0 < fval kappa (r : ℤ) := by
    unfold fval
    have hrR : (0 : ℝ) < r := by exact_mod_cast hr1
    exact mul_pos (sq_pos_of_pos hrR) (besselI_pos _ hk)
  linarith

private lemma cos_le_quartic (x : ℝ) (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have hd : ∀ t ∈ Set.Icc (0 : ℝ) x, HasDerivAt (fun u => 1 - u ^ 2 / 2 + u ^ 4 / 24 - Real.cos u)
      (t ^ 3 / 6 - t + Real.sin t) t := fun t _ => by
    have h1 := ((hasDerivAt_pow 2 t).div_const (2 : ℝ))
    have h2 := ((hasDerivAt_pow 4 t).div_const (24 : ℝ))
    have h3 := Real.hasDerivAt_cos t
    have h0 := (((hasDerivAt_const t (1 : ℝ)).sub h1).add h2).sub h3
    refine h0.congr_deriv ?_
    ring
  have hmono : MonotoneOn (fun u => 1 - u ^ 2 / 2 + u ^ 4 / 24 - Real.cos u) (Set.Icc 0 x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
    · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hd t (interior_subset ht)).deriv]
      rw [interior_Icc] at ht
      linarith [Real.sin_gt_sub_cube ht.1]
  have hle := hmono ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx
  simp only [Real.cos_zero] at hle
  linarith

theorem hA_of_gt_regimeB (n : ℕ) (kappa : ℝ) (hn : 5 ≤ n) (hk : (n : ℝ) ^ 2 / 32 < kappa) :
    Real.cos (2 * Real.pi / n) < kappa * Real.sin (2 * Real.pi / n) ^ 2 := by
  set x := 2 * π / n
  have hnR : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hpi3 : (3 : ℝ) < π := Real.pi_gt_three
  have hpi_ub : π < 3.15 := Real.pi_lt_d2
  have hx_pos : 0 < x := div_pos Real.two_pi_pos hnpos
  have hx_lt : x < 1.26 := by
    dsimp only [x]; rw [div_lt_iff₀ hnpos]; nlinarith
  have hsin_lb : x * (1 - x ^ 2 / 6) < Real.sin x := by
    have := Real.sin_gt_sub_cube hx_pos
    linarith
  have h1x_pos : 0 < 1 - x ^ 2 / 6 := by nlinarith
  have hsin_sq : x ^ 2 * (1 - x ^ 2 / 6) ^ 2 < Real.sin x ^ 2 := by
    have hpos_lhs : 0 < x * (1 - x ^ 2 / 6) := mul_pos hx_pos h1x_pos
    have heq : x ^ 2 * (1 - x ^ 2 / 6) ^ 2 = (x * (1 - x ^ 2 / 6)) ^ 2 := by ring
    rw [heq]; nlinarith
  have hcos_ub : Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := cos_le_quartic x hx_pos.le
  have hpoly : 1 - x ^ 2 / 2 + x ^ 4 / 24 ≤ (1 - x ^ 2 / 6) ^ 2 := by
    have : (1 - x ^ 2 / 6) ^ 2 - (1 - x ^ 2 / 2 + x ^ 4 / 24) = x ^ 2 * (12 - x ^ 2) / 72 := by ring
    nlinarith [mul_pos (sq_pos_of_pos hx_pos) (by nlinarith : 0 < 12 - x ^ 2)]
  have hcos_lt_sin : x ^ 2 * Real.cos x < Real.sin x ^ 2 := by
    have h1 : x ^ 2 * Real.cos x ≤ x ^ 2 * (1 - x ^ 2 / 6) ^ 2 :=
      mul_le_mul_of_nonneg_left (hcos_ub.trans hpoly) (sq_nonneg x)
    linarith
  have hkappa_pos : 0 < kappa := lt_trans (by positivity) hk
  have hk_x : 1 < kappa * x ^ 2 := by
    have hx_sq : (36 : ℝ) / (n : ℝ) ^ 2 < x ^ 2 := by
      dsimp only [x]
      have h6_pos : (0 : ℝ) < 6 / (n : ℝ) := div_pos (by norm_num) hnpos
      have h6_lt : (6 : ℝ) / n < 2 * π / n := div_lt_div_of_pos_right (by linarith) hnpos
      have hsq : (6 / (n : ℝ)) ^ 2 < (2 * π / n) ^ 2 := by nlinarith
      have heq : (36 : ℝ) / (n : ℝ) ^ 2 = (6 / (n : ℝ)) ^ 2 := by ring
      linarith
    have h32_lt : (32 : ℝ) / (n : ℝ) ^ 2 < (36 : ℝ) / (n : ℝ) ^ 2 :=
      div_lt_div_of_pos_right (by norm_num) (pow_pos hnpos 2)
    have h32_x : (32 : ℝ) / (n : ℝ) ^ 2 < x ^ 2 := h32_lt.trans hx_sq
    have h1 : 1 < kappa * ((32 : ℝ) / (n : ℝ) ^ 2) := by
      have : (n : ℝ) ^ 2 / 32 * ((32 : ℝ) / (n : ℝ) ^ 2) = 1 := by field_simp [hnpos.ne']
      nlinarith [div_pos (by norm_num : (0 : ℝ) < 32) (pow_pos hnpos 2)]
    exact lt_trans h1 (mul_lt_mul_of_pos_left h32_x hkappa_pos)
  rcases le_or_gt (Real.cos x) 0 with hc | hc
  · have hsin_pos : 0 < Real.sin x ^ 2 := by nlinarith [sq_pos_of_pos (mul_pos hx_pos h1x_pos)]
    linarith [mul_pos hkappa_pos hsin_pos]
  · calc Real.cos x < (kappa * x ^ 2) * Real.cos x := by nlinarith
      _ = kappa * (x ^ 2 * Real.cos x) := by ring
      _ < kappa * Real.sin x ^ 2 := mul_lt_mul_of_pos_left hcos_lt_sin hkappa_pos

end RegimeB

/-- Unconditional positivity of `modeSum n kappa r - modeSum n kappa 0` for all `kappa > 0`,
`n ≥ 2`, and `1 ≤ r ≤ n - 1`. -/
theorem modeSum_sub_modeSum_zero_pos_all (n : ℕ) (kappa : ℝ) (h1 : 0 < kappa) (h2 : 2 ≤ n)
    (r : ℕ) (hr1 : 1 ≤ r) (hr2 : r ≤ n - 1) :
    0 < modeSum n kappa r - modeSum n kappa 0 := by
  by_cases hn4 : n ≤ 4
  · exact modeSum_sub_modeSum_zero_pos_of_le_four n kappa h1 h2 hn4 r hr1 hr2
  · have hn5 : 5 ≤ n := by omega
    by_cases hkB : kappa ≤ (n : ℝ) ^ 2 / 32
    · exact modeSum_sub_modeSum_zero_pos_regimeB n kappa h1 hn5 hkB r hr1 hr2
    · exact modeSum_sub_modeSum_zero_pos n kappa h1 h2
        (hA_of_gt_regimeB n kappa hn5 (lt_of_not_ge hkB)) r hr1 hr2

end Minilab.Conjectures.VonMisesCircle

#print axioms Minilab.Conjectures.VonMisesCircle.modeSum_sub_modeSum_zero_pos_all
#print axioms Minilab.Conjectures.VonMisesCircle.modeSum_sub_modeSum_zero_pos_of_le_four
#print axioms Minilab.Conjectures.VonMisesCircle.modeSum_sub_modeSum_zero_pos
