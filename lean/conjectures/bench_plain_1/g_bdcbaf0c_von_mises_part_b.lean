import Mathlib

/-!
Part (b) of the von Mises circle conjecture (bead minilab-55285a), in the regime
`cos (2π/n) < κ sin² (2π/n)`.

`besselI` and `modeSum` are copied verbatim from `g_bdcbaf0c_von_mises_circle.lean`.

Proof outline. Let `k t = exp (κ cos t)` and `g = -k''`.
1. Integration by parts (twice) shows that the `m`-th Fourier coefficient of `g` on `[0, 2π]`
   is `m² · ĉ_m`, where `Re ĉ_m = besselI m κ`.
2. Integrating by parts four times bounds the coefficients by `C / m²`, so they are summable,
   and the Fourier series of `g` converges to `g` at every point.
3. Summing over the `n`-th roots of unity gives
   `modeSum n κ r = (1/n) Σ_{j<n} g(2πj/n) cos (2πrj/n)`.
4. `k'' > 0` on `[2π/n, 2π - 2π/n]` under the hypothesis, so the difference is positive.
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

end Minilab.Conjectures.VonMisesCircle

#print axioms Minilab.Conjectures.VonMisesCircle.modeSum_sub_modeSum_zero_pos_of_le_four
#print axioms Minilab.Conjectures.VonMisesCircle.modeSum_sub_modeSum_zero_pos
