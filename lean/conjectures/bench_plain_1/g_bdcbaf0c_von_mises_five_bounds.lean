import conjectures.bench_plain_1.g_bdcbaf0c_von_mises_rearrange

/-! Analytic building blocks for the five-label window inequality (W₅) of doc-7jg Theorem 4. -/
noncomputable section
open Real Set
namespace Minilab.Conjectures.VonMisesCircle.Separation
open Variation

private theorem secant {f d : ℝ → ℝ} (hd : ∀ t, HasDerivAt f (d t) t)
    {a b : ℝ} (h : a < b) : ∃ t ∈ Ioo a b, f b - f a = d t * (b - a) := by
  have hf : Differentiable ℝ f := fun t => (hd t).differentiableAt
  obtain ⟨t, ht, he⟩ := exists_deriv_eq_slope f h hf.continuous.continuousOn hf.differentiableOn
  rw [(hd t).deriv] at he
  exact ⟨t, ht, ((eq_div_iff (sub_ne_zero.mpr h.ne')).mp he).symm⟩

private theorem nonneg_of_deriv_nonneg {f d : ℝ → ℝ} (hd : ∀ t, HasDerivAt f (d t) t)
    (h0 : 0 ≤ f 0) (hn : ∀ t, 0 ≤ t → 0 ≤ d t) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  rcases hx.eq_or_lt with rfl | h
  · exact h0
  obtain ⟨t, ht, e⟩ := secant hd h
  have := mul_nonneg (hn t ht.1.le) (sub_nonneg.mpr h.le)
  linarith

private theorem nonneg_of_second_deriv_nonneg {f d1 d2 : ℝ → ℝ}
    (h1 : ∀ t, HasDerivAt f (d1 t) t) (h2 : ∀ t, HasDerivAt d1 (d2 t) t)
    (hf0 : f 0 = 0) (hd0 : d1 0 = 0) (hnn : ∀ t, 0 ≤ d2 t) (x : ℝ) : 0 ≤ f x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · obtain ⟨t, ht, e⟩ := secant h1 hx
    obtain ⟨u, hu, e'⟩ := secant h2 ht.2
    have hdu : d1 t ≤ 0 := by
      have := mul_nonneg (hnn u) (sub_nonneg.mpr ht.2.le)
      linarith
    have := mul_nonpos_of_nonpos_of_nonneg hdu (sub_nonneg.mpr hx.le)
    linarith
  · exact hf0.ge
  · obtain ⟨t, ht, e⟩ := secant h1 hx
    obtain ⟨u, _, e'⟩ := secant h2 ht.1
    have hdu : 0 ≤ d1 t := by
      have := mul_nonneg (hnn u) (sub_nonneg.mpr ht.1.le)
      linarith
    have := mul_nonneg hdu (sub_nonneg.mpr hx.le)
    linarith

/-! ### Elementary Taylor bounds for exp, sin, and cos -/

theorem exp_ge_poly3 (x : ℝ) : 1 + x + x ^ 2 / 2 + x ^ 3 / 6 ≤ exp x := by
  have h := nonneg_of_second_deriv_nonneg
    (f := fun t => exp t - (1 + t + t ^ 2 / 2 + t ^ 3 / 6))
    (d1 := fun t => exp t - (1 + t + t ^ 2 / 2))
    (d2 := fun t => exp t - (1 + t))
    (fun t => by
      convert (hasDerivAt_exp t).sub
        (((((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id' t)).add
          (((hasDerivAt_id' t).pow 2).div_const 2)).add
          (((hasDerivAt_id' t).pow 3).div_const 6))) using 1
      norm_num; ring)
    (fun t => by
      convert (hasDerivAt_exp t).sub
        (((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id' t)).add
          (((hasDerivAt_id' t).pow 2).div_const 2)) using 1
      norm_num)
    (by simp) (by simp) (fun t => by linarith [add_one_le_exp t]) x
  linarith

theorem exp_ge_poly5 (x : ℝ) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 ≤ exp x := by
  have h := nonneg_of_second_deriv_nonneg
    (f := fun t => exp t - (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120))
    (d1 := fun t => exp t - (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24))
    (d2 := fun t => exp t - (1 + t + t ^ 2 / 2 + t ^ 3 / 6))
    (fun t => by
      convert (hasDerivAt_exp t).sub
        ((((((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id' t)).add
          (((hasDerivAt_id' t).pow 2).div_const 2)).add
          (((hasDerivAt_id' t).pow 3).div_const 6)).add
          (((hasDerivAt_id' t).pow 4).div_const 24)).add
          (((hasDerivAt_id' t).pow 5).div_const 120)) using 1
      norm_num; ring)
    (fun t => by
      convert (hasDerivAt_exp t).sub
        (((((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id' t)).add
          (((hasDerivAt_id' t).pow 2).div_const 2)).add
          (((hasDerivAt_id' t).pow 3).div_const 6)).add
          (((hasDerivAt_id' t).pow 4).div_const 24)) using 1
      norm_num; ring)
    (by simp) (by simp) (fun t => by linarith [exp_ge_poly3 t]) x
  linarith

theorem exp_le_inv_poly5 {x : ℝ}
    (hp : 0 < 1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120) :
    exp x ≤ (1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120)⁻¹ := by
  have h := exp_ge_poly5 (-x)
  have he : 1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120 ≤ exp (-x) := by
    linarith [show 1 + (-x) + (-x) ^ 2 / 2 + (-x) ^ 3 / 6 + (-x) ^ 4 / 24 + (-x) ^ 5 / 120 =
      1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120 by ring]
  rw [← inv_inv (exp x), ← exp_neg]
  exact inv_anti₀ hp he

theorem sin_le_self {x : ℝ} (hx : 0 ≤ x) : sin x ≤ x := by
  have h := nonneg_of_deriv_nonneg (f := fun t => t - sin t) (d := fun t => 1 - cos t)
    (fun t => (hasDerivAt_id' t).sub (hasDerivAt_sin t))
    (by simp) (fun t _ => sub_nonneg.mpr (cos_le_one t)) hx
  linarith

theorem cos_ge_poly2 {x : ℝ} (hx : 0 ≤ x) : 1 - x ^ 2 / 2 ≤ cos x := by
  have h := nonneg_of_deriv_nonneg (f := fun t => cos t - (1 - t ^ 2 / 2))
    (d := fun t => t - sin t)
    (fun t => by
      convert (hasDerivAt_cos t).sub
        ((hasDerivAt_const t (1 : ℝ)).sub (((hasDerivAt_id' t).pow 2).div_const 2)) using 1
      norm_num; ring)
    (by simp) (fun t ht => sub_nonneg.mpr (sin_le_self ht)) hx
  linarith

theorem sin_ge_poly3 {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 6 ≤ sin x := by
  have h := nonneg_of_deriv_nonneg (f := fun t => sin t - (t - t ^ 3 / 6))
    (d := fun t => cos t - (1 - t ^ 2 / 2))
    (fun t => by
      convert (hasDerivAt_sin t).sub
        ((hasDerivAt_id' t).sub (((hasDerivAt_id' t).pow 3).div_const 6)) using 1
      norm_num; ring)
    (by simp) (fun t ht => sub_nonneg.mpr (cos_ge_poly2 ht)) hx
  linarith

theorem cos_le_poly4 {x : ℝ} (hx : 0 ≤ x) : cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have h := nonneg_of_deriv_nonneg (f := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24) - cos t)
    (d := fun t => sin t - (t - t ^ 3 / 6))
    (fun t => by
      convert (((hasDerivAt_const t (1 : ℝ)).sub (((hasDerivAt_id' t).pow 2).div_const 2)).add
        (((hasDerivAt_id' t).pow 4).div_const 24)).sub (hasDerivAt_cos t) using 1
      norm_num; ring)
    (by simp) (fun t ht => sub_nonneg.mpr (sin_ge_poly3 ht)) hx
  linarith

theorem sin_le_poly5 {x : ℝ} (hx : 0 ≤ x) : sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have h := nonneg_of_deriv_nonneg (f := fun t => (t - t ^ 3 / 6 + t ^ 5 / 120) - sin t)
    (d := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24) - cos t)
    (fun t => by
      convert (((hasDerivAt_id' t).sub (((hasDerivAt_id' t).pow 3).div_const 6)).add
        (((hasDerivAt_id' t).pow 5).div_const 120)).sub (hasDerivAt_sin t) using 1
      norm_num; ring)
    (by simp) (fun t ht => sub_nonneg.mpr (cos_le_poly4 ht)) hx
  linarith

theorem cos_ge_poly6 {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ cos x := by
  have h := nonneg_of_deriv_nonneg
    (f := fun t => cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720))
    (d := fun t => (t - t ^ 3 / 6 + t ^ 5 / 120) - sin t)
    (fun t => by
      convert (hasDerivAt_cos t).sub
        ((((hasDerivAt_const t (1 : ℝ)).sub (((hasDerivAt_id' t).pow 2).div_const 2)).add
          (((hasDerivAt_id' t).pow 4).div_const 24)).sub
          (((hasDerivAt_id' t).pow 6).div_const 720)) using 1
      norm_num; ring)
    (by simp) (fun t ht => sub_nonneg.mpr (sin_le_poly5 ht)) hx
  linarith

theorem sin_ge_poly7 {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 ≤ sin x := by
  have h := nonneg_of_deriv_nonneg
    (f := fun t => sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040))
    (d := fun t => cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720))
    (fun t => by
      convert (hasDerivAt_sin t).sub
        ((((hasDerivAt_id' t).sub (((hasDerivAt_id' t).pow 3).div_const 6)).add
          (((hasDerivAt_id' t).pow 5).div_const 120)).sub
          (((hasDerivAt_id' t).pow 7).div_const 5040)) using 1
      norm_num; ring)
    (by simp) (fun t ht => sub_nonneg.mpr (cos_ge_poly6 ht)) hx
  linarith

theorem cos_le_poly8 {x : ℝ} (hx : 0 ≤ x) :
    cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 := by
  have h := nonneg_of_deriv_nonneg
    (f := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320) - cos t)
    (d := fun t => sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040))
    (fun t => by
      convert (((((hasDerivAt_const t (1 : ℝ)).sub (((hasDerivAt_id' t).pow 2).div_const 2)).add
        (((hasDerivAt_id' t).pow 4).div_const 24)).sub
        (((hasDerivAt_id' t).pow 6).div_const 720)).add
        (((hasDerivAt_id' t).pow 8).div_const 40320)).sub (hasDerivAt_cos t) using 1
      norm_num; ring)
    (by simp) (fun t ht => sub_nonneg.mpr (sin_ge_poly7 ht)) hx
  linarith

theorem sin_le_poly9 {x : ℝ} (hx : 0 ≤ x) :
    sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 := by
  have h := nonneg_of_deriv_nonneg
    (f := fun t => (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880) - sin t)
    (d := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320) - cos t)
    (fun t => by
      convert (((((hasDerivAt_id' t).sub (((hasDerivAt_id' t).pow 3).div_const 6)).add
        (((hasDerivAt_id' t).pow 5).div_const 120)).sub
        (((hasDerivAt_id' t).pow 7).div_const 5040)).add
        (((hasDerivAt_id' t).pow 9).div_const 362880)).sub (hasDerivAt_sin t) using 1
      norm_num; ring)
    (by simp) (fun t ht => sub_nonneg.mpr (cos_le_poly8 ht)) hx
  linarith

/-! ### Monotonicity of sinc and repulsion / s -/

private theorem sin_ge_mul_cos {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ π) : x * cos x ≤ sin x := by
  rcases hx.eq_or_lt with rfl | h
  · simp
  have hd (t : ℝ) : HasDerivAt (fun u => sin u - u * cos u) (t * sin t) t := by
    convert (hasDerivAt_sin t).sub ((hasDerivAt_id' t).mul (hasDerivAt_cos t)) using 1
    ring
  obtain ⟨t, ht, e⟩ := secant hd h
  have hs := sin_nonneg_of_nonneg_of_le_pi ht.1.le (ht.2.le.trans hu)
  have hnn := mul_nonneg (mul_nonneg ht.1.le hs) (sub_nonneg.mpr h.le)
  simp only [sin_zero, zero_mul, sub_zero] at e
  linarith

theorem sinc_anti {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ π) :
    sin b / b ≤ sin a / a := by
  rcases hab.eq_or_lt with rfl | h
  · exact le_rfl
  have hd (t : ℝ) (ht : t ≠ 0) : HasDerivAt (fun u => sin u / u) ((t * cos t - sin t) / t ^ 2) t := by
    convert (hasDerivAt_sin t).fun_div (hasDerivAt_id' t) ht using 1
    ring
  have hf : ContinuousOn (fun u => sin u / u) (Icc a b) :=
    continuousOn_sin.div continuousOn_id fun u hu => (ha.trans_le hu.1).ne'
  have hdiff : DifferentiableOn ℝ (fun u => sin u / u) (Ioo a b) := fun u hu =>
    (hd u (ha.trans hu.1).ne').differentiableAt.differentiableWithinAt
  obtain ⟨t, ht, he⟩ := exists_deriv_eq_slope (fun u => sin u / u) h hf hdiff
  rw [(hd t (ha.trans ht.1).ne').deriv] at he
  have hle : (t * cos t - sin t) / t ^ 2 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (sin_ge_mul_cos (ha.trans ht.1).le (ht.2.le.trans hb))) (sq_nonneg t)
  have hsub := ((eq_div_iff (sub_ne_zero.mpr h.ne')).mp he).symm
  have := mul_nonpos_of_nonpos_of_nonneg hle (sub_nonneg.mpr h.le)
  linarith

theorem repulsion_div_anti {k a b : ℝ} (hk : 0 < k) (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ π) :
    repulsion k b / b ≤ repulsion k a / a := by
  have eq (x : ℝ) : repulsion k x / x = k * (sin x / x) * exp (k * cos x) := by
    rw [repulsion_eq]; ring
  rw [eq, eq]
  have hs := sinc_anti ha hab hb
  have hc := cos_le_cos_of_nonneg_of_le_pi ha.le hb hab
  have he : exp (k * cos b) ≤ exp (k * cos a) := exp_le_exp.mpr (mul_le_mul_of_nonneg_left hc hk.le)
  have hsb : 0 ≤ sin b / b := div_nonneg (sin_nonneg_of_nonneg_of_le_pi (ha.le.trans hab) hb) (ha.trans_le hab).le
  exact mul_le_mul (mul_le_mul_of_nonneg_left hs hk.le) he (exp_pos _).le
    (mul_nonneg hk.le (hsb.trans hs))

/-! ### Sharp Padé bound on x / sin x and universal inflection ratio lower bound -/

theorem sine_pade {x : ℝ} (hx : 0 < x) (hu : x < π / 2) :
    x ≤ sin x * (11 + cos x) / (7 + 5 * cos x) := by
  have hden (t : ℝ) (hc : 0 ≤ cos t) : 0 < 7 + 5 * cos t := by linarith
  let f := fun t => sin t * (11 + cos t) / (7 + 5 * cos t) - t
  have hd (t : ℝ) (hn : 7 + 5 * cos t ≠ 0) :
      HasDerivAt f ((cos t - 1) ^ 2 * (5 * cos t - 1) / (7 + 5 * cos t) ^ 2) t := by
    have h1 : HasDerivAt (fun u => sin u * (11 + cos u))
        (cos t * (11 + cos t) + sin t * (-sin t)) t :=
      (hasDerivAt_sin t).fun_mul ((hasDerivAt_cos t).const_add 11)
    have h2 : HasDerivAt (fun u => 7 + 5 * cos u) (5 * (-sin t)) t :=
      ((hasDerivAt_cos t).const_mul 5).const_add 7
    convert (h1.fun_div h2 hn).fun_sub (hasDerivAt_id' t) using 1
    have hn2 : (7 + 5 * cos t) ^ 2 ≠ 0 := pow_ne_zero 2 hn
    rw [div_sub_one hn2]
    congr 1
    nlinarith only [Real.sin_sq t]
  have hf_cont : ContinuousOn f (Icc 0 (π / 2)) := by
    refine ContinuousOn.sub ?_ continuousOn_id
    refine (continuousOn_sin.mul (continuousOn_const.add continuousOn_cos)).div
      (continuousOn_const.add (continuousOn_const.mul continuousOn_cos)) ?_
    intro t ht
    exact (hden t (cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, pi_pos], ht.2⟩)).ne'
  have hf_diff : DifferentiableOn ℝ f (Ioo 0 (π / 2)) := fun t ht =>
    (hd t (hden t (cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, pi_pos], ht.2.le⟩)).ne').differentiableAt.differentiableWithinAt
  suffices 0 ≤ f x by
    unfold f at this; linarith
  by_cases h : 1 / 5 ≤ cos x
  · obtain ⟨t, ht, he⟩ := exists_deriv_eq_slope f hx
      (hf_cont.mono (Icc_subset_Icc_right hu.le))
      (hf_diff.mono (Ioo_subset_Ioo_right hu.le))
    have hct : 0 ≤ cos t := cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, pi_pos], (ht.2.trans hu).le⟩
    rw [(hd t (hden t hct).ne').deriv] at he
    have hc := cos_lt_cos_of_nonneg_of_le_pi ht.1.le (by linarith [hu, pi_pos]) ht.2
    have h0 : f 0 = 0 := by simp [f]
    have hder : 0 ≤ (cos t - 1) ^ 2 * (5 * cos t - 1) / (7 + 5 * cos t) ^ 2 :=
      div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (sq_nonneg _)
    have hsub := ((eq_div_iff (sub_ne_zero.mpr hx.ne')).mp he).symm
    have := mul_nonneg hder (sub_nonneg.mpr hx.le)
    linarith
  · obtain ⟨t, ht, he⟩ := exists_deriv_eq_slope f hu
      (hf_cont.mono (Icc_subset_Icc_left hx.le))
      (hf_diff.mono (Ioo_subset_Ioo_left hx.le))
    have hct : 0 ≤ cos t := cos_nonneg_of_mem_Icc ⟨by linarith [hx, ht.1, pi_pos], ht.2.le⟩
    rw [(hd t (hden t hct).ne').deriv] at he
    have hc := cos_lt_cos_of_nonneg_of_le_pi hx.le (by linarith [ht.2, pi_pos]) ht.1
    have hder : (cos t - 1) ^ 2 * (5 * cos t - 1) / (7 + 5 * cos t) ^ 2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith))
        (sq_nonneg _)
    have hpi : 0 ≤ f (π / 2) := by
      simp only [f, sin_pi_div_two, cos_pi_div_two]
      linarith [pi_lt_d4]
    have hsub := ((eq_div_iff (sub_ne_zero.mpr hu.ne')).mp he).symm
    have := mul_nonpos_of_nonpos_of_nonneg hder (sub_nonneg.mpr hu.le)
    linarith

/-- Universal lower bound on `ψ(s) / (κ e^κ s)` up to the inflection point `t`. -/
theorem inflection_ratio_lb {k t s : ℝ} (hk : 0 < k) (ht : t ∈ Ioo 0 (π / 2))
    (he : k * sin t ^ 2 = cos t) (hs : 0 < s) (hst : s ≤ t) :
    (5918 / 10000 : ℝ) * (k * exp k) * s < repulsion k s := by
  have hanti := repulsion_div_anti hk hs hst (by linarith [ht.2, pi_pos])
  suffices h : (5918 / 10000 : ℝ) * (k * exp k) < repulsion k t / t by
    have h1 := h.trans_le hanti
    exact (lt_div_iff₀ hs).mp h1
  have ct : 0 < cos t := cos_pos_of_mem_Ioo ⟨by linarith [ht.1, pi_pos], ht.2⟩
  have st : 0 < sin t := sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, pi_pos])
  have hc1 : cos t < 1 := by
    have := cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [ht.2, pi_pos]) ht.1
    simpa using this
  let w := cos t / (1 + cos t)
  have hw0 : 0 < w := div_pos ct (by linarith)
  have hw2 : w < 1 / 2 := by
    unfold w; rw [div_lt_iff₀ (by linarith)]; linarith
  have hu : k * (1 - cos t) = w := by
    have h1 : k * (1 - cos t) * (1 + cos t) = cos t := by
      rw [show k * (1 - cos t) * (1 + cos t) = k * (1 - cos t ^ 2) by ring, ← Real.sin_sq]; exact he
    unfold w; exact (eq_div_iff (by linarith : 1 + cos t ≠ 0)).mpr h1
  have hpad := sine_pade ht.1 ht.2
  have hrat : (7 + 5 * cos t) / (11 + cos t) = (7 - 2 * w) / (11 - 10 * w) := by
    have h11 : 11 - 10 * w ≠ 0 := by linarith
    have hc1p : 1 + cos t ≠ 0 := by linarith
    have h11c : 11 + cos t ≠ 0 := by linarith
    rw [div_eq_div_iff h11c h11]
    unfold w
    field_simp [hc1p]
    ring
  have hsinc : (7 - 2 * w) / (11 - 10 * w) ≤ sin t / t := by
    rw [← hrat, div_le_div_iff₀ (by linarith) ht.1]
    have := (le_div_iff₀ (by linarith : 0 < 7 + 5 * cos t)).mp hpad
    linarith
  have hexp : 1 - w + w ^ 2 / 2 - w ^ 3 / 6 + w ^ 4 / 24 - w ^ 5 / 120 ≤ exp (-w) := by
    have := exp_ge_poly5 (-w)
    linarith [show 1 + (-w) + (-w) ^ 2 / 2 + (-w) ^ 3 / 6 + (-w) ^ 4 / 24 + (-w) ^ 5 / 120 =
      1 - w + w ^ 2 / 2 - w ^ 3 / 6 + w ^ 4 / 24 - w ^ 5 / 120 by ring]
  have hpoly : (5918 / 10000 : ℝ) * (11 - 10 * w) <
      (7 - 2 * w) * (1 - w + w ^ 2 / 2 - w ^ 3 / 6 + w ^ 4 / 24 - w ^ 5 / 120) := by
    have hw4 : 0 ≤ w ^ 4 := by positivity
    have h5 : w ^ 5 ≤ w ^ 4 / 2 := by
      have : w ^ 5 = w ^ 4 * w := by ring
      rw [this]; nlinarith
    have h6 : 0 ≤ w ^ 6 := by positivity
    nlinarith [sq_nonneg (w ^ 2 - (260 / 133 : ℝ) * w + 53 / 100),
      sq_nonneg (w - 347 / 1000)]
  have hprod : (5918 / 10000 : ℝ) < (sin t / t) * exp (-w) := by
    have h1 : (5918 / 10000 : ℝ) <
        ((7 - 2 * w) / (11 - 10 * w)) * (1 - w + w ^ 2 / 2 - w ^ 3 / 6 + w ^ 4 / 24 - w ^ 5 / 120) := by
      rw [← mul_div_right_comm, lt_div_iff₀ (by linarith)]
      linarith
    have hpos : 0 < (7 - 2 * w) / (11 - 10 * w) := div_pos (by linarith) (by linarith)
    exact h1.trans_le (mul_le_mul hsinc hexp
      (by nlinarith [sq_nonneg (w - 1 / 2), pow_nonneg hw0.le 3]) (hpos.le.trans hsinc))
  calc
    (5918 / 10000 : ℝ) * (k * exp k)
      < ((sin t / t) * exp (-w)) * (k * exp k) := mul_lt_mul_of_pos_right hprod (by positivity)
    _ = repulsion k t / t := by
      rw [repulsion_eq, ← hu]
      have : exp (- (k * (1 - cos t))) * exp k = exp (k * cos t) := by
        rw [← exp_add]; congr 1; ring
      calc
        sin t / t * exp (-(k * (1 - cos t))) * (k * exp k)
          = k * sin t * (exp (-(k * (1 - cos t))) * exp k) / t := by ring
        _ = k * sin t * exp (k * cos t) / t := by rw [this]

/-! ### Inflection localization helpers -/

theorem t0_lt_of_bracket_pos {k t r : ℝ} (hk : 0 < k) (ht : t ∈ Ioo 0 (π / 2))
    (he : k * sin t ^ 2 = cos t) (hr : r ∈ Ioo 0 (π / 2)) (hb : cos r < k * sin r ^ 2) :
    t < r := by
  by_contra! h
  have ct : 0 < cos t := cos_pos_of_mem_Ioo ⟨by linarith [ht.1, pi_pos], ht.2⟩
  have cr : 0 < cos r := cos_pos_of_mem_Ioo ⟨by linarith [hr.1, pi_pos], hr.2⟩
  have hcos := cos_le_cos_of_nonneg_of_le_pi hr.1.le (by linarith [ht.2, pi_pos]) h
  rw [Real.sin_sq] at he hb
  nlinarith [mul_nonneg hk.le (show 0 ≤ cos r ^ 2 - cos t ^ 2 by nlinarith)]

theorem lt_t0_of_bracket_neg {k t r : ℝ} (hk : 0 < k) (ht : t ∈ Ioo 0 (π / 2))
    (he : k * sin t ^ 2 = cos t) (hr : r ∈ Ioo 0 (π / 2)) (hb : k * sin r ^ 2 < cos r) :
    r < t := by
  by_contra! h
  have ct : 0 < cos t := cos_pos_of_mem_Ioo ⟨by linarith [ht.1, pi_pos], ht.2⟩
  have cr : 0 < cos r := cos_pos_of_mem_Ioo ⟨by linarith [hr.1, pi_pos], hr.2⟩
  have hcos := cos_le_cos_of_nonneg_of_le_pi ht.1.le (by linarith [hr.2, pi_pos]) h
  rw [Real.sin_sq] at he hb
  nlinarith [mul_nonneg hk.le (show 0 ≤ cos t ^ 2 - cos r ^ 2 by nlinarith)]

/-- Via the exact algebraic values at `2π/5`: `κ ≥ 69/200` forces `t₀ < 2π/5`. -/
theorem t0_lt_two_pi_div_five {k t : ℝ} (hk : 69 / 200 ≤ k) (ht : t ∈ Ioo 0 (π / 2))
    (he : k * sin t ^ 2 = cos t) : t < 2 * π / 5 := by
  have hcos : cos (2 * π / 5) = (√5 - 1) / 4 := by
    have h1 : 2 * π / 5 = 2 * (π / 5) := by ring
    rw [h1, cos_two_mul, cos_pi_div_five]
    have hsq : (√5) ^ 2 = 5 := sq_sqrt (by norm_num)
    nlinarith
  have hsin : sin (2 * π / 5) ^ 2 = (5 + √5) / 8 := by
    rw [Real.sin_sq, hcos]
    have hsq : (√5) ^ 2 = 5 := sq_sqrt (by norm_num)
    nlinarith
  have hsq : (√5) ^ 2 = 5 := sq_sqrt (by norm_num)
  have hsqrt : (0 : ℝ) < √5 := sqrt_pos.mpr (by norm_num)
  have hb : cos (2 * π / 5) < k * sin (2 * π / 5) ^ 2 := by
    rw [hcos, hsin]
    have h1 : (√5 - 1) / 4 < (69 / 200 : ℝ) * ((5 + √5) / 8) := by
      have h2 : 200 * √5 < 448 := by nlinarith
      nlinarith
    have hpos : (0 : ℝ) < (5 + √5) / 8 := by linarith
    exact h1.trans_le (mul_le_mul_of_nonneg_right hk hpos.le)
  exact t0_lt_of_bracket_pos (by linarith) ht he ⟨by positivity, by linarith [pi_pos]⟩ hb

/-- For `κ ≥ 1`, the inflection point satisfies `t₀ < 1 / √κ`. -/
theorem t0_lt_inv_sqrt {k t : ℝ} (hk : 1 ≤ k) (ht : t ∈ Ioo 0 (π / 2))
    (he : k * sin t ^ 2 = cos t) : t < 1 / √k := by
  have hkpos : 0 < k := by linarith
  have hsq : 0 < √k := sqrt_pos.mpr hkpos
  let z := 1 / √k
  have hz0 : 0 < z := div_pos one_pos hsq
  have hz1 : z ≤ 1 := by
    unfold z; rw [div_le_one hsq]; exact one_le_sqrt.mpr hk
  have hzpi : z < π / 2 := by linarith [pi_gt_d2]
  have hsin := sin_ge_poly3 hz0.le
  have hcos := cos_le_poly4 hz0.le
  have hzsq : k * z ^ 2 = 1 := by
    unfold z; rw [div_pow, one_pow, sq_sqrt hkpos.le]; field_simp [hkpos.ne']
  have hb : cos z < k * sin z ^ 2 := by
    have h1 : 0 ≤ z - z ^ 3 / 6 := by nlinarith [sq_nonneg z]
    have h2 : (z - z ^ 3 / 6) ^ 2 ≤ sin z ^ 2 :=
      pow_le_pow_left₀ h1 hsin 2
    have h3 : z ^ 2 * cos z < sin z ^ 2 := by
      have h4 : z ^ 2 * (1 - z ^ 2 / 2 + z ^ 4 / 24) < (z - z ^ 3 / 6) ^ 2 := by
        have hpos : 0 < z ^ 4 := pow_pos hz0 4
        have hle : z ^ 2 ≤ 1 := by nlinarith
        nlinarith [show (z - z ^ 3 / 6) ^ 2 - z ^ 2 * (1 - z ^ 2 / 2 + z ^ 4 / 24) =
          z ^ 4 * (12 - z ^ 2) / 72 by ring]
      exact (mul_le_mul_of_nonneg_left hcos (sq_nonneg z)).trans_lt (h4.trans_le h2)
    have h4 := mul_lt_mul_of_pos_left h3 hkpos
    rw [← mul_assoc, hzsq, one_mul] at h4
    exact h4
  exact t0_lt_of_bracket_pos hkpos ht he ⟨hz0, hzpi⟩ hb

/-- Universal Gaussian peak upper bound: `ψ(θ) ≤ √κ e^(κ - 1/2)` for all `θ`. -/
theorem psi_le_gauss_max {k : ℝ} (hk : 0 < k) (θ : ℝ) :
    repulsion k θ ≤ √k * exp (k - 1 / 2) := by
  let u := k * (1 - cos θ)
  have hu : 0 ≤ u := mul_nonneg hk.le (sub_nonneg.mpr (cos_le_one θ))
  have h1 : 2 * u ≤ exp (2 * u - 1) := by linarith [add_one_le_exp (2 * u - 1)]
  have hsq : repulsion k θ ^ 2 ≤ (√k * exp (k - 1 / 2)) ^ 2 := by
    rw [repulsion_eq, mul_pow, mul_pow, mul_pow, sq_sqrt hk.le, ← exp_natCast_mul, ← exp_natCast_mul]
    have hsin : k ^ 2 * sin θ ^ 2 = k * u * (2 - u / k) := by
      rw [Real.sin_sq]; unfold u; field_simp [hk.ne']; ring
    have hle : k ^ 2 * sin θ ^ 2 ≤ k * (2 * u) := by
      rw [hsin]
      have heq : k * u * (2 - u / k) = k * (2 * u) - u ^ 2 := by
        field_simp [hk.ne']
      nlinarith [sq_nonneg u]
    have hexp : exp ((2 : ℕ) * (k * cos θ)) * exp (2 * u - 1) = exp ((2 : ℕ) * (k - 1 / 2)) := by
      rw [← exp_add]; congr 1; unfold u; push_cast; ring
    calc
      k ^ 2 * sin θ ^ 2 * exp ((2 : ℕ) * (k * cos θ))
        ≤ k * (2 * u) * exp ((2 : ℕ) * (k * cos θ)) :=
          mul_le_mul_of_nonneg_right hle (exp_pos _).le
      _ ≤ k * exp (2 * u - 1) * exp ((2 : ℕ) * (k * cos θ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hk.le) (exp_pos _).le
      _ = k * (exp ((2 : ℕ) * (k * cos θ)) * exp (2 * u - 1)) := by ring
      _ = k * exp ((2 : ℕ) * (k - 1 / 2)) := by rw [hexp]
  have hr : 0 ≤ √k * exp (k - 1 / 2) := by positivity
  nlinarith [sq_nonneg (repulsion k θ + √k * exp (k - 1 / 2))]

/-! ### Curvature upper bounds via quadratic tangents -/

theorem curv_le_of_tangent {kL kR M u1 E1 u2 E2 : ℝ}
    (hkL : 0 < kL) (hM : 0 ≤ M)
    (hE1 : 0 ≤ E1) (hE1' : E1 ≤ exp u1)
    (hE2 : 0 ≤ E2) (hE2' : E2 ≤ exp u2)
    (hq1 : ∀ u : ℝ, -(1 / kL) * u ^ 2 + (2 + 1 / kL) * u - 1 ≤ M * E1 * (1 + (u - u1)))
    (hq2 : ∀ u : ℝ, -(1 / kR) * u ^ 2 + (2 + 1 / kR) * u - 1 ≤ M * E2 * (1 + (u - u2)))
    {k : ℝ} (hkl : kL ≤ k) (hkr : k ≤ kR) (θ : ℝ) :
    curvature k θ ≤ M * (k * exp k) := by
  have hk : 0 < k := hkL.trans_le hkl
  have hkR : 0 < kR := hk.trans_le hkr
  let u := k * (1 - cos θ)
  have hu : 0 ≤ u := mul_nonneg hk.le (sub_nonneg.mpr (cos_le_one θ))
  have hb : k * sin θ ^ 2 - cos θ ≤ M * exp u := by
    have heq : k * sin θ ^ 2 - cos θ = 2 * u - 1 + (u - u ^ 2) / k := by
      rw [Real.sin_sq]; unfold u; field_simp [hk.ne']; ring
    rw [heq]
    rcases le_total u 1 with h1 | h1
    · have hdiv : (u - u ^ 2) / k ≤ (u - u ^ 2) / kL :=
        div_le_div_of_nonneg_left (by nlinarith) hkL hkl
      have hlin : 2 * u - 1 + (u - u ^ 2) / kL = -(1 / kL) * u ^ 2 + (2 + 1 / kL) * u - 1 := by
        ring
      have hex : -(1 / kL) * u ^ 2 + (2 + 1 / kL) * u - 1 ≤ M * exp u := by
        by_cases hp : 0 ≤ 1 + (u - u1)
        · calc
            _ ≤ M * E1 * (1 + (u - u1)) := hq1 u
            _ ≤ M * exp u1 * exp (u - u1) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hE1' hM) (by linarith [add_one_le_exp (u - u1)])
                hp (by positivity)
            _ = M * exp u := by rw [mul_assoc, ← exp_add]; congr 2; ring
        · exact (hq1 u).trans ((mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hM hE1) (by linarith)).trans (by positivity))
      linarith
    · have hdiv : (u - u ^ 2) / k ≤ (u - u ^ 2) / kR := by
        have hneg : u - u ^ 2 ≤ 0 := by nlinarith
        rw [show (u - u ^ 2) / k = -((u ^ 2 - u) / k) by ring,
          show (u - u ^ 2) / kR = -((u ^ 2 - u) / kR) by ring]
        exact neg_le_neg (div_le_div_of_nonneg_left (by linarith) hk hkr)
      have hlin : 2 * u - 1 + (u - u ^ 2) / kR = -(1 / kR) * u ^ 2 + (2 + 1 / kR) * u - 1 := by
        ring
      have hex : -(1 / kR) * u ^ 2 + (2 + 1 / kR) * u - 1 ≤ M * exp u := by
        by_cases hp : 0 ≤ 1 + (u - u2)
        · calc
            _ ≤ M * E2 * (1 + (u - u2)) := hq2 u
            _ ≤ M * exp u2 * exp (u - u2) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hE2' hM) (by linarith [add_one_le_exp (u - u2)])
                hp (by positivity)
            _ = M * exp u := by rw [mul_assoc, ← exp_add]; congr 2; ring
        · exact (hq2 u).trans ((mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hM hE2) (by linarith)).trans (by positivity))
      linarith
  calc
    curvature k θ = k * exp (k * cos θ) * (k * sin θ ^ 2 - cos θ) := by unfold curvature; ring
    _ ≤ k * exp (k * cos θ) * (M * exp u) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = M * (k * exp k) := by
      have : exp (k * cos θ) * exp u = exp k := by rw [← exp_add]; congr 1; unfold u; ring
      calc
        k * exp (k * cos θ) * (M * exp u) = M * (k * (exp (k * cos θ) * exp u)) := by ring
        _ = M * (k * exp k) := by rw [this]

/-- Curvature bound for `κ ≥ 1`: `k''(θ) ≤ 2 e^(-3/2) κ e^κ`. -/
theorem curv_ge_one {k : ℝ} (hk : 1 ≤ k) (θ : ℝ) :
    curvature k θ ≤ (2 * exp (-(3 / 2 : ℝ))) * (k * exp k) := by
  have hkpos : 0 < k := by linarith
  let u := k * (1 - cos θ)
  have hu : 0 ≤ u := mul_nonneg hkpos.le (sub_nonneg.mpr (cos_le_one θ))
  have hb : k * sin θ ^ 2 - cos θ ≤ 2 * exp (u - 3 / 2) := by
    have heq : k * sin θ ^ 2 - cos θ = 2 * u - 1 + (u - u ^ 2) / k := by
      rw [Real.sin_sq]; unfold u; field_simp [hkpos.ne']; ring
    rw [heq]
    rcases le_total 1 u with h1 | h1
    · have hnp : (u - u ^ 2) / k ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by nlinarith) hkpos.le
      linarith [add_one_le_exp (u - 3 / 2)]
    · have hdiv : (u - u ^ 2) / k ≤ u - u ^ 2 :=
        div_le_self (by nlinarith) hk
      have he3 : exp (3 / 2 : ℝ) < 9 / 2 := by
        have hsq : exp (3 / 2 : ℝ) ^ 2 = exp 3 := by rw [sq, ← exp_add]; norm_num
        have he1 : exp (1 : ℝ) < 272 / 100 := by linarith [Real.exp_one_lt_d9]
        have h3 : exp (3 : ℝ) = exp 1 ^ 3 := by
          rw [show (3 : ℝ) = (3 : ℕ) * (1 : ℝ) by norm_num, exp_natCast_mul]
        have h3lt : exp (3 : ℝ) < 81 / 4 := by
          rw [h3]
          have : (272 / 100 : ℝ) ^ 3 < 81 / 4 := by norm_num
          exact (pow_lt_pow_left₀ he1 (exp_pos 1).le (by norm_num)).trans this
        nlinarith [exp_pos (3 / 2 : ℝ)]
      have h49 : (4 / 9 : ℝ) ≤ 2 * exp (-(3 / 2 : ℝ)) := by
        rw [exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (by norm_num) (exp_pos _)]
        linarith
      have hpoly : 3 * u - 1 - u ^ 2 ≤ (4 / 9 : ℝ) * (1 + u + u ^ 2 / 2) := by
        nlinarith [sq_nonneg (11 * u - 23 / 2)]
      have heu : 1 + u + u ^ 2 / 2 ≤ exp u := by
        have h2 := nonneg_of_deriv_nonneg
          (f := fun t => exp t - (1 + t + t ^ 2 / 2))
          (d := fun t => exp t - (1 + t))
          (fun t => by
            convert (hasDerivAt_exp t).sub
              (((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id' t)).add
                (((hasDerivAt_id' t).pow 2).div_const 2)) using 1
            norm_num)
          (by simp) (fun t _ => by linarith [add_one_le_exp t]) hu
        linarith
      have hmul : (4 / 9 : ℝ) * (1 + u + u ^ 2 / 2) ≤ (2 * exp (-(3 / 2 : ℝ))) * exp u :=
        mul_le_mul h49 heu (by nlinarith) (by positivity)
      rw [mul_assoc, ← exp_add, show -(3 / 2 : ℝ) + u = u - 3 / 2 by ring] at hmul
      linarith
  calc
    curvature k θ = k * exp (k * cos θ) * (k * sin θ ^ 2 - cos θ) := by unfold curvature; ring
    _ ≤ k * exp (k * cos θ) * (2 * exp (u - 3 / 2)) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = (2 * exp (-(3 / 2 : ℝ))) * (k * exp k) := by
      have : exp (k * cos θ) * exp (u - 3 / 2) = exp (-(3 / 2 : ℝ)) * exp k := by
        rw [← exp_add, ← exp_add]; congr 1; unfold u; ring
      calc
        k * exp (k * cos θ) * (2 * exp (u - 3 / 2))
          = 2 * k * (exp (k * cos θ) * exp (u - 3 / 2)) := by ring
        _ = 2 * k * (exp (-(3 / 2 : ℝ)) * exp k) := by rw [this]
        _ = (2 * exp (-(3 / 2 : ℝ))) * (k * exp k) := by ring

/-! ### Window reduction lemmas (MVT and right-endpoint maximum) -/

theorem window_of_mvt {k M s a : ℝ} (hs : 0 < s)
    (hcurv : ∀ θ : ℝ, curvature k θ ≤ M * (k * exp k))
    (hmvt : (3 / 2 : ℝ) * M * (k * exp k) * s < repulsion k s) :
    repulsion k a - repulsion k (a + (3 / 2 : ℝ) * s) < repulsion k s := by
  have hd (t : ℝ) : HasDerivAt (repulsion k) (-curvature k t) t := (forceD k t).neg
  obtain ⟨ξ, _, he⟩ := secant hd (show a < a + (3 / 2 : ℝ) * s by linarith)
  have h1 : repulsion k a - repulsion k (a + (3 / 2 : ℝ) * s) = curvature k ξ * ((3 / 2 : ℝ) * s) := by
    linarith
  have h2 : curvature k ξ * ((3 / 2 : ℝ) * s) ≤ (3 / 2 : ℝ) * M * (k * exp k) * s := by
    have := mul_le_mul_of_nonneg_right (hcurv ξ) (by positivity : (0 : ℝ) ≤ (3 / 2 : ℝ) * s)
    linarith
  linarith

/-- If `k''(π - d) ≤ k''(π)`, then `ψ(a) - ψ(a + d)` is maximized at the right endpoint `a = π - d`. -/
theorem endpoint_max {k d a : ℝ} (hk : 0 < k) (hd : 0 < d) (hdu : d < π)
    (hep : curvature k (π - d) ≤ curvature k π) (ha : a ∈ Icc 0 (π - d)) :
    repulsion k a - repulsion k (a + d) ≤ repulsion k (π - d) := by
  let l := curvature k (π - d)
  have hleft : ∀ x ∈ Ioo 0 (π - d), curvature k x ≤ l := by
    intro x hx
    by_contra! h
    exact hep.not_gt (single_peak hk hx.1.le hx.2 (by linarith) le_rfl h.le)
  have hright : ∀ x ∈ Ioo (π - d) π, l ≤ curvature k x := by
    intro x hx
    by_contra! h
    exact hep.not_gt ((single_peak hk (by linarith) hx.1 hx.2 le_rfl h.le).trans h)
  have hrepD (t : ℝ) : HasDerivAt (repulsion k) (-curvature k t) t := (forceD k t).neg
  have hpi : repulsion k π = 0 := by simp [repulsion_eq]
  rcases ha.2.eq_or_lt with rfl | hlt
  · rw [sub_add_cancel, hpi, sub_zero]
  rcases le_or_gt (a + d) (π - d) with hdisj | hover
  · obtain ⟨ξ1, hξ1, e1⟩ := secant hrepD (show a < a + d by linarith)
    obtain ⟨ξ2, hξ2, e2⟩ := secant hrepD (show π - d < π by linarith)
    have h1 := hleft ξ1 ⟨ha.1.trans_lt hξ1.1, hξ1.2.trans_le hdisj⟩
    have h2 := hright ξ2 hξ2
    have hm1 := mul_le_mul_of_nonneg_right h1 hd.le
    have hm2 := mul_le_mul_of_nonneg_right h2 hd.le
    linarith
  · obtain ⟨ξ1, hξ1, e1⟩ := secant hrepD hlt
    obtain ⟨ξ2, hξ2, e2⟩ := secant hrepD (show a + d < π by linarith)
    have h1 := hleft ξ1 ⟨ha.1.trans_lt hξ1.1, hξ1.2⟩
    have h2 := hright ξ2 ⟨hover.trans hξ2.1, hξ2.2⟩
    have hlen : 0 ≤ π - d - a := by linarith
    have hm1 := mul_le_mul_of_nonneg_right h1 hlen
    have hm2 := mul_le_mul_of_nonneg_right h2 hlen
    linarith

#print axioms exp_ge_poly3
#print axioms exp_ge_poly5
#print axioms exp_le_inv_poly5
#print axioms sin_le_self
#print axioms cos_ge_poly2
#print axioms sin_ge_poly3
#print axioms cos_le_poly4
#print axioms sin_le_poly5
#print axioms cos_ge_poly6
#print axioms sin_ge_poly7
#print axioms cos_le_poly8
#print axioms sin_le_poly9
#print axioms sinc_anti
#print axioms repulsion_div_anti
#print axioms sine_pade
#print axioms inflection_ratio_lb
#print axioms t0_lt_of_bracket_pos
#print axioms lt_t0_of_bracket_neg
#print axioms t0_lt_two_pi_div_five
#print axioms t0_lt_inv_sqrt
#print axioms psi_le_gauss_max
#print axioms curv_le_of_tangent
#print axioms curv_ge_one
#print axioms window_of_mvt
#print axioms endpoint_max
end Minilab.Conjectures.VonMisesCircle.Separation
