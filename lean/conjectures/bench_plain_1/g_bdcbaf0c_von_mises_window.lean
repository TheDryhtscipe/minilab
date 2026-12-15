import conjectures.bench_plain_1.g_bdcbaf0c_von_mises_curvature

/-! Force profile, Lemma D and Claim H of doc-mwe, without interval certificates. -/
noncomputable section
open Real Set
namespace Minilab.Conjectures.VonMisesCircle.Variation

def repulsion (k t : ℝ) := -force k t

theorem repulsion_eq (k t : ℝ) : repulsion k t = k * sin t * exp (k * cos t) := by
  unfold repulsion force
  ring

private theorem sec {f d : ℝ → ℝ} (hd : ∀ t, HasDerivAt f (d t) t)
    {a b : ℝ} (h : a < b) : ∃ t ∈ Ioo a b, f b - f a = d t * (b - a) := by
  have hf : Differentiable ℝ f := fun t => (hd t).differentiableAt
  obtain ⟨t, ht, he⟩ := exists_deriv_eq_slope f h hf.continuous.continuousOn hf.differentiableOn
  rw [(hd t).deriv] at he
  exact ⟨t, ht, ((eq_div_iff (sub_ne_zero.mpr h.ne')).mp he).symm⟩

/-- A rational majorant for x / sin x. The error has a single interior maximum. -/
theorem sine_bound {x : ℝ} (hx : 0 < x) (hu : x < π/2) :
    x ≤ sin x * (8 - 3 * cos x) / 5 := by
  let f := fun t => sin t * (8 - 3 * cos t) - 5 * t
  have hd (t : ℝ) : HasDerivAt f ((1 - cos t) * (6 * cos t - 2)) t := by
    convert ((hasDerivAt_sin t).mul (((hasDerivAt_cos t).const_mul 3).const_sub 8)).sub
      ((hasDerivAt_id' t).const_mul 5) using 1
    nlinarith only [sin_sq_add_cos_sq t]
  suffices 0 ≤ f x by unfold f at this; linarith
  by_cases h : 1/3 ≤ cos x
  · obtain ⟨t, ht, he⟩ := sec hd hx
    have hc := cos_lt_cos_of_nonneg_of_le_pi ht.1.le (by linarith) ht.2
    rw [show f 0 = 0 by simp [f], sub_zero] at he
    rw [he]
    exact mul_nonneg (mul_nonneg (sub_nonneg.mpr (cos_le_one _)) (by linarith)) (sub_nonneg.mpr hx.le)
  · obtain ⟨t, ht, he⟩ := sec hd hu
    have hc := cos_lt_cos_of_nonneg_of_le_pi hx.le (by linarith [ht.2]) ht.1
    have hn := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (cos_le_one t))
        (show 6 * cos t - 2 ≤ 0 by linarith)) (sub_nonneg.mpr hu.le)
    rw [show f (π/2) = 8 - 5 * (π/2) by simp [f]] at he
    linarith [pi_lt_d2]

theorem lemma_D {k x : ℝ} (hk : 0 < k) (hx : 0 < x) (hu : x < π/2)
    (hc : k * sin x ^ 2 ≤ cos x) :
    exp (-(2/3)) * (k * exp k) * x < repulsion k x := by
  have cs := cos_pos_of_mem_Ioo (show x ∈ Ioo (-(π/2)) (π/2) from ⟨by linarith, hu⟩)
  have sn := sin_pos_of_pos_of_lt_pi hx (by linarith)
  rw [Real.sin_sq] at hc
  have hb : (8 - 3 * cos x) / 5 < exp (2/3 - k * (1 - cos x)) := by
    apply lt_of_lt_of_le _ (add_one_le_exp _)
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ 1 + cos x by linarith)
    nlinarith [sq_nonneg (18 * cos x - 5)]
  have ha : x < sin x * exp (2/3 - k * (1 - cos x)) := by
    linarith [sine_bound hx hu, mul_lt_mul_of_pos_left hb sn]
  calc
    _ < exp (-(2/3)) * (k * exp k) * (sin x * exp (2/3 - k * (1 - cos x))) :=
      mul_lt_mul_of_pos_left ha (by positivity)
    _ = _ := by
      rw [repulsion_eq, show k * cos x = -(2/3) + k + (2/3 - k * (1-cos x)) by ring,
        exp_add, exp_add]
      ring

private theorem repD (k t : ℝ) : HasDerivAt (repulsion k) (-curvature k t) t :=
  (forceD k t).neg

private theorem curv_factor (k x : ℝ) :
    curvature k x = exp (k*cos x) * k * (k * sin x ^ 2 - cos x) := by
  unfold curvature
  ring

theorem inflection {k : ℝ} (hk : 0 < k) :
    ∃ t ∈ Ioo 0 (π/2), k * sin t ^ 2 = cos t ∧
      StrictMonoOn (repulsion k) (Icc 0 t) ∧ StrictAntiOn (repulsion k) (Icc t π) := by
  let g := fun x => k * sin x ^ 2 - cos x
  have hz : 0 ∈ Ioo (g 0) (g (π/2)) := by simp [g, hk]
  obtain ⟨t, ht, he⟩ := intermediate_value_Ioo (by positivity : (0:ℝ) ≤ π/2)
    (show ContinuousOn g (Icc 0 (π/2)) by unfold g; fun_prop) hz
  unfold g at he
  have ct := cos_pos_of_mem_Ioo (show t ∈ Ioo (-(π/2)) (π/2) from
    ⟨by linarith [ht.1, pi_pos], ht.2⟩)
  refine ⟨t, ht, sub_eq_zero.mp he, ?_, ?_⟩
  · intro a ha b hb hab
    obtain ⟨x, hx, e⟩ := sec (repD k) hab
    have cx := cos_lt_cos_of_nonneg_of_le_pi (ha.1.trans hx.1.le)
      (by linarith [ht.2, pi_pos]) (hx.2.trans_le hb.2)
    have h : k * sin x ^ 2 - cos x < 0 := by
      rw [Real.sin_sq] at he ⊢
      nlinarith [mul_pos hk (show 0 < cos x ^ 2 - cos t ^ 2 by nlinarith)]
    rw [curv_factor] at e
    exact sub_pos.mp (e.symm ▸ mul_pos
      (neg_pos.mpr (mul_neg_of_pos_of_neg (by positivity) h)) (sub_pos.mpr hab))
  · intro a ha b hb hab
    obtain ⟨x, hx, e⟩ := sec (repD k) hab
    have cx := cos_lt_cos_of_nonneg_of_le_pi ht.1.le (hx.2.le.trans hb.2) (ha.1.trans_lt hx.1)
    have h : 0 < k * sin x ^ 2 - cos x := by
      rcases lt_or_ge (cos x) 0 with h | h
      · exact sub_pos.mpr (h.trans_le (by positivity))
      rw [Real.sin_sq] at he ⊢
      nlinarith [mul_pos hk (show 0 < cos t ^ 2 - cos x ^ 2 by nlinarith)]
    rw [curv_factor] at e
    apply sub_neg.mp
    rw [e]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (sub_pos.mpr hab)

theorem curvature_increasing {k : ℝ} (hk : 0 < k) (hu : k ≤ 1/3) :
    MonotoneOn (curvature k) (Icc 0 π) := by
  let f := fun c : ℝ => exp (k*c) * (k*(1-c^2)-c)
  have hd (c : ℝ) : HasDerivAt f
      (exp (k*c) * (k^2*(1-c^2)-3*k*c-1)) c := by
    convert ((hasDerivAt_id' c).const_mul k).exp.mul
      (((((hasDerivAt_id' c).pow 2).const_sub 1).const_mul k).sub (hasDerivAt_id' c)) using 1
    norm_num; ring
  intro a ha b hb hab
  rcases hab.eq_or_lt with e | e
  · exact le_of_eq (congrArg _ e)
  have hc := cos_lt_cos_of_nonneg_of_le_pi ha.1 hb.2 e
  obtain ⟨c, ht, he⟩ := sec hd hc
  have hl := (neg_one_le_cos b).trans ht.1.le
  have hr := ht.2.le.trans (cos_le_one a)
  have ht1 : k*(1-c) ≤ 3 := by nlinarith
  have ht2 : k^2*(1-c^2)-3*k*c-1 ≤ 0 := by
    nlinarith [mul_nonneg (mul_nonneg hk.le (show 0 ≤ 1+c by linarith))
      (sub_nonneg.mpr ht1)]
  have hf : f (cos a) ≤ f (cos b) := by
    apply sub_nonpos.mp
    rw [he]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le ht2) (sub_nonneg.mpr hc.le)
  have eq (x : ℝ) : curvature k x = f (cos x) * k := by
    rw [curv_factor, Real.sin_sq]
    unfold f
    ring
  rw [eq, eq]
  exact mul_le_mul_of_nonneg_right hf hk.le

theorem reflection_lt {k x : ℝ} (hk : 0 < k) (hx : 0 < x) (hu : x < π/2) :
    repulsion k (π-x) < repulsion k x := by
  rw [repulsion_eq, repulsion_eq, sin_pi_sub, cos_pi_sub]
  have cs := cos_pos_of_mem_Ioo (show x ∈ Ioo (-(π/2)) (π/2) from ⟨by linarith, hu⟩)
  exact mul_lt_mul_of_pos_left (exp_lt_exp.mpr (mul_lt_mul_of_pos_left (by linarith) hk))
    (mul_pos hk (sin_pos_of_pos_of_lt_pi hx (by linarith)))

/-- Claim H, including the inflection endpoint and allowing 0 ≤ y < x. -/
theorem window_lt {k x y : ℝ} (hk : 0 < k) (hx : 0 < x) (hu : x < π/2)
    (hc : k * sin x ^ 2 ≤ cos x) (hy : 0 ≤ y) (hs : y+x ≤ π) :
    repulsion k y - repulsion k (y+x) < repulsion k x := by
  rcases le_total k (1/3) with hl | hl
  · let f := fun t => repulsion k t - repulsion k (t+x)
    have hd (t : ℝ) : HasDerivAt f (-curvature k t - -curvature k (t+x)) t := by
      have h := (repD k (t+x)).comp t ((hasDerivAt_id' t).add_const x)
      rw [mul_one] at h
      exact (repD k t).sub h
    have hb : f y ≤ f (π-x) := by
      rcases eq_or_lt_of_le (show y ≤ π-x by linarith) with h | h
      · rw [h]
      obtain ⟨t, ht, he⟩ := sec hd h
      have hm := curvature_increasing hk hl
        (show t ∈ Icc 0 π from ⟨by linarith [ht.1], by linarith [ht.2]⟩)
        (show t+x ∈ Icc 0 π from ⟨by linarith [ht.1], by linarith [ht.2]⟩) (by linarith)
      apply sub_nonneg.mp
      rw [he]
      exact mul_nonneg (by linarith) (sub_nonneg.mpr h.le)
    apply hb.trans_lt
    simpa only [f, sub_add_cancel, show repulsion k π = 0 by simp [repulsion_eq], sub_zero]
      using reflection_lt hk hx hu
  · obtain ⟨t, _, he⟩ := sec (repD k) (show y < y+x by linarith)
    refine lt_of_le_of_lt ?_ (lemma_D hk hx hu hc)
    linarith [mul_le_mul_of_nonneg_right (curvature_large hl t) hx.le]

#print axioms repulsion_eq
#print axioms sine_bound
#print axioms lemma_D
#print axioms inflection
#print axioms curvature_increasing
#print axioms reflection_lt
#print axioms window_lt
end Minilab.Conjectures.VonMisesCircle.Variation
