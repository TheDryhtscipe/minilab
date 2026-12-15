import conjectures.bench_plain_1.g_bdcbaf0c_von_mises_curvature

/-! doc-7jg Theorem 3. A stronger collision range using two exponential tangents. -/
noncomputable section
open Real
namespace Minilab.Conjectures.VonMisesCircle.Variation

private theorem tangents (u : ℝ) (hu : 0 ≤ u) :
    2*u-1 < exp u / 2 ∧ u+1/4 < exp u / 2 := by
  have h : 4 < exp (3/2) := by
    rw [show (3:ℝ)/2 = 1 + 1/2 by norm_num, exp_add]
    nlinarith [Real.exp_one_gt_d9, add_one_le_exp (1/2)]
  have h' : 2 < exp (3/4) := by
    have e : exp (3/4)^2 = exp (3/2) := by rw [sq, ← exp_add]; norm_num
    nlinarith [exp_pos (3/4)]
  constructor
  · by_cases hl : u ≤ 1/2
    · linarith [exp_pos u]
    have he := mul_lt_mul_of_pos_right h (show 0 < u - 3/2 + 1 by linarith)
    have he' := mul_le_mul_of_nonneg_left (add_one_le_exp (u-3/2)) (exp_pos (3/2)).le
    rw [← exp_add, add_sub_cancel] at he'
    linarith
  · have he := mul_lt_mul_of_pos_right h' (show 0 < u - 3/4 + 1 by linarith)
    have he' := mul_le_mul_of_nonneg_left (add_one_le_exp (u-3/4)) (exp_pos (3/4)).le
    rw [← exp_add, add_sub_cancel] at he'
    linarith

theorem half_bound {k : ℝ} (hk : 2/5 ≤ k) (t : ℝ) :
    curvature k t < k * exp k / 2 := by
  have hp : 0 < k := by linarith
  let u := k*(1-cos t)
  have h := sub_nonneg.mpr (cos_le_one t)
  have hu : 0 ≤ u := mul_nonneg hp.le h
  have ht := tangents u hu
  have hb : k * sin t ^ 2 - cos t < exp u / 2 := by
    rw [Real.sin_sq, show k*(1-cos t^2)-cos t = 2*u-1+(1-cos t)*(1-u) by unfold u; ring]
    rcases le_total 1 u with hlo | hlo
    · exact lt_of_le_of_lt (add_le_of_nonpos_right
        (mul_nonpos_of_nonneg_of_nonpos h (sub_nonpos.mpr hlo))) ht.1
    · have he : 1 - cos t ≤ 5/2*u := by unfold u; nlinarith
      apply lt_of_le_of_lt _ ht.2
      nlinarith [sq_nonneg (10*u-7), mul_le_mul_of_nonneg_right he (sub_nonneg.mpr hlo)]
  calc
    _ = k*exp (k*cos t) * (k*sin t^2-cos t) := by unfold curvature; ring
    _ < k*exp (k*cos t) * (exp u/2) := mul_lt_mul_of_pos_left hb (by positivity)
    _ = _ := by
      rw [← mul_div_assoc, mul_assoc, ← exp_add, show k*cos t+u = k by unfold u; ring]

theorem six_pair {k : ℝ} (hk : 2/5 ≤ k) (x : Fin 6 → ℝ) (a b : Fin 6)
    (hab : a ≠ b) (hs : SameSite (x a) (x b)) :
    deriv (deriv (potential k x)) (x a) < 0 := by
  let s : Finset (Fin 6) := {a,b}
  have hcard : sᶜ.card = 4 := by rw [Finset.card_compl]; simp [s,hab]
  have hn := Finset.card_pos.mp (show 0 < sᶜ.card by omega)
  have ho := Finset.sum_lt_sum_of_nonempty hn (fun j _ => half_bound hk (x a-x j))
  rw [Finset.sum_const, hcard, nsmul_eq_mul] at ho
  have he : (∑ j ∈ s, curvature k (x a-x j)) = -2 * (k*exp k) := by
    obtain ⟨m,hm⟩ := hs
    rw [Finset.sum_pair hab, sub_self, show x a - x b = 0 + m*(2*π) by linarith]
    simp only [curvature, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi, sin_zero, cos_zero]
    ring_nf
  rw [potentialD2, ← Finset.sum_add_sum_compl s, he]
  push_cast at ho
  linarith

theorem c_six {k : ℝ} (hk : 2/5 ≤ k) : C 6 k := by
  rintro x _ ⟨a,b,hab,hs⟩
  exact ⟨a,b,hab,hs,six_pair hk x a b hab hs⟩

theorem six_split {k : ℝ} (hk : 2/5 ≤ k) (x : Fin 6 → ℝ) (a b : Fin 6)
    (hab : a ≠ b) (hs : SameSite (x a) (x b)) :
    fderiv ℝ (fderiv ℝ (energy 6 k)) x (split a b) (split a b) < 0 := by
  rw [← hessian, collision k x a b hab hs]
  exact mul_neg_of_pos_of_neg (by positivity) (six_pair hk x a b hab hs)

theorem six_distinct {k : ℝ} (hk : 2/5 ≤ k) (x : Fin 6 → ℝ)
    (hx : SecondOrder k x) : ∀ i j, i ≠ j → ¬ SameSite (x i) (x j) :=
  fun i j h hs => (six_split hk x i j h hs).not_ge (((secondOrder_iff k x).mp hx).2 _)

#print axioms half_bound
#print axioms six_pair
#print axioms c_six
#print axioms six_split
#print axioms six_distinct
end Minilab.Conjectures.VonMisesCircle.Variation
