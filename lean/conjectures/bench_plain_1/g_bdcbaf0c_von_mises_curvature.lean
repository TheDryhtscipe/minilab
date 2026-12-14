import conjectures.bench_plain_1.g_bdcbaf0c_von_mises_foundations

/-! doc-mwe, Lemmas B and C. Exact curvature bounds, including the five-point endpoint. -/
noncomputable section
open Real
namespace Minilab.Conjectures.VonMisesCircle.Variation

private theorem normalize {k t d : ℝ} (hk : 0 < k) :
    curvature k t ≤ exp (-d) * (k * exp k) ↔
      k * sin t ^ 2 - cos t ≤ exp (k * (1 - cos t) - d) := by
  have h : 0 < k * exp (k * cos t) := by positivity
  conv_rhs => rw [← mul_le_mul_iff_right₀ h]
  have he : exp (-d) * (k * exp k) =
      k * exp (k * cos t) * exp (k * (1 - cos t) - d) := by
    rw [mul_assoc, ← exp_add, show k * cos t + (k * (1 - cos t) - d) = -d + k by ring,
      exp_add]
    ring
  rw [he, curvature]
  ring_nf

theorem curvature_small {k : ℝ} (hk : 0 < k) (hu : k ≤ 1/3) (t : ℝ) :
    curvature k t ≤ exp (-(2*k)) * (k * exp k) := by
  rw [normalize hk, Real.sin_sq]
  have h : 0 ≤ 1 + cos t := by linarith [neg_one_le_cos t]
  have hb : k * (2 - cos t) ≤ 1 := by nlinarith [neg_one_le_cos t]
  nlinarith [mul_nonneg h (sub_nonneg.mpr hb), add_one_le_exp (k * (1 - cos t) - 2*k)]

private theorem tangent (u : ℝ) (hu : 1 ≤ u) :
    2*u - 1 ≤ exp (u - 2/3) := by
  have h : 2 ≤ exp (5/6) := by
    rw [show (5:ℝ)/6 = 5/12 + 5/12 by norm_num, exp_add]
    nlinarith [add_one_le_exp (5/12)]
  rw [show u - 2/3 = 5/6 + (u - 3/2) by ring, exp_add]
  calc
    _ = 2 * ((u - 3/2) + 1) := by ring
    _ ≤ _ := mul_le_mul h (add_one_le_exp _) (by linarith) (exp_pos _).le

theorem curvature_large {k : ℝ} (hk : 1/3 ≤ k) (t : ℝ) :
    curvature k t ≤ exp (-(2/3)) * (k * exp k) := by
  rw [normalize (by linarith : 0 < k), Real.sin_sq]
  let u := k * (1 - cos t)
  have eq : k * (1 - cos t ^ 2) - cos t = 2*u - 1 + (1 - cos t)*(1-u) := by
    unfold u
    ring
  rw [eq]
  change _ ≤ exp (u - 2/3)
  have hn := sub_nonneg.mpr (cos_le_one t)
  rcases le_total 1 u with h | h
  · exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hn
      (sub_nonpos.mpr h))).trans (tangent u h)
  · have hl : 1 - cos t ≤ 3*u := by unfold u; nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr h),
      sq_nonneg (u - 2/3), add_one_le_exp (u - 2/3)]

/-- Equality at the five-point threshold forces the other label to be antipodal. -/
theorem five_bound {k : ℝ} (hk : log (3/2) / 2 ≤ k) (t : ℝ) :
    curvature k t ≤ (2/3) * (k * exp k) ∧
    (curvature k t = (2/3) * (k * exp k) → cos t = -1 ∧ k = log (3/2) / 2) := by
  have hp : 0 < k := by linarith [log_pos (show (1:ℝ) < 3/2 by norm_num)]
  have hl : exp (-log (3/2)) = 2/3 := by rw [exp_neg, exp_log (by norm_num)]; norm_num
  have hu : log (3/2) < 2/3 := by linarith [log_le_sub_one_of_pos (show (0:ℝ) < 3/2 by norm_num)]
  have hp' : 0 < k * exp k := by positivity
  rcases lt_trichotomy (log (3/2)/2) k with h | h | h
  · suffices ht : curvature k t < (2/3) * (k * exp k) from
      ⟨ht.le, fun he => (ht.ne he).elim⟩
    rw [← hl]
    rcases le_total k (1/3) with hs | hs
    · exact (curvature_small hp hs t).trans_lt
        (mul_lt_mul_of_pos_right (exp_lt_exp.mpr (by linarith)) hp')
    · exact (curvature_large hs t).trans_lt
        (mul_lt_mul_of_pos_right (exp_lt_exp.mpr (by linarith)) hp')
  · have he : exp (-(2*k)) = 2/3 := by rw [show 2*k = log (3/2) by linarith, hl]
    refine ⟨he ▸ curvature_small hp (by linarith) t, fun ht => ⟨?_, h.symm⟩⟩
    have ee : k * sin t ^ 2 - cos t = exp (k * (1 - cos t) - 2*k) := by
      apply mul_left_cancel₀ (show k * exp (k*cos t) ≠ 0 by positivity)
      rw [mul_assoc k (exp _) (exp _), ← exp_add,
        show k*cos t + (k * (1 - cos t) - 2*k) = -(2*k) + k by ring, exp_add, he]
      unfold curvature at ht
      linarith
    rw [Real.sin_sq] at ee
    by_contra hc
    have hn := lt_of_le_of_ne (neg_one_le_cos t) (Ne.symm hc)
    have hb : k * (2 - cos t) < 1 := by nlinarith
    nlinarith [mul_pos (show 0 < 1 + cos t by linarith) (sub_pos.mpr hb),
      add_one_le_exp (k * (1 - cos t) - 2*k)]
  · linarith

/-- For a doubled site, the only possible obstruction to strictly negative
potential curvature is an antipodal triple at exact equality. -/
theorem five_pair {k : ℝ} (hk : log (3/2) / 2 ≤ k) (x : Fin 5 → ℝ)
    (a b : Fin 5) (hab : a ≠ b) (hs : SameSite (x a) (x b)) :
    deriv (deriv (potential k x)) (x a) < 0 ∨
      (k = log (3/2) / 2 ∧ ∀ j ∈ ({a,b} : Finset (Fin 5))ᶜ, SameSite (x a - π) (x j)) := by
  let s : Finset (Fin 5) := {a,b}
  have size : sᶜ.card = 3 := by rw [Finset.card_compl]; simp [s, hab]
  let w := fun i => curvature k (x a - x i)
  let B := k * exp k
  have bound (i) : w i ≤ (2/3) * B := (five_bound hk _).1
  have inside : ∑ i ∈ s, w i = -(2*B) := by
    obtain ⟨m, he⟩ := hs
    unfold s w B
    rw [Finset.sum_pair hab, sub_self, show x a - x b = 0 + m * (2 * π) by linarith]
    unfold curvature
    rw [cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]
    simp
    ring
  by_cases h : deriv (deriv (potential k x)) (x a) < 0
  · exact Or.inl h
  right
  rw [potentialD2, ← Finset.sum_add_sum_compl s] at h
  change ¬ (∑ i ∈ s, w i) + (∑ i ∈ sᶜ, w i) < 0 at h
  rw [inside] at h
  have outside (j) (hj : j ∈ sᶜ) : w j = (2/3) * B := by
    refine le_antisymm (bound j) (le_of_not_gt fun ht => ?_)
    have hh := Finset.sum_lt_sum (s := sᶜ) (fun i _ => bound i) ⟨j, hj, ht⟩
    rw [Finset.sum_const, size, nsmul_eq_mul] at hh
    norm_num at hh
    linarith
  obtain ⟨j, hj⟩ := Finset.card_pos.mp (show 0 < sᶜ.card by omega)
  refine ⟨((five_bound hk _).2 (outside j hj)).2, ?_⟩
  intro i hi
  have hc := ((five_bound hk _).2 (outside i hi)).1
  obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff (x a - x i - π)).mp (by rw [cos_sub_pi, hc]; norm_num)
  exact ⟨m, by linarith⟩

theorem five_collision {k : ℝ} (hk : log (3/2) / 2 ≤ k) (x : Fin 5 → ℝ)
    (a b : Fin 5) (hab : a ≠ b) (hs : SameSite (x a) (x b)) :
    ∃ i j, i ≠ j ∧ SameSite (x i) (x j) ∧ deriv (deriv (potential k x)) (x i) < 0 := by
  rcases five_pair hk x a b hab hs with h | ⟨_, h⟩
  · exact ⟨a, b, hab, hs, h⟩
  let t := ({a,b} : Finset (Fin 5))ᶜ
  have size : t.card = 3 := by unfold t; rw [Finset.card_compl]; simp [hab]
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (show 1 < t.card by omega)
  have at_i (l) (hl : l ∈ t) : SameSite (x i) (x l) := by
    obtain ⟨u, hu⟩ := h i hi
    obtain ⟨v, hv⟩ := h l hl
    exact ⟨v-u, by push_cast; linarith⟩
  have hp : 0 < k := by linarith [log_pos (show (1:ℝ) < 3/2 by norm_num)]
  exact ⟨i, j, hij, at_i j hj, cluster_negative hp x (x i) t at_i (by omega) (by omega)⟩

theorem c_five {k : ℝ} (hk : log (3/2) / 2 ≤ k) : C 5 k := by
  rintro x _ ⟨a,b,hab,hs⟩
  exact five_collision hk x a b hab hs


theorem actual_curvature (k t : ℝ) :
    deriv (deriv (vonMises k)) t = curvature k t := by
  rw [show deriv (vonMises k) = force k from funext fun u => (kernelD k u).deriv]
  exact (forceD k t).deriv

theorem five_negative_direction {k : ℝ} (hk : log (3/2) / 2 ≤ k) (x : Fin 5 → ℝ)
    (a b : Fin 5) (hab : a ≠ b) (hs : SameSite (x a) (x b)) :
    ∃ v, fderiv ℝ (fderiv ℝ (energy 5 k)) x v v < 0 := by
  obtain ⟨i,j,hn,he,hu⟩ := five_collision hk x a b hab hs
  refine ⟨split i j, ?_⟩
  rw [← hessian, collision k x i j hn he]
  exact mul_neg_of_pos_of_neg (by positivity) hu

theorem five_distinct {k : ℝ} (hk : log (3/2) / 2 ≤ k) (x : Fin 5 → ℝ)
    (hx : SecondOrder k x) : ∀ i j, i ≠ j → ¬ SameSite (x i) (x j) := by
  intro i j hne hs
  obtain ⟨v, hv⟩ := five_negative_direction hk x i j hne hs
  exact hv.not_ge (((secondOrder_iff k x).mp hx).2 v)

/-- Even at a critical point, the particular repeated pair need not provide
the negative direction. Exactly at the endpoint it can have zero curvature. -/
theorem endpoint_example :
    let k := log (3/2) / 2
    let x : Fin 5 → ℝ := ![0,0,π,π,π]
    Critical k x ∧ deriv (deriv (potential k x)) 0 = 0 ∧
      deriv (deriv (potential k x)) π < 0 := by
  intro k x
  have hp : 0 < k := half_pos (log_pos (by norm_num))
  have e : exp (-k) = 2/3 * exp k := by
    rw [show -k = -log (3/2) + k by unfold k; ring, exp_add, exp_neg,
      exp_log (by norm_num)]
    ring
  refine ⟨?_, ?_, ?_⟩
  · intro v
    rw [(pathD k x v 0).deriv]
    have hf (i j) : force k (x i - x j) = 0 := by
      fin_cases i <;> fin_cases j <;> simp [force, x]
    simp [velocity, hf]
  · rw [potentialD2]
    simp [Fin.sum_univ_succ, x, curvature, e]
    ring
  · rw [potentialD2]
    simp [Fin.sum_univ_succ, x, curvature, e]
    nlinarith [mul_pos hp (exp_pos k)]

#print axioms curvature_small
#print axioms curvature_large
#print axioms five_bound
#print axioms five_pair
#print axioms five_collision
#print axioms c_five
#print axioms actual_curvature
#print axioms five_negative_direction
#print axioms five_distinct
#print axioms endpoint_example
end Minilab.Conjectures.VonMisesCircle.Variation
