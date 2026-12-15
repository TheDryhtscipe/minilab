import conjectures.bench_plain_1.g_bdcbaf0c_von_mises_pairtrace

/-! The first three power sums control departure from a common sixth power. -/
noncomputable section
open Real
open scoped ComplexConjugate
namespace Minilab.Conjectures.VonMisesCircle.Hexagon
open Pentagon

abbrev Labels := Fin 6

def size (z : Labels → ℂ) := ‖P z 1‖ + ‖P z 2‖ + ‖P z 3‖
def U (z : Labels → ℂ) := ∏ i, z i
variable {z : Labels → ℂ}

theorem size_nn (z : Labels → ℂ) : 0 ≤ size z := by unfold size; positivity

theorem P_bound (hz : ∀ i, ‖z i‖ = 1) (m : ℕ) : ‖P z m‖ ≤ 6 := by
  apply (norm_sum_le _ _).trans
  simp [norm_pow, hz]

theorem U_unit (hz : ∀ i, ‖z i‖ = 1) : ‖U z‖ = 1 := by
  simp [U, norm_prod, hz]

private theorem inv_conj (hz : ∀ i, ‖z i‖ = 1) (i) : conj (z i) = (z i)⁻¹ := by
  apply left_inv_eq_right_inv _ (mul_inv_cancel₀ (norm_ne_zero_iff.mp (by rw [hz]; norm_num)))
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
  norm_num

set_option maxHeartbeats 4000000 in
theorem characteristic (hz : ∀ i, ‖z i‖ = 1) (w : ℂ) :
    6 * (w^6 + U z) = 6 * (∏ i, (w-z i)) +
      6*P z 1*w^5 - 3*(P z 1 ^ 2 - P z 2)*w^4 +
      (P z 1 ^ 3 - 3*P z 1*P z 2 + 2*P z 3)*w^3 -
      3*U z*conj (P z 1 ^ 2 - P z 2)*w^2 + 6*U z*conj (P z 1)*w := by
  have hn (i) : z i ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; norm_num)
  simp [P, U, Labels, Fin.sum_univ_succ, Fin.prod_univ_succ, inv_conj hz]
  field_simp [hn]
  ring

set_option maxHeartbeats 1000000 in
private theorem cubic_bound (hs : size z ≤ 1) :
    ‖P z 1 ^ 3 - 3*P z 1*P z 2 + 2*P z 3‖ ≤ 6*size z := by
  have ha : 0 ≤ ‖P z 1‖ := norm_nonneg _
  have hb : 0 ≤ ‖P z 2‖ := norm_nonneg _
  have hc : 0 ≤ ‖P z 3‖ := norm_nonneg _
  have h1 : ‖P z 1‖ ≤ 1 := by unfold size at hs; linarith
  have hsq : ‖P z 1‖^2 ≤ 1 := by nlinarith
  have hcube : ‖P z 1‖^3 ≤ ‖P z 1‖ := by nlinarith [mul_nonneg ha (sub_nonneg.mpr hsq)]
  have hab : ‖P z 1‖ * ‖P z 2‖ ≤ ‖P z 2‖ := by nlinarith
  have h : ‖P z 1 ^ 3 - 3*P z 1*P z 2 + 2*P z 3‖ ≤
      ‖P z 1 ^ 3‖ + ‖3*P z 1*P z 2‖ + ‖2*P z 3‖ := by
    linarith [norm_add_le (P z 1 ^ 3 - 3*P z 1*P z 2) (2*P z 3),
      norm_sub_le (P z 1 ^ 3) (3*P z 1*P z 2)]
  simp only [norm_pow, norm_mul, RCLike.norm_ofNat] at h
  unfold size
  linarith

set_option maxHeartbeats 1000000 in
theorem near_sixth (hz : ∀ i, ‖z i‖ = 1) (i : Labels) :
    ‖z i ^ 6 + U z‖ ≤ 4 * size z := by
  by_cases hs : size z ≤ 1
  · have he := characteristic hz (z i)
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _), mul_zero, zero_add] at he
    have h2 : ‖P z 1 ^ 2 - P z 2‖ ≤ size z := by
      apply (norm_sub_le _ _).trans
      rw [norm_pow]
      unfold size at hs ⊢
      nlinarith [norm_nonneg (P z 1), norm_nonneg (P z 2), norm_nonneg (P z 3)]
    have hc := cubic_bound hs
    let a := 6*P z 1*z i^5
    let b := 3*(P z 1 ^ 2 - P z 2)*z i^4
    let c := (P z 1 ^ 3 - 3*P z 1*P z 2 + 2*P z 3)*z i^3
    let d := 3*U z*conj (P z 1 ^ 2 - P z 2)*z i^2
    let e := 6*U z*conj (P z 1)*z i
    have ht : ‖a-b+c-d+e‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ := by
      linarith [norm_add_le (a-b+c-d) e, norm_sub_le (a-b+c) d,
        norm_add_le (a-b) c, norm_sub_le a b]
    have he' : 6 * (z i ^ 6 + U z) = a-b+c-d+e := by simpa [a,b,c,d,e] using he
    rw [← he'] at ht
    simp only [a,b,c,d,e, norm_mul, norm_pow, RCLike.norm_ofNat, hz, U_unit hz,
      RCLike.norm_conj, one_pow, mul_one] at ht
    have ha : ‖P z 1‖ ≤ size z := by
      unfold size
      linarith [norm_nonneg (P z 2), norm_nonneg (P z 3)]
    linarith
  apply (norm_add_le _ _).trans
  rw [norm_pow, hz, U_unit hz]
  linarith [size_nn z]

private def phase (z : Labels → ℂ) := -U z
private theorem phase_unit (hz : ∀ i, ‖z i‖ = 1) : ‖phase z‖ = 1 := by
  simp [phase, U_unit hz]
private theorem near_phase (hz : ∀ i, ‖z i‖ = 1) (i) :
    ‖z i ^ 6 - phase z‖ ≤ 4 * size z := by simpa [phase] using near_sixth hz i

private theorem shift (hz : ∀ i, ‖z i‖ = 1) (m : ℕ) :
    ‖P z (m+6) - phase z * P z m‖ ≤ 24 * size z := by
  unfold P
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _ : Labels, 4 * size z := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [pow_add, mul_comm (phase z), ← mul_sub, norm_mul, norm_pow, hz, one_pow, one_mul]
      exact near_phase hz i
    _ = _ := by simp [Labels]; ring

private theorem reflected (hz : ∀ i, ‖z i‖ = 1) (m : ℕ) (hm : m ≤ 6) :
    ‖P z (6-m) - phase z * conj (P z m)‖ ≤ 24 * size z := by
  unfold P
  rw [map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _ : Labels, 4 * size z := by
      refine Finset.sum_le_sum fun i _ => ?_
      have e : z i ^ (6-m) = z i ^ 6 * conj (z i ^ m) := by
        rw [map_pow, inv_conj hz, inv_pow, ← div_eq_mul_inv]
        apply (eq_div_iff (pow_ne_zero _ (norm_ne_zero_iff.mp (by rw [hz]; norm_num)))).mpr
        rw [← pow_add, Nat.sub_add_cancel hm]
      rw [e, ← sub_mul, norm_mul, RCLike.norm_conj, norm_pow, hz, one_pow, mul_one]
      exact near_phase hz i
    _ = _ := by simp [Labels]; ring

theorem moment_bound (hz : ∀ i, ‖z i‖ = 1) (m : ℕ) (hm : ¬ 6 ∣ m) :
    ‖P z m‖ ≤ 7 * m * size z := by
  have h := size_nn z
  have h1 : ‖P z 1‖ ≤ size z := by
    unfold size
    linarith [norm_nonneg (P z 2), norm_nonneg (P z 3)]
  have h2 : ‖P z 2‖ ≤ size z := by
    unfold size
    linarith [norm_nonneg (P z 1), norm_nonneg (P z 3)]
  have h3 : ‖P z 3‖ ≤ size z := by
    unfold size
    linarith [norm_nonneg (P z 1), norm_nonneg (P z 2)]
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hu : m < 6
    · have hc (a : ℕ) (ha : a ≤ 6) : ‖P z (6-a)‖ ≤ 24 * size z + ‖P z a‖ := by
        have e := norm_le_norm_sub_add (P z (6-a)) (phase z * conj (P z a))
        have e' := e.trans (add_le_add_left (reflected hz a ha) _)
        simpa [norm_mul, phase_unit hz] using e'
      interval_cases m
      · exact (hm (dvd_zero _)).elim
      · push_cast; linarith
      · push_cast; linarith
      · push_cast; linarith
      · have ht := hc 2 (by decide)
        norm_num at ht ⊢
        linarith
      · have ht := hc 1 (by decide)
        norm_num at ht ⊢
        linarith
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hu)
    rw [add_comm] at hm ⊢
    have hr := ih r (by omega) (by omega)
    have e := norm_le_norm_sub_add (P z (r+6)) (phase z * P z r)
    rw [norm_mul, phase_unit hz, one_mul] at e
    push_cast
    linarith [shift hz r]

theorem multiple_bound (hz : ∀ i, ‖z i‖ = 1) (m : ℕ) (hm : 6 ∣ m) :
    ∃ u : ℂ, ∀ j, ‖z j ^ m - u‖ ≤ m * size z := by
  obtain ⟨q,rfl⟩ := hm
  refine ⟨phase z ^ q, fun j => ?_⟩
  rw [pow_mul]
  induction q with
  | zero => simp
  | succ q ih =>
    rw [pow_succ _ q, pow_succ (phase z) q, show (z j ^ 6)^q * z j^6 - phase z ^ q * phase z =
      (z j ^ 6)^q * (z j^6-phase z) + ((z j ^ 6)^q-phase z ^ q)*phase z by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul, norm_mul, norm_pow, norm_pow, hz, phase_unit hz, one_pow, one_pow, one_mul, mul_one]
    push_cast at ih ⊢
    linarith [near_phase hz j, size_nn z]

#print axioms size_nn
#print axioms P_bound
#print axioms U_unit
#print axioms characteristic
#print axioms near_sixth
#print axioms moment_bound
#print axioms multiple_bound
end Minilab.Conjectures.VonMisesCircle.Hexagon
