import conjectures.bench_plain_1.g_bdcbaf0c_von_mises_pairtrace

/-! The first two power sums control departure from a common fifth power. -/
noncomputable section
open Real
open scoped ComplexConjugate
namespace Minilab.Conjectures.VonMisesCircle.Pentagon
open Variation

abbrev Labels := Fin 5

def size (z : Labels → ℂ) := ‖P z 1‖ + ‖P z 2‖
def U (z : Labels → ℂ) := ∏ i, z i
variable {z : Labels → ℂ}

theorem size_nn (z : Labels → ℂ) : 0 ≤ size z := by unfold size; positivity

theorem P_bound (hz : ∀ i, ‖z i‖ = 1) (m : ℕ) : ‖P z m‖ ≤ 5 := by
  apply (norm_sum_le _ _).trans
  simp [norm_pow, hz]

theorem U_unit (hz : ∀ i, ‖z i‖ = 1) : ‖U z‖ = 1 := by
  simp [U, norm_prod, hz]

private theorem inv_conj (hz : ∀ i, ‖z i‖ = 1) (i) : conj (z i) = (z i)⁻¹ := by
  apply left_inv_eq_right_inv _ (mul_inv_cancel₀ (norm_ne_zero_iff.mp (by rw [hz]; norm_num)))
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
  norm_num

set_option maxHeartbeats 3000000 in
private theorem characteristic (hz : ∀ i, ‖z i‖ = 1) (w : ℂ) :
    2 * (w^5 - U z) = 2 * (∏ i, (w-z i)) +
      (2*P z 1*w^4 - (P z 1 ^ 2 - P z 2)*w^3) +
      (U z * conj (P z 1 ^ 2 - P z 2) * w^2 - 2*U z*conj (P z 1)*w) := by
  have hn (i) : z i ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; norm_num)
  simp [P, U, Labels, Fin.sum_univ_succ, Fin.prod_univ_succ, inv_conj hz]
  field_simp [hn]
  ring

theorem near_fifth (hz : ∀ i, ‖z i‖ = 1) (i : Labels) :
    ‖z i ^ 5 - U z‖ ≤ 3 * size z := by
  by_cases h : size z ≤ 1
  · have he := characteristic hz (z i)
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _), mul_zero, zero_add] at he
    have hb : ‖P z 1 ^ 2 - P z 2‖ ≤ size z := by
      apply (norm_sub_le _ _).trans
      rw [norm_pow]
      unfold size at h ⊢
      nlinarith [norm_nonneg (P z 1), norm_nonneg (P z 2)]
    have hh := norm_add_le
      (2*P z 1*z i^4 - (P z 1 ^ 2 - P z 2)*z i^3)
      (U z * conj (P z 1 ^ 2 - P z 2) * z i^2 - 2*U z*conj (P z 1)*z i)
    rw [← he] at hh
    have e := hh.trans (add_le_add (norm_sub_le _ _) (norm_sub_le _ _))
    simp only [norm_mul, norm_pow, RCLike.norm_ofNat, hz, U_unit hz, RCLike.norm_conj,
      one_pow, one_mul, mul_one] at e
    have hp : ‖P z 1‖ ≤ size z := le_add_of_nonneg_right (norm_nonneg _)
    linarith
  apply (norm_sub_le _ _).trans
  rw [norm_pow, hz, U_unit hz]
  linarith

private theorem shift (hz : ∀ i, ‖z i‖ = 1) (m : ℕ) :
    ‖P z (m+5) - U z * P z m‖ ≤ 15 * size z := by
  unfold P
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _ : Labels, 3 * size z := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [pow_add, mul_comm (U z), ← mul_sub, norm_mul, norm_pow, hz, one_pow, one_mul]
      exact near_fifth hz i
    _ = _ := by simp [Labels]; ring

private theorem reflected (hz : ∀ i, ‖z i‖ = 1) (m : ℕ) (hm : m ≤ 5) :
    ‖P z (5-m) - U z * conj (P z m)‖ ≤ 15 * size z := by
  unfold P
  rw [map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _ : Labels, 3 * size z := by
      refine Finset.sum_le_sum fun i _ => ?_
      have e : z i ^ (5-m) = z i ^ 5 * conj (z i ^ m) := by
        rw [map_pow, inv_conj hz, inv_pow, ← div_eq_mul_inv]
        apply (eq_div_iff (pow_ne_zero _ (norm_ne_zero_iff.mp (by rw [hz]; norm_num)))).mpr
        rw [← pow_add, Nat.sub_add_cancel hm]
      rw [e, ← sub_mul, norm_mul, RCLike.norm_conj, norm_pow, hz, one_pow, mul_one]
      exact near_fifth hz i
    _ = _ := by simp [Labels]; ring

theorem moment_bound (hz : ∀ i, ‖z i‖ = 1) (m : ℕ) (hm : ¬ 5 ∣ m) :
    ‖P z m‖ ≤ 6 * m * size z := by
  have h := size_nn z
  have h1 : ‖P z 1‖ ≤ size z := le_add_of_nonneg_right (norm_nonneg _)
  have h2 : ‖P z 2‖ ≤ size z := le_add_of_nonneg_left (norm_nonneg _)
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hu : m < 5
    · have hc (a : ℕ) (ha : a ≤ 5) : ‖P z (5-a)‖ ≤ 15 * size z + ‖P z a‖ := by
        have e := norm_le_norm_sub_add (P z (5-a)) (U z * conj (P z a))
        have e' := e.trans (add_le_add_left (reflected hz a ha) _)
        simpa [norm_mul, U_unit hz] using e'
      interval_cases m
      · exact (hm (dvd_zero _)).elim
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
    have e := norm_le_norm_sub_add (P z (r+5)) (U z * P z r)
    rw [norm_mul, U_unit hz, one_mul] at e
    push_cast
    linarith [shift hz r]

theorem multiple_bound (hz : ∀ i, ‖z i‖ = 1) (m : ℕ) (hm : 5 ∣ m) :
    ∃ u : ℂ, ∀ j, ‖z j ^ m - u‖ ≤ m * size z := by
  obtain ⟨q,rfl⟩ := hm
  refine ⟨U z ^ q, fun j => ?_⟩
  rw [pow_mul]
  induction q with
  | zero => simp
  | succ q ih =>
    rw [pow_succ _ q, pow_succ (U z) q, show (z j ^ 5)^q * z j^5 - U z ^ q * U z =
      (z j ^ 5)^q * (z j^5-U z) + ((z j ^ 5)^q-U z ^ q)*U z by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul, norm_mul, norm_pow, norm_pow, hz, U_unit hz, one_pow, one_pow, one_mul, mul_one]
    push_cast at ih ⊢
    linarith [near_fifth hz j, size_nn z]

#print axioms size_nn
#print axioms P_bound
#print axioms U_unit
#print axioms near_fifth
#print axioms moment_bound
#print axioms multiple_bound
end Minilab.Conjectures.VonMisesCircle.Pentagon
