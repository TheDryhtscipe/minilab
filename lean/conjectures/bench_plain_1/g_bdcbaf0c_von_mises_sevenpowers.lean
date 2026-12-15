import conjectures.bench_plain_1.g_bdcbaf0c_von_mises_pairtrace

/-! The first three power sums control departure from a common seventh power. -/
noncomputable section
open Real
open scoped ComplexConjugate
namespace Minilab.Conjectures.VonMisesCircle.Heptagon
open Pentagon

abbrev Labels := Fin 7

def size (z : Labels → ℂ) := 3*‖P z 1‖ + 2*‖P z 2‖ + ‖P z 3‖
def U (z : Labels → ℂ) := ∏ i, z i
variable {z : Labels → ℂ}

theorem size_nn (z : Labels → ℂ) : 0 ≤ size z := by unfold size; positivity

theorem P_bound (hz : ∀ i, ‖z i‖ = 1) (m : ℕ) : ‖P z m‖ ≤ 7 := by
  apply (norm_sum_le _ _).trans
  simp [norm_pow, hz]

theorem U_unit (hz : ∀ i, ‖z i‖ = 1) : ‖U z‖ = 1 := by
  simp [U, norm_prod, hz]

private theorem inv_conj (hz : ∀ i, ‖z i‖ = 1) (i) : conj (z i) = (z i)⁻¹ := by
  apply left_inv_eq_right_inv _ (mul_inv_cancel₀ (norm_ne_zero_iff.mp (by rw [hz]; norm_num)))
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
  norm_num

set_option maxHeartbeats 16000000 in
theorem characteristic (hz : ∀ i, ‖z i‖ = 1) (w : ℂ) :
    6 * (w^7 - U z) = 6 * (∏ i, (w-z i)) +
      6*P z 1*w^6 - 3*(P z 1 ^ 2 - P z 2)*w^5 +
      (P z 1 ^ 3 - 3*P z 1*P z 2 + 2*P z 3)*w^4 -
      U z*conj (P z 1 ^ 3 - 3*P z 1*P z 2 + 2*P z 3)*w^3 +
      3*U z*conj (P z 1 ^ 2 - P z 2)*w^2 - 6*U z*conj (P z 1)*w := by
  have hn (i) : z i ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; norm_num)
  simp [P, U, Labels, Fin.sum_univ_succ, Fin.prod_univ_succ, inv_conj hz, map_ofNat]
  field_simp [hn]
  ring

set_option maxHeartbeats 1200000 in
theorem near_seventh (hz : ∀ i, ‖z i‖ = 1) (i : Labels) :
    ‖z i ^ 7 - U z‖ ≤ size z := by
  by_cases hs : size z ≤ 2
  · have he := characteristic hz (z i)
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _), mul_zero, zero_add] at he
    let a := 6*P z 1*z i^6
    let b := 3*(P z 1 ^ 2 - P z 2)*z i^5
    let c := (P z 1 ^ 3 - 3*P z 1*P z 2 + 2*P z 3)*z i^4
    let d := U z*conj (P z 1 ^ 3 - 3*P z 1*P z 2 + 2*P z 3)*z i^3
    let e := 3*U z*conj (P z 1 ^ 2 - P z 2)*z i^2
    let f := 6*U z*conj (P z 1)*z i
    have ht : ‖a-b+c-d+e-f‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ + ‖f‖ := by
      linarith [norm_sub_le (a-b+c-d+e) f, norm_add_le (a-b+c-d) e, norm_sub_le (a-b+c) d,
        norm_add_le (a-b) c, norm_sub_le a b]
    change 6 * (z i ^ 7 - U z) = a-b+c-d+e-f at he
    rw [← he] at ht
    have h2 := norm_sub_le (P z 1 ^ 2) (P z 2)
    have h3 := norm_add_le (P z 1 ^ 3 - 3*P z 1*P z 2) (2*P z 3)
    have h4 := norm_sub_le (P z 1 ^ 3) (3*P z 1*P z 2)
    simp only [a,b,c,d,e,f,norm_mul,norm_pow,RCLike.norm_ofNat,hz,U_unit hz,
      RCLike.norm_conj,one_pow,mul_one,one_mul] at ht h2 h3 h4
    have ha := norm_nonneg (P z 1)
    have hb := norm_nonneg (P z 2)
    have hc := norm_nonneg (P z 3)
    unfold size at hs ⊢
    have h1 : ‖P z 1‖ ≤ 2/3 := by linarith
    have hs2 : ‖P z 1‖^2 ≤ 2/3 * ‖P z 1‖ := by nlinarith
    have hs3 : ‖P z 1‖^3 ≤ ‖P z 1‖ := by
      nlinarith [mul_le_mul_of_nonneg_left hs2 ha]
    linarith [mul_le_mul_of_nonneg_right h1 hb]
  apply (norm_sub_le _ _).trans
  rw [norm_pow,hz,U_unit hz]
  linarith

private theorem shift (hz : ∀ i, ‖z i‖ = 1) (m : ℕ) :
    ‖P z (m+7) - U z * P z m‖ ≤ 7 * size z := by
  unfold P
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _ : Labels, size z := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [pow_add, mul_comm (U z), ← mul_sub, norm_mul, norm_pow, hz, one_pow, one_mul]
      exact near_seventh hz i
    _ = _ := by simp [Labels]

private theorem reflected (hz : ∀ i, ‖z i‖ = 1) (m : ℕ) (hm : m ≤ 7) :
    ‖P z (7-m) - U z * conj (P z m)‖ ≤ 7 * size z := by
  unfold P
  rw [map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _ : Labels, size z := by
      refine Finset.sum_le_sum fun i _ => ?_
      have e : z i ^ (7-m) = z i ^ 7 * conj (z i ^ m) := by
        rw [map_pow, inv_conj hz, inv_pow, ← div_eq_mul_inv]
        apply (eq_div_iff (pow_ne_zero _ (norm_ne_zero_iff.mp (by rw [hz]; norm_num)))).mpr
        rw [← pow_add, Nat.sub_add_cancel hm]
      rw [e, ← sub_mul, norm_mul, RCLike.norm_conj, norm_pow, hz, one_pow, mul_one]
      exact near_seventh hz i
    _ = _ := by simp [Labels]

private theorem first (z : Labels → ℂ) (a : ℕ) (ha : 1 ≤ a ∧ a ≤ 3) :
    ‖P z a‖ ≤ size z := by
  obtain ⟨l,u⟩ := ha
  unfold size
  interval_cases a <;> linarith [norm_nonneg (P z 1), norm_nonneg (P z 2), norm_nonneg (P z 3)]

theorem early (hz : ∀ i, ‖z i‖ = 1) (a : ℕ) (ha : 1 ≤ a ∧ a ≤ 3) :
    ‖P z (a+7)‖ ≤ 8*size z := by
  have h := norm_le_norm_sub_add (P z (a+7)) (U z * P z a)
  rw [norm_mul, U_unit hz, one_mul] at h
  linarith [shift hz a, first z a ha]

theorem moment_bound (hz : ∀ i, ‖z i‖ = 1) (m : ℕ) (hm : ¬ 7 ∣ m) :
    ‖P z m‖ ≤ 2 * m * size z := by
  have h := size_nn z
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hu : m < 7
    · have hc (a : ℕ) (ha : a ≤ 7) : ‖P z (7-a)‖ ≤ 7 * size z + ‖P z a‖ := by
        have e := norm_le_norm_sub_add (P z (7-a)) (U z * conj (P z a))
        have e' := e.trans (add_le_add_left (reflected hz a ha) _)
        simpa [norm_mul, U_unit hz] using e'
      by_cases hm' : m ≤ 3
      · have hl : 1 ≤ m := by omega
        have hl' : 1 ≤ (m:ℝ) := by exact_mod_cast hl
        nlinarith [first z m ⟨hl,hm'⟩]
      have he := hc (7-m) (by omega)
      rw [Nat.sub_sub_self (by omega : m ≤ 7)] at he
      have hl : 4 ≤ (m:ℝ) := by exact_mod_cast (show 4 ≤ m by omega)
      nlinarith [first z (7-m) (by omega)]
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hu)
    rw [add_comm] at hm ⊢
    have hr := ih r (by omega) (by omega)
    have e := norm_le_norm_sub_add (P z (r+7)) (U z * P z r)
    rw [norm_mul, U_unit hz, one_mul] at e
    push_cast
    linarith [shift hz r]

theorem multiple_bound (hz : ∀ i, ‖z i‖ = 1) (m : ℕ) (hm : 7 ∣ m) :
    ∃ u : ℂ, ∀ j, ‖z j ^ m - u‖ ≤ m * size z / 7 := by
  obtain ⟨q,rfl⟩ := hm
  refine ⟨U z ^ q, fun j => ?_⟩
  rw [pow_mul]
  induction q with
  | zero => simp
  | succ q ih =>
    rw [pow_succ _ q, pow_succ (U z) q, show (z j ^ 7)^q * z j^7 - U z ^ q * U z =
      (z j ^ 7)^q * (z j^7-U z) + ((z j ^ 7)^q-U z ^ q)*U z by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul, norm_mul, norm_pow, norm_pow, hz, U_unit hz, one_pow, one_pow, one_mul, mul_one]
    push_cast at ih ⊢
    linarith [near_seventh hz j, size_nn z]

#print axioms size_nn
#print axioms P_bound
#print axioms U_unit
#print axioms characteristic
#print axioms near_seventh
#print axioms early
#print axioms moment_bound
#print axioms multiple_bound
end Minilab.Conjectures.VonMisesCircle.Heptagon
