import conjectures.bench_plain_1.g_bdcbaf0c_von_mises_operator

/-! doc-7jg Theorem 1. The series runs over all integers, for arbitrary real lifts. -/
noncomputable section
open Real
open scoped ComplexConjugate
namespace Minilab.Conjectures.VonMisesCircle.Density
open Variation
variable {n : ℕ}

def ph (m : ℤ) (x : ℝ) := Complex.exp ((m : ℂ) * x * Complex.I)
def moment (x v : Fin n → ℝ) (m : ℤ) := ∑ i, (v i : ℂ) * ph m (x i)
def quadratic (k : ℝ) (x v : Fin n → ℝ) :=
  ∑ i, ∑ j, v i * v j * curvature k (x i - x j)

private theorem kernel_series (k t : ℝ) (hab : (0:ℝ) < 0+2*π) :
    HasSum (fun m : ℤ => fourierCoeffOn hab (Gfun k) m * ph m t)
      (-(curvature k t : ℂ)) := by
  let : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
  let F : C(AddCircle (2 * π), ℂ) :=
    ⟨AddCircle.liftIco (2 * π) 0 (Gfun k),
      AddCircle.liftIco_continuous (Gfun_periodic k) (Gfun_continuous k).continuousOn⟩
  have hFc : fourierCoeff F = fourierCoeffOn hab (Gfun k) := by
    funext m
    exact fourierCoeff_liftIco_eq (Gfun k) m
  have hsum : Summable (fourierCoeff F) := by rw [hFc]; exact Gcoeff_summable k hab
  have h := has_pointwise_sum_fourier_series_of_summable hsum (t : AddCircle (2 * π))
  have hF : F (t : AddCircle (2*π)) = -(curvature k t : ℂ) := by
    obtain ⟨a,ha,_⟩ := existsUnique_sub_zsmul_mem_Ico Real.two_pi_pos t 0
    have he : (↑(t - a • (2*π) : ℝ) : AddCircle (2*π)) = (t : AddCircle (2*π)) := by
      rw [AddCircle.coe_sub, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, sub_zero]
    rw [← he]
    change AddCircle.liftIco _ _ (Gfun k) _ = _
    rw [AddCircle.liftIco_coe_apply ha, Gfun, Psi, psi_two, zsmul_eq_mul,
      cos_sub_int_mul_two_pi, sin_sub_int_mul_two_pi, curvature]
    push_cast
    ring
  rw [hFc, hF] at h
  convert h using 1
  funext m
  rw [smul_eq_mul, fourier_coe_apply, ph]
  have hp : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  push_cast
  congr 2
  field_simp

private theorem pair_phase (m : ℤ) (x y : ℝ) :
    ph m (x-y) = ph m x * conj (ph m y) := by
  unfold ph
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_intCast]
  push_cast
  ring

private theorem moment_sq (x v : Fin n → ℝ) (m : ℤ) :
    (∑ i, ∑ j, ((v i * v j : ℝ) : ℂ) * ph m (x i - x j)) =
      (↑(‖moment x v m‖ ^ 2) : ℂ) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  unfold moment
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pair_phase, map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
  ring

theorem quadratic_series (k : ℝ) (x v : Fin n → ℝ) :
    HasSum (fun m : ℤ => (m:ℝ)^2 * besselI m k * ‖moment x v m‖^2) (-quadratic k x v) := by
  have hab : (0 : ℝ) < 0 + 2*π := by positivity
  let g := fourierCoeffOn hab (Gfun k)
  have h (i j : Fin n) : HasSum
      (fun m : ℤ => g m * (((v i * v j : ℝ) : ℂ) * ph m (x i-x j)))
      (-((v i*v j*curvature k (x i-x j) : ℝ) : ℂ)) := by
    convert (kernel_series k (x i-x j) hab).mul_left (↑(v i*v j : ℝ) : ℂ) using 1
    · funext m
      unfold g
      ring
    · push_cast
      ring
  have hs := hasSum_sum (s := Finset.univ) (fun i _ =>
    hasSum_sum (s := Finset.univ) (fun j _ => h i j))
  simp_rw [← Finset.mul_sum, moment_sq, Finset.sum_neg_distrib, ← Complex.ofReal_sum] at hs
  have hr := Complex.hasSum_re hs
  convert hr using 1
  · funext m
    have e : (g m).re = (m:ℝ)^2 * besselI m k := by
      unfold g
      rw [Gcoeff, show (m:ℂ)^2 = (↑((m:ℝ)^2) : ℂ) by push_cast; rfl,
        Complex.re_ofReal_mul, coeff_re]
    rw [mul_comm (g m), Complex.re_ofReal_mul, e, mul_comm]
  · simp [quadratic]

theorem nonpositive {k : ℝ} (hk : 0 < k) (x v : Fin n → ℝ) : quadratic k x v ≤ 0 := by
  have h := quadratic_series k x v
  exact neg_nonneg.mp (h.nonneg fun m =>
    mul_nonneg (mul_nonneg (sq_nonneg _) (besselI_pos m hk).le) (sq_nonneg _))

#print axioms quadratic_series
#print axioms nonpositive

/-- An annihilating polynomial proves the finite power-sum step even with repeats. -/
theorem power_witness (hn : 0 < n) (z : Fin n → ℂ) (hz : ∀ i, z i ≠ 0) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧ ∑ i, z i ^ m ≠ 0 := by
  by_contra! h
  have eq (s : Finset (Fin n)) (m : ℕ) (hm : m + s.card ≤ n) :
      (∑ i, z i ^ m * ∏ j ∈ s, (z i - z j)) =
        (∑ i, z i ^ m) * ∏ j ∈ s, (-z j) := by
    induction s using Finset.induction_on generalizing m with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.card_insert_of_notMem ha] at hm
      have term (i) : z i ^ m * ∏ j ∈ insert a s, (z i - z j) =
          z i ^ (m+1) * (∏ j ∈ s, (z i-z j)) -
          z a * (z i ^ m * ∏ j ∈ s, (z i-z j)) := by
        rw [Finset.prod_insert ha, pow_succ]
        ring
      simp_rw [term]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ih (m+1) (by omega),
        ih m (by omega), h (m+1) (by omega) (by omega), Finset.prod_insert ha]
      ring
  have e := eq Finset.univ 0 (by simp)
  have hzero (i : Fin n) : ∏ j, (z i - z j) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
  have hp : (∏ j, -z j) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => neg_ne_zero.mpr (hz i)
  have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  simp [hzero, hp, hn'] at e

theorem density_witness (hn : 0 < n) (x : Fin n → ℝ) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧ moment x (fun _ => 1) m ≠ 0 := by
  obtain ⟨m,h1,h2,h3⟩ := power_witness hn (fun i => Complex.exp (x i * Complex.I))
    (fun i => Complex.exp_ne_zero _)
  refine ⟨m,h1,h2,?_⟩
  simpa [moment, ph, mul_assoc, Complex.exp_natCast_mul] using h3

theorem potential_series (k : ℝ) (x : Fin n → ℝ) :
    HasSum (fun m : ℤ => (m:ℝ)^2 * besselI m k * ‖moment x (fun _ => 1) m‖^2)
      (-(∑ i, deriv (deriv (potential k x)) (x i))) := by
  simpa only [potentialD2, quadratic, one_mul] using quadratic_series k x (fun _ => 1)

theorem potential_sum_negative (hn : 0 < n) {k : ℝ} (hk : 0 < k) (x : Fin n → ℝ) :
    (∑ i, deriv (deriv (potential k x)) (x i)) < 0 := by
  obtain ⟨m,h1,_,hm⟩ := density_witness hn x
  have h := potential_series k x
  have he := h.summable.le_tsum (m:ℤ) (fun j _ =>
    mul_nonneg (mul_nonneg (sq_nonneg _) (besselI_pos j hk).le) (sq_nonneg _))
  rw [h.tsum_eq] at he
  have hp : 0 < ((m:ℤ):ℝ) := by exact_mod_cast (show 0 < m by omega)
  exact neg_pos.mp (lt_of_lt_of_le
    (mul_pos (mul_pos (sq_pos_of_pos hp) (besselI_pos _ hk))
      (sq_pos_of_pos (norm_pos_iff.mpr hm))) he)

theorem all_repeated (hn : 0 < n) {k : ℝ} (hk : 0 < k) (x : Fin n → ℝ)
    (hd : ∀ i, ∃ j, i ≠ j ∧ SameSite (x i) (x j)) :
    ∃ a b, a ≠ b ∧ SameSite (x a) (x b) ∧ deriv (deriv (potential k x)) (x a) < 0 := by
  by_contra! h
  apply (potential_sum_negative hn hk x).not_ge
  refine Finset.sum_nonneg fun i _ => ?_
  obtain ⟨j,hj,hs⟩ := hd i
  exact h i j hj hs

#print axioms power_witness
#print axioms density_witness
#print axioms potential_series
#print axioms potential_sum_negative
#print axioms all_repeated
end Minilab.Conjectures.VonMisesCircle.Density
