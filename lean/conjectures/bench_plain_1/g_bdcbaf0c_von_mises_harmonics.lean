import conjectures.bench_plain_1.g_bdcbaf0c_von_mises_part_b
import conjectures.bench_plain_1.g_bdcbaf0c_von_mises_curvature

/-! Sine and cosine expansions from the original integral coefficients. -/
noncomputable section
open Real
open scoped ComplexConjugate
namespace Minilab.Conjectures.VonMisesCircle.Pentagon
open Variation

def weight (k : ℝ) (m : ℕ) := 2 * (m:ℝ) * besselI m k

private theorem series (k t : ℝ) (j : ℕ) (hj : j = 1 ∨ j = 2)
    (hab : (0:ℝ) < 0+2*π) :
    HasSum (fun m : ℤ => fourierCoeffOn hab (Psi k j) m *
      Complex.exp ((m:ℂ) * t * Complex.I)) (Psi k j t) := by
  let _ : Fact (0 < 2*π) := ⟨two_pi_pos⟩
  have hp : Function.Periodic (Psi k j) (2*π) := fun a => congrArg Complex.ofReal (psi_periodic k j a)
  let F : C(AddCircle (2*π), ℂ) := ⟨AddCircle.liftIco (2*π) 0 (Psi k j),
    AddCircle.liftIco_continuous (hp 0).symm (Psi_continuous k j).continuousOn⟩
  have hc : fourierCoeff F = fourierCoeffOn hab (Psi k j) := by
    funext m
    exact fourierCoeff_liftIco_eq (Psi k j) m
  have hs : Summable (fourierCoeff F) := by
    rw [hc]
    apply Summable.of_norm_bounded (Gcoeff_summable k hab).norm
    intro m
    rw [Gcoeff, coeff_iter, norm_mul, norm_mul, norm_pow, norm_pow, norm_mul, Complex.norm_I,
      one_mul, Complex.norm_intCast]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rcases hj with rfl | rfl
    · rw [pow_one]
      by_cases h : m = 0
      · simp [h]
      have : (1:ℝ) ≤ |(m:ℝ)| := by exact_mod_cast (show (1:ℤ) ≤ |m| by rw [abs_eq_max_neg]; omega)
      nlinarith
    · exact le_rfl
  have h := has_pointwise_sum_fourier_series_of_summable hs (t : AddCircle (2*π))
  have ht : F (t : AddCircle (2*π)) = Psi k j t := by
    obtain ⟨a,ha,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos t 0
    have e : (↑(t - a • (2*π) : ℝ) : AddCircle (2*π)) = (t : AddCircle (2*π)) := by
      rw [AddCircle.coe_sub, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, sub_zero]
    rw [← e]
    change AddCircle.liftIco _ _ (Psi k j) _ = _
    rw [AddCircle.liftIco_coe_apply ha, zsmul_eq_mul, sub_eq_add_neg, ← neg_mul, ← Int.cast_neg]
    exact hp.int_mul (-a) t
  rw [hc, ht] at h
  convert h using 1
  funext m
  rw [smul_eq_mul, fourier_coe_apply]
  have hπ : (π:ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  push_cast
  congr 2
  field_simp

private theorem wave_re (m : ℤ) (t : ℝ) :
    (Complex.exp ((m:ℂ)*t*Complex.I)).re = cos (m*t) := by
  simpa only [Complex.ofReal_mul, Complex.ofReal_intCast] using
    Complex.exp_ofReal_mul_I_re ((m:ℝ)*t)

private theorem wave_im (m : ℤ) (t : ℝ) :
    (Complex.exp ((m:ℂ)*t*Complex.I)).im = sin (m*t) := by
  simpa only [Complex.ofReal_mul, Complex.ofReal_intCast] using
    Complex.exp_ofReal_mul_I_im ((m:ℝ)*t)

set_option maxHeartbeats 800000 in
theorem force_series (k t : ℝ) :
    HasSum (fun m : ℕ => weight k m * sin (m*t)) (-force k t) := by
  have hab : (0:ℝ) < 0+2*π := by positivity
  have h := Complex.hasSum_re ((series k (-t) 1 (Or.inl rfl) hab).sub
    (series k t 1 (Or.inl rfl) hab))
  have hn : HasSum (fun m : ℤ => 2 * (m:ℝ) * besselI m k * sin (m*t)) (-2 * force k t) := by
    convert h using 1
    · funext m
      rw [show (m:ℂ) * ↑(-t) * Complex.I = -((m:ℂ)*t*Complex.I) by push_cast; ring,
        show Complex.exp (-((m:ℂ)*t*Complex.I)) = conj (Complex.exp ((m:ℂ)*t*Complex.I)) by
          rw [← Complex.exp_conj]; simp, coeff_iter]
      simp only [pow_one, Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.conj_re,
        Complex.conj_im, Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im,
        coeff_re, wave_re, wave_im]
      ring
    · have e (x) : psi k 1 x = force k x := by
        rw [← (kernelD k x).deriv]; simp [psi, iteratedDeriv_succ]; rfl
      simp only [Complex.sub_re, Psi, Complex.ofReal_re, e]
      unfold force
      rw [cos_neg, sin_neg]
      ring
  convert hn.nat_add_neg.mul_left (1/2:ℝ) using 1
  · funext m
    simp only [weight, besselI_neg_idx, Int.cast_neg, Int.cast_natCast, neg_mul, sin_neg]
    ring
  · simp

set_option maxHeartbeats 800000 in
theorem bend_series (k t : ℝ) :
    HasSum (fun m : ℕ => weight k m * (m * cos (m*t))) (-curvature k t) := by
  have hab : (0:ℝ) < 0+2*π := by positivity
  have h := Complex.hasSum_re ((series k (-t) 2 (Or.inr rfl) hab).add
    (series k t 2 (Or.inr rfl) hab))
  have hn : HasSum (fun m : ℤ => -2 * (m:ℝ)^2 * besselI m k * cos (m*t)) (2 * curvature k t) := by
    convert h using 1
    · funext m
      rw [show (m:ℂ) * ↑(-t) * Complex.I = -((m:ℂ)*t*Complex.I) by push_cast; ring,
        show Complex.exp (-((m:ℂ)*t*Complex.I)) = conj (Complex.exp ((m:ℂ)*t*Complex.I)) by
          rw [← Complex.exp_conj]; simp, coeff_iter]
      simp only [sq, Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.conj_re,
        Complex.conj_im, Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im,
        coeff_re, wave_re, wave_im]
      ring
    · simp only [Complex.add_re, Psi, Complex.ofReal_re, psi_two, curvature, cos_neg, sin_neg]
      ring
  convert hn.nat_add_neg.mul_left (-1/2:ℝ) using 1
  · funext m
    simp only [weight, besselI_neg_idx, Int.cast_neg, Int.cast_natCast, neg_mul, cos_neg]
    ring
  · simp; ring

#print axioms force_series
#print axioms bend_series
end Minilab.Conjectures.VonMisesCircle.Pentagon
