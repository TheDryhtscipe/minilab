import conjectures.bench_plain_1.g_bdcbaf0c_von_mises_sixtracebounds
import conjectures.bench_plain_1.g_bdcbaf0c_von_mises_tracepositive

/-! Bessel-weighted coercivity of the six-label stationary pair trace. -/
noncomputable section
open Real
open scoped ComplexConjugate
namespace Minilab.Conjectures.VonMisesCircle.Hexagon
open Pentagon
open Variation

variable {k : ℝ}

theorem decay (hk : 0 < k) (hu : k ≤ 2/3) (m : ℕ) :
    3 * m * weight k (m+1) ≤ weight k m := by
  have h := besselI_recurrence ((m:ℤ)+1) hk.ne'
  rw [add_sub_cancel_right] at h
  have e := (eq_div_iff hk.ne').mp (show besselI m k - besselI ((m:ℤ)+1+1) k =
      (2 * (↑((m:ℤ)+1) : ℝ) * besselI ((m:ℤ)+1) k) / k by rw [h]; ring)
  have ha : weight k (m+1) ≤ 2/3 * besselI m k := by
    unfold weight
    push_cast at e ⊢
    linarith [mul_pos hk (besselI_pos ((m:ℤ)+1+1) hk),
      mul_le_mul_of_nonneg_right hu (besselI_pos m hk).le]
  calc
    _ ≤ 3 * m * (2/3 * besselI m k) := mul_le_mul_of_nonneg_left ha (by positivity)
    _ = _ := by unfold weight; ring

private theorem first_weights (hk : 0 < k) (hu : k ≤ 2/3) :
    3 * weight k 2 ≤ weight k 1 ∧
    6 * weight k 3 ≤ weight k 2 ∧
    9 * weight k 4 ≤ weight k 3 ∧
    108 * weight k 5 ≤ weight k 3 ∧
    1620 * weight k 6 ≤ weight k 3 ∧
    29160 * weight k 7 ≤ weight k 3 ∧
    612360 * weight k 8 ≤ weight k 3 := by
  have h1 := decay hk hu 1
  have h2 := decay hk hu 2
  have h3 := decay hk hu 3
  have h4 := decay hk hu 4
  have h5 := decay hk hu 5
  have h6 := decay hk hu 6
  have h7 := decay hk hu 7
  have hpos (m : ℕ) (hm : 0 < m) := Pentagon.weight_pos hk m hm
  norm_num at h1 h2 h3 h4 h5 h6 h7
  refine ⟨by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith⟩

private theorem tail_decay (hk : 0 < k) (hu : k ≤ 2/3) (j : ℕ) :
    weight k (j+8) * ((↑(j+8:ℕ):ℝ)^3) ≤
      (512/612360 * weight k 3) * (1/10)^j := by
  induction j with
  | zero =>
    have h := (first_weights hk hu).2.2.2.2.2.2
    norm_num
    linarith
  | succ j ih =>
    let m := j+8
    have hm : 8 ≤ (m:ℝ) := by exact_mod_cast (show 8 ≤ m by omega)
    have h1 := decay hk hu m
    have hp := Pentagon.weight_pos hk (m+1) (by omega)
    have h2 : weight k (m+1) ≤ weight k m / 24 := by
      nlinarith [mul_nonneg (by linarith : 0 ≤ (m:ℝ)-8) hp.le]
    have h3 : ((↑(m+1:ℕ):ℝ)^3) ≤ 2*(m:ℝ)^3 := by
      push_cast
      calc
        _ ≤ (9/8*(m:ℝ))^3 := by gcongr; linarith
        _ ≤ _ := by linarith [show 0 ≤ (m:ℝ)^3 by positivity]
    rw [show j+1+8 = m+1 by unfold m; omega, pow_succ (1/10:ℝ) j]
    calc
      _ ≤ (weight k m / 24) * (2*(m:ℝ)^3) :=
        mul_le_mul h2 h3 (by positivity) (hp.le.trans h2)
      _ ≤ (weight k m * (m:ℝ)^3) * (1/10) := by
        have hw := Pentagon.weight_pos hk m (by omega)
        nlinarith [mul_nonneg hw.le (show 0 ≤ (m:ℝ)^3 by positivity)]
      _ ≤ _ := by
        rw [show m = j+8 by rfl, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right ih (by norm_num)

private theorem remainder {z : Labels → ℂ} (hz : ∀ i, ‖z i‖ = 1)
    (hk : 0 < k) (hu : k ≤ 2/3) {r : ℝ}
    (hs : HasSum (fun m => weight k m * D z m) r) :
    (∑ m ∈ Finset.range 8, weight k m * D z m) -
      1/2 * weight k 3 * size z^2 ≤ r := by
  have h := (hasSum_nat_add_iff' 8).mpr hs
  have g := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/10) (by norm_num)).mul_left
    (500 * (512/612360 * weight k 3) * size z^2)
  have hn := (h.add g).nonneg (by
    intro j
    have a := mul_le_mul_of_nonneg_left (tail_bound hz (j+8))
      (Pentagon.weight_pos hk (j+8) (by omega)).le
    have b := mul_le_mul_of_nonneg_right (tail_decay hk hu j) (sq_nonneg (size z))
    linarith)
  norm_num at hn
  have hw := Pentagon.weight_pos hk 3 (by decide)
  nlinarith [mul_nonneg hw.le (sq_nonneg (size z))]

private theorem remainder7 {z : Labels → ℂ} (hz : ∀ i, ‖z i‖ = 1)
    (hk : 0 < k) (hu : k ≤ 2/3) {r : ℝ}
    (hs : HasSum (fun m => weight k m * D z m) r) :
    (∑ m ∈ Finset.range 7, weight k m * D z m) -
      2/3 * weight k 3 * size z^2 ≤ r := by
  have h := remainder hz hk hu hs
  have hw7 := Pentagon.weight_pos hk 7 (by decide)
  have hw3 := Pentagon.weight_pos hk 3 (by decide)
  have h7 := mul_le_mul_of_nonneg_left (D_seven hz) hw7.le
  have he := (first_weights hk hu).2.2.2.2.2.1
  have hf := mul_le_mul_of_nonneg_right he (sq_nonneg (size z))
  rw [Finset.sum_range_succ] at h
  nlinarith [mul_nonneg hw3.le (sq_nonneg (size z))]

private theorem scalar_coercive (A B C : ℝ) :
    let S := A+B+C
    let Q := A^2+B^2+C^2
    1/10 * Q ≤ 48*A^2 + 18*B^2 + 3*C^2 - 2/3*Q -
      35/9*A*S - 1/9*B*C - 7/27*A*S - 28/135*B*S -
      1/270*C^2 - 2*Q := by
  dsimp
  nlinarith [sq_nonneg (A-B), sq_nonneg (16*A-C), sq_nonneg (4*B-C)]

set_option maxHeartbeats 1000000 in
theorem coercive {z : Labels → ℂ} (hz : ∀ i, ‖z i‖ = 1)
    (hk : 0 < k) (hu : k ≤ 2/3) {r : ℝ}
    (hs : HasSum (fun m => weight k m * D z m) r) :
    1/10 * weight k 3 *
      (‖P z 1‖^2 + ‖P z 2‖^2 + ‖P z 3‖^2) ≤ r := by
  let A := ‖P z 1‖
  let B := ‖P z 2‖
  let C := ‖P z 3‖
  let S := A+B+C
  let Q := A^2+B^2+C^2
  have hS : size z = S := rfl
  have hA : 0 ≤ A := norm_nonneg _
  have hB : 0 ≤ B := norm_nonneg _
  have hC : 0 ≤ C := norm_nonneg _
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hS2 : S^2 ≤ 3*Q := by
    dsimp [S,Q]
    nlinarith [sq_nonneg (A-B), sq_nonneg (A-C), sq_nonneg (B-C)]
  have hw1 := Pentagon.weight_pos hk 1 (by decide)
  have hw2 := Pentagon.weight_pos hk 2 (by decide)
  have hw3 := Pentagon.weight_pos hk 3 (by decide)
  have hw4 := Pentagon.weight_pos hk 4 (by decide)
  have hw5 := Pentagon.weight_pos hk 5 (by decide)
  have hw6 := Pentagon.weight_pos hk 6 (by decide)
  obtain ⟨h12,h23,h34,h35,h36,_,_⟩ := first_weights hk hu
  have w12 := mul_le_mul_of_nonneg_right h12 (sq_nonneg A)
  have w23A := mul_le_mul_of_nonneg_right h23 (sq_nonneg A)
  have w23B := mul_le_mul_of_nonneg_right h23 (sq_nonneg B)
  have w34 := mul_le_mul_of_nonneg_right h34 hQ
  have t5 : 0 ≤ 420*A*S + 12*B*C := by dsimp [S]; positivity
  have t6 : 0 ≤ 420*A*S + 336*B*S + 6*C^2 := by dsimp [S]; positivity
  have w35 := mul_le_mul_of_nonneg_right h35 t5
  have w36 := mul_le_mul_of_nonneg_right h36 t6
  have e1 : D z 1 = 5*A^2 := D_one z
  have e2 : 4*B^2-6*A^2 ≤ D z 2 := D_two hz
  have e3 : 3*C^2-6*A^2-6*B^2 ≤ D z 3 := D_three hz
  have e4 : -6*Q ≤ D z 4 := D_four hz
  have e5 : -420*A*S-12*B*C ≤ D z 5 := by simpa [← hS] using D_five hz
  have e6 : -420*A*S-336*B*S-6*C^2 ≤ D z 6 := by simpa [← hS] using D_six hz
  have d2 := mul_le_mul_of_nonneg_left e2 hw2.le
  have d3 := mul_le_mul_of_nonneg_left e3 hw3.le
  have d4 := mul_le_mul_of_nonneg_left e4 hw4.le
  have d5 := mul_le_mul_of_nonneg_left e5 hw5.le
  have d6 := mul_le_mul_of_nonneg_left e6 hw6.le
  have hr := remainder7 hz hk hu hs
  rw [hS] at hr
  have w0 : weight k 0 = 0 := by simp [weight]
  norm_num [Finset.sum_range_succ,w0,e1] at hr
  have hscalar := scalar_coercive A B C
  dsimp at hscalar
  have hscaled := mul_le_mul_of_nonneg_left hscalar hw3.le
  change 1/10 * weight k 3 * Q ≤ r
  nlinarith only [hr,hS2,hscaled,w12,w23A,w23B,w34,w35,w36,d2,d3,d4,d5,d6,
    hQ,hw1.le,hw2.le,hw3.le,hw4.le,hw5.le,hw6.le]

theorem vanish (hk : 0 < k) (hu : k ≤ 2/3) {x : Labels → ℝ}
    (hx : StablePairs k x) :
    P (points x) 1 = 0 ∧ P (points x) 2 = 0 ∧ P (points x) 3 = 0 := by
  obtain ⟨r,hr,hs⟩ := trace_nonpos hx
  have he := (coercive (unit x) hk hu hs).trans hr
  have h : ‖P (points x) 1‖^2 + ‖P (points x) 2‖^2 +
      ‖P (points x) 3‖^2 ≤ 0 := by
    have hw := Pentagon.weight_pos hk 3 (by decide)
    nlinarith [mul_nonneg (by norm_num : (0:ℝ) ≤ 1/10)
      (mul_nonneg hw.le (by positivity :
        0 ≤ ‖P (points x) 1‖^2 + ‖P (points x) 2‖^2 +
          ‖P (points x) 3‖^2))]
  constructor
  · apply norm_eq_zero.mp
    nlinarith [sq_nonneg (‖P (points x) 2‖), sq_nonneg (‖P (points x) 3‖)]
  constructor
  · apply norm_eq_zero.mp
    nlinarith [sq_nonneg (‖P (points x) 1‖), sq_nonneg (‖P (points x) 3‖)]
  · apply norm_eq_zero.mp
    nlinarith [sq_nonneg (‖P (points x) 1‖), sq_nonneg (‖P (points x) 2‖)]

#print axioms decay
#print axioms coercive
#print axioms vanish
end Minilab.Conjectures.VonMisesCircle.Hexagon
