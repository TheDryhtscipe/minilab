import conjectures.bench_plain_1.g_bdcbaf0c_von_mises_tracebounds

/-! Control the infinite weighted sum without truncation. -/
noncomputable section
open Real
open scoped ComplexConjugate
namespace Minilab.Conjectures.VonMisesCircle.Pentagon
open Variation

variable {k : ℝ}

theorem weight_pos (hk : 0 < k) (m : ℕ) (hm : 0 < m) : 0 < weight k m :=
  mul_pos (by positivity) (besselI_pos _ hk)

theorem decay (hk : 0 < k) (hu : k ≤ 7/20) (m : ℕ) :
    40 * m * weight k (m+1) ≤ 7 * weight k m := by
  have h := besselI_recurrence ((m:ℤ)+1) hk.ne'
  rw [add_sub_cancel_right] at h
  have e := (eq_div_iff hk.ne').mp (show besselI m k - besselI ((m:ℤ)+1+1) k =
      (2 * (↑((m:ℤ)+1) : ℝ) * besselI ((m:ℤ)+1) k) / k by rw [h]; ring)
  have ha : weight k (m+1) ≤ 7/20 * besselI m k := by
    unfold weight
    push_cast at e ⊢
    linarith [mul_pos hk (besselI_pos ((m:ℤ)+1+1) hk),
      mul_le_mul_of_nonneg_right hu (besselI_pos m hk).le]
  calc
    _ ≤ 40 * m * (7/20 * besselI m k) := mul_le_mul_of_nonneg_left ha (by positivity)
    _ = _ := by unfold weight; ring

private theorem first_weights (hk : 0 < k) (hu : k ≤ 7/20) :
    5 * weight k 2 ≤ weight k 1 ∧ weight k 3 ≤ 9/100 * weight k 2 ∧
    weight k 4 ≤ 6/1000 * weight k 2 ∧ weight k 5 ≤ 27/100000 * weight k 2 ∧
    weight k 6 ≤ 1/100000 * weight k 2 := by
  have h1 := decay hk hu 1
  have h2 := decay hk hu 2
  have h3 := decay hk hu 3
  have h4 := decay hk hu 4
  have h5 := decay hk hu 5
  norm_num at h1 h2 h3 h4 h5
  have h := weight_pos hk 2 (by decide)
  constructor
  · linarith
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

private theorem tail_decay (hk : 0 < k) (hu : k ≤ 7/20) (j : ℕ) :
    weight k (j+6) * ((↑(j+6:ℕ):ℝ)^3) ≤ (216/100000 * weight k 2) * (1/10)^j := by
  induction j with
  | zero =>
    have h := (first_weights hk hu).2.2.2.2
    norm_num
    linarith
  | succ j ih =>
    let m := j+6
    have hm : 6 ≤ (m:ℝ) := by exact_mod_cast (show 6 ≤ m by omega)
    have h1 := decay hk hu m
    have hp := weight_pos hk (m+1) (by omega)
    have h2 : weight k (m+1) ≤ weight k m / 20 := by nlinarith [weight_pos hk m (by omega)]
    have h3 : ((↑(m+1:ℕ):ℝ)^3) ≤ 2*(m:ℝ)^3 := by
      push_cast
      calc
        _ ≤ (7/6*(m:ℝ))^3 := by gcongr; linarith
        _ ≤ _ := by linarith [show 0 ≤ (m:ℝ)^3 by positivity]
    rw [show j+1+6 = m+1 by unfold m; omega, pow_succ (1/10:ℝ) j]
    calc
      _ ≤ (weight k m / 20) * (2*(m:ℝ)^3) :=
        mul_le_mul h2 h3 (by positivity) (hp.le.trans h2)
      _ = (weight k (j+6) * (↑(j+6:ℕ):ℝ)^3) * (1/10) := by unfold m; ring
      _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right ih (by norm_num)

private theorem remainder {z : Labels → ℂ} (hz : ∀ i, ‖z i‖ = 1)
    (hk : 0 < k) (hu : k ≤ 7/20) {r : ℝ}
    (hs : HasSum (fun m => weight k m * D z m) r) :
    (∑ m ∈ Finset.range 6, weight k m * D z m) - 3/5 * weight k 2 * size z^2 ≤ r := by
  have h := (hasSum_nat_add_iff' 6).mpr hs
  have g := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/10) (by norm_num)).mul_left
    (250 * (216/100000 * weight k 2) * size z^2)
  have hn := (h.add g).nonneg (by
    intro j
    have a := mul_le_mul_of_nonneg_left (tail_bound hz (j+6)) (weight_pos hk (j+6) (by omega)).le
    have b := mul_le_mul_of_nonneg_right (tail_decay hk hu j) (sq_nonneg (size z))
    linarith)
  norm_num at hn
  linarith

set_option maxHeartbeats 800000 in
theorem coercive {z : Labels → ℂ} (hz : ∀ i, ‖z i‖ = 1)
    (hk : 0 < k) (hu : k ≤ 7/20) {r : ℝ}
    (hs : HasSum (fun m => weight k m * D z m) r) :
    weight k 2 * (‖P z 1‖^2 + ‖P z 2‖^2) ≤ r := by
  obtain ⟨h1,h3,h4,h5,_⟩ := first_weights hk hu
  have h := remainder hz hk hu hs
  have hw := weight_pos hk 2 (by decide)
  have e1 := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖P z 1‖)
  have e2 := mul_le_mul_of_nonneg_left (D_two hz) hw.le
  have e3 := mul_le_mul_of_nonneg_left (D_three hz) (weight_pos hk 3 (by decide)).le
  have e4 := mul_le_mul_of_nonneg_left (D_four hz) (weight_pos hk 4 (by decide)).le
  have e5 := mul_le_mul_of_nonneg_left (D_five hz) (weight_pos hk 5 (by decide)).le
  have f3 := mul_le_mul_of_nonneg_right h3 (sq_nonneg ‖P z 1‖)
  have f4 := mul_le_mul_of_nonneg_right h4 (sq_nonneg ‖P z 1‖)
  have g4 := mul_le_mul_of_nonneg_right h4 (sq_nonneg ‖P z 2‖)
  have f5 := mul_le_mul_of_nonneg_right h5 (sq_nonneg (size z))
  have sz : size z^2 ≤ 2*(‖P z 1‖^2 + ‖P z 2‖^2) := by
    unfold size
    linarith [sq_nonneg (‖P z 1‖-‖P z 2‖)]
  have f := mul_le_mul_of_nonneg_left sz hw.le
  have hz0 : weight k 0 = 0 := by simp [weight]
  norm_num [Finset.sum_range_succ,hz0,D_one] at h
  linarith only [h,e1,e2,e3,e4,e5,f3,f4,g4,f5,f,
    mul_nonneg hw.le (sq_nonneg ‖P z 1‖), mul_nonneg hw.le (sq_nonneg ‖P z 2‖)]

theorem vanish (hk : 0 < k) (hu : k ≤ 7/20) {x : Labels → ℝ} (hx : StablePairs k x) :
    P (points x) 1 = 0 ∧ P (points x) 2 = 0 := by
  obtain ⟨r,hr,hs⟩ := trace_nonpos hx
  have he := (coercive (unit x) hk hu hs).trans hr
  have h := nonpos_of_mul_nonpos_right he (weight_pos hk 2 (by decide))
  constructor
  · exact norm_eq_zero.mp (by nlinarith [sq_nonneg ‖P (points x) 2‖])
  · exact norm_eq_zero.mp (by nlinarith [sq_nonneg ‖P (points x) 1‖])

#print axioms weight_pos
#print axioms decay
#print axioms coercive
#print axioms vanish
end Minilab.Conjectures.VonMisesCircle.Pentagon
