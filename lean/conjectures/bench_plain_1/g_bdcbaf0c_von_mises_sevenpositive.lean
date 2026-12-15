import conjectures.bench_plain_1.g_bdcbaf0c_von_mises_seventail
import conjectures.bench_plain_1.g_bdcbaf0c_von_mises_sevenmatrix

/-! For 0 < κ ≤ 2 combine the finite form with the entire Bessel tail. -/
noncomputable section
open Real
open scoped ComplexConjugate
namespace Minilab.Conjectures.VonMisesCircle.Heptagon
open Pentagon Variation

variable {z : Labels → ℂ}
variable {k : ℝ}

theorem weight_pos (hk : 0 < k) (m : ℕ) (hm : 0 < m) : 0 < weight k m :=
  mul_pos (by positivity) (besselI_pos _ hk)

theorem decay (hk : 0 < k) (hu : k ≤ 2) (m : ℕ) :
    (m:ℝ) * weight k (m+1) ≤ weight k m := by
  have h := besselI_recurrence ((m:ℤ)+1) hk.ne'
  rw [add_sub_cancel_right] at h
  have e := (eq_div_iff hk.ne').mp (show besselI m k - besselI ((m:ℤ)+1+1) k =
      (2 * (↑((m:ℤ)+1) : ℝ) * besselI ((m:ℤ)+1) k) / k by rw [h]; ring)
  have ha : weight k (m+1) ≤ 2 * besselI m k := by
    unfold weight
    push_cast at e ⊢
    linarith [mul_pos hk (besselI_pos ((m:ℤ)+1+1) hk),
      mul_le_mul_of_nonneg_right hu (besselI_pos m hk).le]
  calc
    _ ≤ (m:ℝ) * (2 * besselI m k) := mul_le_mul_of_nonneg_left ha (by positivity)
    _ = _ := by unfold weight; ring

private theorem later (hk : 0 < k) (hu : k ≤ 2) :
    7 * weight k 8 ≤ weight k 7 ∧ 56 * weight k 9 ≤ weight k 7 ∧
    504 * weight k 10 ≤ weight k 7 ∧ 5040 * weight k 11 ≤ weight k 7 := by
  have a := decay hk hu 7
  have b := decay hk hu 8
  have c := decay hk hu 9
  have d := decay hk hu 10
  norm_num at a b c d
  exact ⟨a,by linarith,by linarith,by linarith⟩

private theorem tail_decay (hk : 0 < k) (hu : k ≤ 2) (j : ℕ) :
    weight k (j+11) * ((↑(j+11:ℕ):ℝ)^3) ≤ (1331/5040 * weight k 7) * (1/5)^j := by
  induction j with
  | zero =>
    have h := (later hk hu).2.2.2
    norm_num
    linarith
  | succ j ih =>
    let m := j+11
    have hm : 11 ≤ (m:ℝ) := by exact_mod_cast (show 11 ≤ m by omega)
    have h1 := decay hk hu m
    have hp := weight_pos hk (m+1) (by omega)
    have h2 : weight k (m+1) ≤ weight k m / 10 := by nlinarith [weight_pos hk m (by omega)]
    have h3 : ((↑(m+1:ℕ):ℝ)^3) ≤ 2*(m:ℝ)^3 := by
      push_cast
      calc
        _ ≤ (12/11*(m:ℝ))^3 := by gcongr; linarith
        _ ≤ _ := by linarith [show 0 ≤ (m:ℝ)^3 by positivity]
    rw [show j+1+11 = m+1 by unfold m; omega, pow_succ (1/5:ℝ) j]
    calc
      _ ≤ (weight k m / 10) * (2*(m:ℝ)^3) :=
        mul_le_mul h2 h3 (by positivity) (hp.le.trans h2)
      _ = (weight k (j+11) * (↑(j+11:ℕ):ℝ)^3) * (1/5) := by unfold m; ring
      _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right ih (by norm_num)

private theorem remainder {z : Labels → ℂ} (hz : ∀ i, ‖z i‖ = 1)
    (hk : 0 < k) (hu : k ≤ 2) {r : ℝ}
    (hs : HasSum (fun m => weight k m * D z m) r) :
    (∑ m ∈ Finset.range 11, weight k m * D z m) - 15/1000 * 720 * weight k 7 * size z^2 ≤ r := by
  have h := (hasSum_nat_add_iff' 11).mpr hs
  have g := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/5) (by norm_num)).mul_left
    (32 * (1331/5040 * weight k 7) * size z^2)
  have hn := (h.add g).nonneg (by
    intro j
    have a := mul_le_mul_of_nonneg_left (tail_bound hz (j+11)) (weight_pos hk (j+11) (by omega)).le
    have b := mul_le_mul_of_nonneg_right (tail_decay hk hu j) (sq_nonneg (size z))
    linarith)
  norm_num at hn
  linarith [mul_nonneg (weight_pos hk 7 (by decide)).le (sq_nonneg (size z))]

set_option maxHeartbeats 1800000 in
theorem coercive (hz : ∀ i, ‖z i‖ = 1) (hk : 0 < k) (hu : k ≤ 2) {r : ℝ}
    (hs : HasSum (fun m => weight k m * D z m) r) :
    36*weight k 7 * (‖P z 1‖^2 + ‖P z 2‖^2 + ‖P z 3‖^2) ≤ r := by
  have hp := weight_pos hk 7 (by decide)
  have h := remainder hz hk hu hs
  have hz0 : weight k 0 = 0 := by simp [weight]
  norm_num [Finset.sum_range_succ,hz0] at h
  have hf := finite hz (weight k 1) (weight k 2) (weight k 3)
    (weight k 4) (weight k 5) (weight k 6) (weight k 7)
    (by simpa using decay hk hu 1)
    (by simpa using decay hk hu 2)
    (by simpa using decay hk hu 3)
    (by simpa using decay hk hu 4)
    (by simpa using decay hk hu 5)
    (by simpa using decay hk hu 6)
    hp.le
  have h7 := mul_le_mul_of_nonneg_left (D_seven hz) hp.le
  have h8 := mul_le_mul_of_nonneg_left (D_eight hz) (weight_pos hk 8 (by decide)).le
  have h9 := mul_le_mul_of_nonneg_left (D_nine hz) (weight_pos hk 9 (by decide)).le
  have ht := mul_le_mul_of_nonneg_left (D_ten hz) (weight_pos hk 10 (by decide)).le
  obtain ⟨a,b,c,_⟩ := later hk hu
  have hn : 0 ≤ strip z := by unfold strip size; positivity
  have hq := sq_nonneg (size z)
  have hb := mul_le_mul_of_nonneg_left (absorb ‖P z 1‖ ‖P z 2‖ ‖P z 3‖
    ‖P z 4‖ ‖P z 5‖ ‖P z 6‖) hp.le
  rw [mul_assoc (27/1000 : ℝ)] at hb
  change weight k 7 * ((‖P z 1‖^2 + ‖P z 2‖^2 + ‖P z 3‖^2)/20 +
    14/720 * paired z + 32/1000 * size z^2 + 27/1000 * strip z) ≤
    weight k 7 * reserve z at hb
  linarith only [h,hf,h7,h8,h9,ht,hb,mul_nonneg hp.le hn,mul_nonneg hp.le hq,
    mul_le_mul_of_nonneg_right a hn,mul_le_mul_of_nonneg_right b hn,
    mul_le_mul_of_nonneg_right c hn,mul_le_mul_of_nonneg_right a hq,
    mul_le_mul_of_nonneg_right b hq,mul_le_mul_of_nonneg_right c hq]

theorem vanish (hk : 0 < k) (hu : k ≤ 2) {x : Labels → ℝ} (hx : StablePairs k x) :
    P (points x) 1 = 0 ∧ P (points x) 2 = 0 ∧ P (points x) 3 = 0 := by
  obtain ⟨r,hr,hs⟩ := trace_nonpos hx
  have he := (coercive (unit x) hk hu hs).trans hr
  have h := nonpos_of_mul_nonpos_right he
    (mul_pos (by norm_num) (weight_pos hk 7 (by decide)))
  refine ⟨?_,?_,?_⟩ <;> apply norm_eq_zero.mp <;>
    nlinarith [sq_nonneg ‖P (points x) 1‖,sq_nonneg ‖P (points x) 2‖,sq_nonneg ‖P (points x) 3‖]

#print axioms weight_pos
#print axioms decay
#print axioms coercive
#print axioms vanish
end Minilab.Conjectures.VonMisesCircle.Heptagon
