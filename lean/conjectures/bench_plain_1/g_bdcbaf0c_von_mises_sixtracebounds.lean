import conjectures.bench_plain_1.g_bdcbaf0c_von_mises_sixpowers

/-! Quantitative pair-trace bounds for six unit phases. -/
noncomputable section
open Real
open scoped ComplexConjugate
namespace Minilab.Conjectures.VonMisesCircle.Hexagon
open Pentagon

variable {z : Labels → ℂ}
private theorem cross (z : Labels → ℂ) (m l : ℕ) :
    -(‖P z l‖ * ‖P z (m-l)‖ * ‖P z m‖) ≤ triple z m l := by
  have h := (abs_le.mp (Complex.abs_re_le_norm (P z l * P z (m-l) * conj (P z m)))).1
  simpa only [triple, norm_mul, RCLike.norm_conj] using h

private theorem head (z : Labels → ℂ) (m : ℕ) :
    triple z m 0 = 6 * ‖P z m‖^2 := by
  have he : P z 0 = 6 := by simp [P]
  rw [triple, he, Nat.sub_zero, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [show (6:ℂ) = (↑(6:ℝ) : ℂ) by norm_num, ← Complex.ofReal_mul, Complex.ofReal_re]

theorem D_one (z : Labels → ℂ) : D z 1 = 5 * ‖P z 1‖^2 := by
  simp [D, head]
  ring

theorem D_two (hz : ∀ i, ‖z i‖ = 1) :
    4 * ‖P z 2‖^2 - 6 * ‖P z 1‖^2 ≤ D z 2 := by
  have e := cross z 2 1
  norm_num [D, Finset.sum_range_succ, head] at e ⊢
  linarith [mul_le_mul_of_nonneg_left (P_bound hz 2) (sq_nonneg ‖P z 1‖)]

theorem D_three (hz : ∀ i, ‖z i‖ = 1) :
    3 * ‖P z 3‖^2 - 6 * ‖P z 1‖^2 - 6 * ‖P z 2‖^2 ≤ D z 3 := by
  have e := cross z 3 1
  have f := cross z 3 2
  have h : ‖P z 1‖ * ‖P z 2‖ * ‖P z 3‖ ≤
      6 * ‖P z 1‖ * ‖P z 2‖ := by
    have hp := mul_le_mul_of_nonneg_left (P_bound hz 3)
      (mul_nonneg (norm_nonneg (P z 1)) (norm_nonneg (P z 2)))
    nlinarith
  norm_num [D, Finset.sum_range_succ, head] at e f ⊢
  nlinarith [sq_nonneg (‖P z 1‖ - ‖P z 2‖)]

theorem D_four (hz : ∀ i, ‖z i‖ = 1) :
    -6 * (‖P z 1‖^2 + ‖P z 2‖^2 + ‖P z 3‖^2) ≤ D z 4 := by
  have e := cross z 4 1
  have f := cross z 4 2
  have g := cross z 4 3
  have h14 : ‖P z 1‖ * ‖P z 3‖ * ‖P z 4‖ ≤
      6 * ‖P z 1‖ * ‖P z 3‖ := by
    have hp := mul_le_mul_of_nonneg_left (P_bound hz 4)
      (mul_nonneg (norm_nonneg (P z 1)) (norm_nonneg (P z 3)))
    nlinarith
  have h22 : ‖P z 2‖ * ‖P z 2‖ * ‖P z 4‖ ≤ 6 * ‖P z 2‖^2 := by
    have hp := mul_le_mul_of_nonneg_left (P_bound hz 4) (sq_nonneg ‖P z 2‖)
    nlinarith
  norm_num [D, Finset.sum_range_succ, head] at e f g ⊢
  nlinarith [sq_nonneg (‖P z 1‖ - ‖P z 3‖), sq_nonneg ‖P z 4‖]

theorem D_five (hz : ∀ i, ‖z i‖ = 1) :
    -420 * ‖P z 1‖ * size z - 12 * ‖P z 2‖ * ‖P z 3‖ ≤ D z 5 := by
  have h14 : ‖P z 1‖ * ‖P z 4‖ * ‖P z 5‖ ≤
      210 * ‖P z 1‖ * size z := by
    have hp := moment_bound hz 5 (by decide)
    have hq := P_bound hz 4
    have ha := norm_nonneg (P z 1)
    have hs := size_nn z
    norm_num at hp
    calc
      _ ≤ ‖P z 1‖ * 6 * (35 * size z) := by gcongr
      _ = _ := by ring
  have h23 : ‖P z 2‖ * ‖P z 3‖ * ‖P z 5‖ ≤
      6 * ‖P z 2‖ * ‖P z 3‖ := by
    have hp := mul_le_mul_of_nonneg_left (P_bound hz 5)
      (mul_nonneg (norm_nonneg (P z 2)) (norm_nonneg (P z 3)))
    nlinarith
  have e := cross z 5 1
  have f := cross z 5 2
  have g := cross z 5 3
  have h := cross z 5 4
  norm_num [D, Finset.sum_range_succ, head] at e f g h ⊢
  nlinarith [sq_nonneg ‖P z 5‖]

theorem D_six (hz : ∀ i, ‖z i‖ = 1) :
    -420 * ‖P z 1‖ * size z - 336 * ‖P z 2‖ * size z -
      6 * ‖P z 3‖^2 ≤ D z 6 := by
  have h15 : ‖P z 1‖ * ‖P z 5‖ * ‖P z 6‖ ≤
      210 * ‖P z 1‖ * size z := by
    have hp := moment_bound hz 5 (by decide)
    have hq := P_bound hz 6
    have hs := size_nn z
    norm_num at hp
    calc
      _ ≤ ‖P z 1‖ * (35 * size z) * 6 := by gcongr
      _ = _ := by ring
  have h24 : ‖P z 2‖ * ‖P z 4‖ * ‖P z 6‖ ≤
      168 * ‖P z 2‖ * size z := by
    have hp := moment_bound hz 4 (by decide)
    have hq := P_bound hz 6
    have hs := size_nn z
    norm_num at hp
    calc
      _ ≤ ‖P z 2‖ * (28 * size z) * 6 := by gcongr
      _ = _ := by ring
  have h33 : ‖P z 3‖ * ‖P z 3‖ * ‖P z 6‖ ≤
      6 * ‖P z 3‖^2 := by
    have hp := mul_le_mul_of_nonneg_left (P_bound hz 6) (sq_nonneg ‖P z 3‖)
    nlinarith
  have e := cross z 6 1
  have f := cross z 6 2
  have g := cross z 6 3
  have h := cross z 6 4
  have j := cross z 6 5
  norm_num [D, Finset.sum_range_succ, head] at e f g h j ⊢
  nlinarith

theorem D_seven (hz : ∀ i, ‖z i‖ = 1) :
    -4165 * size z^2 ≤ D z 7 := by
  have hp := moment_bound hz 7 (by decide)
  norm_num at hp
  have hsz := size_nn z
  have hpow := pow_le_pow_left₀ (norm_nonneg _) hp 2
  have hlo (r : ℕ) (hr : r = 1 ∨ r = 2 ∨ r = 3) : ‖P z r‖ ≤ size z := by
    rcases hr with rfl | rfl | rfl <;> unfold size <;>
      linarith [norm_nonneg (P z 1), norm_nonneg (P z 2), norm_nonneg (P z 3)]
  have h (a b : ℕ) (ha : a = 1 ∨ a = 2 ∨ a = 3)
      (hb : b = 4 ∨ b = 5 ∨ b = 6) :
      ‖P z a‖ * ‖P z b‖ * ‖P z 7‖ ≤ 294 * size z^2 := by
    have h1 := hlo a ha
    have h2 := P_bound hz b
    calc
      _ ≤ size z * 6 * (49 * size z) := by gcongr
      _ = _ := by ring
  have e1 := cross z 7 1
  have e2 := cross z 7 2
  have e3 := cross z 7 3
  have e4 := cross z 7 4
  have e5 := cross z 7 5
  have e6 := cross z 7 6
  norm_num [D, Finset.sum_range_succ, head] at e1 e2 e3 e4 e5 e6 ⊢
  nlinarith [h 1 6 (by decide) (by decide), h 2 5 (by decide) (by decide),
    h 3 4 (by decide) (by decide)]

private theorem product_error (hz : ∀ i, ‖z i‖ = 1) {a b : ℕ} (ha : 6 ∣ a) (hb : 6 ∣ b) :
    ‖P z a * P z b - 6 * P z (a+b)‖ ≤ 72 * (a:ℝ) * b * size z^2 := by
  obtain ⟨u,hu⟩ := multiple_bound hz a ha
  obtain ⟨v,hv⟩ := multiple_bound hz b hb
  have e : P z a * P z b - 6 * P z (a+b) =
      ∑ i, ∑ j, (z i ^ a - u) * (z j ^ b - z i ^ b) := by
    simp only [P, sub_mul, mul_sub, Finset.sum_sub_distrib, pow_add, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Labels]
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
    push_cast
    ring
  rw [e]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _ : Labels, ∑ _ : Labels, (a:ℝ)*size z * (2*b*size z) := by
      refine Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_mul]
      apply mul_le_mul (hu i) _ (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (size_nn z))
      rw [show z j ^ b - z i ^ b = (z j ^ b - v) - (z i ^ b - v) by ring]
      exact (norm_sub_le _ _).trans (by linarith [hv i,hv j])
    _ = _ := by simp [Labels]; ring

private theorem plain_cross (hz : ∀ i, ‖z i‖ = 1) (m l : ℕ) (hl : l < m)
    (h : ¬ 6 ∣ m ∨ ¬ 6 ∣ l) :
    -294 * (m:ℝ)^2 * size z^2 ≤ triple z m l := by
  have hsz := size_nn z
  have small (i : ℕ) (hi : i ≤ m) (hd : ¬6 ∣ i) : ‖P z i‖ ≤ 7 * m * size z :=
    (moment_bound hz i hd).trans (mul_le_mul_of_nonneg_right (by gcongr) (size_nn _))
  have ht : ‖P z l‖ * ‖P z (m-l)‖ * ‖P z m‖ ≤
      6 * (7*m*size z) * (7*m*size z) := by
    have h1 := P_bound hz l
    have h2 := P_bound hz (m-l)
    have h3 := P_bound hz m
    by_cases a : 6 ∣ l
    · have hb := small (m-l) (by omega) (by omega)
      have hc := small m le_rfl (by omega)
      gcongr
    have ha := small l hl.le a
    by_cases b : 6 ∣ (m-l)
    · have hc := small m le_rfl (by omega)
      rw [mul_comm ‖P z l‖]
      gcongr
    have hb := small (m-l) (by omega) b
    rw [mul_comm _ ‖P z m‖, ← mul_assoc]
    gcongr
  linarith [cross z m l]

private theorem count (m : ℕ) :
    (∑ l ∈ Finset.range m, if 6 ∣ l then 6 else 0 : ℕ) = m + (6-m%6)%6 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    split <;> omega

theorem tail_bound (hz : ∀ i, ‖z i‖ = 1) (m : ℕ) :
    -500 * (m:ℝ)^3 * size z^2 ≤ D z m := by
  let adj (l : ℕ) : ℕ := if 6 ∣ m ∧ 6 ∣ l then 6 else 0
  have h (l) (hl : l ∈ Finset.range m) :
      (adj l:ℝ) * ‖P z m‖^2 - 500 * (m:ℝ)^2 * size z^2 ≤ triple z m l := by
    have hl' := Finset.mem_range.mp hl
    by_cases he : 6 ∣ m ∧ 6 ∣ l
    · have hp := product_error hz he.2 (show 6 ∣ m-l by omega)
      rw [Nat.add_sub_of_le hl'.le] at hp
      have hn := (abs_le.mp (Complex.abs_re_le_norm
        ((P z l * P z (m-l) - 6 * P z m) * conj (P z m)))).1
      rw [norm_mul, RCLike.norm_conj, sub_mul, Complex.sub_re, mul_assoc 6, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, show (6:ℂ) = (↑(6:ℝ) : ℂ) by norm_num,
        ← Complex.ofReal_mul, Complex.ofReal_re] at hn
      push_cast at hn
      have ht : ‖P z l * P z (m-l) - 6 * P z m‖ * ‖P z m‖ ≤
          72 * (m:ℝ) * m * size z^2 * 6 := by
        have h1 := P_bound hz m
        apply mul_le_mul _ h1 (norm_nonneg _) (by positivity)
        apply hp.trans
        gcongr; omega
      rw [show adj l = 6 by simp [adj,he]]
      unfold triple
      push_cast
      linarith [mul_nonneg (sq_nonneg (m:ℝ)) (sq_nonneg (size z))]
    · rw [show adj l = 0 by simp [adj,he], Nat.cast_zero, zero_mul]
      linarith [plain_cross hz m l hl' (by omega), mul_nonneg (sq_nonneg (m:ℝ)) (sq_nonneg (size z))]
  have hs := Finset.sum_le_sum h
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, ← Nat.cast_sum] at hs
  by_cases hm : 6 ∣ m
  · have hc : (∑ l ∈ Finset.range m, adj l) = m := by
      simp only [adj, hm, true_and, count, Nat.mod_eq_zero_of_dvd hm]
      simp
    rw [hc] at hs
    unfold D
    linarith
  · have ha : (∑ l ∈ Finset.range m, adj l) = 0 := by simp [adj,hm]
    rw [ha, Nat.cast_zero, zero_mul] at hs
    have he := pow_le_pow_left₀ (norm_nonneg _) (moment_bound hz m hm) 2
    have he' := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg m : (0:ℝ) ≤ m)
    unfold D
    have hb := Finset.sum_le_sum (s := Finset.range m)
      (fun l hl => plain_cross hz m l (Finset.mem_range.mp hl) (Or.inl hm))
    rw [Finset.sum_const, Finset.card_range,nsmul_eq_mul] at hb
    linarith [show 0 ≤ (m:ℝ)^3 * size z^2 by positivity]

#print axioms D_one
#print axioms D_two
#print axioms D_three
#print axioms D_four
#print axioms D_five
#print axioms D_six
#print axioms D_seven
#print axioms tail_bound
end Minilab.Conjectures.VonMisesCircle.Hexagon
