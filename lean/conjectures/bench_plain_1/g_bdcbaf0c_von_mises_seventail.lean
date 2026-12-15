import conjectures.bench_plain_1.g_bdcbaf0c_von_mises_sevenpowers

/-! Tail cancellation at multiples of seven. Modes 7 through 10 need separate estimates. -/
noncomputable section
open Real
open scoped ComplexConjugate
namespace Minilab.Conjectures.VonMisesCircle.Heptagon
open Pentagon Variation

variable {z : Labels → ℂ}
private theorem cross (z : Labels → ℂ) (m l : ℕ) :
    -(‖P z l‖ * ‖P z (m-l)‖ * ‖P z m‖) ≤ triple z m l := by
  have h := (abs_le.mp (Complex.abs_re_le_norm (P z l * P z (m-l) * conj (P z m)))).1
  simpa only [triple, norm_mul, RCLike.norm_conj] using h

private theorem head (z : Labels → ℂ) (m : ℕ) :
    triple z m 0 = 7 * ‖P z m‖^2 := by
  have he : P z 0 = 7 := by simp [P]
  rw [triple, he, Nat.sub_zero, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [show (7:ℂ) = (↑(7:ℝ) : ℂ) by norm_num, ← Complex.ofReal_mul, Complex.ofReal_re]

def paired (z : Labels → ℂ) :=
  ‖P z 1‖*‖P z 6‖ + ‖P z 2‖*‖P z 5‖ + ‖P z 3‖*‖P z 4‖

def strip (z : Labels → ℂ) :=
  (‖P z 1‖ + ‖P z 2‖ + ‖P z 3‖ + ‖P z 4‖ + ‖P z 5‖)*size z

theorem D_seven (hz : ∀ i, ‖z i‖ = 1) :
    -14*paired z ≤ D z 7 := by
  have h (a b : ℕ) := mul_le_mul_of_nonneg_left (P_bound hz 7)
    (mul_nonneg (norm_nonneg (P z a)) (norm_nonneg (P z b)))
  have e1 := cross z 7 1
  have e2 := cross z 7 2
  have e3 := cross z 7 3
  have e4 := cross z 7 4
  have e5 := cross z 7 5
  have e6 := cross z 7 6
  norm_num [D,Finset.sum_range_succ,head,paired] at e1 e2 e3 e4 e5 e6 ⊢
  linarith [h 1 6, h 2 5, h 3 4]

theorem D_eight (hz : ∀ i, ‖z i‖ = 1) :
    -64*size z^2 - 112*strip z ≤ D z 8 := by
  have hm : ‖P z 8‖ ≤ 8*size z := early hz 1 (by decide)
  have hs := size_nn z
  have h (a b : ℕ) : ‖P z a‖ * ‖P z b‖ * ‖P z 8‖ ≤ 56 * ‖P z a‖ * size z := by
    calc
      _ ≤ ‖P z a‖ * 7 * (8*size z) := by gcongr; exact P_bound hz b
      _ = _ := by ring
  have hh := pow_le_pow_left₀ (norm_nonneg _) hm 2
  have e1 := cross z 8 1
  have e2 := cross z 8 2
  have e3 := cross z 8 3
  have e4 := cross z 8 4
  have e5 := cross z 8 5
  have e6 := cross z 8 6
  have e7 := cross z 8 7
  norm_num [D,Finset.sum_range_succ,head,strip] at e1 e2 e3 e4 e5 e6 e7 ⊢
  linarith [h 1 7, h 2 6, h 3 5, h 4 4, mul_nonneg (norm_nonneg (P z 4)) hs, mul_nonneg (norm_nonneg (P z 5)) hs]

theorem D_nine (hz : ∀ i, ‖z i‖ = 1) :
    -128*size z^2 - 112*strip z ≤ D z 9 := by
  have hm : ‖P z 9‖ ≤ 8*size z := early hz 2 (by decide)
  have hs := size_nn z
  have h (a b : ℕ) : ‖P z a‖ * ‖P z b‖ * ‖P z 9‖ ≤ 56 * ‖P z a‖ * size z := by
    calc
      _ ≤ ‖P z a‖ * 7 * (8*size z) := by gcongr; exact P_bound hz b
      _ = _ := by ring
  have hh := pow_le_pow_left₀ (norm_nonneg _) hm 2
  have e1 := cross z 9 1
  have e2 := cross z 9 2
  have e3 := cross z 9 3
  have e4 := cross z 9 4
  have e5 := cross z 9 5
  have e6 := cross z 9 6
  have e7 := cross z 9 7
  have e8 := cross z 9 8
  norm_num [D,Finset.sum_range_succ,head,strip] at e1 e2 e3 e4 e5 e6 e7 e8 ⊢
  linarith [h 1 8, h 2 7, h 3 6, h 4 5, mul_nonneg (norm_nonneg (P z 5)) hs]

theorem D_ten (hz : ∀ i, ‖z i‖ = 1) :
    -192*size z^2 - 112*strip z ≤ D z 10 := by
  have hm : ‖P z 10‖ ≤ 8*size z := early hz 3 (by decide)
  have hs := size_nn z
  have h (a b : ℕ) : ‖P z a‖ * ‖P z b‖ * ‖P z 10‖ ≤ 56 * ‖P z a‖ * size z := by
    calc
      _ ≤ ‖P z a‖ * 7 * (8*size z) := by gcongr; exact P_bound hz b
      _ = _ := by ring
  have hh := pow_le_pow_left₀ (norm_nonneg _) hm 2
  have e1 := cross z 10 1
  have e2 := cross z 10 2
  have e3 := cross z 10 3
  have e4 := cross z 10 4
  have e5 := cross z 10 5
  have e6 := cross z 10 6
  have e7 := cross z 10 7
  have e8 := cross z 10 8
  have e9 := cross z 10 9
  norm_num [D,Finset.sum_range_succ,head,strip] at e1 e2 e3 e4 e5 e6 e7 e8 e9 ⊢
  linarith [h 1 9, h 2 8, h 3 7, h 4 6, h 5 5, mul_nonneg (norm_nonneg (P z 5)) hs]

private theorem product_error (hz : ∀ i, ‖z i‖ = 1) {a b : ℕ} (ha : 7 ∣ a) (hb : 7 ∣ b) :
    ‖P z a * P z b - 7 * P z (a+b)‖ ≤ 2 * (a:ℝ) * b * size z^2 := by
  obtain ⟨u,hu⟩ := multiple_bound hz a ha
  obtain ⟨v,hv⟩ := multiple_bound hz b hb
  have e : P z a * P z b - 7 * P z (a+b) =
      ∑ i, ∑ j, (z i ^ a - u) * (z j ^ b - z i ^ b) := by
    simp only [P, sub_mul, mul_sub, Finset.sum_sub_distrib, pow_add, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Labels]
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
    push_cast
    ring
  rw [e]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _ : Labels, ∑ _ : Labels, ((a:ℝ)*size z/7) * (2*b*size z/7) := by
      refine Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_mul]
      apply mul_le_mul (hu i) _ (norm_nonneg _) (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (size_nn z)) (by norm_num))
      rw [show z j ^ b - z i ^ b = (z j ^ b - v) - (z i ^ b - v) by ring]
      exact (norm_sub_le _ _).trans (by linarith [hv i,hv j])
    _ = _ := by simp [Labels]; ring

private theorem plain_cross (hz : ∀ i, ‖z i‖ = 1) (m l : ℕ) (hl : l < m)
    (h : ¬ 7 ∣ m ∨ ¬ 7 ∣ l) :
    -28 * (m:ℝ)^2 * size z^2 ≤ triple z m l := by
  have hsz := size_nn z
  have small (i : ℕ) (hi : i ≤ m) (hd : ¬7 ∣ i) : ‖P z i‖ ≤ 2 * m * size z :=
    (moment_bound hz i hd).trans (mul_le_mul_of_nonneg_right (by gcongr) (size_nn _))
  have ht : ‖P z l‖ * ‖P z (m-l)‖ * ‖P z m‖ ≤
      7 * (2*m*size z) * (2*m*size z) := by
    have h1 := P_bound hz l
    have h2 := P_bound hz (m-l)
    have h3 := P_bound hz m
    by_cases a : 7 ∣ l
    · have hb := small (m-l) (by omega) (by omega)
      have hc := small m le_rfl (by omega)
      gcongr
    have ha := small l hl.le a
    by_cases b : 7 ∣ (m-l)
    · have hc := small m le_rfl (by omega)
      rw [mul_comm ‖P z l‖]
      gcongr
    have hb := small (m-l) (by omega) b
    rw [mul_comm _ ‖P z m‖, ← mul_assoc]
    gcongr
  linarith [cross z m l]

private theorem count (m : ℕ) :
    (∑ l ∈ Finset.range m, if 7 ∣ l then 7 else 0 : ℕ) = m + (7-m%7)%7 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    split <;> omega

theorem tail_bound (hz : ∀ i, ‖z i‖ = 1) (m : ℕ) :
    -32 * (m:ℝ)^3 * size z^2 ≤ D z m := by
  let adj (l : ℕ) : ℕ := if 7 ∣ m ∧ 7 ∣ l then 7 else 0
  have h (l) (hl : l ∈ Finset.range m) :
      (adj l:ℝ) * ‖P z m‖^2 - 32 * (m:ℝ)^2 * size z^2 ≤ triple z m l := by
    have hl' := Finset.mem_range.mp hl
    by_cases he : 7 ∣ m ∧ 7 ∣ l
    · have hp := product_error hz he.2 (show 7 ∣ m-l by omega)
      rw [Nat.add_sub_of_le hl'.le] at hp
      have hn := (abs_le.mp (Complex.abs_re_le_norm
        ((P z l * P z (m-l) - 7 * P z m) * conj (P z m)))).1
      rw [norm_mul, RCLike.norm_conj, sub_mul, Complex.sub_re, mul_assoc 7, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, show (7:ℂ) = (↑(7:ℝ) : ℂ) by norm_num,
        ← Complex.ofReal_mul, Complex.ofReal_re] at hn
      push_cast at hn
      have ht : ‖P z l * P z (m-l) - 7 * P z m‖ * ‖P z m‖ ≤
          2 * ((m:ℝ)^2/4) * size z^2 * 7 := by
        have h1 := P_bound hz m
        apply mul_le_mul _ h1 (norm_nonneg _) (by positivity)
        apply hp.trans
        have he : (l:ℝ) * ↑(m-l) ≤ (m:ℝ)^2/4 := by
          rw [Nat.cast_sub hl'.le]
          nlinarith [sq_nonneg ((m:ℝ)-2*l)]
        rw [mul_assoc 2 (l:ℝ)]
        gcongr
      rw [show adj l = 7 by simp [adj,he]]
      unfold triple
      push_cast
      linarith [mul_nonneg (sq_nonneg (m:ℝ)) (sq_nonneg (size z))]
    · rw [show adj l = 0 by simp [adj,he], Nat.cast_zero, zero_mul]
      linarith [plain_cross hz m l hl' (by omega), mul_nonneg (sq_nonneg (m:ℝ)) (sq_nonneg (size z))]
  have hs := Finset.sum_le_sum h
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, ← Nat.cast_sum] at hs
  by_cases hm : 7 ∣ m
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

#print axioms D_seven
#print axioms D_eight
#print axioms D_nine
#print axioms D_ten
#print axioms tail_bound
end Minilab.Conjectures.VonMisesCircle.Heptagon
