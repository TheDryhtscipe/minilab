import conjectures.bench_plain_1.g_bdcbaf0c_von_mises_clump

/-! doc-cn8 §2. The recorded threshold and a threshold of order n² log n both
imply the hypothesis `High` of the cut argument. -/
noncomputable section
open Real Set
namespace Minilab.Conjectures.VonMisesCircle.Clump
open Variation
variable {n : ℕ}

/-- The chord of the sine through 0 and π/6 gives equality at n = 3. -/
theorem cos_gap (hn : 3 ≤ n) : 9/(2*(n:ℝ)^2) ≤ 1 - cos (π/n) := by
  have h3 : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  set t := π/(2*n) with ht
  have ht0 : 0 ≤ t := by positivity
  have ht6 : t ≤ π/6 := by
    rw [ht]
    exact div_le_div_of_nonneg_left pi_pos.le (by norm_num) (by linarith)
  have hw : 0 ≤ 6*t/π := by positivity
  have hw1 : 0 ≤ 1 - 6*t/π := by
    rw [sub_nonneg, div_le_one pi_pos]
    linarith
  have hsin : 3/(2*(n:ℝ)) ≤ sin t := by
    have hc := strictConcaveOn_sin_Icc.concaveOn.2
      (show (0:ℝ) ∈ Icc 0 π from ⟨le_rfl, pi_pos.le⟩)
      (show π/6 ∈ Icc 0 π from ⟨by positivity, by linarith [pi_pos]⟩) hw1 hw (by ring)
    simp only [smul_eq_mul, sin_zero, mul_zero, zero_add, sin_pi_div_six] at hc
    have e : 6*t/π * (π/6) = t := by field_simp
    rw [e] at hc
    have e2 : 6*t/π * (1/2) = 3/(2*(n:ℝ)) := by
      rw [ht]
      field_simp
      ring
    linarith
  have e : cos (π/n) = 1 - 2 * sin t ^ 2 := by
    rw [show π/n = 2*t by rw [ht]; field_simp, cos_two_mul, cos_sq']
    ring
  have hpos : (0:ℝ) ≤ 3/(2*(n:ℝ)) := by positivity
  have hsq : (3/(2*(n:ℝ)))^2 ≤ sin t ^ 2 := pow_le_pow_left₀ hpos hsin 2
  have e3 : 9/(2*(n:ℝ)^2) = 2 * (3/(2*(n:ℝ)))^2 := by
    field_simp
    ring
  rw [e, e3]
  linarith

/-- Past depth 1 the hypothesis persists as the concentration grows. -/
theorem high_mono (hn : 2 ≤ n) {k0 k : ℝ} (h0 : High n k0)
    (hd : 1 ≤ k0 * (1 - cos (π/n))) (hk : k0 ≤ k) : High n k := by
  unfold High at *
  have h2 : (0:ℝ) ≤ (n:ℝ) - 2 := by
    have : (2:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  set c := 1 - cos (π/n) with hc
  have hc0 : 0 ≤ c := by
    rw [hc]
    linarith [cos_le_one (π/n)]
  have e : exp (k*c) = exp (k0*c) * exp ((k-k0)*c) := by
    rw [← exp_add]
    ring_nf
  have hkk : 0 ≤ k - k0 := sub_nonneg.mpr hk
  have h1 : 1 + (k-k0)*c ≤ exp ((k-k0)*c) := by linarith [add_one_le_exp ((k-k0)*c)]
  have h4 : (k - k0) ≤ (k0+1) * ((k-k0)*c) := by
    nlinarith [mul_nonneg hkk hc0, mul_nonneg hkk (sub_nonneg.mpr hd)]
  have h3 : ((n:ℝ)-2)*(k+1) ≤ ((n:ℝ)-2)*(k0+1) * (1 + (k-k0)*c) := by
    nlinarith [mul_le_mul_of_nonneg_left h4 h2]
  rw [e]
  exact h3.trans (mul_le_mul h0 h1 (by nlinarith [mul_nonneg hkk hc0]) (exp_pos _).le)

/-- Concentration of order n² log n suffices. -/
theorem high_log (hn : 3 ≤ n) {k : ℝ} (hk : 8/9 * (n:ℝ)^2 * log n ≤ k) : High n k := by
  have h3 : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hgap := cos_gap hn
  have hlog : 1/2 ≤ log (n:ℝ) := by
    have : log 2 ≤ log (n:ℝ) := log_le_log (by norm_num) (by linarith)
    linarith [Real.log_two_gt_d9]
  have hlogle : log (n:ℝ) ≤ n - 1 := log_le_sub_one_of_pos hn0
  set k0 := 8/9 * (n:ℝ)^2 * log n with hk0
  have hk0pos : 0 ≤ k0 := by positivity
  have hdepth : 4 * log (n:ℝ) ≤ k0 * (1 - cos (π/n)) := by
    calc 4 * log (n:ℝ) = k0 * (9/(2*(n:ℝ)^2)) := by
          rw [hk0]
          field_simp
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hgap hk0pos
  refine high_mono (by omega) ?_ (by linarith) hk
  unfold High
  have hcube : k0 + 1 ≤ (n:ℝ)^3 := by
    have := mul_le_mul_of_nonneg_left hlogle (show (0:ℝ) ≤ 8/9 * (n:ℝ)^2 by positivity)
    rw [hk0]
    nlinarith [mul_pos hn0 hn0, mul_pos hn0 (mul_pos hn0 hn0)]
  have e4 : exp (4 * log (n:ℝ)) = (n:ℝ)^4 := by
    rw [show (4:ℝ) * log (n:ℝ) = ((4:ℕ):ℝ) * log (n:ℝ) by norm_num, Real.exp_natCast_mul,
      Real.exp_log hn0]
  calc ((n:ℝ) - 2) * (k0 + 1) ≤ (n:ℝ)^4 := by
        nlinarith [mul_pos hn0 (mul_pos hn0 hn0), mul_le_mul_of_nonneg_left hcube
          (show (0:ℝ) ≤ (n:ℝ) - 2 by linarith)]
    _ = exp (4 * log (n:ℝ)) := e4.symm
    _ ≤ _ := exp_le_exp.mpr hdepth

/-- The threshold of doc-cn8 §2, with the floor of n/2 as natural division. -/
def kappaSharp (n : ℕ) : ℝ :=
  (n:ℝ)^2 / 11 * (log 2 + ((n/2 : ℕ) : ℝ) * log (3 * ((n:ℝ) - 1) / 2)) + 3/4 * (n:ℝ)^2

private theorem poly (hn : 3 ≤ n) :
    (6/5 * ((n:ℝ) - 2) * (n:ℝ)^2)^3 ≤
      2 * (3 * ((n:ℝ) - 1) / 2)^(n/2) * (27/10 : ℝ)^10 := by
  rcases le_or_gt n 17 with h17 | h17
  · interval_cases n <;> norm_num
  · have h18 : (18:ℝ) ≤ n := by exact_mod_cast h17
    have hB1 : (1:ℝ) ≤ 3 * ((n:ℝ) - 1) / 2 := by linarith
    have hBn : (n:ℝ) ≤ 3 * ((n:ℝ) - 1) / 2 := by linarith
    have h9 : (n:ℝ)^9 ≤ (3 * ((n:ℝ) - 1) / 2)^(n/2) :=
      (pow_le_pow_left₀ (by linarith) hBn 9).trans (pow_le_pow_right₀ hB1 (by omega))
    have hA : 6/5 * ((n:ℝ) - 2) * (n:ℝ)^2 ≤ 6/5 * (n:ℝ)^3 := by
      nlinarith [sq_nonneg (n:ℝ)]
    have hA0 : (0:ℝ) ≤ 6/5 * ((n:ℝ) - 2) * (n:ℝ)^2 := by
      have : (0:ℝ) ≤ (n:ℝ) - 2 := by linarith
      positivity
    have h27 : (1:ℝ) ≤ (27/10 : ℝ)^10 := one_le_pow₀ (by norm_num)
    have hn9 : (0:ℝ) ≤ (n:ℝ)^9 := by positivity
    calc (6/5 * ((n:ℝ) - 2) * (n:ℝ)^2)^3 ≤ (6/5 * (n:ℝ)^3)^3 := pow_le_pow_left₀ hA0 hA 3
      _ = 216/125 * (n:ℝ)^9 := by ring
      _ ≤ 2 * (n:ℝ)^9 * 1 := by nlinarith
      _ ≤ 2 * (3 * ((n:ℝ) - 1) / 2)^(n/2) * (27/10 : ℝ)^10 := by
        gcongr

theorem kappaSharp_pos (hn : 3 ≤ n) : 0 < kappaSharp n := by
  have h3 : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hB : 0 ≤ log (3 * ((n:ℝ) - 1) / 2) := log_nonneg (by linarith)
  have h2 : 0 < log (2:ℝ) := log_pos (by norm_num)
  unfold kappaSharp
  positivity

/-- The recorded threshold implies the hypothesis of the cut argument. -/
theorem high_sharp (hn : 3 ≤ n) {k : ℝ} (hk : kappaSharp n ≤ k) : High n k := by
  have h3 : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hn2 : (0:ℝ) < (n:ℝ)^2 := by positivity
  have hkpos : 0 < k := (kappaSharp_pos hn).trans_le hk
  have hgap := cos_gap hn
  set B := 3 * ((n:ℝ) - 1) / 2 with hB
  set m := n/2 with hm
  set T := 6/5 * (n:ℝ)^2 with hT
  have hT0 : 0 < T := by positivity
  have hw0 : (0:ℝ) < (n:ℝ) - 2 := by linarith
  have hB0 : 0 < B := by rw [hB]; linarith
  -- exp 10 from the decimal bound on e
  have hexp : (27/10 : ℝ)^10 ≤ exp 10 := by
    have := Real.exp_one_gt_d9
    calc (27/10 : ℝ)^10 ≤ exp 1 ^ 10 := pow_le_pow_left₀ (by norm_num) (by linarith) 10
      _ = exp 10 := by rw [← Real.exp_natCast_mul]; norm_num
  -- the polynomial comparison in logarithms
  have hlogA : 3 * log (((n:ℝ) - 2) * T) ≤ log 2 + m * log B + 10 := by
    have hp := poly hn
    have hA0 : 0 < ((n:ℝ) - 2) * T := by positivity
    have hle : (((n:ℝ) - 2) * T)^3 ≤ 2 * B^m * exp 10 := by
      calc (((n:ℝ) - 2) * T)^3 = (6/5 * ((n:ℝ) - 2) * (n:ℝ)^2)^3 := by rw [hT]; ring
        _ ≤ 2 * B^m * (27/10 : ℝ)^10 := hp
        _ ≤ 2 * B^m * exp 10 := by gcongr
    have h := Real.log_le_log (pow_pos hA0 3) hle
    have e1 : log ((((n:ℝ) - 2) * T)^3) = 3 * log (((n:ℝ) - 2) * T) := by
      rw [Real.log_pow]
      norm_num
    have e2 : log (2 * B^m * exp 10) = log 2 + m * log B + 10 := by
      rw [Real.log_mul (mul_pos two_pos (pow_pos hB0 m)).ne' (exp_pos _).ne',
        Real.log_mul two_ne_zero (pow_pos hB0 m).ne', Real.log_pow, Real.log_exp]
    rw [e1, e2] at h
    exact h
  -- a tangent of the logarithm
  have htan : log (k+1) ≤ (k+1)/T + log T - 1 := by
    have := Real.log_le_sub_one_of_pos (show 0 < (k+1)/T by positivity)
    rw [Real.log_div (by linarith) hT0.ne'] at this
    linarith
  -- the threshold, divided by n²
  have hkx : (log 2 + m * log B)/11 + 3/4 ≤ k / (n:ℝ)^2 := by
    rw [le_div_iff₀ hn2]
    unfold kappaSharp at hk
    rw [← hB, ← hm] at hk
    linarith
  have hlog : log (((n:ℝ) - 2) * (k+1)) ≤ k * (1 - cos (π/n)) := by
    rw [Real.log_mul hw0.ne' (by linarith)]
    have e1 : log (((n:ℝ) - 2) * T) = log ((n:ℝ) - 2) + log T :=
      Real.log_mul hw0.ne' hT0.ne'
    have e2 : (k+1)/T = 5/6 * (k/(n:ℝ)^2) + 5/6 * (1/(n:ℝ)^2) := by
      rw [hT]
      field_simp
    have h1 : 9/2 * (k/(n:ℝ)^2) ≤ k * (1 - cos (π/n)) := by
      calc 9/2 * (k/(n:ℝ)^2) = k * (9/(2*(n:ℝ)^2)) := by
            field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hgap hkpos.le
    have h2 : 1/(n:ℝ)^2 ≤ 1/9 := by
      rw [div_le_div_iff₀ hn2 (by norm_num)]
      nlinarith
    linarith
  unfold High
  calc ((n:ℝ) - 2) * (k+1) = exp (log (((n:ℝ) - 2) * (k+1))) :=
        (Real.exp_log (by positivity)).symm
    _ ≤ _ := exp_le_exp.mpr hlog

/-- Conjectures P3 and C at the threshold of doc-cn8 §2. The gradient-flow part
of the recorded theorem is not formalised. -/
theorem clump_marching (hn : 3 ≤ n) {k : ℝ} (hk : kappaSharp n ≤ k) : P3 n k ∧ C n k :=
  have hp := (kappaSharp_pos hn).trans_le hk
  ⟨p3 hn hp (high_sharp hn hk), collision hn hp (high_sharp hn hk)⟩

theorem p2_sharp (hn : 3 ≤ n) {k : ℝ} (hk : kappaSharp n ≤ k) : P2 n k :=
  p2 hn ((kappaSharp_pos hn).trans_le hk) (high_sharp hn hk)

theorem part_a_sharp (hn : 3 ≤ n) {k : ℝ} (hk : kappaSharp n ≤ k) :
    ∀ x : Fin n → ℝ, IsLocalMin (energy n k) x → IsEquispacedRotation n x :=
  part_a_of_p2 (p2_sharp hn hk)

theorem part_a_torus_sharp (hn : 3 ≤ n) {k : ℝ} (hk : kappaSharp n ≤ k)
    (z : Fin n → Angle) (hm : IsLocalMin (torusEnergy k) z) : torusRegular z :=
  part_a_torus_of_p2 (p2_sharp hn hk) z hm

theorem classification_sharp (hn : 3 ≤ n) {k : ℝ} (hk : kappaSharp n ≤ k)
    (x : Fin n → ℝ) :
    (gradEnergy n k x = 0 ∧ ∀ v, 0 ≤ fderiv ℝ (fderiv ℝ (energy n k)) x v v) ↔
      IsEquispacedRotation n x :=
  classification hn ((kappaSharp_pos hn).trans_le hk) (high_sharp hn hk) x

private theorem log_pos' (hn : 3 ≤ n) {k : ℝ} (hk : 8/9 * (n:ℝ)^2 * log n ≤ k) : 0 < k := by
  have h3 : (3:ℝ) ≤ n := by exact_mod_cast hn
  have : 0 < log (n:ℝ) := log_pos (by linarith)
  exact lt_of_lt_of_le (by positivity) hk

/-- The same conclusions from concentration of order n² log n. -/
theorem clump_log (hn : 3 ≤ n) {k : ℝ} (hk : 8/9 * (n:ℝ)^2 * log n ≤ k) :
    P3 n k ∧ C n k :=
  ⟨p3 hn (log_pos' hn hk) (high_log hn hk), collision hn (log_pos' hn hk) (high_log hn hk)⟩

theorem p2_log (hn : 3 ≤ n) {k : ℝ} (hk : 8/9 * (n:ℝ)^2 * log n ≤ k) : P2 n k :=
  p2 hn (log_pos' hn hk) (high_log hn hk)

theorem part_a_log (hn : 3 ≤ n) {k : ℝ} (hk : 8/9 * (n:ℝ)^2 * log n ≤ k) :
    ∀ x : Fin n → ℝ, IsLocalMin (energy n k) x → IsEquispacedRotation n x :=
  part_a_of_p2 (p2_log hn hk)

theorem part_a_torus_log (hn : 3 ≤ n) {k : ℝ} (hk : 8/9 * (n:ℝ)^2 * log n ≤ k)
    (z : Fin n → Angle) (hm : IsLocalMin (torusEnergy k) z) : torusRegular z :=
  part_a_torus_of_p2 (p2_log hn hk) z hm

theorem classification_log (hn : 3 ≤ n) {k : ℝ} (hk : 8/9 * (n:ℝ)^2 * log n ≤ k)
    (x : Fin n → ℝ) :
    (gradEnergy n k x = 0 ∧ ∀ v, 0 ≤ fderiv ℝ (fderiv ℝ (energy n k)) x v v) ↔
      IsEquispacedRotation n x :=
  classification hn (log_pos' hn hk) (high_log hn hk) x

#print axioms cos_gap
#print axioms high_mono
#print axioms high_log
#print axioms kappaSharp_pos
#print axioms high_sharp
#print axioms clump_marching
#print axioms p2_sharp
#print axioms part_a_sharp
#print axioms part_a_torus_sharp
#print axioms classification_sharp
#print axioms clump_log
#print axioms p2_log
#print axioms part_a_log
#print axioms part_a_torus_log
#print axioms classification_log
end Minilab.Conjectures.VonMisesCircle.Clump
