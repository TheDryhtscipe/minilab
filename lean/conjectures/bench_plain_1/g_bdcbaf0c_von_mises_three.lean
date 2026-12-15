import conjectures.bench_plain_1.g_bdcbaf0c_von_mises_foundations

/-! Three distinct stationary labels form a regular triangle (doc-uvx, doc-mwe). -/
noncomputable section
open Real
namespace Minilab.Conjectures.VonMisesCircle.Variation

private theorem ratio {k a b : ℝ} (hk : 0 < k) (hf : force k a = force k b) :
    sin b = (exp (k * cos a) / exp (k * cos b)) * sin a := by
  unfold force at hf
  field_simp
  apply mul_left_cancel₀ hk.ne'
  linarith

private theorem cos_le {k a b c : ℝ} (hk : 0 < k) (hs : a+b+c = 0)
    (ha : sin a ≠ 0) (hb : force k a = force k b) (hc : force k a = force k c) :
    cos a ≤ cos b := by
  by_contra! h
  let q := exp (k * cos a) / exp (k * cos b)
  let r := exp (k * cos a) / exp (k * cos c)
  have hq : 1 < q := (one_lt_div (exp_pos _)).mpr (exp_lt_exp.mpr (by gcongr))
  have hr : 0 < r := by unfold r; positivity
  have eb : sin b = q * sin a := ratio hk hb
  have ec : sin c = r * sin a := ratio hk hc
  have hab : cos b + q * cos a + r = 0 := by
    apply mul_left_cancel₀ ha
    have ht : sin (a+b) = -sin c := by rw [show a+b = -c by linarith, sin_neg]
    rw [sin_add, eb, ec] at ht
    linarith
  have hsq : sin a ^ 2 < sin b ^ 2 := by
    rw [eb, mul_pow]
    exact lt_mul_of_one_lt_left (sq_pos_of_ne_zero ha) (by nlinarith)
  have hsum : 0 < cos a + cos b := by
    by_contra! hn
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h.le) hn,
      sin_sq_add_cos_sq a, sin_sq_add_cos_sq b]
  nlinarith [mul_pos (sub_pos.mpr hq) (show 0 < cos a by linarith)]

private theorem equal_cos {k a b c : ℝ} (hk : 0 < k) (hs : a+b+c = 0)
    (ha : sin a ≠ 0) (hb : force k a = force k b) (hc : force k a = force k c) :
    cos a = cos b := by
  have hne : sin b ≠ 0 := by
    rw [ratio hk hb]
    exact mul_ne_zero (by positivity) ha
  exact le_antisymm (cos_le hk hs ha hb hc)
    (cos_le hk (by linarith : b+a+c = 0) hne hb.symm (hb.symm.trans hc))

private theorem angles {k a b c : ℝ} (hk : 0 < k) (hs : a+b+c = 0)
    (ha : sin a ≠ 0) (hb : force k a = force k b) (hc : force k a = force k c) :
    cos a = -(1/2) ∧ SameSite b a := by
  have eb := equal_cos hk hs ha hb hc
  have ec := equal_cos hk (by linarith : a+c+b = 0) ha hc hb
  have sb : sin b = sin a := by rw [ratio hk hb, eb, div_self (exp_pos _).ne', one_mul]
  have sc : sin c = sin a := by rw [ratio hk hc, ec, div_self (exp_pos _).ne', one_mul]
  constructor
  · have ht : sin (a+b) = -sin c := by rw [show a+b = -c by linarith, sin_neg]
    rw [sin_add, ← eb, sb, sc] at ht
    apply mul_left_cancel₀ ha
    linarith
  · obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff (b-a)).mp (by
      rw [cos_sub, ← eb, sb]; nlinarith [sin_sq_add_cos_sq a])
    exact ⟨m, by linarith⟩

private theorem balance {k : ℝ} {x : Fin 3 → ℝ} (h : Critical k x) :
    force k (x 1 - x 0) = force k (x 2 - x 1) ∧
    force k (x 1 - x 0) = force k (x 0 - x 2) := by
  have hv (v : Fin 3 → ℝ) : velocity k x v 0 = 0 := (pathD k x v 0).deriv.symm.trans (h v)
  have h1 := hv ![0, 1, 0]
  have h0 := hv ![1, 0, 0]
  norm_num [velocity, Fin.sum_univ_succ] at h1 h0
  rw [force_swap k (x 0) (x 1), force_swap k (x 1) (x 2)] at h1
  rw [force_swap k (x 0) (x 1), force_swap k (x 2) (x 0)] at h0
  constructor <;> linarith

private theorem cos_ne {a b : ℝ} (h : ¬ SameSite a b) : cos (a-b) ≠ 1 := by
  intro he
  obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff _).mp he
  exact h ⟨m, by linarith⟩

theorem p3_three {k : ℝ} (hk : 0 < k) : P3 3 k := by
  intro x h hd
  obtain ⟨hb, hc⟩ := balance h
  have ha : sin (x 1 - x 0) ≠ 0 := by
    intro hz
    have hz' : sin (x 2 - x 1) = 0 := by rw [ratio hk hb, hz, mul_zero]
    have h1 := (sin_eq_zero_iff_cos_eq.mp hz).resolve_left (cos_ne (hd 1 0 (by decide)))
    have h2 := (sin_eq_zero_iff_cos_eq.mp hz').resolve_left (cos_ne (hd 2 1 (by decide)))
    apply cos_ne (hd 2 0 (by decide))
    rw [show x 2 - x 0 = (x 2 - x 1) + (x 1 - x 0) by ring, cos_add, h1, h2, hz]
    ring
  obtain ⟨he, m, hm⟩ := angles hk (by ring : x 1 - x 0 + (x 2 - x 1) + (x 0 - x 2) = 0) ha hb hc
  have ht : cos (2 * π / 3) = cos (x 1 - x 0) := by
    rw [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three, he]
  obtain ⟨j, hj | hj⟩ := Real.cos_eq_cos_iff.mp ht
  · refine ⟨Equiv.refl _, x 0, ![0, j, 2*j+m], ?_⟩
    intro i
    fin_cases i <;> norm_num <;> linarith
  · refine ⟨Equiv.swap 1 2, x 0, ![0, 2*j+m-1, j-1], ?_⟩
    intro i
    fin_cases i <;> norm_num [Equiv.swap_apply_def] <;> linarith

theorem p2_three {k : ℝ} (hk : 0 < k) : P2 3 k :=
  p2_of_p3_and_c (p3_three hk) (c_le_four hk (by decide))

theorem part_a_three {k : ℝ} (hk : 0 < k) :
    ∀ x : Fin 3 → ℝ, IsLocalMin (energy 3 k) x → IsEquispacedRotation 3 x :=
  part_a_of_p2 (p2_three hk)

#print axioms p3_three
#print axioms p2_three
#print axioms part_a_three
end Minilab.Conjectures.VonMisesCircle.Variation
