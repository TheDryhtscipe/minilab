import conjectures.bench_plain_1.g_bdcbaf0c_von_mises_window
import conjectures.bench_plain_1.g_bdcbaf0c_von_mises_cyclic

/-! doc-mwe, four labels. Sort once, then rotate only the scalar equations. -/
noncomputable section
open Real Set
namespace Minilab.Conjectures.VonMisesCircle.Variation

theorem ordered_lifts {n : ℕ} (x : Fin n → ℝ)
    (hd : ∀ a b, a ≠ b → ¬ SameSite (x a) (x b)) :
    ∃ (p : Equiv.Perm (Fin n)) (y : Fin n → ℝ) (m : Fin n → ℤ),
      StrictMono y ∧ (∀ i, y i ∈ Ico 0 (2*π)) ∧ ∀ i, x (p i) = y i + m i * (2*π) := by
  have ex (i) : ∃ m : ℤ, x i - m * (2*π) ∈ Ico 0 (2*π) := by
    simpa [zsmul_eq_mul] using
      (existsUnique_sub_zsmul_mem_Ico (by positivity : (0:ℝ) < 2*π) (x i) 0).exists
  choose m hm using ex
  let r := fun i => x i - m i * (2*π)
  let p := Tuple.sort r
  refine ⟨p, r ∘ p, m ∘ p, ?_, fun i => hm (p i), fun i => (sub_add_cancel _ _).symm⟩
  intro i j hij
  refine lt_of_le_of_ne (Tuple.monotone_sort r hij.le) ?_
  intro he
  apply hd (p i) (p j) (p.injective.ne hij.ne)
  refine ⟨m (p i) - m (p j), ?_⟩
  change x (p i) - m (p i) * (2*π) = x (p j) - m (p j) * (2*π) at he
  push_cast
  linarith

theorem lifted_balance {n : ℕ} {k : ℝ} {x y : Fin n → ℝ} (hc : Critical k x)
    (p : Equiv.Perm (Fin n)) (m : Fin n → ℤ)
    (he : ∀ i, x (p i) = y i + m i * (2*π)) (i : Fin n) :
    ∑ j, repulsion k (y i - y j) = 0 := by
  have eq (j) : force k (x (p i) - x (p j)) = force k (y i - y j) := by
    rw [show x (p i) - x (p j) = y i - y j + (↑(m i - m j : ℤ) : ℝ) * (2*π) by
      push_cast; linarith [he i, he j], force, force, cos_add_int_mul_two_pi,
      sin_add_int_mul_two_pi]
  unfold repulsion
  simp_rw [← eq, Finset.sum_neg_distrib]
  rw [Equiv.sum_comp p (fun j => force k (x (p i) - x j)), Cyclic.rows hc, neg_zero]

private theorem flip (k a b : ℝ) (h : a+b = 2*π) :
    repulsion k a = -repulsion k b := by
  rw [show a = 2*π-b by linarith, repulsion_eq, repulsion_eq, sin_two_pi_sub, cos_two_pi_sub]
  ring

private theorem normal {k a b c d : ℝ} (hk : 0 < k)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hs : a+b+c+d = 2*π)
    (hab : a+b ≤ π) (hbc : b+c ≤ π)
    (h1 : repulsion k a = repulsion k b + repulsion k (b+c))
    (h2 : repulsion k c = repulsion k b + repulsion k (a+b))
    (h3 : repulsion k d = repulsion k c + repulsion k (b+c)) :
    a = π/2 ∧ b = π/2 ∧ c = π/2 ∧ d = π/2 := by
  have nn (x : ℝ) (hx : 0 ≤ x) (hu : x ≤ π) : 0 ≤ repulsion k x := by
    rw [repulsion_eq]
    exact mul_nonneg (mul_nonneg hk.le (sin_nonneg_of_nonneg_of_le_pi hx hu)) (exp_pos _).le
  have h4 := nn _ (by linarith : 0 ≤ a+b) hab
  have h5 := nn _ (by linarith : 0 ≤ b+c) hbc
  have hp : 0 < repulsion k b := by
    rw [repulsion_eq]
    exact mul_pos (mul_pos hk (sin_pos_of_pos_of_lt_pi hb (by linarith))) (exp_pos _)
  have hu : d < π := by
    by_contra! h
    linarith [flip k d (2*π-d) (by ring), nn (2*π-d) (by linarith) (by linarith)]
  obtain ⟨t, ht, he, _, hanti⟩ := inflection hk
  rcases le_or_gt t b with h | h
  · have le : d ≤ b := by
      by_contra! he'
      linarith [hanti (show b ∈ Icc t π from ⟨h, by linarith⟩)
        (show d ∈ Icc t π from ⟨by linarith, hu.le⟩) he']
    have heq : repulsion k (π-b) = repulsion k b := by
      rw [show π-b = a by linarith, h1, show b+c = π by linarith,
        show repulsion k π = 0 by simp [repulsion_eq], add_zero]
    have mid : b = π/2 := by
      rcases lt_trichotomy b (π/2) with h' | h' | h'
      · exact False.elim ((reflection_lt hk hb h').ne heq)
      · exact h'
      · have hu' := reflection_lt hk (show 0 < π-b by linarith) (by linarith)
        rw [sub_sub_cancel] at hu'
        exact False.elim (hu'.ne heq.symm)
    exact ⟨by linarith, mid, by linarith, by linarith⟩
  · have ct := cos_pos_of_mem_Ioo (show t ∈ Ioo (-(π/2)) (π/2) from
      ⟨by linarith [pi_pos, ht.1], ht.2⟩)
    have cb := cos_lt_cos_of_nonneg_of_le_pi hb.le (by linarith [ht.2, pi_pos]) h
    have hcur : k * sin b ^ 2 ≤ cos b := by
      rw [Real.sin_sq] at he ⊢
      nlinarith [mul_pos hk (show 0 < cos b ^ 2 - cos t ^ 2 by nlinarith)]
    have w {y : ℝ} := window_lt (y := y) hk hb (h.trans ht.2) hcur
    have wc := w hc.le (by linarith)
    rw [add_comm c b] at wc
    linarith [w ha.le hab]

set_option maxHeartbeats 800000 in
theorem square_gaps {k a b c d : ℝ} (hk : 0 < k)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hs : a+b+c+d = 2*π)
    (h1 : repulsion k a = repulsion k b + repulsion k (b+c))
    (h2 : repulsion k c = repulsion k b + repulsion k (a+b))
    (h3 : repulsion k d = repulsion k c + repulsion k (b+c)) :
    a = π/2 ∧ b = π/2 ∧ c = π/2 ∧ d = π/2 := by
  have f := flip k (c+d) (a+b) (by linarith)
  have g := flip k (d+a) (b+c) (by linarith)
  rcases le_total (a+b) π with e | e <;> rcases le_total (b+c) π with j | j
  · exact normal hk ha hb hc hd hs e j h1 h2 h3
  · obtain ⟨u,v,w,z⟩ := normal hk hd ha hb hc (by linarith) (by linarith) e
      (by linarith) (by linarith) h2
    exact ⟨v,w,z,u⟩
  · obtain ⟨u,v,w,z⟩ := normal hk hb hc hd ha (by linarith) j (by linarith)
      (by linarith) h3 (by linarith)
    exact ⟨z,u,v,w⟩
  · obtain ⟨u,v,w,z⟩ := normal hk hc hd ha hb (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith)
    exact ⟨w,z,u,v⟩

theorem p3_four {k : ℝ} (hk : 0 < k) : P3 4 k := by
  intro x h hd
  obtain ⟨p,y,m,hy,hr,he⟩ := ordered_lifts x hd
  have r := lifted_balance h p m he
  have r1 := r 1
  have r2 := r 2
  have r3 := r 3
  have neg (i j) : repulsion k (y i - y j) = -repulsion k (y j - y i) := by
    unfold repulsion
    rw [force_swap k (y i) (y j)]
  simp only [Fin.sum_univ_four, sub_self, show repulsion k 0 = 0 by simp [repulsion_eq],
    add_zero] at r1 r2 r3
  rw [neg 1 2, neg 1 3] at r1
  rw [neg 2 3] at r2
  have wrap := flip k (2*π-(y 3-y 0)) (y 3-y 0) (by ring)
  have h01 := sub_pos.mpr (hy (show (0 : Fin 4) < 1 by decide))
  have h12 := sub_pos.mpr (hy (show (1 : Fin 4) < 2 by decide))
  have h23 := sub_pos.mpr (hy (show (2 : Fin 4) < 3 by decide))
  have h30 : 0 < 2*π-(y 3-y 0) := by linarith [(hr 0).1, (hr 3).2]
  obtain ⟨a,b,c,_⟩ := square_gaps hk h01 h12 h23 h30 (by ring)
    (by rw [sub_add_sub_cancel']; linarith)
    (by rw [sub_add_sub_cancel']; linarith)
    (by rw [sub_add_sub_cancel']; linarith)
  refine ⟨p, y 0, m, fun j => ?_⟩
  rw [he, mul_comm (2*π) (↑(m j) : ℝ)]
  fin_cases j <;> norm_num <;> linarith

theorem p2_four {k : ℝ} (hk : 0 < k) : P2 4 k :=
  p2_of_p3_and_c (p3_four hk) (c_le_four hk le_rfl)

theorem part_a_four {k : ℝ} (hk : 0 < k) :
    ∀ x : Fin 4 → ℝ, IsLocalMin (energy 4 k) x → IsEquispacedRotation 4 x :=
  part_a_of_p2 (p2_four hk)

theorem square_second {k : ℝ} (hk : 0 < k) : SecondOrder k ![0, π/2, π, -(π/2)] := by
  have e3 : π - π/2 = π/2 := by ring
  have e5 : -(π/2) - π/2 = -π := by ring
  constructor
  · intro v
    rw [(pathD k _ v 0).deriv]
    simp [velocity, Fin.sum_univ_four, force, e3, e5, sin_add, cos_add]
    ring
  · intro v
    rw [variation]
    simp [Fin.sum_univ_four, curvature, e3, e5, sin_add, cos_add]
    positivity

#print axioms ordered_lifts
#print axioms lifted_balance
#print axioms square_gaps
#print axioms p3_four
#print axioms p2_four
#print axioms part_a_four
#print axioms square_second
end Minilab.Conjectures.VonMisesCircle.Variation
