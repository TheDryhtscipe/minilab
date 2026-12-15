import conjectures.bench_plain_1.g_bdcbaf0c_von_mises_sevenpositive
import conjectures.bench_plain_1.g_bdcbaf0c_von_mises_separation
import conjectures.bench_plain_1.g_bdcbaf0c_von_mises_torus
import conjectures.bench_plain_1.g_bdcbaf0c_von_mises_positive

/-! Seven labels, 0 < κ ≤ 2. The reverse implication holds at every positive κ. -/
noncomputable section
open Real
open scoped ComplexConjugate
namespace Minilab.Conjectures.VonMisesCircle.Heptagon
open Pentagon Variation

private theorem each_root {z : Labels → ℂ} (hz : ∀ i, ‖z i‖ = 1)
    (h1 : P z 1 = 0) (h2 : P z 2 = 0) (h3 : P z 3 = 0)
    (w : ℂ) (he : w^7 = U z) : ∃ i, z i = w := by
  have h := characteristic hz w
  rw [he,h1,h2,h3] at h
  by_contra! hn
  have hp := Finset.prod_ne_zero_iff.mpr
    (show ∀ i ∈ Finset.univ, w - z i ≠ 0 from fun i _ => sub_ne_zero.mpr (hn i).symm)
  apply hp
  simpa [eq_comm] using h

private def target (c : ℝ) (j : Labels) := c + 2*π*j.val/7

private theorem target_inj (c : ℝ) : Function.Injective (points (target c)) := by
  intro i j e
  obtain ⟨m,hm⟩ := (same (target c) i j).mp e
  unfold target at hm
  have he : (i.val:ℝ) = j.val + 7 * (m:ℝ) := by
    apply mul_left_cancel₀ pi_ne_zero
    linarith
  have h : (i.val:ℤ) = j.val + 7 * m := by exact_mod_cast he
  apply Fin.ext
  have hi : i.val < 7 := i.isLt
  have hj : j.val < 7 := j.isLt
  omega

theorem regular_of_moments (x : Labels → ℝ) (h1 : P (points x) 1 = 0)
    (h2 : P (points x) 2 = 0) (h3 : P (points x) 3 = 0) :
    IsEquispacedRotation 7 x ∧ Function.Injective (points x) := by
  have hs : size (points x) = 0 := by simp [size,h1,h2,h3]
  let y := target (x 0)
  have hu := near_seventh (unit x) 0
  rw [hs] at hu
  have h0 : (points x 0)^7 = U (points x) := by
    have ha := norm_le_zero_iff.mp hu
    linear_combination ha
  have ex (j : Labels) : ∃ i, points x i = points y j := by
    apply each_root (unit x) h1 h2 h3 (points y j)
    rw [← h0]
    unfold points
    rw [← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul]
    apply Complex.exp_eq_exp_iff_exists_int.mpr
    refine ⟨j.val,?_⟩
    unfold y target
    push_cast
    ring
  choose f hf using ex
  have hinj : Function.Injective f := by
    intro i j he
    exact target_inj (x 0) ((hf i).symm.trans ((congrArg (points x) he).trans (hf j)))
  let p := Equiv.ofBijective f ⟨hinj,Finite.injective_iff_surjective.mp hinj⟩
  constructor
  · have h (i : Labels) : SameSite (x (p i)) (y i) := by
      have e := hf i
      unfold points at e
      rw [Complex.exp_eq_exp_iff_exists_int] at e
      obtain ⟨m,hm⟩ := e
      refine ⟨m, ?_⟩
      change x (f i) = y i + m * (2*π)
      simpa using congrArg Complex.im hm
    unfold SameSite at h
    choose m hm using h
    refine ⟨p,x 0,m,fun i => ?_⟩
    rw [hm]
    unfold y target
    push_cast
    ring
  · intro a b hab
    obtain ⟨i,rfl⟩ := p.surjective a
    obtain ⟨j,rfl⟩ := p.surjective b
    exact congrArg p (target_inj (x 0) ((hf i).symm.trans (hab.trans (hf j))))

/-- doc-y6q, n=7. No criticality assumption. The ordered sum includes collision terms. -/
theorem cot_positive {k : ℝ} (hk : 0 < k) (hu : k ≤ 2) (x : Labels → ℝ)
    (hn : ¬ IsEquispacedRotation 7 x) : 0 < ∑ i, ∑ j, cotPair k x i j := by
  by_contra! h
  have he := (coercive (unit x) hk hu (cot_trace k x)).trans h
  have hq := nonpos_of_mul_nonpos_right he
    (mul_pos (by norm_num) (weight_pos hk 7 (by decide)))
  apply hn
  suffices h : P (points x) 1 = 0 ∧ P (points x) 2 = 0 ∧ P (points x) 3 = 0 from
    (regular_of_moments x h.1 h.2.1 h.2.2).1
  refine ⟨?_,?_,?_⟩ <;> apply norm_eq_zero.mp <;>
    nlinarith [sq_nonneg ‖P (points x) 1‖,sq_nonneg ‖P (points x) 2‖,sq_nonneg ‖P (points x) 3‖]

theorem low {k : ℝ} (hk : 0 < k) (hu : k ≤ 2) {x : Labels → ℝ} (hx : StablePairs k x) :
    IsEquispacedRotation 7 x ∧ Function.Injective (points x) := by
  obtain ⟨a,b,c⟩ := vanish hk hu hx
  exact regular_of_moments x a b c

theorem p2_seven {k : ℝ} (hk : 0 < k) (hu : k ≤ 2) : P2 7 k :=
  fun _ hx => (low hk hu (stable_of_second hx)).1

theorem p3_seven {k : ℝ} (hk : 0 < k) (hu : k ≤ 2) : P3 7 k := by
  intro x hc hd
  exact (low hk hu (x := x) ⟨hc,fun i j hne he => (hd i j hne he).elim⟩).1

theorem collision_seven {k : ℝ} (hk : 0 < k) (hu : k ≤ 2) : C 7 k := by
  rintro x hc ⟨a,b,hab,he⟩
  by_contra! hn
  have hs : StablePairs k x := ⟨hc,fun i j h1 h2 => hn i j h1 h2⟩
  exact hab ((low hk hu hs).2 ((same x a b).mpr he))

theorem part_a_seven {k : ℝ} (hk : 0 < k) (hu : k ≤ 2) :
    ∀ x : Fin 7 → ℝ, IsLocalMin (energy 7 k) x → IsEquispacedRotation 7 x :=
  part_a_of_p2 (p2_seven hk hu)

theorem part_a_seven_torus {k : ℝ} (hk : 0 < k) (hu : k ≤ 2) (z : Fin 7 → Angle)
    (hm : IsLocalMin (torusEnergy k) z) : torusRegular z :=
  part_a_torus_of_p2 (p2_seven hk hu) z hm

private theorem regular_critical (k : ℝ) {x : Fin 7 → ℝ} (hx : IsEquispacedRotation 7 x) :
    Critical k x := by
  obtain ⟨p,c,m,h⟩ := hx
  have col (i : Fin 7) : ∑ j, force k (x j - x i) = 0 := by
    obtain ⟨i,rfl⟩ := p.surjective i
    have e (j : Fin 7) : force k (x (p j) - x (p i)) =
        force k (Spectral.angle j - Spectral.angle i) := by
      rw [show x (p j) - x (p i) = Spectral.angle j - Spectral.angle i +
            (↑(m j - m i : ℤ) : ℝ) * (2*π) by rw [h,h]; unfold Spectral.angle; push_cast; ring,
          force, force, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]
    rw [← Equiv.sum_comp p (fun j => force k (x j-x (p i)))]
    simp_rw [e]
    simpa [repulsion, Finset.sum_neg_distrib] using Separation.regular_row k i
  have row0 (i : Fin 7) : ∑ j, force k (x i - x j) = 0 := by
    simp_rw [force_swap k (x i) _, Finset.sum_neg_distrib,col,neg_zero]
  intro v
  rw [(pathD k x v 0).deriv]
  simp only [velocity, zero_mul, add_zero, mul_sub, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun i j => force k (x i-x j)*v j)]
  simp only [← Finset.sum_mul, row0, col, zero_mul, Finset.sum_const_zero, sub_zero, mul_zero]

theorem regular_second {k : ℝ} (hk : 0 < k) {x : Fin 7 → ℝ}
    (hx : IsEquispacedRotation 7 x) : SecondOrder k x := by
  apply (secondOrder_iff k x).mpr
  refine ⟨(critical_iff_grad_zero k x).mp (regular_critical k hx), fun v => ?_⟩
  by_cases hv : ∃ c, ∀ i, v i = c
  · obtain ⟨c,h⟩ := hv
    rw [← Spectral.pairing, show v = fun _ => c from funext h, Spectral.rotation]
    simp
  exact (Spectral.strict_nonconstant (by decide) hk hx v hv).le

theorem classification {k : ℝ} (hk : 0 < k) (hu : k ≤ 2) (x : Fin 7 → ℝ) :
    (gradEnergy 7 k x = 0 ∧ ∀ v, 0 ≤ fderiv ℝ (fderiv ℝ (energy 7 k)) x v v) ↔
      IsEquispacedRotation 7 x := by
  rw [← secondOrder_iff]
  exact ⟨p2_seven hk hu x,regular_second hk⟩

theorem cot_zero_iff {k : ℝ} (hk : 0 < k) (hu : k ≤ 2) (x : Labels → ℝ) :
    (∑ i, ∑ j, cotPair k x i j) = 0 ↔ IsEquispacedRotation 7 x := by
  constructor
  · intro he
    by_contra hn
    exact (cot_positive hk hu x hn).ne' he
  · intro hr
    obtain ⟨r,hr',hs⟩ := trace_nonpos (stable_of_second (regular_second hk hr))
    rw [(cot_trace k x).unique hs]
    exact le_antisymm hr' (le_trans (by have := weight_pos hk 7 (by decide); positivity)
      (coercive (unit x) hk hu hs))

theorem witness {k : ℝ} (hk : 0 < k) : SecondOrder k (Spectral.angle (n := 7)) :=
  regular_second hk (Spectral.canonical_regular 7)

theorem zero_boundary : IsLocalMin (energy 7 0) (fun _ => 0) ∧
    ¬ IsEquispacedRotation 7 (fun _ => 0) := by
  constructor
  · unfold IsLocalMin IsMinFilter
    exact Filter.Eventually.of_forall fun y => by simp [energy,vonMises]
  · rintro ⟨_,c,m,h⟩
    have e0 := h 0
    have e1 := h 1
    norm_num at e0 e1
    have he : (7:ℝ) * ((m 0:ℝ) - m 1) = 1 := by
      apply mul_left_cancel₀ pi_ne_zero
      linarith
    have : (7:ℤ) * (m 0 - m 1) = 1 := by exact_mod_cast he
    omega

#print axioms regular_of_moments
#print axioms cot_positive
#print axioms low
#print axioms p2_seven
#print axioms p3_seven
#print axioms collision_seven
#print axioms part_a_seven
#print axioms part_a_seven_torus
#print axioms regular_second
#print axioms classification
#print axioms cot_zero_iff
#print axioms witness
#print axioms zero_boundary
end Minilab.Conjectures.VonMisesCircle.Heptagon
