import conjectures.bench_plain_1.g_bdcbaf0c_von_mises_tracepositive
import conjectures.bench_plain_1.g_bdcbaf0c_von_mises_five
import conjectures.bench_plain_1.g_bdcbaf0c_von_mises_positive

/-! Five labels, all positive concentrations. The low and high proofs overlap. -/
noncomputable section
open Real
open scoped ComplexConjugate
namespace Minilab.Conjectures.VonMisesCircle.Pentagon
open Variation

private theorem each_root {z : Labels → ℂ} (hz : ∀ i, ‖z i‖ = 1) (hs : size z = 0)
    (w : ℂ) (hw : w ≠ 0) (he : w^5 = U z) : ∃ i, z i = w := by
  have h (m : ℕ) (h1 : 1 ≤ m) (h2 : m ≤ 4) : P z m = 0 := by
    have h := moment_bound hz m (by omega)
    rw [hs,mul_zero] at h
    exact norm_le_zero_iff.mp h
  have f (m : ℕ) : ∑ i, (z i / w)^m = P z m / w^m := by
    simp_rw [div_pow, ← Finset.sum_div, P]
  have e : (∑ i, ∑ m ∈ Finset.range 5, (z i / w)^m) = 5 := by
    rw [Finset.sum_comm]
    simp_rw [f]
    have hp : P z 0 = 5 := by simp [P,Labels]
    norm_num [Finset.sum_range_succ, hp, h 1 (by decide) (by decide),
      h 2 (by decide) (by decide), h 3 (by decide) (by decide), h 4 (by decide) (by decide)]
  obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (e.trans_ne (by norm_num))
  have hu := near_fifth hz i
  rw [hs,mul_zero] at hu
  have ha := sub_eq_zero.mp (norm_le_zero_iff.mp hu)
  have hg := geom_sum_mul (z i/w) 5
  rw [div_pow, ha, ← he, div_self (pow_ne_zero _ hw), sub_self] at hg
  exact ⟨i,(div_eq_one_iff_eq hw).mp (sub_eq_zero.mp ((mul_eq_zero.mp hg).resolve_left hi))⟩

private def target (c : ℝ) (j : Labels) := c + 2*π*j.val/5

private theorem target_inj (c : ℝ) : Function.Injective (points (target c)) := by
  intro i j e
  obtain ⟨m,hm⟩ := (same (target c) i j).mp e
  unfold target at hm
  have he : (i.val:ℝ) = j.val + 5 * (m:ℝ) := by
    apply mul_left_cancel₀ pi_ne_zero
    linarith
  have h : (i.val:ℤ) = j.val + 5 * m := by exact_mod_cast he
  apply Fin.ext
  have hi : i.val < 5 := i.isLt
  have hj : j.val < 5 := j.isLt
  omega

theorem regular_of_moments (x : Labels → ℝ) (h1 : P (points x) 1 = 0)
    (h2 : P (points x) 2 = 0) :
    IsEquispacedRotation 5 x ∧ Function.Injective (points x) := by
  have hs : size (points x) = 0 := by simp [size,h1,h2]
  let y := target (x 0)
  have hu := near_fifth (unit x) 0
  rw [hs,mul_zero] at hu
  have h0 := sub_eq_zero.mp (norm_le_zero_iff.mp hu)
  have ex (j : Labels) : ∃ i, points x i = points y j := by
    apply each_root (unit x) hs (points y j) (Complex.exp_ne_zero _)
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

theorem low {k : ℝ} (hk : 0 < k) (hu : k ≤ 7/20) {x : Labels → ℝ} (hx : StablePairs k x) :
    IsEquispacedRotation 5 x ∧ Function.Injective (points x) :=
  regular_of_moments x (vanish hk hu hx).1 (vanish hk hu hx).2

theorem p2_five_low {k : ℝ} (hk : 0 < k) (hu : k ≤ 7/20) : P2 5 k :=
  fun _ hx => (low hk hu (stable_of_second hx)).1

theorem p3_five {k : ℝ} (hk : 0 < k) : P3 5 k := by
  rcases le_total k (7/20) with h | h
  · intro x hc hd
    exact (low hk h (x := x) ⟨hc,fun i j hne he => (hd i j hne he).elim⟩).1
  exact Separation.p3_five_high (by linarith)

theorem collision_five {k : ℝ} (hk : 0 < k) : C 5 k := by
  rcases le_total k (7/20) with h | h
  · rintro x hc ⟨a,b,hab,he⟩
    by_contra! hn
    have hs : StablePairs k x := ⟨hc,fun i j h1 h2 => hn i j h1 h2⟩
    exact hab ((low hk h hs).2 ((same x a b).mpr he))
  exact c_five (by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3/2)])

theorem p2_five {k : ℝ} (hk : 0 < k) : P2 5 k :=
  p2_of_p3_and_c (p3_five hk) (collision_five hk)

theorem part_a_five {k : ℝ} (hk : 0 < k) :
    ∀ x : Fin 5 → ℝ, IsLocalMin (energy 5 k) x → IsEquispacedRotation 5 x :=
  part_a_of_p2 (p2_five hk)

theorem part_a_five_torus {k : ℝ} (hk : 0 < k) (z : Fin 5 → Angle)
    (hm : IsLocalMin (torusEnergy k) z) : torusRegular z :=
  part_a_torus_of_p2 (p2_five hk) z hm

#print axioms regular_of_moments
#print axioms low
#print axioms p2_five_low
#print axioms p3_five
#print axioms collision_five
#print axioms p2_five
#print axioms part_a_five
#print axioms part_a_five_torus

private theorem regular_critical (k : ℝ) {x : Fin 5 → ℝ} (hx : IsEquispacedRotation 5 x) :
    Critical k x := by
  obtain ⟨p,c,m,h⟩ := hx
  have col (i : Fin 5) : ∑ j, force k (x j - x i) = 0 := by
    obtain ⟨i,rfl⟩ := p.surjective i
    have e (j : Fin 5) : force k (x (p j) - x (p i)) =
        force k (Spectral.angle j - Spectral.angle i) := by
      rw [show x (p j) - x (p i) = Spectral.angle j - Spectral.angle i +
            (↑(m j - m i : ℤ) : ℝ) * (2*π) by rw [h,h]; unfold Spectral.angle; push_cast; ring,
          force, force, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]
    rw [← Equiv.sum_comp p (fun j => force k (x j-x (p i)))]
    simp_rw [e]
    simpa [repulsion, Finset.sum_neg_distrib] using Separation.regular_row k i
  have row0 (i : Fin 5) : ∑ j, force k (x i - x j) = 0 := by
    simp_rw [force_swap k (x i) _, Finset.sum_neg_distrib,col,neg_zero]
  intro v
  rw [(pathD k x v 0).deriv]
  simp only [velocity, zero_mul, add_zero, mul_sub, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun i j => force k (x i-x j)*v j)]
  simp only [← Finset.sum_mul, row0, col, zero_mul, Finset.sum_const_zero, sub_zero, mul_zero]

theorem classification {k : ℝ} (hk : 0 < k) (x : Fin 5 → ℝ) :
    (gradEnergy 5 k x = 0 ∧ ∀ v, 0 ≤ fderiv ℝ (fderiv ℝ (energy 5 k)) x v v) ↔
      IsEquispacedRotation 5 x := by
  constructor
  · exact fun h => p2_five hk x ((secondOrder_iff k x).mpr h)
  · intro hx
    refine ⟨(critical_iff_grad_zero k x).mp (regular_critical k hx), fun v => ?_⟩
    by_cases hv : ∃ c, ∀ i, v i = c
    · obtain ⟨c,h⟩ := hv
      rw [← Spectral.pairing, show v = fun _ => c from funext h, Spectral.rotation]
      simp
    exact (Spectral.strict_nonconstant (by decide) hk hx v hv).le

theorem witness {k : ℝ} (hk : 0 < k) : SecondOrder k (Spectral.angle (n := 5)) :=
  (secondOrder_iff _ _).mpr ((classification hk _).mpr (Spectral.canonical_regular 5))

theorem zero_boundary : IsLocalMin (energy 5 0) (fun _ => 0) ∧
    ¬ IsEquispacedRotation 5 (fun _ => 0) := by
  constructor
  · unfold IsLocalMin IsMinFilter
    exact Filter.Eventually.of_forall fun y => by simp [energy,vonMises]
  · rintro ⟨_,c,m,h⟩
    have e0 := h 0
    have e1 := h 1
    norm_num at e0 e1
    have he : (5:ℝ) * ((m 0:ℝ) - m 1) = 1 := by
      apply mul_left_cancel₀ pi_ne_zero
      linarith
    have : (5:ℤ) * (m 0 - m 1) = 1 := by exact_mod_cast he
    omega

#print axioms classification
#print axioms witness
#print axioms zero_boundary
end Minilab.Conjectures.VonMisesCircle.Pentagon
