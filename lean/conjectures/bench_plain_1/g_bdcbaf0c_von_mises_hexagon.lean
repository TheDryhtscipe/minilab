import conjectures.bench_plain_1.g_bdcbaf0c_von_mises_sixtracepositive
import conjectures.bench_plain_1.g_bdcbaf0c_von_mises_six_window
import conjectures.bench_plain_1.g_bdcbaf0c_von_mises_positive

/-! Six labels, all positive concentrations. The low and high proofs meet at 2/3. -/
noncomputable section
open Real
open scoped ComplexConjugate
namespace Minilab.Conjectures.VonMisesCircle.Hexagon
open Pentagon Variation

private theorem each_root {z : Labels → ℂ} (hz : ∀ i, ‖z i‖ = 1) (hs : size z = 0)
    (w : ℂ) (hw : w ≠ 0) (he : w^6 = -U z) : ∃ i, z i = w := by
  have h (m : ℕ) (h1 : 1 ≤ m) (h2 : m ≤ 5) : P z m = 0 := by
    have h := moment_bound hz m (by omega)
    rw [hs,mul_zero] at h
    exact norm_le_zero_iff.mp h
  have f (m : ℕ) : ∑ i, (z i / w)^m = P z m / w^m := by
    simp_rw [div_pow, ← Finset.sum_div, P]
  have e : (∑ i, ∑ m ∈ Finset.range 6, (z i / w)^m) = 6 := by
    rw [Finset.sum_comm]
    simp_rw [f]
    have hp : P z 0 = 6 := by simp [P]
    norm_num [Finset.sum_range_succ, hp, h 1 (by decide) (by decide),
      h 2 (by decide) (by decide), h 3 (by decide) (by decide),
      h 4 (by decide) (by decide), h 5 (by decide) (by decide)]
  obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (e.trans_ne (by norm_num))
  have hu := near_sixth hz i
  rw [hs,mul_zero] at hu
  have ha : z i^6 = -U z := by
    have h0 := norm_le_zero_iff.mp hu
    linear_combination h0
  have hg := geom_sum_mul (z i/w) 6
  rw [div_pow, ha, ← he, div_self (pow_ne_zero _ hw), sub_self] at hg
  exact ⟨i,(div_eq_one_iff_eq hw).mp (sub_eq_zero.mp ((mul_eq_zero.mp hg).resolve_left hi))⟩

private def target (c : ℝ) (j : Labels) := c + 2*π*j.val/6

private theorem target_inj (c : ℝ) : Function.Injective (points (target c)) := by
  intro i j e
  obtain ⟨m,hm⟩ := (same (target c) i j).mp e
  unfold target at hm
  have he : (i.val:ℝ) = j.val + 6 * (m:ℝ) := by
    apply mul_left_cancel₀ pi_ne_zero
    linarith
  have h : (i.val:ℤ) = j.val + 6 * m := by exact_mod_cast he
  apply Fin.ext
  have hi : i.val < 6 := i.isLt
  have hj : j.val < 6 := j.isLt
  omega

theorem regular_of_moments (x : Labels → ℝ) (h1 : P (points x) 1 = 0)
    (h2 : P (points x) 2 = 0) (h3 : P (points x) 3 = 0) :
    IsEquispacedRotation 6 x ∧ Function.Injective (points x) := by
  have hs : size (points x) = 0 := by simp [size,h1,h2,h3]
  let y := target (x 0)
  have hu := near_sixth (unit x) 0
  rw [hs,mul_zero] at hu
  have h0 : (points x 0)^6 = -U (points x) := by
    have ha := norm_le_zero_iff.mp hu
    linear_combination ha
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

theorem low {k : ℝ} (hk : 0 < k) (hu : k ≤ 2/3) {x : Labels → ℝ}
    (hx : StablePairs k x) :
    IsEquispacedRotation 6 x ∧ Function.Injective (points x) :=
  regular_of_moments x (vanish hk hu hx).1 (vanish hk hu hx).2.1
    (vanish hk hu hx).2.2

theorem p2_six_low {k : ℝ} (hk : 0 < k) (hu : k ≤ 2/3) : P2 6 k :=
  fun _ hx => (low hk hu (stable_of_second hx)).1

theorem p3_six {k : ℝ} (hk : 0 < k) : P3 6 k := by
  rcases le_total k (2/3) with h | h
  · intro x hc hd
    exact (low hk h (x := x) ⟨hc,fun i j hne he => (hd i j hne he).elim⟩).1
  exact Separation.p3_six_high h

theorem collision_six {k : ℝ} (hk : 0 < k) : C 6 k := by
  rcases le_total k (2/3) with h | h
  · rintro x hc ⟨a,b,hab,he⟩
    by_contra! hn
    have hs : StablePairs k x := ⟨hc,fun i j h1 h2 => hn i j h1 h2⟩
    exact hab ((low hk h hs).2 ((same x a b).mpr he))
  exact c_six (by linarith)

theorem p2_six {k : ℝ} (hk : 0 < k) : P2 6 k :=
  p2_of_p3_and_c (p3_six hk) (collision_six hk)

theorem part_a_six {k : ℝ} (hk : 0 < k) :
    ∀ x : Fin 6 → ℝ, IsLocalMin (energy 6 k) x → IsEquispacedRotation 6 x :=
  part_a_of_p2 (p2_six hk)

theorem part_a_six_torus {k : ℝ} (hk : 0 < k) (z : Fin 6 → Angle)
    (hm : IsLocalMin (torusEnergy k) z) : torusRegular z :=
  part_a_torus_of_p2 (p2_six hk) z hm

private theorem regular_critical (k : ℝ) {x : Fin 6 → ℝ} (hx : IsEquispacedRotation 6 x) :
    Critical k x := by
  obtain ⟨p,c,m,h⟩ := hx
  have col (i : Fin 6) : ∑ j, force k (x j - x i) = 0 := by
    obtain ⟨i,rfl⟩ := p.surjective i
    have e (j : Fin 6) : force k (x (p j) - x (p i)) =
        force k (Spectral.angle j - Spectral.angle i) := by
      rw [show x (p j) - x (p i) = Spectral.angle j - Spectral.angle i +
            (↑(m j - m i : ℤ) : ℝ) * (2*π) by rw [h,h]; unfold Spectral.angle; push_cast; ring,
          force, force, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]
    rw [← Equiv.sum_comp p (fun j => force k (x j-x (p i)))]
    simp_rw [e]
    simpa [repulsion, Finset.sum_neg_distrib] using Separation.regular_row k i
  have row0 (i : Fin 6) : ∑ j, force k (x i - x j) = 0 := by
    simp_rw [force_swap k (x i) _, Finset.sum_neg_distrib,col,neg_zero]
  intro v
  rw [(pathD k x v 0).deriv]
  simp only [velocity, zero_mul, add_zero, mul_sub, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun i j => force k (x i-x j)*v j)]
  simp only [← Finset.sum_mul, row0, col, zero_mul, Finset.sum_const_zero, sub_zero, mul_zero]

theorem classification {k : ℝ} (hk : 0 < k) (x : Fin 6 → ℝ) :
    (gradEnergy 6 k x = 0 ∧ ∀ v, 0 ≤ fderiv ℝ (fderiv ℝ (energy 6 k)) x v v) ↔
      IsEquispacedRotation 6 x := by
  constructor
  · exact fun h => p2_six hk x ((secondOrder_iff k x).mpr h)
  · intro hx
    refine ⟨(critical_iff_grad_zero k x).mp (regular_critical k hx), fun v => ?_⟩
    by_cases hv : ∃ c, ∀ i, v i = c
    · obtain ⟨c,h⟩ := hv
      rw [← Spectral.pairing, show v = fun _ => c from funext h, Spectral.rotation]
      simp
    exact (Spectral.strict_nonconstant (by decide) hk hx v hv).le

theorem witness {k : ℝ} (hk : 0 < k) : SecondOrder k (Spectral.angle (n := 6)) :=
  (secondOrder_iff _ _).mpr ((classification hk _).mpr (Spectral.canonical_regular 6))

theorem zero_boundary : IsLocalMin (energy 6 0) (fun _ => 0) ∧
    ¬ IsEquispacedRotation 6 (fun _ => 0) := by
  constructor
  · unfold IsLocalMin IsMinFilter
    exact Filter.Eventually.of_forall fun y => by simp [energy,vonMises]
  · rintro ⟨_,c,m,h⟩
    have e0 := h 0
    have e1 := h 1
    norm_num at e0 e1
    have he : (6:ℝ) * ((m 0:ℝ) - m 1) = 1 := by
      apply mul_left_cancel₀ pi_ne_zero
      linarith
    have : (6:ℤ) * (m 0 - m 1) = 1 := by exact_mod_cast he
    omega

#print axioms regular_of_moments
#print axioms low
#print axioms p2_six_low
#print axioms p3_six
#print axioms collision_six
#print axioms p2_six
#print axioms part_a_six
#print axioms part_a_six_torus
#print axioms classification
#print axioms witness
#print axioms zero_boundary
end Minilab.Conjectures.VonMisesCircle.Hexagon
