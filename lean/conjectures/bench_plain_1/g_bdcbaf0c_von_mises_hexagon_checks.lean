import conjectures.bench_plain_1.g_bdcbaf0c_von_mises_hexagon

/-! Expanded API regression tests and witnesses for the six-label classification. -/
open Real
open Minilab.Conjectures.VonMisesCircle.Pentagon
noncomputable section
namespace Minilab.Conjectures.VonMisesCircle.Hexagon.Audit

private def E (k : ℝ) (x : Fin 6 → ℝ) := (1/36:ℝ) * ∑ i, ∑ j, exp (k*cos (x i-x j))

private def R (x : Fin 6 → ℝ) := ∃ (p : Equiv.Perm (Fin 6)) (c : ℝ) (t : Fin 6 → ℤ),
    ∀ j, x (p j) = c + 2*π*j.val/6 + 2*π*t j
variable {k : ℝ}
private theorem eqE (k : ℝ) : E k = energy 6 k := by
  funext x
  norm_num [E,energy,vonMises]

example (hk : 0 < k) (x : Fin 6 → ℝ) :
    ((∀ i, fderiv ℝ (E k) x (Pi.single i 1) = 0) ∧
    ∀ v, 0 ≤ fderiv ℝ (fderiv ℝ (E k)) x v v) ↔ R x := by
  rw [eqE]
  have h := Hexagon.classification hk x
  rw [funext_iff] at h
  simpa [gradEnergy,R,IsEquispacedRotation] using h

example (hk : 0 < k) (x : Fin 6 → ℝ) (hm : IsLocalMin (E k) x) : R x := by
  rw [eqE] at hm
  simpa [R,IsEquispacedRotation] using Hexagon.part_a_six hk x hm

example (hk : 0 < k) (x : Fin 6 → Angle)
    (hm : IsLocalMin (fun y : Fin 6 → Angle =>
      (1/36:ℝ)*∑ i, ∑ j, exp (k*Angle.cos (y i-y j))) x) :
    ∃ (p : Equiv.Perm (Fin 6)) (c : Angle), ∀ j,
      x (p j) = c + ((2*π*j.val/6 : ℝ) : Angle) := by
  have he : (fun y : Fin 6 → Angle =>
      (1/36:ℝ)*∑ i, ∑ j, exp (k*Angle.cos (y i-y j))) = Variation.torusEnergy (n := 6) k := by
    funext y
    norm_num [Variation.torusEnergy]
  rw [he] at hm
  simpa [Variation.torusRegular] using Hexagon.part_a_six_torus hk x hm

example : Variation.P2 6 (2/3) := p2_six_low (by norm_num) le_rfl
example : Variation.P2 6 (2/3) := Separation.p2_six_high le_rfl


-- Criticality at a genuine collision is possible. The site in C is existential.
example (hk : 0 < k) :
    Variation.Critical k (fun _ : Fin 6 => 0) ∧
    ∃ a b : Fin 6, a ≠ b ∧
      deriv (deriv (fun t : ℝ => ∑ _ : Fin 6, exp (k * cos (t - 0)))) 0 < 0 := by
  have hc : Variation.Critical k (fun _ : Fin 6 => 0) := by
    intro v
    rw [(Variation.pathD k _ v 0).deriv]
    simp [Variation.velocity, Variation.force]
  obtain ⟨a,b,hab,_,hn⟩ := collision_six hk _ hc
    ⟨0,1,by decide,0,by simp⟩
  exact ⟨hc,a,b,hab,hn⟩

example (hk : 0 < k) (x : Fin 6 → ℝ)
    (hg : ∀ i, fderiv ℝ (E k) x (Pi.single i 1) = 0)
    (hd : Function.Injective (fun i => (x i : Angle))) : R x := by
  rw [eqE] at hg
  have hc := (Variation.critical_iff_grad_zero k x).mpr (funext hg)
  have he := p3_six hk x hc (fun a b hne hs =>
    hne (hd ((Variation.site_iff _ _).mp hs)))
  simpa [R,IsEquispacedRotation] using he

-- Two equilateral triangles separated by a quarter turn.
open Complex in
theorem triangles :
    ∃ z : Fin 6 → ℂ, (∀ i, ‖z i‖ = 1) ∧ P z 1 = 0 ∧ P z 2 = 0 ∧ P z 3 ≠ 0 ∧
      Function.Injective z := by
  let q : ℂ := (-1 + Real.sqrt 3 * I)/2
  have hs : (↑(Real.sqrt 3) : ℂ)^2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have he : q^2 + q + 1 = 0 := by
    unfold q
    ring_nf
    rw [hs, Complex.I_sq]
    ring
  have hc : q^3 = 1 := by linear_combination (q-1)*he
  have hu : ‖q‖ = 1 := by
    have h := congrArg norm hc
    rw [norm_pow, norm_one] at h
    have hz : (‖q‖-1) * (‖q‖^2 + ‖q‖ + 1) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (by positivity))
  let z : Fin 6 → ℂ := ![1,q,q^2,I,I*q,I*q^2]
  refine ⟨z,?_,?_,?_,?_,?_⟩
  · intro i
    fin_cases i <;> simp [z,norm_pow,hu]
  · simp [z,P,Fin.sum_univ_succ]
    linear_combination (1+I)*he
  · simp [z,P,Fin.sum_univ_succ,mul_pow]
    ring
  · simp [z,P,Fin.sum_univ_succ,mul_pow,← pow_mul]
    simp only [show (6:ℕ) = 3*2 by decide, pow_mul q 3, hc]
    intro h
    have e := congrArg Complex.re h
    norm_num at e
  · have hn : 1 < Real.sqrt 3 := by norm_num [Real.lt_sqrt]
    have hl : Real.sqrt 3 < 2 := by norm_num [Real.sqrt_lt']
    have hq : q^2 = -q-1 := by linear_combination he
    intro i j hij
    have a := congrArg Complex.re hij
    have b := congrArg Complex.im hij
    fin_cases i <;> fin_cases j
    all_goals try rfl
    all_goals simp [z,hq] at a
    all_goals simp [z,hq] at b
    all_goals norm_num [q] at a
    all_goals norm_num [q] at b
    all_goals linarith

#print axioms triangles
end Minilab.Conjectures.VonMisesCircle.Hexagon.Audit
