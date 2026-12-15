import conjectures.bench_plain_1.g_bdcbaf0c_von_mises_heptagon

/-! Expanded API regression tests and witnesses for the seven-label classification. -/
open Real
open Minilab.Conjectures.VonMisesCircle.Pentagon
noncomputable section
namespace Minilab.Conjectures.VonMisesCircle.Heptagon.Audit

private def E (k : ℝ) (x : Fin 7 → ℝ) := (1/49:ℝ) * ∑ i, ∑ j, exp (k*cos (x i-x j))

private def R (x : Fin 7 → ℝ) := ∃ (p : Equiv.Perm (Fin 7)) (c : ℝ) (t : Fin 7 → ℤ),
    ∀ j, x (p j) = c + 2*π*j.val/7 + 2*π*t j
variable {k : ℝ}
private theorem eqE (k : ℝ) : E k = energy 7 k := by
  funext x
  norm_num [E,energy,vonMises]

example (hk : 0 < k) (hu : k ≤ 2) (x : Fin 7 → ℝ) :
    ((∀ i, fderiv ℝ (E k) x (Pi.single i 1) = 0) ∧
    ∀ v, 0 ≤ fderiv ℝ (fderiv ℝ (E k)) x v v) ↔ R x := by
  rw [eqE]
  have h := Heptagon.classification hk hu x
  rw [funext_iff] at h
  simpa [gradEnergy,R,IsEquispacedRotation] using h

example (hk : 0 < k) (hu : k ≤ 2) (x : Fin 7 → ℝ) (hm : IsLocalMin (E k) x) : R x := by
  rw [eqE] at hm
  simpa [R,IsEquispacedRotation] using Heptagon.part_a_seven hk hu x hm

example (hk : 0 < k) (hu : k ≤ 2) (x : Fin 7 → Angle)
    (hm : IsLocalMin (fun y : Fin 7 → Angle =>
      (1/49:ℝ)*∑ i, ∑ j, exp (k*Angle.cos (y i-y j))) x) :
    ∃ (p : Equiv.Perm (Fin 7)) (c : Angle), ∀ j,
      x (p j) = c + ((2*π*j.val/7 : ℝ) : Angle) := by
  have he : (fun y : Fin 7 → Angle =>
      (1/49:ℝ)*∑ i, ∑ j, exp (k*Angle.cos (y i-y j))) = Variation.torusEnergy (n := 7) k := by
    funext y
    norm_num [Variation.torusEnergy]
  rw [he] at hm
  simpa [Variation.torusRegular] using Heptagon.part_a_seven_torus hk hu x hm

example : Variation.P2 7 2 := p2_seven (by norm_num) le_rfl
example : Variation.SecondOrder (1/1000000) (Spectral.angle (n := 7)) :=
  witness (by norm_num)
example : Variation.SecondOrder 20 (Spectral.angle (n := 7)) := witness (by norm_num)

-- Criticality at a genuine collision is possible. The site in C is existential.
example (hk : 0 < k) (hu : k ≤ 2) :
    Variation.Critical k (fun _ : Fin 7 => 0) ∧
    ∃ a b : Fin 7, a ≠ b ∧
      deriv (deriv (fun t : ℝ => ∑ _ : Fin 7, exp (k * cos (t - 0)))) 0 < 0 := by
  have hc : Variation.Critical k (fun _ : Fin 7 => 0) := by
    intro v
    rw [(Variation.pathD k _ v 0).deriv]
    simp [Variation.velocity, Variation.force]
  obtain ⟨a,b,hab,_,hn⟩ := collision_seven hk hu _ hc
    ⟨0,1,by decide,0,by simp⟩
  exact ⟨hc,a,b,hab,hn⟩

example (hk : 0 < k) (hu : k ≤ 2) (x : Fin 7 → ℝ)
    (hg : ∀ i, fderiv ℝ (E k) x (Pi.single i 1) = 0)
    (hd : Function.Injective (fun i => (x i : Angle))) : R x := by
  rw [eqE] at hg
  have hc := (Variation.critical_iff_grad_zero k x).mpr (funext hg)
  have he := p3_seven hk hu x hc (fun a b hne hs =>
    hne (hd ((Variation.site_iff _ _).mp hs)))
  simpa [R,IsEquispacedRotation] using he


-- Check the test off the stationary locus as well, including coincident lifts.
private def V (k : ℝ) (x : Fin 7 → ℝ) (y : ℝ) :=
  ∑ j, exp (k * cos (y - x j))

open scoped Classical in
example (hk : 0 < k) (hu : k ≤ 2) (x : Fin 7 → ℝ) (hn : ¬ R x) :
    0 < ∑ i, ∑ j, if i = j then (0:ℝ) else
      if (x i : Angle) = (x j : Angle) then -deriv (deriv (V k x)) (x i) else
      cos ((x i-x j)/2) / sin ((x i-x j)/2) / 2 *
        (-deriv (V k x) (x i) - -deriv (V k x) (x j)) := by
  have h := cot_positive hk hu x (by simpa [IsEquispacedRotation,R] using hn)
  simp only [cotPair,drive_eq,same,Variation.site_iff] at h
  exact h

open Variation

-- The two oriented entries give 2κ at a right angle.
example (k : ℝ) : (∑ i, ∑ j, cotPair k (![0,π/2] : Fin 2 → ℝ) i j) = 2*k := by
  let x : Fin 2 → ℝ := ![0,π/2]
  have hd : points x 0 ≠ points x 1 := by
    intro he
    have h := congrArg Complex.re he
    norm_num [points,x,Complex.exp_ofReal_mul_I_re] at h
  have h0 : drive k x 0 = -k := by simp [drive,x,Fin.sum_univ_succ,force]
  have h1 : drive k x 1 = k := by simp [drive,x,Fin.sum_univ_succ,force]
  change (∑ i, ∑ j, cotPair k x i j) = _
  simp only [Fin.sum_univ_two, cotPair, hd, Ne.symm hd, Fin.zero_ne_one, (show (1 : Fin 2) ≠ 0 by decide),
    ↓reduceIte, h0, h1]
  norm_num [x,show π / 2 / 2 = π / 4 by ring,show -π / 2 / 2 = -(π / 4) by ring,
    show -(π / 2) / 2 = -(π / 4) by ring,cos_pi_div_four,sin_pi_div_four]
  field_simp
  ring

-- Two different lifts of the same site must take the curvature branch.
example (k : ℝ) : cotPair k (![0,2*π] : Fin 2 → ℝ) 0 1 = 2*k*exp k := by
  let x : Fin 2 → ℝ := ![0,2*π]
  have he : points x 0 = points x 1 := (same x _ _).mpr ⟨-1,by simp [x]⟩
  change cotPair k x 0 1 = _
  rw [cotPair, ite_eq_right Fin.zero_ne_one, ite_eq_left he, potentialD2]
  simp [Fin.sum_univ_two,x,curvature]
  ring


-- A collision in the input does not prescribe which cluster must split.
example (hk : 0 < k) (hu : k ≤ 2) (x : Fin 7 → ℝ)
    (hg : ∀ i, fderiv ℝ (E k) x (Pi.single i 1) = 0)
    (hc : ∃ a b, a ≠ b ∧ (x a : Angle) = (x b : Angle)) :
    ∃ a b, a ≠ b ∧ (x a : Angle) = (x b : Angle) ∧
      deriv (deriv (V k x)) (x a) < 0 := by
  rw [eqE] at hg
  obtain ⟨a,b,hne,he⟩ := hc
  obtain ⟨i,j,hij,hs,hn⟩ := collision_seven hk hu x
    ((critical_iff_grad_zero k x).mpr (funext hg))
    ⟨a,b,hne,(site_iff _ _).mpr he⟩
  exact ⟨i,j,hij,(site_iff _ _).mp hs,hn⟩

-- Arbitrarily many other labels may approach the site at the same time.
open Filter Topology in
example {n : ℕ} (k : ℝ) (x : Fin n → ℝ) (i j : Fin n)
    (hne : i ≠ j) (he : (x i : Angle) = (x j : Angle)) :
    Tendsto (fun y => cotPair k y i j) (𝓝 x)
      (𝓝 (-deriv (deriv (fun t : ℝ => ∑ r, exp (k*cos (t-x r)))) (x i))) := by
  have h := (cotPair_continuous k i j).tendsto x
  have eq : cotPair k x i j = -deriv (deriv (potential k x)) (x i) := by
    rw [cotPair,ite_eq_right hne,ite_eq_left ((same x i j).mpr ((site_iff _ _).mpr he))]
  rw [eq] at h
  exact h

-- The quantitative inequality uses the original power sums and Bessel normalisation.
example (hk : 0 < k) (hu : k ≤ 2) (x : Fin 7 → ℝ) :
    let p := fun m : ℕ => ∑ j, Complex.exp (x j * Complex.I) ^ m
    504 * besselI 7 k * (‖p 1‖^2 + ‖p 2‖^2 + ‖p 3‖^2) ≤
      ∑ i, ∑ j, cotPair k x i j := by
  have h := coercive (unit x) hk hu (cot_trace k x)
  norm_num [weight] at h
  rw [show 36 * (14 * besselI 7 k) = 504 * besselI 7 k by ring] at h
  exact h

end Minilab.Conjectures.VonMisesCircle.Heptagon.Audit
