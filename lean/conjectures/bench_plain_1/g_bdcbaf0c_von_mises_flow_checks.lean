import conjectures.bench_plain_1.g_bdcbaf0c_von_mises_flow_exists

/-! Expanded API regression tests and witnesses for Part (c), for n ≥ 3 at high
concentration. -/
open Real Set Filter Topology
noncomputable section
namespace Minilab.Conjectures.VonMisesCircle.Flow.Audit
open Variation Clump

private def E (n : ℕ) (k : ℝ) (x : Fin n → ℝ) :=
  (1/(n:ℝ)^2) * ∑ i, ∑ j, exp (k*cos (x i-x j))

private def R (n : ℕ) (x : Fin n → ℝ) := ∃ (p : Equiv.Perm (Fin n)) (c : ℝ) (t : Fin n → ℤ),
    ∀ j, x (p j) = c + 2*π*j.val/n + 2*π*t j

/-- The gradient flow, written out. -/
private def F (n : ℕ) (k : ℝ) (γ : ℝ → Fin n → ℝ) :=
  ∀ t : ℝ, HasDerivAt γ (-(fun i => fderiv ℝ (E n k) (γ t) (Pi.single i 1))) t

private def Conv (n : ℕ) (γ : ℝ → Fin n → ℝ) := ∃ q, R n q ∧ Tendsto γ atTop (𝓝 q)

/-- The exceptional set, written out. -/
private def Bad (n : ℕ) (k : ℝ) : Set (Fin n → ℝ) :=
  {θ | ∃ γ : ℝ → Fin n → ℝ, γ 0 = θ ∧ F n k γ ∧ ¬ Conv n γ}

/-- The threshold of doc-cn8 §2, written out. -/
private def T (n : ℕ) : ℝ :=
  (n:ℝ)^2/11 * (log 2 + (Nat.floor ((n:ℝ)/2) : ℝ) * log (3*((n:ℝ)-1)/2)) + 3/4*(n:ℝ)^2

variable {n : ℕ} {k : ℝ} {γ : ℝ → Fin n → ℝ}

private theorem eqE (n : ℕ) (k : ℝ) : E n k = energy n k := rfl
private theorem eqF (γ : ℝ → Fin n → ℝ) : F n k γ ↔ IsGradientFlow n k γ := Iff.rfl
private theorem eqR (x : Fin n → ℝ) : R n x ↔ IsEquispacedRotation n x := by
  simp [R, IsEquispacedRotation]
private theorem eqConv (γ : ℝ → Fin n → ℝ) : Conv n γ ↔ ConvergesToEquispaced n γ := by
  simp [Conv, ConvergesToEquispaced, eqR]
private theorem eqBad (n : ℕ) (k : ℝ) : Bad n k = BadInitialSet n k := by
  ext θ
  simp [Bad, BadInitialSet, eqF, eqConv]

private theorem eqT (n : ℕ) : T n = kappaSharp n := by
  have h : Nat.floor ((n:ℝ)/2) = n/2 := by
    simpa using Nat.floor_div_eq_div (K := ℝ) n 2
  simp [T, kappaSharp, h]

private theorem high33 : High 3 3 := by
  unfold High
  have h1 := Real.exp_one_gt_d9
  have h2 : (3/2:ℝ) ≤ exp (1/2) := by linarith [add_one_le_exp (1/2:ℝ)]
  have e : exp (3 * (1 - cos (π / (3:ℕ)))) = exp 1 * exp (1/2) := by
    rw [← exp_add]
    norm_num [cos_pi_div_three]
  rw [e]
  push_cast
  nlinarith

-- The third clause of the recorded statement, restricted to n ≥ 3 and the recorded
-- threshold: the exceptional initial points have measure zero.
example (hn : 3 ≤ n) (hk : T n ≤ k) : MeasureTheory.volume (Bad n k) = 0 := by
  rw [eqBad, eqT] at *
  exact part_c_sharp hn hk

-- The same statement from concentration of order n² log n.
example (hn : 3 ≤ n) (hk : 8/9 * (n:ℝ)^2 * log n ≤ k) :
    MeasureTheory.volume (Bad n k) = 0 := by
  rw [eqBad]
  exact part_c_log hn hk

-- The same statement from the hypothesis of the cut argument, written out.
example (hn : 3 ≤ n) (hk : 0 < k)
    (h : ((n:ℝ) - 2) * (k + 1) ≤ exp (k * (1 - cos (π / n)))) :
    MeasureTheory.volume (Bad n k) = 0 := by
  rw [eqBad]
  exact part_c hn hk h

-- The third clause of the recorded conjecture at n = 3, k = 3, below the recorded threshold.
example : MeasureTheory.volume (BadInitialSet 3 3) = 0 :=
  part_c le_rfl (by norm_num) high33

example : MeasureTheory.volume (BadInitialSet 7 100) = 0 := by
  refine part_c_log (by norm_num) ?_
  have h8 : log (7:ℝ) ≤ 3 * log 2 := by
    have : log (7:ℝ) ≤ log ((2:ℝ)^3) := log_le_log (by norm_num) (by norm_num)
    rwa [Real.log_pow] at this
  have := Real.log_two_lt_d9
  push_cast
  nlinarith

-- The drift of the flow, written out. For k > 0 a label within half a turn pushes away.
example (hγ : F n k γ) (i : Fin n) (t : ℝ) :
    HasDerivAt (fun s => γ s i)
      (2 / (n:ℝ)^2 * ∑ j, k * sin (γ t i - γ t j) * exp (k * cos (γ t i - γ t j))) t := by
  have h := coord hγ i t
  simpa only [push, repulsion_eq] using h

-- The energy does not increase along a trajectory.
example (hγ : F n k γ) : Antitone fun t => E n k (γ t) :=
  antitone_of_deriv_nonpos (fun t => (energyD hγ t).differentiableAt) fun t => by
    rw [eqE, (energyD hγ t).deriv]
    linarith [speed_nonneg k (γ t)]

-- The sum of the labels is conserved.
example (hγ : F n k γ) (t : ℝ) : ∑ i, γ t i = ∑ i, γ 0 i := mean hγ t

-- A trajectory converges to a regular polygon exactly when no two labels start at one site.
example (hn : 3 ≤ n) (hk : T n ≤ k) (hγ : F n k γ) :
    Conv n γ ↔ ∀ a b, a ≠ b → ∀ m : ℤ, γ 0 a - γ 0 b ≠ m * (2*π) := by
  rw [eqT] at hk
  rw [eqConv, converges_iff hn ((kappaSharp_pos hn).trans_le hk) (high_sharp hn hk) hγ]
  refine forall_congr' fun a => forall_congr' fun b => imp_congr_right fun _ => ?_
  rw [Ne, cos_eq_one_iff, not_exists]
  exact forall_congr' fun m => ⟨fun h e => h e.symm, fun h e => h e.symm⟩

-- The exceptional set is the collision set: countably many hyperplanes.
example (hn : 3 ≤ n) (hk : T n ≤ k) :
    Bad n k = {θ | ∃ a b, a ≠ b ∧ ∃ m : ℤ, θ a - θ b = m * (2*π)} := by
  rw [eqBad, eqT] at *
  exact bad_eq hn ((kappaSharp_pos hn).trans_le hk) (high_sharp hn hk)

-- A trajectory exists from every initial point and is the only one, at every concentration.
example (hk : 0 ≤ k) (θ : Fin n → ℝ) : ∃! γ : ℝ → Fin n → ℝ, γ 0 = θ ∧ F n k γ :=
  exists_unique_flow hk θ

-- Existence and convergence, with uniqueness among all trajectories from the point.
example (hn : 3 ≤ n) (hk : T n ≤ k) (θ : Fin n → ℝ)
    (hθ : ∀ a b, a ≠ b → ∀ m : ℤ, θ a - θ b ≠ m * (2*π)) :
    ∃ γ : ℝ → Fin n → ℝ, (γ 0 = θ ∧ F n k γ ∧ Conv n γ) ∧
      ∀ γ' : ℝ → Fin n → ℝ, γ' 0 = θ → F n k γ' → γ' = γ := by
  rw [eqT] at hk
  simp only [eqConv]
  exact main hn ((kappaSharp_pos hn).trans_le hk) (high_sharp hn hk) θ hθ

-- Witness: the trajectory resting at a regular polygon is a gradient flow and converges.
example [NeZero n] (k : ℝ) :
    F n k (fun _ => Spectral.angle) ∧ Conv n (fun _ => Spectral.angle) := by
  constructor
  · intro t
    have hg : gradEnergy n k (Spectral.angle (n := n)) = 0 :=
      (critical_iff_grad_zero k _).mp (regular_critical k (Spectral.canonical_regular n))
    have h := hasDerivAt_const t (Spectral.angle (n := n))
    have e : -(fun i => fderiv ℝ (E n k) (Spectral.angle (n := n)) (Pi.single i 1)) = 0 := by
      have : (fun i => fderiv ℝ (E n k) (Spectral.angle (n := n)) (Pi.single i 1)) =
          gradEnergy n k Spectral.angle := rfl
      rw [this, hg, neg_zero]
    rw [e]
    exact h
  · exact (eqConv _).mpr ⟨Spectral.angle, Spectral.canonical_regular n, tendsto_const_nhds⟩

-- Witness: the total collision is an exceptional point, so the set is null but not empty.
example (hn : 3 ≤ n) (hk : T n ≤ k) : (fun _ : Fin n => (0:ℝ)) ∈ Bad n k := by
  rw [eqBad, eqT] at *
  rw [bad_eq hn ((kappaSharp_pos hn).trans_le hk) (high_sharp hn hk)]
  have h0 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
    simp [Fin.ext_iff]
  exact ⟨⟨0, by omega⟩, ⟨1, by omega⟩, h0, 0, by simp⟩

-- Two labels that share a site at time 0 share a site at every time, at every k ≥ 0.
example (hk : 0 ≤ k) (hγ : F n k γ) (a b : Fin n) (m : ℤ)
    (h0 : γ 0 a - γ 0 b = m * (2*π)) (t : ℝ) : ∃ m' : ℤ, γ t a - γ t b = m' * (2*π) := by
  have h := collide hk hγ a b ((cos_eq_one_iff _).mpr ⟨m, h0.symm⟩) t
  obtain ⟨m', hm'⟩ := (cos_eq_one_iff _).mp h
  exact ⟨m', hm'.symm⟩

-- The hypothesis 0 < k carries weight: the inequality of the cut argument alone holds at k = 0.
example : High 3 0 := by
  unfold High
  norm_num

-- The space of initial points is not itself null.
example (hn : 0 < n) : MeasureTheory.volume (univ : Set (Fin n → ℝ)) ≠ 0 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  simp

end Minilab.Conjectures.VonMisesCircle.Flow.Audit
