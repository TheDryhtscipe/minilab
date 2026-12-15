import conjectures.bench_plain_1.g_bdcbaf0c_von_mises_clump_threshold

/-! Expanded API regression tests and witnesses for the high-concentration classification. -/
open Real
noncomputable section
namespace Minilab.Conjectures.VonMisesCircle.Clump.Audit
open Variation

private def E (n : ℕ) (k : ℝ) (x : Fin n → ℝ) :=
  (1/(n:ℝ)^2) * ∑ i, ∑ j, exp (k*cos (x i-x j))

private def R (n : ℕ) (x : Fin n → ℝ) := ∃ (p : Equiv.Perm (Fin n)) (c : ℝ) (t : Fin n → ℤ),
    ∀ j, x (p j) = c + 2*π*j.val/n + 2*π*t j

private def V {n : ℕ} (k : ℝ) (x : Fin n → ℝ) (y : ℝ) := ∑ j, exp (k * cos (y - x j))

/-- The threshold of doc-cn8 §2, written out. -/
private def T (n : ℕ) : ℝ :=
  (n:ℝ)^2/11 * (log 2 + (Nat.floor ((n:ℝ)/2) : ℝ) * log (3*((n:ℝ)-1)/2)) + 3/4*(n:ℝ)^2

variable {n : ℕ} {k : ℝ}

private theorem eqE (n : ℕ) (k : ℝ) : E n k = energy n k := rfl
private theorem eqV (k : ℝ) (x : Fin n → ℝ) : V k x = potential k x := rfl

private theorem eqT (n : ℕ) : T n = kappaSharp n := by
  have h : Nat.floor ((n:ℝ)/2) = n/2 := by
    simpa using Nat.floor_div_eq_div (K := ℝ) n 2
  simp [T, kappaSharp, h]

-- The recorded statement: critical with positive semidefinite Hessian iff equispaced.
example (hn : 3 ≤ n) (hk : T n ≤ k) (x : Fin n → ℝ) :
    ((∀ i, fderiv ℝ (E n k) x (Pi.single i 1) = 0) ∧
    ∀ v, 0 ≤ fderiv ℝ (fderiv ℝ (E n k)) x v v) ↔ R n x := by
  rw [eqE, eqT] at *
  have h := classification_sharp hn hk x
  rw [funext_iff] at h
  simpa [gradEnergy, R, IsEquispacedRotation] using h

-- The same statement from concentration of order n² log n.
example (hn : 3 ≤ n) (hk : 8/9 * (n:ℝ)^2 * log n ≤ k) (x : Fin n → ℝ) :
    ((∀ i, fderiv ℝ (E n k) x (Pi.single i 1) = 0) ∧
    ∀ v, 0 ≤ fderiv ℝ (fderiv ℝ (E n k)) x v v) ↔ R n x := by
  rw [eqE]
  have h := classification_log hn hk x
  rw [funext_iff] at h
  simpa [gradEnergy, R, IsEquispacedRotation] using h

-- The same statement from the hypothesis of the cut argument, written out.
example (hn : 3 ≤ n) (hk : 0 < k)
    (h : ((n:ℝ) - 2) * (k + 1) ≤ exp (k * (1 - cos (π / n)))) (x : Fin n → ℝ) :
    ((∀ i, fderiv ℝ (E n k) x (Pi.single i 1) = 0) ∧
    ∀ v, 0 ≤ fderiv ℝ (fderiv ℝ (E n k)) x v v) ↔ R n x := by
  rw [eqE]
  have h := classification hn hk h x
  rw [funext_iff] at h
  simpa [gradEnergy, R, IsEquispacedRotation] using h

example (hn : 3 ≤ n) (hk : T n ≤ k) (x : Fin n → ℝ) (hm : IsLocalMin (E n k) x) : R n x := by
  rw [eqE] at hm
  rw [eqT] at hk
  simpa [R, IsEquispacedRotation] using part_a_sharp hn hk x hm

example (hn : 3 ≤ n) (hk : T n ≤ k) (z : Fin n → Angle)
    (hm : IsLocalMin (fun y : Fin n → Angle =>
      (1/(n:ℝ)^2) * ∑ i, ∑ j, exp (k*Angle.cos (y i-y j))) z) :
    ∃ (p : Equiv.Perm (Fin n)) (c : Angle), ∀ j,
      z (p j) = c + ((2*π*j.val/n : ℝ) : Angle) := by
  rw [eqT] at hk
  exact part_a_torus_sharp hn hk z hm

-- P3: a critical point with distinct sites is equispaced.
example (hn : 3 ≤ n) (hk : T n ≤ k) (x : Fin n → ℝ)
    (hg : ∀ i, fderiv ℝ (E n k) x (Pi.single i 1) = 0)
    (hd : Function.Injective (fun i => (x i : Angle))) : R n x := by
  rw [eqE] at hg
  rw [eqT] at hk
  have hc := (critical_iff_grad_zero k x).mpr (funext hg)
  have he := (clump_marching hn hk).1 x hc (fun a b hne hs =>
    hne (hd ((site_iff _ _).mp hs)))
  simpa [R, IsEquispacedRotation] using he

-- C: a collision in the input does not prescribe which cluster must split.
example (hn : 3 ≤ n) (hk : T n ≤ k) (x : Fin n → ℝ)
    (hg : ∀ i, fderiv ℝ (E n k) x (Pi.single i 1) = 0)
    (hc : ∃ a b, a ≠ b ∧ (x a : Angle) = (x b : Angle)) :
    ∃ a b, a ≠ b ∧ (x a : Angle) = (x b : Angle) ∧
      deriv (deriv (V k x)) (x a) < 0 := by
  rw [eqE] at hg
  rw [eqT] at hk
  obtain ⟨a, b, hne, he⟩ := hc
  obtain ⟨i, j, hij, hs, hneg⟩ := (clump_marching hn hk).2 x
    ((critical_iff_grad_zero k x).mpr (funext hg))
    ⟨a, b, hne, (site_iff _ _).mpr he⟩
  exact ⟨i, j, hij, (site_iff _ _).mp hs, hneg⟩

-- The cut argument proves more: every repeated site has negative curvature.
example (hn : 3 ≤ n) (hk : T n ≤ k) (x : Fin n → ℝ)
    (hg : ∀ i, fderiv ℝ (E n k) x (Pi.single i 1) = 0)
    (a b : Fin n) (hab : a ≠ b) (he : (x a : Angle) = (x b : Angle)) :
    deriv (deriv (V k x)) (x a) < 0 := by
  rw [eqE] at hg
  rw [eqT] at hk
  exact pair_negative hn ((kappaSharp_pos hn).trans_le hk) (high_sharp hn hk)
    ((critical_iff_grad_zero k x).mpr (funext hg)) a b hab ((site_iff _ _).mpr he)

-- Two labels at a critical point share a site or lie further apart than π/n.
example (hn : 3 ≤ n) (hk : T n ≤ k) (x : Fin n → ℝ)
    (hg : ∀ i, fderiv ℝ (E n k) x (Pi.single i 1) = 0) (a b : Fin n) :
    (x a : Angle) = (x b : Angle) ∨ cos (x a - x b) < cos (π / n) := by
  rw [eqE] at hg
  rw [eqT] at hk
  rcases sites hn ((kappaSharp_pos hn).trans_le hk) (high_sharp hn hk)
    ((critical_iff_grad_zero k x).mpr (funext hg)) a b with h | h
  · exact Or.inl ((site_iff _ _).mp h)
  · exact Or.inr h

-- A total collision is critical, so the hypothesis of C can hold.
example (hn : 3 ≤ n) (hk : T n ≤ k) :
    Critical k (fun _ : Fin n => 0) ∧
      deriv (deriv (fun t : ℝ => ∑ _ : Fin n, exp (k * cos (t - 0)))) 0 < 0 := by
  rw [eqT] at hk
  have hc : Critical k (fun _ : Fin n => 0) := by
    intro v
    rw [(pathD k _ v 0).deriv]
    simp [velocity, force]
  have h0 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
    simp [Fin.ext_iff]
  exact ⟨hc, pair_negative hn ((kappaSharp_pos hn).trans_le hk) (high_sharp hn hk) hc
    ⟨0, by omega⟩ ⟨1, by omega⟩ h0 ⟨0, by simp⟩⟩

-- The regular configuration passes the second-order test, so the hypothesis of P2 can hold.
example (hn : 3 ≤ n) (hk : T n ≤ k) : SecondOrder k (Spectral.angle (n := n)) := by
  rw [eqT] at hk
  exact witness hn ((kappaSharp_pos hn).trans_le hk) (high_sharp hn hk)

-- The floor in the recorded threshold at an odd and an even label count.
example : kappaSharp 3 = 9/11 * (log 2 + log 3) + 27/4 := by
  norm_num [kappaSharp]

example : kappaSharp 7 = 49/11 * (log 2 + 3 * log 9) + 147/4 := by
  norm_num [kappaSharp]

example : kappaSharp 10 = 100/11 * (log 2 + 5 * log (27/2)) + 75 := by
  norm_num [kappaSharp]

-- At n = 3 the hypothesis of the cut argument holds at k = 3, below the recorded threshold.
example : High 3 3 ∧ (3:ℝ) < kappaSharp 3 := by
  constructor
  · unfold High
    have h1 := Real.exp_one_gt_d9
    have h2 : (3/2:ℝ) ≤ exp (1/2) := by linarith [add_one_le_exp (1/2:ℝ)]
    have e : exp (3 * (1 - cos (π / (3:ℕ)))) = exp 1 * exp (1/2) := by
      rw [← exp_add]
      norm_num [cos_pi_div_three]
    rw [e]
    push_cast
    nlinarith
  · have h2 : 0 ≤ log (2:ℝ) := log_nonneg (by norm_num)
    have h3 : 0 ≤ log (3:ℝ) := log_nonneg (by norm_num)
    have e : kappaSharp 3 = 9/11 * (log 2 + log 3) + 27/4 := by norm_num [kappaSharp]
    rw [e]
    linarith

-- The hypothesis is a real restriction: it fails at low concentration.
example : ¬ High 3 1 := by
  unfold High
  have h1 := Real.exp_one_lt_d9
  have e : exp (1 * (1 - cos (π / (3:ℕ)))) = exp (1/2) := by
    norm_num [cos_pi_div_three]
  have hsq : exp (1/2) * exp (1/2) = exp 1 := by
    rw [← exp_add]
    norm_num
  rw [e]
  push_cast
  intro h
  nlinarith [exp_pos (1/2:ℝ)]

example : P2 3 3 := by
  have h : High 3 3 := by
    unfold High
    have h1 := Real.exp_one_gt_d9
    have h2 : (3/2:ℝ) ≤ exp (1/2) := by linarith [add_one_le_exp (1/2:ℝ)]
    have e : exp (3 * (1 - cos (π / (3:ℕ)))) = exp 1 * exp (1/2) := by
      rw [← exp_add]
      norm_num [cos_pi_div_three]
    rw [e]
    push_cast
    nlinarith
  exact p2 le_rfl (by norm_num) h

example : P2 7 100 := by
  refine p2_log (by norm_num) ?_
  have h8 : log (7:ℝ) ≤ 3 * log 2 := by
    have : log (7:ℝ) ≤ log ((2:ℝ)^3) := log_le_log (by norm_num) (by norm_num)
    rwa [Real.log_pow] at this
  have := Real.log_two_lt_d9
  push_cast
  nlinarith

end Minilab.Conjectures.VonMisesCircle.Clump.Audit
