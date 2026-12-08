import Mathlib

namespace Minilab.Conjectures.VonMisesCircle

noncomputable def vonMises (kappa θ : ℝ) : ℝ :=
  Real.exp (kappa * Real.cos θ)

noncomputable def energy (n : ℕ) (kappa : ℝ) (θ : Fin n → ℝ) : ℝ :=
  (1 / (n : ℝ) ^ 2) * ∑ i : Fin n, ∑ j : Fin n, vonMises kappa (θ i - θ j)

noncomputable def besselI (m : ℤ) (kappa : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) *
    ∫ t in (0 : ℝ)..(2 * Real.pi), Real.exp (kappa * Real.cos t) * Real.cos ((m : ℝ) * t)

noncomputable def modeSum (n : ℕ) (kappa : ℝ) (r : ℕ) : ℝ :=
  ∑' m : ℤ, if m % (n : ℤ) = (r : ℤ) % (n : ℤ) then (m : ℝ) ^ 2 * besselI m kappa else 0

def IsEquispacedRotation (n : ℕ) (θ : Fin n → ℝ) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), ∃ c : ℝ, ∃ k : Fin n → ℤ, ∀ j : Fin n,
    θ (σ j) = c + 2 * Real.pi * ((j : ℕ) : ℝ) / (n : ℝ) + 2 * Real.pi * ((k j : ℤ) : ℝ)

noncomputable def gradEnergy (n : ℕ) (kappa : ℝ) (θ : Fin n → ℝ) : Fin n → ℝ :=
  fun i => fderiv ℝ (energy n kappa) θ (Pi.single i 1)

def IsGradientFlow (n : ℕ) (kappa : ℝ) (γ : ℝ → Fin n → ℝ) : Prop :=
  ∀ t : ℝ, HasDerivAt γ (-(gradEnergy n kappa (γ t))) t

def ConvergesToEquispaced (n : ℕ) (γ : ℝ → Fin n → ℝ) : Prop :=
  ∃ θstar : Fin n → ℝ, IsEquispacedRotation n θstar ∧
    Filter.Tendsto γ Filter.atTop (nhds θstar)

def BadInitialSet (n : ℕ) (kappa : ℝ) : Set (Fin n → ℝ) :=
  {θ0 | ∃ γ : ℝ → Fin n → ℝ, γ 0 = θ0 ∧ IsGradientFlow n kappa γ ∧
    ¬ ConvergesToEquispaced n γ}

theorem conjecture (n : ℕ) (kappa : ℝ)
    (h1 : 0 < kappa)
    (h2 : 2 ≤ n) :
    (∀ θ : Fin n → ℝ, IsLocalMin (energy n kappa) θ → IsEquispacedRotation n θ) ∧
    (∀ r : ℕ, 1 ≤ r → r ≤ n - 1 → 0 < modeSum n kappa r - modeSum n kappa 0) ∧
    MeasureTheory.volume (BadInitialSet n kappa) = 0 := by
  sorry

end Minilab.Conjectures.VonMisesCircle
