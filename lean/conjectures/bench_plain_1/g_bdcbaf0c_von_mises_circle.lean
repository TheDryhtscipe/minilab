import conjectures.bench_plain_1.g_bdcbaf0c_von_mises_part_b

namespace Minilab.Conjectures.VonMisesCircle

theorem conjecture (n : ℕ) (kappa : ℝ)
    (h1 : 0 < kappa)
    (h2 : 2 ≤ n) :
    (∀ θ : Fin n → ℝ, IsLocalMin (energy n kappa) θ → IsEquispacedRotation n θ) ∧
    (∀ r : ℕ, 1 ≤ r → r ≤ n - 1 → 0 < modeSum n kappa r - modeSum n kappa 0) ∧
    MeasureTheory.volume (BadInitialSet n kappa) = 0 := by
  refine ⟨?_, fun r hr1 hr2 => modeSum_sub_modeSum_zero_pos_all n kappa h1 h2 r hr1 hr2, ?_⟩
  · sorry
  · sorry

end Minilab.Conjectures.VonMisesCircle
