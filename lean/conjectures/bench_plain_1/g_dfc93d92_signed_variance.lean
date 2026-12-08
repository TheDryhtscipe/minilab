import Mathlib

namespace Minilab.Conjectures.SignedVariance

noncomputable def signedAdjacency {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (σ : G.edgeSet → Bool) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j =>
    if h : G.Adj i j then
      (if σ ⟨s(i, j), G.mem_edgeSet.mpr h⟩ then (1 : ℝ) else -1)
    else 0

noncomputable def lambdaMax {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sSup {μ : ℝ | ∃ v : Fin n → ℝ, v ≠ 0 ∧ A.mulVec v = μ • v}

noncomputable def signingAverage {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (f : (G.edgeSet → Bool) → ℝ) : ℝ :=
  (∑ σ : G.edgeSet → Bool, f σ) / (Fintype.card (G.edgeSet → Bool) : ℝ)

noncomputable def signingVariance {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℝ :=
  signingAverage G (fun σ => (lambdaMax (signedAdjacency G σ)) ^ 2)
    - (signingAverage G (fun σ => lambdaMax (signedAdjacency G σ))) ^ 2

theorem conjecture (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (h1 : 2 ≤ n) (h2 : G.edgeSet.Nonempty) :
    signingVariance G ≤ 1 / 2 := by
  sorry

end Minilab.Conjectures.SignedVariance
