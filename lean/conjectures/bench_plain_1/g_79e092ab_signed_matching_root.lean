import Mathlib

namespace Minilab.Conjectures.SignedMatchingRoot

noncomputable def signedAdjacency {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (s : G.edgeSet → Bool) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j =>
    if h : G.Adj i j then
      if s ⟨s(i, j), G.mem_edgeSet.mpr h⟩ then (1 : ℝ) else -1
    else 0

noncomputable def lambdaMax {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sSup {μ : ℝ | ∃ v : Fin n → ℝ, v ≠ 0 ∧ A.mulVec v = μ • v}

noncomputable def expectedLambdaMax {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℝ :=
  (∑ s : G.edgeSet → Bool, lambdaMax (signedAdjacency G s)) /
    (Fintype.card (G.edgeSet → Bool) : ℝ)

def IsMatching {n : ℕ} (M : Finset (Sym2 (Fin n))) : Prop :=
  ∀ e ∈ M, ∀ f ∈ M, e ≠ f → ∀ v : Fin n, ¬ (v ∈ e ∧ v ∈ f)

open Classical in
noncomputable def matchingCount {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : ℕ :=
  (G.edgeFinset.powerset.filter (fun M => M.card = k ∧ IsMatching M)).card

noncomputable def matchingPoly {n : ℕ} (G : SimpleGraph (Fin n)) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (n / 2 + 1),
    Polynomial.C ((-1 : ℝ) ^ k * (matchingCount G k : ℝ)) * Polynomial.X ^ (n - 2 * k)

noncomputable def mu {n : ℕ} (G : SimpleGraph (Fin n)) : ℝ :=
  sSup {x : ℝ | (matchingPoly G).IsRoot x}

theorem conjecture (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (h1 : 2 ≤ n) (h2 : G.edgeSet.Nonempty) :
    Real.sqrt 3 / 2 * mu G ≤ expectedLambdaMax G := by
  sorry

end Minilab.Conjectures.SignedMatchingRoot
