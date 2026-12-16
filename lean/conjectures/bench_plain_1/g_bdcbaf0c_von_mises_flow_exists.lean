import conjectures.bench_plain_1.g_bdcbaf0c_von_mises_flow_sharp
import Mathlib.Analysis.ODE.ExistUnique

/-! The gradient flow of the von Mises energy exists for all time from every
initial point and is unique, for every n and every k ≥ 0. With this, for n ≥ 3 at
high concentration, the exceptional set of Part (c) is the collision set itself. -/
noncomputable section
open Real Set Filter Topology NNReal
namespace Minilab.Conjectures.VonMisesCircle.Flow
open Variation Clump
variable {n : ℕ} {k : ℝ}

theorem flow_iff (γ : ℝ → Fin n → ℝ) :
    IsGradientFlow n k γ ↔ ∀ t, HasDerivAt γ (push k (γ t)) t := by
  have e : ∀ x : Fin n → ℝ, -gradEnergy n k x = push k x := fun x => by
    funext i
    rw [Pi.neg_apply, grad_eq, neg_neg]
  simp only [IsGradientFlow, e]

theorem push_lipschitz (hk : 0 ≤ k) :
    LipschitzWith (4 * lip k).toNNReal (push (n := n) k) := by
  have hl : 0 ≤ 4 * lip k := by
    have := lip_nonneg hk
    positivity
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.coe_toNNReal _ hl]
  have hd : ∀ j, |x j - y j| ≤ dist x y := fun j => by
    rw [← Real.dist_eq]
    exact dist_le_pi_dist x y j
  rw [dist_pi_le_iff (mul_nonneg hl dist_nonneg)]
  intro i
  rw [Real.dist_eq]
  have := push_close hk hd i
  linarith

theorem push_norm (hk : 0 ≤ k) (x : Fin n → ℝ) : ‖push k x‖ ≤ 2 * (k * exp k) := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [Real.norm_eq_abs]
  exact push_abs hk x i

private theorem exists_on (hk : 0 ≤ k) (x : Fin n → ℝ) {N : ℝ} (hN : 0 < N) :
    ∃ α : ℝ → Fin n → ℝ, α 0 = x ∧
      ∀ t ∈ Icc (-N) N, HasDerivWithinAt α (push k (α t)) (Icc (-N) N) t := by
  set L : ℝ≥0 := (2 * (k * exp k)).toNNReal with hLdef
  have hL : (L:ℝ) = 2 * (k * exp k) := Real.coe_toNNReal _ (by positivity)
  have h0 : (0:ℝ) ∈ Icc (-N) N := ⟨by linarith, hN.le⟩
  have hpl : IsPicardLindelof (fun _ : ℝ => push (n := n) k) (⟨0, h0⟩ : Icc (-N) N) x
      (L * N.toNNReal) 0 L (4 * lip k).toNNReal :=
    { lipschitzOnWith := fun _ _ => (push_lipschitz hk).lipschitzOnWith
      continuousOn := fun _ _ => continuousOn_const
      norm_le := fun _ _ y _ => by
        rw [hL]
        exact push_norm hk y
      mul_max_le := by
        simp only [NNReal.coe_mul, NNReal.coe_zero, sub_zero, zero_sub, neg_neg, max_self]
        rw [Real.coe_toNNReal _ hN.le] }
  obtain ⟨α, h1, h2⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨α, h1, h2⟩

/-- A gradient-flow trajectory exists for all time from every initial point. -/
theorem exists_flow (hk : 0 ≤ k) (x : Fin n → ℝ) :
    ∃ γ : ℝ → Fin n → ℝ, γ 0 = x ∧ IsGradientFlow n k γ := by
  have H : ∀ N : ℕ, ∃ α : ℝ → Fin n → ℝ, α 0 = x ∧
      ∀ t ∈ Icc (-((N:ℝ)+1)) (N+1),
        HasDerivWithinAt α (push k (α t)) (Icc (-((N:ℝ)+1)) (N+1)) t := fun N =>
    exists_on hk x (by positivity)
  choose α hα0 hα using H
  have hd : ∀ (N : ℕ) t, t ∈ Ioo (-((N:ℝ)+1)) (N+1) → HasDerivAt (α N) (push k (α N t)) t :=
    fun N t ht => (hα N t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hc : ∀ N : ℕ, ContinuousOn (α N) (Icc (-((N:ℝ)+1)) (N+1)) := fun N t ht =>
    (hα N t ht).continuousWithinAt
  have agree : ∀ N M : ℕ, N ≤ M → EqOn (α N) (α M) (Icc (-((N:ℝ)+1)) (N+1)) := by
    intro N M hNM
    have hN0 : (0:ℝ) ≤ N := N.cast_nonneg
    have hle : (N:ℝ) + 1 ≤ M + 1 := by exact_mod_cast Nat.succ_le_succ hNM
    have hsub : Icc (-((N:ℝ)+1)) (N+1) ⊆ Icc (-((M:ℝ)+1)) (M+1) :=
      Icc_subset_Icc (by linarith) hle
    have hsub' : Ioo (-((N:ℝ)+1)) (N+1) ⊆ Ioo (-((M:ℝ)+1)) (M+1) :=
      Ioo_subset_Ioo (by linarith) hle
    exact ODE_solution_unique_of_mem_Icc (v := fun _ => push k) (s := fun _ => univ) (t₀ := 0)
      (fun _ _ => (push_lipschitz hk).lipschitzOnWith)
      ⟨by linarith, by linarith⟩
      (hc N) (fun t ht => hd N t ht) (fun _ _ => mem_univ _)
      ((hc M).mono hsub) (fun t ht => hd M t (hsub' ht)) (fun _ _ => mem_univ _)
      ((hα0 N).trans (hα0 M).symm)
  have agree' : ∀ (N M : ℕ) (s : ℝ), |s| ≤ N + 1 → |s| ≤ M + 1 → α N s = α M s := by
    intro N M s hN hM
    rcases le_total N M with h | h
    · exact agree N M h (abs_le.mp hN)
    · exact (agree M N h (abs_le.mp hM)).symm
  refine ⟨fun t => α ⌈|t|⌉₊ t, ?_, ?_⟩
  · simp [hα0]
  · rw [flow_iff]
    intro t
    have hlt : |t| < (⌈|t|⌉₊ : ℝ) + 1 := by
      have := Nat.le_ceil |t|
      linarith
    have ht : t ∈ Ioo (-((⌈|t|⌉₊ : ℝ)+1)) (⌈|t|⌉₊+1) := abs_lt.mp hlt
    have hev : (fun s => α ⌈|s|⌉₊ s) =ᶠ[𝓝 t] α ⌈|t|⌉₊ := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      exact agree' _ _ s (by have := Nat.le_ceil |s|; linarith)
        (abs_le.mpr ⟨hs.1.le, hs.2.le⟩)
    exact (hd _ t ht).congr_of_eventuallyEq hev

/-- Two trajectories from the same initial point are equal. -/
theorem flow_unique (hk : 0 ≤ k) {γ γ' : ℝ → Fin n → ℝ} (h : IsGradientFlow n k γ)
    (h' : IsGradientFlow n k γ') (h0 : γ 0 = γ' 0) : γ = γ' :=
  ODE_solution_unique_univ (v := fun _ => push k) (s := fun _ => univ) (t₀ := 0)
    (fun _ => (push_lipschitz hk).lipschitzOnWith)
    (fun t => ⟨(flow_iff γ).mp h t, mem_univ _⟩)
    (fun t => ⟨(flow_iff γ').mp h' t, mem_univ _⟩) h0

theorem exists_unique_flow (hk : 0 ≤ k) (x : Fin n → ℝ) :
    ∃! γ : ℝ → Fin n → ℝ, γ 0 = x ∧ IsGradientFlow n k γ := by
  obtain ⟨γ, h0, hγ⟩ := exists_flow hk x
  exact ⟨γ, ⟨h0, hγ⟩, fun γ' h => flow_unique hk h.2 hγ (h.1.trans h0.symm)⟩

/-- For n ≥ 3 at high concentration, the exceptional set is the set of initial points
with two labels at one site. -/
theorem bad_eq (hn : 3 ≤ n) (hk : 0 < k) (h : High n k) :
    BadInitialSet n k = {θ | ∃ a b, a ≠ b ∧ ∃ m : ℤ, θ a - θ b = m * (2*π)} := by
  ext θ
  rw [bad_iff hn hk h]
  simp only [mem_ofPred_eq, cos_eq_one_iff]
  constructor
  · rintro ⟨-, a, b, hab, m, hm⟩
    exact ⟨a, b, hab, m, hm.symm⟩
  · rintro ⟨a, b, hab, m, hm⟩
    exact ⟨exists_flow hk.le θ, a, b, hab, m, hm.symm⟩

/-- For n ≥ 3 at high concentration, from every initial point with labels at distinct
sites a trajectory exists and converges to a regular polygon, and every trajectory
from that point equals it. -/
theorem main (hn : 3 ≤ n) (hk : 0 < k) (h : High n k) (θ : Fin n → ℝ)
    (hθ : ∀ a b, a ≠ b → ∀ m : ℤ, θ a - θ b ≠ m * (2*π)) :
    ∃ γ : ℝ → Fin n → ℝ, (γ 0 = θ ∧ IsGradientFlow n k γ ∧ ConvergesToEquispaced n γ) ∧
      ∀ γ' : ℝ → Fin n → ℝ, γ' 0 = θ → IsGradientFlow n k γ' → γ' = γ := by
  obtain ⟨γ, h0, hγ⟩ := exists_flow hk.le θ
  refine ⟨γ, ⟨h0, hγ, converges hn hk h hγ fun a b hab hcos => ?_⟩,
    fun γ' h0' hγ' => flow_unique hk.le hγ' hγ (h0'.trans h0.symm)⟩
  obtain ⟨m, hm⟩ := (cos_eq_one_iff _).mp hcos
  rw [h0] at hm
  exact hθ a b hab m hm.symm

#print axioms push_lipschitz
#print axioms exists_flow
#print axioms flow_unique
#print axioms exists_unique_flow
#print axioms bad_eq
#print axioms main
end Minilab.Conjectures.VonMisesCircle.Flow
