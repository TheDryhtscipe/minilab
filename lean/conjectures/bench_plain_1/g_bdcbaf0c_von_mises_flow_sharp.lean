import conjectures.bench_plain_1.g_bdcbaf0c_von_mises_flow
import conjectures.bench_plain_1.g_bdcbaf0c_von_mises_clump_threshold

/-! For n ≥ 3 at high concentration, a gradient-flow trajectory converges to a
regular polygon exactly when no two labels start at one site. Thresholds as in
doc-5wc. -/
noncomputable section
open Real Set Filter Topology
namespace Minilab.Conjectures.VonMisesCircle.Flow
open Variation Clump
variable {n : ℕ} {k : ℝ} {γ : ℝ → Fin n → ℝ}

/-- Distinct labels of a regular polygon lie at distinct sites. -/
theorem regular_distinct {q : Fin n → ℝ} (hq : IsEquispacedRotation n q) {a b : Fin n}
    (hab : a ≠ b) : cos (q a - q b) ≠ 1 := by
  obtain ⟨σ, c, kk, hq⟩ := hq
  obtain ⟨i, rfl⟩ := σ.surjective a
  obtain ⟨j, rfl⟩ := σ.surjective b
  have hij : i ≠ j := fun h => hab (by rw [h])
  intro hcos
  obtain ⟨m, hm⟩ := (cos_eq_one_iff _).mp hcos
  have hn : (0:ℝ) < n := by exact_mod_cast i.pos
  have hπ := pi_pos
  rw [hq i, hq j] at hm
  have h1 : (m:ℝ) * (2*π) * n =
      (2*π) * ((i.val:ℝ) - j.val) + (2*π) * n * ((kk i:ℝ) - kk j) := by
    rw [hm]
    field_simp
    ring
  have h2 : (2*π) * (((i.val:ℝ) - j.val) - n * ((m:ℝ) - kk i + kk j)) = 0 := by
    linear_combination (-1 : ℝ) * h1
  have h3 : ((i.val:ℝ) - j.val) - n * ((m:ℝ) - kk i + kk j) = 0 :=
    (mul_eq_zero.mp h2).resolve_left (by positivity)
  have hz : (((i.val : ℤ) - (j.val : ℤ) : ℤ) : ℝ) = (((n : ℤ) * (m - kk i + kk j) : ℤ) : ℝ) := by
    push_cast
    linarith
  have hzi : (i.val : ℤ) - (j.val : ℤ) = (n : ℤ) * (m - kk i + kk j) := Int.cast_injective hz
  have hi := i.isLt
  have hj := j.isLt
  rcases lt_trichotomy (m - kk i + kk j) 0 with hneg | hzero | hpos
  · have : (n:ℤ) * (m - kk i + kk j) ≤ -n := by nlinarith
    omega
  · rw [hzero, mul_zero] at hzi
    exact hij (Fin.ext (by omega))
  · have : (n:ℤ) ≤ n * (m - kk i + kk j) := by nlinarith
    omega

/-- Two labels that share a site at time 0 share a site at every time, before and after. -/
theorem collide (hk : 0 ≤ k) (hγ : IsGradientFlow n k γ) (a b : Fin n)
    (h0 : cos (γ 0 a - γ 0 b) = 1) (t : ℝ) : cos (γ t a - γ t b) = 1 := by
  set w : ℝ → ℝ := fun s => 1 - cos (γ s a - γ s b) with hw
  set w' : ℝ → ℝ := fun t => sin (γ t a - γ t b) * (push k (γ t) a - push k (γ t) b) with hw'
  have hwd : ∀ t, HasDerivAt w (w' t) t := gapD hγ a b
  set C : ℝ := π^2 / (n:ℝ) * lip k with hC
  have hbound : ∀ t, |w' t| ≤ C * w t := fun t => pair_bound hk (γ t) a b
  have hw00 : w 0 = 0 := by
    simp only [hw]
    linarith
  have h2 : w t ≤ 0 := by
    rcases le_total 0 t with ht | ht
    · have hu : ∀ t, HasDerivAt (fun s => w s * exp (-C * s))
          (w' t * exp (-C * t) + w t * (exp (-C * t) * (-C * 1))) t := fun t =>
        (hwd t).mul ((hasDerivAt_id' t).const_mul (-C)).exp
      have hanti : Antitone fun s => w s * exp (-C * s) :=
        antitone_of_deriv_nonpos (fun t => (hu t).differentiableAt) fun t => by
          rw [(hu t).deriv]
          have h1 := (abs_le.mp (hbound t)).2
          have h2 := exp_pos (-C * t)
          nlinarith
      have h1 := hanti ht
      simp only [mul_zero, exp_zero, mul_one] at h1
      rw [hw00] at h1
      by_contra hpos
      rw [not_le] at hpos
      have := mul_pos hpos (exp_pos (-C * t))
      linarith
    · have hu : ∀ t, HasDerivAt (fun s => w s * exp (C * s))
          (w' t * exp (C * t) + w t * (exp (C * t) * (C * 1))) t := fun t =>
        (hwd t).mul ((hasDerivAt_id' t).const_mul C).exp
      have hmono : Monotone fun s => w s * exp (C * s) :=
        monotone_of_deriv_nonneg (fun t => (hu t).differentiableAt) fun t => by
          rw [(hu t).deriv]
          have h1 := (abs_le.mp (hbound t)).1
          have h2 := exp_pos (C * t)
          nlinarith
      have h1 := hmono ht
      simp only [mul_zero, exp_zero, mul_one] at h1
      rw [hw00] at h1
      by_contra hpos
      rw [not_le] at hpos
      have := mul_pos hpos (exp_pos (C * t))
      linarith
  simp only [hw] at h2
  linarith [cos_le_one (γ t a - γ t b)]

/-- A trajectory converges to a regular polygon exactly when its labels start at
distinct sites. -/
theorem converges_iff (hn : 3 ≤ n) (hk : 0 < k) (h : High n k) (hγ : IsGradientFlow n k γ) :
    ConvergesToEquispaced n γ ↔ ∀ a b, a ≠ b → cos (γ 0 a - γ 0 b) ≠ 1 := by
  refine ⟨fun ⟨q, hq, hlim⟩ a b hab hcos => ?_, converges hn hk h hγ⟩
  have ha : Tendsto (fun t => γ t a) atTop (𝓝 (q a)) :=
    ((continuous_apply a).tendsto q).comp hlim
  have hb : Tendsto (fun t => γ t b) atTop (𝓝 (q b)) :=
    ((continuous_apply b).tendsto q).comp hlim
  have hc : Tendsto (fun t => cos (γ t a - γ t b)) atTop (𝓝 (cos (q a - q b))) :=
    (continuous_cos.tendsto _).comp (ha.sub hb)
  have he : (fun t => cos (γ t a - γ t b)) =ᶠ[atTop] fun _ => (1:ℝ) :=
    Eventually.of_forall fun t => collide hk.le hγ a b hcos t
  exact regular_distinct hq hab (tendsto_nhds_unique (hc.congr' he) tendsto_const_nhds)

/-- Membership of the exceptional set: a trajectory starts there and two labels share
a site. `bad_eq` removes the existence clause. -/
theorem bad_iff (hn : 3 ≤ n) (hk : 0 < k) (h : High n k) (θ : Fin n → ℝ) :
    θ ∈ BadInitialSet n k ↔
      (∃ γ : ℝ → Fin n → ℝ, γ 0 = θ ∧ IsGradientFlow n k γ) ∧
        ∃ a b, a ≠ b ∧ cos (θ a - θ b) = 1 := by
  constructor
  · rintro ⟨γ, rfl, hγ, hbad⟩
    refine ⟨⟨γ, rfl, hγ⟩, ?_⟩
    by_contra hnot
    push Not at hnot
    exact hbad (converges hn hk h hγ hnot)
  · rintro ⟨⟨γ, rfl, hγ⟩, a, b, hab, hcos⟩
    exact ⟨γ, rfl, hγ, fun hconv => (converges_iff hn hk h hγ).mp hconv a b hab hcos⟩

/-- Part (c) for n ≥ 3 from the threshold of doc-cn8 §2. -/
theorem part_c_sharp (hn : 3 ≤ n) (hk : kappaSharp n ≤ k) :
    MeasureTheory.volume (BadInitialSet n k) = 0 :=
  part_c hn ((kappaSharp_pos hn).trans_le hk) (high_sharp hn hk)

/-- Part (c) for n ≥ 3 from concentration of order n² log n. -/
theorem part_c_log (hn : 3 ≤ n) (hk : 8/9 * (n:ℝ)^2 * log n ≤ k) :
    MeasureTheory.volume (BadInitialSet n k) = 0 := by
  have h3 : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hl : 0 < log (n:ℝ) := log_pos (by linarith)
  exact part_c hn (lt_of_lt_of_le (by positivity) hk) (high_log hn hk)

#print axioms regular_distinct
#print axioms collide
#print axioms converges_iff
#print axioms bad_iff
#print axioms part_c_sharp
#print axioms part_c_log
end Minilab.Conjectures.VonMisesCircle.Flow
