import conjectures.bench_plain_1.g_bdcbaf0c_von_mises_flow_static

/-! Part (c) of doc-ebz for n ≥ 3 at high concentration (`High n k` with k > 0).
A gradient-flow trajectory whose labels start at distinct sites converges to a
regular polygon. The exceptional initial points lie on countably many hyperplanes.
Nothing here covers n = 2 or concentrations below the `High` threshold. -/
noncomputable section
open Real Set Filter Topology
namespace Minilab.Conjectures.VonMisesCircle.Flow
open Variation Clump
variable {n : ℕ} {k : ℝ} {γ : ℝ → Fin n → ℝ}

private theorem two_div (hn : 0 < n) {X : ℝ} (hX : 0 ≤ X) : 2 / (n:ℝ)^2 * (n * X) ≤ 2 * X := by
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  rw [show 2 / (n:ℝ)^2 * (n * X) = 2 * X / n by field_simp]
  exact div_le_self (by positivity) h1

theorem push_abs (hk : 0 ≤ k) (x : Fin n → ℝ) (i : Fin n) : |push k x i| ≤ 2 * (k * exp k) := by
  unfold push
  rw [abs_mul, abs_of_pos (by have : (0:ℝ) < n := by exact_mod_cast i.pos
                              positivity : (0:ℝ) < 2 / (n:ℝ)^2)]
  have h1 : |∑ j, repulsion k (x i - x j)| ≤ ∑ _j : Fin n, k * exp k :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => rep_abs hk _)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (two_div i.pos (by positivity))

theorem push_close (hk : 0 ≤ k) {x y : Fin n → ℝ} {D : ℝ} (hD : ∀ j, |x j - y j| ≤ D)
    (i : Fin n) : |push k x i - push k y i| ≤ 4 * (lip k * D) := by
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD i)
  have hl := lip_nonneg hk
  unfold push
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
    abs_of_pos (by have : (0:ℝ) < n := by exact_mod_cast i.pos
                   positivity : (0:ℝ) < 2 / (n:ℝ)^2)]
  have h1 : |∑ j, (repulsion k (x i - x j) - repulsion k (y i - y j))| ≤
      ∑ _j : Fin n, 2 * (lip k * D) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    refine (rep_lip hk _ _).trans ?_
    have h2 : |x i - x j - (y i - y j)| ≤ D + D := by
      rw [show x i - x j - (y i - y j) = (x i - y i) - (x j - y j) by ring]
      exact (abs_sub _ _).trans (add_le_add (hD i) (hD j))
    nlinarith
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
  have := two_div i.pos (show 0 ≤ 2 * (lip k * D) by positivity)
  linarith

theorem speed_close (hk : 0 ≤ k) {x y : Fin n → ℝ} {D : ℝ} (hD : ∀ j, |x j - y j| ≤ D) :
    |speed k x - speed k y| ≤ n * (16 * (lip k * (k * exp k)) * D) := by
  unfold speed
  rw [← Finset.sum_sub_distrib]
  have h1 : |∑ i, (push k x i ^ 2 - push k y i ^ 2)| ≤
      ∑ _i : Fin n, 16 * (lip k * (k * exp k)) * D := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD i)
    have hl := lip_nonneg hk
    have hc := push_close hk hD i
    have hx := push_abs hk x i
    have hy := push_abs hk y i
    have hs : |push k x i + push k y i| ≤ 4 * (k * exp k) :=
      (abs_add_le _ _).trans (by linarith)
    rw [show push k x i ^ 2 - push k y i ^ 2 =
      (push k x i - push k y i) * (push k x i + push k y i) by ring, abs_mul]
    calc |push k x i - push k y i| * |push k x i + push k y i|
        ≤ 4 * (lip k * D) * (4 * (k * exp k)) :=
          mul_le_mul hc hs (abs_nonneg _) (by positivity)
      _ = 16 * (lip k * (k * exp k)) * D := by ring
  rwa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1

theorem fderiv_eq (k : ℝ) (x w : Fin n → ℝ) :
    fderiv ℝ (energy n k) x w = -∑ i, w i * push k x i := by
  have hw : w = ∑ i, w i • (Pi.single i (1 : ℝ) : Fin n → ℝ) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hw]
  rw [map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have g1 : fderiv ℝ (energy n k) x (Pi.single i 1) = -push k x i := grad_eq k x i
  rw [map_smul, g1, smul_eq_mul]
  ring

/-- Each label moves with the written-out drift. -/
theorem coord (hγ : IsGradientFlow n k γ) (i : Fin n) (t : ℝ) :
    HasDerivAt (fun s => γ s i) (push k (γ t) i) t := by
  have h := (hasDerivAt_pi.mp (hγ t)) i
  simpa [grad_eq] using h

theorem flow_continuous (hγ : IsGradientFlow n k γ) : Continuous γ :=
  continuous_iff_continuousAt.mpr fun t => (hγ t).continuousAt

/-- The energy decreases at the rate of the squared gradient. -/
theorem energyD (hγ : IsGradientFlow n k γ) (t : ℝ) :
    HasDerivAt (fun s => energy n k (γ s)) (-speed k (γ t)) t := by
  have hd : DifferentiableAt ℝ (energy n k) (γ t) := by
    unfold energy vonMises
    fun_prop
  have h := hd.hasFDerivAt.comp_hasDerivAt t (hγ t)
  have e : fderiv ℝ (energy n k) (γ t) (-gradEnergy n k (γ t)) = -speed k (γ t) := by
    rw [fderiv_eq]
    unfold speed
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.neg_apply, grad_eq]
    ring
  rw [e] at h
  exact h

theorem energy_nonneg (k : ℝ) (x : Fin n → ℝ) : 0 ≤ energy n k x := by
  unfold energy vonMises
  positivity

theorem coord_lip (hk : 0 ≤ k) (hγ : IsGradientFlow n k γ) (i : Fin n) (s t : ℝ) :
    |γ s i - γ t i| ≤ 2 * (k * exp k) * |s - t| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s => γ s i) (f' := fun s => push k (γ s) i) (s := univ)
    (fun u _ => (coord hγ i u).hasDerivWithinAt)
    (fun u _ => by rw [Real.norm_eq_abs]; exact push_abs hk _ _) convex_univ
    (mem_univ t) (mem_univ s)
  simpa [Real.norm_eq_abs] using h

/-- The gradient tends to zero along every trajectory. -/
theorem speed_tendsto (hk : 0 ≤ k) (hγ : IsGradientFlow n k γ) :
    Tendsto (fun t => speed k (γ t)) atTop (𝓝 0) := by
  set E : ℝ → ℝ := fun s => energy n k (γ s) with hE
  have hEd : ∀ t, HasDerivAt E (-speed k (γ t)) t := energyD hγ
  have hanti : Antitone E := antitone_of_deriv_nonpos (fun t => (hEd t).differentiableAt)
    fun t => by
      rw [(hEd t).deriv]
      linarith [speed_nonneg k (γ t)]
  have hbdd : BddBelow (range E) := ⟨0, by
    rintro _ ⟨t, rfl⟩
    exact energy_nonneg k _⟩
  have hlim := tendsto_atTop_ciInf hanti hbdd
  set ℓ := ⨅ i, E i
  set P : ℝ := 2 * (k * exp k) with hP
  set L : ℝ := n * (16 * (lip k * (k * exp k)) * P) + 1 with hLdef
  have hl := lip_nonneg hk
  have hP0 : 0 ≤ P := by positivity
  have hL : 0 < L := by positivity
  have hlip : ∀ s t, |speed k (γ s) - speed k (γ t)| ≤ L * |s - t| := fun s t => by
    have h1 := speed_close hk (x := γ s) (y := γ t) (D := P * |s - t|)
      fun j => coord_lip hk hγ j s t
    have h2 : n * (16 * (lip k * (k * exp k)) * (P * |s - t|)) ≤ L * |s - t| := by
      have : 0 ≤ |s - t| := abs_nonneg _
      rw [hLdef]
      nlinarith
    exact h1.trans h2
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ : ℝ := ε / (2 * L) with hδdef
  have hδ : 0 < δ := by positivity
  have hLδ : L * δ = ε / 2 := by
    rw [hδdef]
    field_simp
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim (ε * δ / 4) (by positivity)
  refine ⟨N, fun t ht => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (speed_nonneg k _)]
  by_contra hge
  rw [not_lt] at hge
  have h1 := hN t ht
  have h2 := hN (t + δ) (by linarith)
  rw [Real.dist_eq] at h1 h2
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope E (fun u => -speed k (γ u))
    (show t < t + δ by linarith)
    (continuous_iff_continuousAt.mpr fun u => (hEd u).continuousAt).continuousOn
    (fun u _ => hEd u)
  have hcs : ε / 2 ≤ speed k (γ c) := by
    have h3 := hlip c t
    have h4 : |c - t| ≤ δ := by
      rw [abs_of_nonneg (by linarith [hc.1])]
      linarith [hc.2]
    have h5 : L * |c - t| ≤ ε / 2 := by
      rw [← hLδ]
      exact mul_le_mul_of_nonneg_left h4 hL.le
    have := (abs_le.mp h3).1
    linarith
  have hdrop : E (t + δ) - E t = -speed k (γ c) * δ := by
    rw [hslope, show t + δ - t = δ by ring]
    field_simp
  have h6 := (abs_lt.mp h1).2
  have h7 := (abs_lt.mp h2).1
  nlinarith

theorem push_sum (k : ℝ) (x : Fin n → ℝ) : ∑ i, push k x i = 0 := by
  have hS : ∑ i, ∑ j, repulsion k (x i - x j) = 0 := by
    have h1 : ∑ i, ∑ j, repulsion k (x i - x j) = -∑ i, ∑ j, repulsion k (x i - x j) := by
      conv_lhs => rw [Finset.sum_comm]
      simp only [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [← rep_neg, neg_sub]
    linarith
  simp only [push, ← Finset.mul_sum, hS, mul_zero]

/-- The sum of the labels is conserved. -/
theorem mean (hγ : IsGradientFlow n k γ) (t : ℝ) : ∑ i, γ t i = ∑ i, γ 0 i := by
  have hd : ∀ s, HasDerivAt (fun u => ∑ i, γ u i) 0 s := fun s => by
    have h := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => coord hγ i s
    rwa [push_sum] at h
  exact is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0

theorem gapD (hγ : IsGradientFlow n k γ) (a b : Fin n) (t : ℝ) :
    HasDerivAt (fun s => 1 - cos (γ s a - γ s b))
      (sin (γ t a - γ t b) * (push k (γ t) a - push k (γ t) b)) t := by
  have h := ((coord hγ a t).sub (coord hγ b t)).cos.const_sub 1
  simp only [Pi.sub_apply] at h
  convert h using 1
  ring

/-- Two labels that start at different sites end up separated by a fixed amount. -/
theorem separate (hn : 3 ≤ n) (hk : 0 < k) (h : High n k) (hγ : IsGradientFlow n k γ)
    (a b : Fin n) (hab : a ≠ b) :
    ∃ v0 > 0, cos (γ 0 a - γ 0 b) ≠ 1 → ∀ᶠ t in atTop, v0 ≤ 1 - cos (γ t a - γ t b) := by
  obtain ⟨v0, hv0, c, hc, hrep⟩ := repel hn hk h a b hab
  refine ⟨v0, hv0, fun h0 => ?_⟩
  set w : ℝ → ℝ := fun s => 1 - cos (γ s a - γ s b) with hw
  set w' : ℝ → ℝ := fun t => sin (γ t a - γ t b) * (push k (γ t) a - push k (γ t) b) with hw'
  have hwd : ∀ t, HasDerivAt w (w' t) t := gapD hγ a b
  have hwc : Continuous w := continuous_iff_continuousAt.mpr fun t => (hwd t).continuousAt
  have hw0 : ∀ t, 0 ≤ w t := fun t => by
    simp only [hw]
    linarith [cos_le_one (γ t a - γ t b)]
  set C : ℝ := π^2 / (n:ℝ) * lip k with hC
  have hbound : ∀ t, |w' t| ≤ C * w t := fun t => pair_bound hk.le (γ t) a b
  obtain ⟨T1, hT1⟩ := eventually_atTop.mp
    ((tendsto_order.1 (speed_tendsto hk.le hγ)).2 v0 hv0)
  set T0 : ℝ := max T1 0 with hT0
  have hsmall : ∀ t, T0 ≤ t → speed k (γ t) ≤ v0 := fun t ht =>
    (hT1 t ((le_max_left _ _).trans ht)).le
  have hgrow : ∀ t, T0 ≤ t → w t ≤ v0 → c * w t ≤ w' t := fun t ht hwt =>
    hrep (γ t) (hsmall t ht) hwt
  -- the separation is positive at time T0
  have hpos : 0 < w T0 := by
    refine lt_of_le_of_ne (hw0 T0) fun hzero => h0 ?_
    have hu : ∀ t, HasDerivAt (fun s => w s * exp (C * s))
        (w' t * exp (C * t) + w t * (exp (C * t) * (C * 1))) t := fun t =>
      (hwd t).mul ((hasDerivAt_id' t).const_mul C).exp
    have hmono : Monotone fun s => w s * exp (C * s) :=
      monotone_of_deriv_nonneg (fun t => (hu t).differentiableAt) fun t => by
        rw [(hu t).deriv]
        have h1 := (abs_le.mp (hbound t)).1
        have h2 := exp_pos (C * t)
        nlinarith
    have h1 := hmono (le_max_right T1 0)
    simp only [mul_zero, exp_zero, mul_one] at h1
    rw [← hT0, ← hzero, zero_mul] at h1
    have h2 : w 0 = 0 := le_antisymm h1 (hw0 0)
    simp only [hw] at h2
    linarith
  -- the separation reaches v0
  have hreach : ∃ t1, T0 ≤ t1 ∧ v0 ≤ w t1 := by
    by_contra hnot
    push Not at hnot
    have hu : ∀ t, HasDerivAt (fun s => w s * exp (-c * s))
        (w' t * exp (-c * t) + w t * (exp (-c * t) * (-c * 1))) t := fun t =>
      (hwd t).mul ((hasDerivAt_id' t).const_mul (-c)).exp
    have hmono : MonotoneOn (fun s => w s * exp (-c * s)) (Ici T0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici T0)
        (hwc.mul (by fun_prop)).continuousOn
        (fun t _ => (hu t).differentiableAt.differentiableWithinAt) fun t ht => by
          rw [interior_Ici] at ht
          rw [(hu t).deriv]
          have h1 := hgrow t ht.le (hnot t ht.le).le
          have h2 := exp_pos (-c * t)
          nlinarith
    set t2 : ℝ := T0 + v0 / (c * w T0) with ht2
    have hstep : 0 < v0 / (c * w T0) := by positivity
    have h1 := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr (by linarith : T0 ≤ t2))
      (by linarith : T0 ≤ t2)
    simp only at h1
    have h2 : w T0 * exp (c * (t2 - T0)) ≤ w t2 := by
      have e1 : exp (c * (t2 - T0)) = exp (-c * T0) * exp (c * t2) := by
        rw [← exp_add]
        congr 1
        ring
      have e2 : exp (-c * t2) * exp (c * t2) = 1 := by
        rw [← exp_add, show -c * t2 + c * t2 = 0 by ring, exp_zero]
      have h3 := mul_le_mul_of_nonneg_right h1 (exp_pos (c * t2)).le
      rw [mul_assoc, mul_assoc, e2, mul_one, ← e1] at h3
      exact h3
    have h5 : 1 + c * (t2 - T0) ≤ exp (c * (t2 - T0)) := by
      linarith [add_one_le_exp (c * (t2 - T0))]
    have h6 : c * (t2 - T0) = v0 / w T0 := by
      rw [ht2]
      field_simp
      ring
    have h7 : w T0 * (1 + v0 / w T0) = w T0 + v0 := by
      field_simp
    have h8 : w T0 + v0 ≤ w t2 := by
      rw [← h7, ← h6]
      exact (mul_le_mul_of_nonneg_left h5 hpos.le).trans h2
    linarith [hnot t2 (by linarith)]
  -- it never returns below v0
  obtain ⟨t1, ht1, hv1⟩ := hreach
  refine eventually_atTop.mpr ⟨t1, fun t ht => ?_⟩
  have key := image_le_of_deriv_right_lt_deriv_boundary'
    (f := fun s => -w s) (f' := fun s => -w' s) (a := t1) (b := t)
    (B := fun _ => -v0) (B' := fun _ => 0)
    hwc.neg.continuousOn
    (fun x _ => (hwd x).neg.hasDerivWithinAt)
    (by simpa using hv1)
    continuousOn_const
    (fun x _ => (hasDerivAt_const x (-v0)).hasDerivWithinAt)
    (fun x hx hxe => by
      have hwx : w x = v0 := by linarith
      have := hgrow x (ht1.trans hx.1) hwx.le
      rw [hwx] at this
      have : 0 < c * v0 := by positivity
      linarith)
  have hfin : -w t ≤ -v0 := key (right_mem_Icc.mpr ht)
  linarith

/-- All pairs of labels are separated on the circle. -/
def Sep (n : ℕ) (v0 : ℝ) : Set (Fin n → ℝ) :=
  {x | ∀ a b, a ≠ b → v0 ≤ 1 - cos (x a - x b)}

/-- The regular polygons with all their lifts. -/
def Reg (n : ℕ) : Set (Fin n → ℝ) := {q | IsEquispacedRotation n q}

theorem reg_nonempty (n : ℕ) : (Reg n).Nonempty :=
  ⟨Spectral.angle, Spectral.canonical_regular n⟩

theorem cos_turn (x : Fin n → ℝ) (m : Fin n → ℤ) (a b : Fin n) :
    cos (turn x m a - turn x m b) = cos (x a - x b) := by
  rw [show turn x m a - turn x m b = (x a - x b) + ((m a - m b : ℤ) : ℝ) * (2*π) by
    simp only [turn]
    push_cast
    ring]
  exact cos_add_int_mul_two_pi _ _

theorem turn_regular {q : Fin n → ℝ} (hq : IsEquispacedRotation n q) (m : Fin n → ℤ) :
    IsEquispacedRotation n (turn q m) := by
  obtain ⟨σ, c, kk, hq⟩ := hq
  refine ⟨σ, c, fun j => kk j + m (σ j), fun j => ?_⟩
  simp only [turn]
  rw [hq]
  push_cast
  ring

theorem turn_dist (x q : Fin n → ℝ) (m : Fin n → ℤ) : dist (turn x m) (turn q m) = dist x q := by
  have e : ∀ y : Fin n → ℝ, turn y m = y + fun i => (m i : ℝ) * (2*π) := fun y => rfl
  rw [e, e, dist_add_right]

theorem infDist_turn (x : Fin n → ℝ) (m : Fin n → ℤ) :
    Metric.infDist (turn x m) (Reg n) = Metric.infDist x (Reg n) := by
  have le : ∀ (y : Fin n → ℝ) (m : Fin n → ℤ),
      Metric.infDist (turn y m) (Reg n) ≤ Metric.infDist y (Reg n) := fun y m =>
    (Metric.le_infDist (reg_nonempty n)).mpr fun q hq =>
      (Metric.infDist_le_dist_of_mem (turn_regular hq m)).trans_eq (turn_dist y q m)
  refine le_antisymm (le x m) ?_
  have h := le (turn x m) (fun i => -m i)
  have e : turn (turn x m) (fun i => -m i) = x := by
    funext i
    simp [turn]
  rwa [e] at h

theorem sep_closed (v0 : ℝ) : IsClosed (Sep n v0) := by
  have e : Sep n v0 = ⋂ a, ⋂ b, ⋂ (_ : a ≠ b), {x : Fin n → ℝ | v0 ≤ 1 - cos (x a - x b)} := by
    ext x
    simp [Sep]
  rw [e]
  exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ =>
    isClosed_le continuous_const (by fun_prop)

/-- A separated configuration with small gradient is close to a regular polygon. -/
theorem near_regular (hn : 3 ≤ n) (hk : 0 < k) (h : High n k) {v0 : ℝ} (hv : 0 < v0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ Sep n v0, speed k x ≤ δ →
      ∃ q, IsEquispacedRotation n q ∧ dist x q < ε := by
  obtain ⟨δ, hδ, hgap⟩ := periodic_gap (A := Sep n v0)
    (f := fun x => Metric.infDist x (Reg n) - ε) (g := speed k) (sep_closed v0)
    ((Metric.continuous_infDist_pt _).sub continuous_const) (speed_continuous k)
    (fun x m hx a b hab => by
      rw [cos_turn]
      exact hx a b hab)
    (fun x m => by simp only [infDist_turn])
    (speed_cycle k)
    (fun x hx hs => by
      have hc : Critical k x := critical_of_speed hs
      have hreg : IsEquispacedRotation n x := p3 hn hk h x hc fun a b hab hsite => by
        obtain ⟨m, hm⟩ := hsite
        have h1 := hx a b hab
        rw [show x a - x b = (0:ℝ) + m * (2*π) by linarith, cos_add_int_mul_two_pi,
          cos_zero] at h1
        linarith
      have : Metric.infDist x (Reg n) = 0 := Metric.infDist_zero_of_mem hreg
      simp only [this]
      linarith)
  refine ⟨δ, hδ, fun x hx hs => ?_⟩
  have h1 := hgap x hx hs
  have hlt : Metric.infDist x (Reg n) < ε := by linarith
  obtain ⟨q, hq, hd⟩ := (Metric.infDist_lt_iff (reg_nonempty n)).mp hlt
  exact ⟨q, hq, hd⟩

/-- Every label of a regular polygon lies on one coset of the n-th roots. -/
theorem regular_coord {q : Fin n → ℝ} (hq : IsEquispacedRotation n q) :
    ∃ c : ℝ, ∀ i, ∃ z : ℤ, q i = c + z * (2*π / n) := by
  obtain ⟨σ, c, kk, hq⟩ := hq
  refine ⟨c, fun i => ?_⟩
  obtain ⟨j, rfl⟩ := σ.surjective i
  have hn : (0:ℝ) < n := by exact_mod_cast j.pos
  refine ⟨j + n * kk j, ?_⟩
  rw [hq]
  push_cast
  field_simp
  ring

theorem regular_shift {q : Fin n → ℝ} (hq : IsEquispacedRotation n q) (s : ℝ) :
    IsEquispacedRotation n (fun i => q i + s) := by
  obtain ⟨σ, c, kk, hq⟩ := hq
  refine ⟨σ, c + s, kk, fun j => ?_⟩
  simp only
  rw [hq]
  ring

/-- Regular polygons with the same sum of labels are uniformly separated. -/
theorem regular_discrete {q q' : Fin n → ℝ} (hq : IsEquispacedRotation n q)
    (hq' : IsEquispacedRotation n q') (hs : ∑ i, q i = ∑ i, q' i)
    (hd : dist q q' < π / n) : q = q' := by
  obtain ⟨c, hc⟩ := regular_coord hq
  obtain ⟨c', hc'⟩ := regular_coord hq'
  have hcoord : ∀ i, |q i - q' i| < π / n := fun i =>
    lt_of_le_of_lt (by rw [← Real.dist_eq]; exact dist_le_pi_dist q q' i) hd
  have heq : ∀ i j, q i - q' i = q j - q' j := by
    intro i j
    have hn : (0:ℝ) < n := by exact_mod_cast i.pos
    obtain ⟨z1, h1⟩ := hc i
    obtain ⟨z2, h2⟩ := hc' i
    obtain ⟨z3, h3⟩ := hc j
    obtain ⟨z4, h4⟩ := hc' j
    have hi := abs_lt.mp (hcoord i)
    have hj := abs_lt.mp (hcoord j)
    have hstep : (0:ℝ) < 2*π / n := by positivity
    have hz : ((z1 - z2 - z3 + z4 : ℤ) : ℝ) * (2*π / n) = (q i - q' i) - (q j - q' j) := by
      push_cast
      rw [h1, h2, h3, h4]
      ring
    have e2 : π / n + π / n = 2*π / n := by ring
    have hlt : |((z1 - z2 - z3 + z4 : ℤ) : ℝ)| < 1 := by
      rw [abs_lt]
      constructor
      · by_contra hcon
        rw [not_lt] at hcon
        nlinarith
      · by_contra hcon
        rw [not_lt] at hcon
        nlinarith
    have hzero : (z1 - z2 - z3 + z4 : ℤ) = 0 := by
      have : |(z1 - z2 - z3 + z4 : ℤ)| < 1 := by exact_mod_cast hlt
      exact Int.abs_lt_one_iff.mp this
    rw [hzero, Int.cast_zero, zero_mul] at hz
    linarith
  funext i
  have hn : (0:ℝ) < n := by exact_mod_cast i.pos
  have hsum : ∑ j, (q j - q' j) = n * (q i - q' i) := by
    rw [Finset.sum_congr rfl fun j _ => (heq j i), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  rw [Finset.sum_sub_distrib, hs, sub_self] at hsum
  have : q i - q' i = 0 := by
    rcases mul_eq_zero.mp hsum.symm with h0 | h0
    · linarith
    · exact h0
  linarith

/-- Move a nearby regular polygon onto the slice with the same sum of labels. -/
theorem to_slice {x q : Fin n → ℝ} (hq : IsEquispacedRotation n q) {ε : ℝ}
    (hd : dist x q < ε) :
    ∃ q', IsEquispacedRotation n q' ∧ ∑ i, q' i = ∑ i, x i ∧ dist x q' < 2 * ε := by
  have hε : 0 < ε := lt_of_le_of_lt dist_nonneg hd
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨q, hq, by simp, by
      rw [Subsingleton.elim x q, dist_self]
      linarith⟩
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hcoord : ∀ i, |x i - q i| < ε := fun i =>
    lt_of_le_of_lt (by rw [← Real.dist_eq]; exact dist_le_pi_dist x q i) hd
  set s : ℝ := (∑ i, x i - ∑ i, q i) / n with hs
  have hsabs : |s| < ε := by
    have h1 : |∑ i, x i - ∑ i, q i| ≤ ∑ _i : Fin n, ε := by
      rw [← Finset.sum_sub_distrib]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => (hcoord i).le)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    rw [hs, abs_div, abs_of_pos hn0, div_lt_iff₀ hn0]
    -- strict: at least one coordinate, each strictly below ε
    have h2 : |∑ i, x i - ∑ i, q i| < n * ε := by
      rw [← Finset.sum_sub_distrib]
      have h3 : ∑ i, |x i - q i| < ∑ _i : Fin n, ε :=
        Finset.sum_lt_sum_of_nonempty ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun i _ => hcoord i
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
      exact (Finset.abs_sum_le_sum_abs _ _).trans_lt h3
    linarith
  refine ⟨fun i => q i + s, regular_shift hq s, ?_, ?_⟩
  · rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, hs]
    field_simp
    ring
  · rw [dist_pi_lt_iff (by linarith)]
    intro i
    rw [Real.dist_eq, show x i - (q i + s) = (x i - q i) - s by ring]
    have h1 := abs_lt.mp (hcoord i)
    have h2 := abs_lt.mp hsabs
    rw [abs_lt]
    constructor <;> linarith

/-- A trajectory whose labels start at distinct sites converges to a regular polygon. -/
theorem converges (hn : 3 ≤ n) (hk : 0 < k) (h : High n k) (hγ : IsGradientFlow n k γ)
    (h0 : ∀ a b, a ≠ b → cos (γ 0 a - γ 0 b) ≠ 1) : ConvergesToEquispaced n γ := by
  have hn0 : 0 < n := by omega
  have hnr : (0:ℝ) < n := by exact_mod_cast hn0
  have hγc := flow_continuous hγ
  -- a common separation for all pairs
  have H : ∀ a b : Fin n, ∃ v > 0, a ≠ b → ∀ᶠ t in atTop, v ≤ 1 - cos (γ t a - γ t b) := by
    intro a b
    by_cases hab : a = b
    · exact ⟨1, one_pos, fun h' => absurd hab h'⟩
    · obtain ⟨v, hv, hsep⟩ := separate hn hk h hγ a b hab
      exact ⟨v, hv, fun _ => hsep (h0 a b hab)⟩
  choose v hvpos hv using H
  obtain ⟨p, -, hp⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin n × Fin n))
    (fun p => v p.1 p.2) ⟨(⟨0, hn0⟩, ⟨0, hn0⟩), Finset.mem_univ _⟩
  set v0 : ℝ := v p.1 p.2 with hv0def
  have hv0 : 0 < v0 := hvpos _ _
  have hsep : ∀ᶠ t in atTop, γ t ∈ Sep n v0 := by
    simp only [Sep, mem_ofPred_eq]
    refine eventually_all.mpr fun a => eventually_all.mpr fun b => ?_
    by_cases hab : a = b
    · exact Eventually.of_forall fun t h' => absurd hab h'
    · exact (hv a b hab).mono fun t ht _ => (hp (a, b) (Finset.mem_univ _)).trans ht
  have hspeed := speed_tendsto hk.le hγ
  -- close to the regular polygons on the slice
  have hclose : ∀ ε > 0, ∀ᶠ t in atTop, ∃ q, IsEquispacedRotation n q ∧
      ∑ i, q i = ∑ i, γ 0 i ∧ dist (γ t) q < ε := by
    intro ε hε
    obtain ⟨δ, hδ, hnear⟩ := near_regular hn hk h hv0 (half_pos hε)
    have hsmall : ∀ᶠ t in atTop, speed k (γ t) < δ := (tendsto_order.1 hspeed).2 δ hδ
    filter_upwards [hsep, hsmall] with t ht1 ht2
    obtain ⟨q, hq, hd⟩ := hnear (γ t) ht1 ht2.le
    obtain ⟨q', hq', hsum, hd'⟩ := to_slice hq hd
    exact ⟨q', hq', hsum.trans (mean hγ t), by linarith⟩
  set r : ℝ := π / n / 2 with hr
  have hr0 : 0 < r := by positivity
  have h2r : r + r = π / n := by
    rw [hr]
    ring
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hclose r hr0)
  obtain ⟨qs, hqs, hsums, hds⟩ := hT T le_rfl
  have uniq : ∀ {x q : Fin n → ℝ}, IsEquispacedRotation n q → ∑ i, q i = ∑ i, γ 0 i →
      dist x q < r → dist x qs < r → q = qs := fun {x q} hq hsum h1 h2 =>
    regular_discrete hq hqs (hsum.trans hsums.symm) (by
      calc dist q qs ≤ dist q x + dist x qs := dist_triangle _ _ _
        _ < r + r := by
            rw [dist_comm q x]
            linarith
        _ = π / n := h2r)
  -- the trajectory stays near one polygon
  have hstay : ∀ t, T ≤ t → dist (γ t) qs < r := by
    set U : Set (Fin n → ℝ) := Metric.ball qs r with hU
    set V : Set (Fin n → ℝ) := ⋃ q ∈ {q : Fin n → ℝ | IsEquispacedRotation n q ∧
      ∑ i, q i = ∑ i, γ 0 i ∧ q ≠ qs}, Metric.ball q r with hV
    have hVopen : IsOpen V := isOpen_biUnion fun _ _ => Metric.isOpen_ball
    have hdisj : Disjoint U V := by
      rw [Set.disjoint_left]
      intro x hxU hxV
      obtain ⟨q, ⟨hq, hsum, hne⟩, hx⟩ := mem_iUnion₂.mp hxV
      exact hne (uniq hq hsum (Metric.mem_ball.mp hx) (Metric.mem_ball.mp hxU))
    have hcover : γ '' Ici T ⊆ U ∪ V := by
      rintro _ ⟨t, ht, rfl⟩
      obtain ⟨q, hq, hsum, hd⟩ := hT t ht
      by_cases hqe : q = qs
      · exact Or.inl (Metric.mem_ball.mpr (hqe ▸ hd))
      · exact Or.inr (mem_iUnion₂.mpr ⟨q, ⟨hq, hsum, hqe⟩, Metric.mem_ball.mpr hd⟩)
    have hsub := IsPreconnected.subset_left_of_subset_union Metric.isOpen_ball hVopen hdisj
      hcover ⟨γ T, ⟨T, mem_Ici.mpr le_rfl, rfl⟩, Metric.mem_ball.mpr hds⟩
      (isPreconnected_Ici.image γ hγc.continuousOn)
    intro t ht
    exact Metric.mem_ball.mp (hsub ⟨t, ht, rfl⟩)
  refine ⟨qs, hqs, Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hclose (min ε r) (lt_min hε hr0))
  refine ⟨max T N, fun t ht => ?_⟩
  obtain ⟨q, hq, hsum, hd⟩ := hN t ((le_max_right _ _).trans ht)
  have hst := hstay t ((le_max_left _ _).trans ht)
  have hqe : q = qs := uniq hq hsum (hd.trans_le (min_le_right _ _)) hst
  rw [← hqe]
  exact hd.trans_le (min_le_left _ _)

theorem hyperplane_null (a b : Fin n) (hab : a ≠ b) (c : ℝ) :
    MeasureTheory.volume {x : Fin n → ℝ | x a - x b = c} = 0 := by
  let L : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
    (LinearMap.proj a : (Fin n → ℝ) →ₗ[ℝ] ℝ) - (LinearMap.proj b : (Fin n → ℝ) →ₗ[ℝ] ℝ)
  let x0 : Fin n → ℝ := Pi.single a c
  let s : AffineSubspace ℝ (Fin n → ℝ) := AffineSubspace.mk' x0 (LinearMap.ker L)
  have hs : (s : Set (Fin n → ℝ)) = {x | x a - x b = c} := by
    ext x
    simp only [s, SetLike.mem_coe, AffineSubspace.mem_mk', LinearMap.mem_ker, mem_ofPred_eq]
    simp only [L, x0, vsub_eq_sub, LinearMap.sub_apply, LinearMap.proj_apply, Pi.sub_apply,
      Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hab)]
    constructor <;> intro h <;> linarith
  have hne : s ≠ ⊤ := by
    intro htop
    have hmem : (x0 + Pi.single a 1) ∈ (s : Set (Fin n → ℝ)) := by
      rw [htop]
      trivial
    rw [hs] at hmem
    simp only [x0, mem_ofPred_eq, Pi.add_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne (Ne.symm hab)] at hmem
    linarith
  rw [← hs]
  exact MeasureTheory.Measure.addHaar_affineSubspace _ s hne

/-- Initial points whose trajectory does not converge to a regular polygon have
two labels at the same site. -/
theorem bad_subset (hn : 3 ≤ n) (hk : 0 < k) (h : High n k) :
    BadInitialSet n k ⊆
      ⋃ a : Fin n, ⋃ b : Fin n, ⋃ m : ℤ, {x | a ≠ b ∧ x a - x b = m * (2*π)} := by
  rintro θ ⟨γ, rfl, hγ, hbad⟩
  by_contra hnot
  refine hbad (converges hn hk h hγ fun a b hab hcos => hnot ?_)
  obtain ⟨m, hm⟩ := (cos_eq_one_iff _).mp hcos
  exact mem_iUnion.mpr ⟨a, mem_iUnion.mpr ⟨b, mem_iUnion.mpr ⟨m, hab, hm.symm⟩⟩⟩

/-- Part (c) for n ≥ 3 at high concentration. -/
theorem part_c (hn : 3 ≤ n) (hk : 0 < k) (h : High n k) :
    MeasureTheory.volume (BadInitialSet n k) = 0 := by
  refine MeasureTheory.measure_mono_null (bad_subset hn hk h) ?_
  refine MeasureTheory.measure_iUnion_null fun a => MeasureTheory.measure_iUnion_null fun b =>
    MeasureTheory.measure_iUnion_null fun m => ?_
  by_cases hab : a = b
  · have e : {x : Fin n → ℝ | a ≠ b ∧ x a - x b = m * (2*π)} = ∅ := by
      ext x
      simp [hab]
    rw [e]
    exact MeasureTheory.measure_empty
  · exact MeasureTheory.measure_mono_null (fun x hx => hx.2) (hyperplane_null a b hab _)

#print axioms energyD
#print axioms speed_tendsto
#print axioms mean
#print axioms separate
#print axioms near_regular
#print axioms regular_discrete
#print axioms converges
#print axioms hyperplane_null
#print axioms bad_subset
#print axioms part_c
end Minilab.Conjectures.VonMisesCircle.Flow
