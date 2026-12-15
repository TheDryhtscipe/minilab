import conjectures.bench_plain_1.g_bdcbaf0c_von_mises_defs

/-! doc-ebz. All variations are derivatives of the original energy on real lifts. -/
noncomputable section
open Real Filter Topology
namespace Minilab.Conjectures.VonMisesCircle
namespace Variation
variable {n : ℕ}

def force (k x : ℝ) := exp (k * cos x) * (k * -sin x)
def curvature (k x : ℝ) := exp (k * cos x) * ((k * sin x)^2 - k * cos x)

theorem kernelD (k x : ℝ) : HasDerivAt (vonMises k) (force k x) x :=
  ((Real.hasDerivAt_cos x).const_mul k).exp

theorem forceD (k x : ℝ) : HasDerivAt (force k) (curvature k x) x := by
  convert (kernelD k x).mul ((Real.hasDerivAt_sin x).neg.const_mul k) using 1
  · rfl
  unfold curvature force vonMises
  simp only [Pi.neg_apply]
  ring

def path (k : ℝ) (x v : Fin n → ℝ) (t : ℝ) :=
  energy n k (fun i => x i + t * v i)

def velocity (k : ℝ) (x v : Fin n → ℝ) (t : ℝ) :=
  (1 / (n : ℝ)^2) * ∑ i, ∑ j,
    force k (x i + t * v i - (x j + t * v j)) * (v i - v j)

def Critical (k : ℝ) (x : Fin n → ℝ) :=
  ∀ v, deriv (path k x v) 0 = 0

def SecondOrder (k : ℝ) (x : Fin n → ℝ) :=
  Critical k x ∧ ∀ v, 0 ≤ deriv (deriv (path k x v)) 0

def P2 (n : ℕ) (k : ℝ) :=
  ∀ x : Fin n → ℝ, SecondOrder k x → IsEquispacedRotation n x

private theorem affineD (a b t : ℝ) : HasDerivAt (fun u => a + u * b) b t := by
  simpa using ((hasDerivAt_id' t).mul_const b).const_add a

theorem pathD (k : ℝ) (x v : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (path k x v) (velocity k x v t) t := by
  unfold path energy velocity
  refine HasDerivAt.const_mul _ (HasDerivAt.fun_sum fun i _ =>
    HasDerivAt.fun_sum fun j _ => ?_)
  exact (kernelD k _).comp t ((affineD (x i) (v i) t).sub (affineD (x j) (v j) t))

private theorem velocityD (k : ℝ) (x v : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (velocity k x v) ((1 / (n : ℝ)^2) * ∑ i, ∑ j,
      curvature k (x i + t * v i - (x j + t * v j)) * (v i - v j) * (v i - v j)) t := by
  unfold velocity
  refine HasDerivAt.const_mul _ (HasDerivAt.fun_sum fun i _ =>
    HasDerivAt.fun_sum fun j _ => ?_)
  have h := (affineD (x i) (v i) t).sub (affineD (x j) (v j) t)
  exact ((forceD k _).comp t h).mul_const (v i - v j)

theorem variation (k : ℝ) (x v : Fin n → ℝ) :
    deriv (deriv (path k x v)) 0 =
    (1 / (n : ℝ)^2) * ∑ i, ∑ j, curvature k (x i - x j) * (v i - v j)^2 := by
  rw [show deriv (path k x v) = velocity k x v from funext fun t => (pathD k x v t).deriv,
    (velocityD k x v 0).deriv]
  simp only [zero_mul, add_zero, sq, mul_assoc]

theorem local_second {k : ℝ} {x : Fin n → ℝ} (hm : IsLocalMin (energy n k) x) :
    SecondOrder k x := by
  have hm' (v : Fin n → ℝ) : IsLocalMin (path k x v) 0 := by
    let g := fun t : ℝ => fun i => x i + t * v i
    have hg : IsLocalMin (energy n k) (g 0) := by simpa [g] using hm
    exact hg.comp_continuous (by unfold g; fun_prop)
  refine ⟨fun v => (hm' v).deriv_eq_zero, fun v => ?_⟩
  by_contra! h
  have hx := isLocalMax_of_deriv_deriv_neg h (hm' v).deriv_eq_zero (pathD k x v 0).continuousAt
  have he : path k x v =ᶠ[𝓝 0] fun _ => path k x v 0 := by
    filter_upwards [hm' v, hx] with t ht hu using le_antisymm hu ht
  rw [he.deriv.deriv_eq] at h
  simp at h

theorem part_a_of_p2 {k : ℝ} (hp : P2 n k) :
    ∀ x : Fin n → ℝ, IsLocalMin (energy n k) x → IsEquispacedRotation n x :=
  fun x h => hp x (local_second h)

theorem force_swap (k a b : ℝ) : force k (a-b) = -force k (b-a) := by
  unfold force
  rw [← neg_sub b a, Real.cos_neg, Real.sin_neg]
  ring

theorem curvature_swap (k a b : ℝ) : curvature k (a-b) = curvature k (b-a) := by
  unfold curvature
  rw [← neg_sub b a, Real.cos_neg, Real.sin_neg]
  ring

theorem p2_two {k : ℝ} (hk : 0 < k) : P2 2 k := by
  intro x h
  let v : Fin 2 → ℝ := ![0, 1]
  have hd := h.1 v
  rw [(pathD k x v 0).deriv] at hd
  norm_num [velocity, Fin.sum_univ_two, v] at hd
  rw [force_swap k (x 0) (x 1)] at hd
  have hf : force k (x 1 - x 0) = 0 := by linarith
  have hs : sin (x 1 - x 0) = 0 := by
    simpa [force, hk.ne', (exp_pos _).ne'] using hf
  have hc : cos (x 1 - x 0) = -1 := by
    rcases Real.sin_eq_zero_iff_cos_eq.mp hs with hc | hc
    · have hp := h.2 v
      rw [variation] at hp
      norm_num [Fin.sum_univ_two, v] at hp
      rw [curvature_swap k (x 0) (x 1)] at hp
      simp [curvature, hs, hc] at hp
      nlinarith [mul_pos hk (exp_pos k)]
    · exact hc
  obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff (x 1 - x 0 - π)).mp (by rw [cos_sub_pi, hc]; norm_num)
  refine ⟨Equiv.refl _, x 0, ![0, m], ?_⟩
  intro j
  fin_cases j <;> norm_num
  linarith

theorem part_a_two {k : ℝ} (hk : 0 < k) :
    ∀ x : Fin 2 → ℝ, IsLocalMin (energy 2 k) x → IsEquispacedRotation 2 x :=
  part_a_of_p2 (p2_two hk)

def potential (k : ℝ) (x : Fin n → ℝ) (y : ℝ) := ∑ j, vonMises k (y - x j)

theorem potentialD2 (k : ℝ) (x : Fin n → ℝ) (y : ℝ) :
    deriv (deriv (potential k x)) y = ∑ j, curvature k (y - x j) := by
  have h (t : ℝ) : HasDerivAt (potential k x) (∑ j, force k (t - x j)) t := by
    unfold potential
    refine HasDerivAt.fun_sum fun j _ => ?_
    simpa only [Function.comp_def, mul_one] using
      (kernelD k _).comp t ((hasDerivAt_id' t).sub_const (x j))
  rw [show deriv (potential k x) = fun t => ∑ j, force k (t - x j) from
    funext fun t => (h t).deriv]
  apply HasDerivAt.deriv
  refine HasDerivAt.fun_sum fun j _ => ?_
  simpa only [Function.comp_def, mul_one] using
    (forceD k _).comp y ((hasDerivAt_id' y).sub_const (x j))

private theorem symmetric_sum (w : Fin n → Fin n → ℝ) (hw : ∀ i j, w i j = w j i)
    (v : Fin n → ℝ) :
    (∑ i, ∑ j, w i j * (v i - v j)^2) =
      2 * ∑ i, v i * ∑ j, w i j * (v i - v j) := by
  let f := fun i j => v i * (w i j * (v i - v j))
  calc
    _ = ∑ i, ∑ j, (f i j + f j i) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      unfold f
      rw [hw i j]
      ring
    _ = (∑ i, ∑ j, f i j) + (∑ i, ∑ j, f j i) := by simp_rw [Finset.sum_add_distrib]
    _ = _ := by rw [Finset.sum_comm (f := fun i j => f j i), two_mul]; simp_rw [Finset.mul_sum, f]

def split (a b : Fin n) (i : Fin n) : ℝ :=
  (if i = a then 1 else 0) - (if i = b then 1 else 0)

private theorem split_sum (a b : Fin n) (f : Fin n → ℝ) :
    (∑ i, split a b i * f i) = f a - f b := by
  simp [split, sub_mul, Finset.sum_sub_distrib, ite_mul]

def SameSite (u v : ℝ) := ∃ m : ℤ, u = v + m * (2 * π)

theorem collision (k : ℝ) (x : Fin n → ℝ) (a b : Fin n) (hab : a ≠ b)
    (hs : SameSite (x a) (x b)) :
    deriv (deriv (path k x (split a b))) 0 =
      (4 / (n : ℝ)^2) * deriv (deriv (potential k x)) (x a) := by
  let w := fun i j => curvature k (x i - x j)
  have sym (i j) : w i j = w j i := curvature_swap k _ _
  have row (j) : w a j = w b j := by
    obtain ⟨m, hm⟩ := hs
    unfold w curvature
    rw [hm, add_sub_right_comm, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]
  have inner (i) : (∑ j, w i j * (split a b i - split a b j)) =
      (∑ j, w i j) * split a b i := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    have hz : (∑ j, w i j * split a b j) = 0 := by
      simp_rw [mul_comm (w i _) (split a b _)]
      rw [split_sum, sym i a, sym i b, row, sub_self]
    rw [hz, sub_zero]
  rw [variation, potentialD2, symmetric_sum w sym, split_sum, inner, inner]
  change _ = _ * ∑ j, w a j
  simp_rw [row]
  simp [split, hab, Ne.symm hab]
  ring

def P3 (n : ℕ) (k : ℝ) :=
  ∀ x : Fin n → ℝ, Critical k x → (∀ a b, a ≠ b → ¬ SameSite (x a) (x b)) →
    IsEquispacedRotation n x

def C (n : ℕ) (k : ℝ) :=
  ∀ x : Fin n → ℝ, Critical k x → (∃ a b, a ≠ b ∧ SameSite (x a) (x b)) →
    ∃ a b, a ≠ b ∧ SameSite (x a) (x b) ∧ deriv (deriv (potential k x)) (x a) < 0

theorem p2_of_p3_and_c {k : ℝ} (hp : P3 n k) (hc : C n k) : P2 n k := by
  intro x hx
  apply hp x hx.1
  intro a b hab hs
  obtain ⟨i, j, hij, he, hu⟩ := hc x hx.1 ⟨a, b, hab, hs⟩
  have h := hx.2 (split i j)
  rw [collision k x i j hij he] at h
  have hn : 0 < n := i.pos
  exact (mul_neg_of_pos_of_neg (by positivity) hu).not_ge h


theorem critical_iff_grad_zero (k : ℝ) (x : Fin n → ℝ) :
    Critical k x ↔ gradEnergy n k x = 0 := by
  have hd : DifferentiableAt ℝ (energy n k) x := by
    unfold energy vonMises
    fun_prop
  have eq (v : Fin n → ℝ) : deriv (path k x v) 0 = fderiv ℝ (energy n k) x v :=
    hd.lineDeriv_eq_fderiv
  constructor
  · intro h
    funext i
    exact (eq (Pi.single i 1)).symm.trans (h _)
  · intro hg v
    rw [eq]
    have hv : v = ∑ i, v i • (Pi.single i (1 : ℝ) : Fin n → ℝ) := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hv, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_smul, show fderiv ℝ (energy n k) x (Pi.single i 1) = 0 from congrFun hg i,
      smul_zero]

theorem antipodes_second {k : ℝ} (hk : 0 < k) : SecondOrder k ![0, π] := by
  constructor
  · intro v
    rw [(pathD k _ v 0).deriv]
    simp [velocity, Fin.sum_univ_two, force]
  · intro v
    rw [variation]
    simp [Fin.sum_univ_two, curvature]
    positivity


theorem hessian (k : ℝ) (x v : Fin n → ℝ) :
    deriv (deriv (path k x v)) 0 = fderiv ℝ (fderiv ℝ (energy n k)) x v v := by
  have hs : ContDiff ℝ 2 (energy n k) := by
    unfold energy vonMises
    fun_prop
  have hd := hs.differentiable (by norm_num)
  have hdd : Differentiable ℝ (fderiv ℝ (energy n k)) :=
    (hs.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  let g := fun t : ℝ => x + t • v
  have hg (t : ℝ) : HasDerivAt g v t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add x
  have eq : deriv (path k x v) = fun t => fderiv ℝ (energy n k) (g t) v :=
    funext fun t => ((hd (g t)).hasFDerivAt.comp_hasDerivAt t (hg t)).deriv
  rw [eq]
  have h := ((hdd (g 0)).hasFDerivAt.comp_hasDerivAt 0 (hg 0)).clm_apply
    (hasDerivAt_const (0 : ℝ) v)
  simpa only [Function.comp_def, show g 0 = x by simp [g], map_zero, add_zero] using h.deriv

theorem secondOrder_iff (k : ℝ) (x : Fin n → ℝ) :
    SecondOrder k x ↔ gradEnergy n k x = 0 ∧
      ∀ v, 0 ≤ fderiv ℝ (fderiv ℝ (energy n k)) x v v := by
  simp_rw [SecondOrder, critical_iff_grad_zero, hessian]


/-- doc-mwe, Lemma A. The stronger strict bound also holds at multiples of 2π. -/
theorem curvature_lt {k : ℝ} (hk : 0 < k) (t : ℝ) : curvature k t < k * exp k := by
  let z := k * (1 - cos t)
  have hz : 0 ≤ z := mul_nonneg hk.le (sub_nonneg.mpr (cos_le_one _))
  have hh : z * (1 + cos t) - cos t < exp z := by
    rcases eq_or_lt_of_le hz with h | h
    · have hc : cos t = 1 := by
        have : 1 - cos t = 0 := (mul_eq_zero.mp h.symm).resolve_left hk.ne'
        linarith
      rw [← h, hc, exp_zero]
      norm_num
    by_cases hl : z ≤ 1
    · nlinarith [exp_pos z, Real.add_one_le_exp z, Real.neg_one_le_cos t,
        mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ cos t + 1 by linarith [neg_one_le_cos t])]
    · have he : (z / 2 + 1)^2 ≤ exp z := by
        calc
          _ ≤ exp (z / 2)^2 := pow_le_pow_left₀ (by linarith) (add_one_le_exp _) 2
          _ = _ := by rw [sq, ← exp_add]; ring_nf
      nlinarith [mul_nonneg (show 0 ≤ z - 1 by linarith) (sub_nonneg.mpr (cos_le_one t)),
        sq_nonneg (z - 2)]
  calc
    curvature k t = (k * exp (k * cos t)) * (z * (1 + cos t) - cos t) := by
      unfold curvature z
      rw [mul_pow, Real.sin_sq]
      ring
    _ < (k * exp (k * cos t)) * exp z := mul_lt_mul_of_pos_left hh (by positivity)
    _ = _ := by rw [mul_assoc, ← exp_add]; unfold z; ring_nf

theorem cluster_negative {k : ℝ} (hk : 0 < k) (x : Fin n → ℝ) (y : ℝ)
    (s : Finset (Fin n)) (hs : ∀ i ∈ s, SameSite y (x i))
    (hm : 2 ≤ s.card) (hmajor : n ≤ 2 * s.card) :
    deriv (deriv (potential k x)) y < 0 := by
  rw [potentialD2, ← Finset.sum_add_sum_compl s]
  have inside : (∑ i ∈ s, curvature k (y - x i)) = -(s.card : ℝ) * (k * exp k) := by
    have h (i) (hi : i ∈ s) : curvature k (y - x i) = -(k * exp k) := by
      obtain ⟨m, he⟩ := hs i hi
      rw [show y - x i = 0 + m * (2 * π) by linarith]
      rw [curvature, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]
      simp
      ring
    rw [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [inside]
  have hp : 0 < (s.card : ℝ) := by exact_mod_cast (show 0 < s.card by omega)
  rcases sᶜ.eq_empty_or_nonempty with he | he
  · rw [he, Finset.sum_empty, add_zero]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos hp) (by positivity)
  have hb : (sᶜ.card : ℝ) ≤ s.card := by
    exact_mod_cast (show sᶜ.card ≤ s.card by rw [Finset.card_compl, Fintype.card_fin]; omega)
  have ht := Finset.sum_lt_sum_of_nonempty he
    (fun i _ => curvature_lt hk (y - x i))
  rw [Finset.sum_const, nsmul_eq_mul] at ht
  linarith [mul_le_mul_of_nonneg_right hb (show 0 ≤ k * exp k by positivity)]


theorem no_majority {k : ℝ} (hk : 0 < k) {x : Fin n → ℝ} (hx : SecondOrder k x)
    (s : Finset (Fin n)) (y : ℝ) (hs : ∀ i ∈ s, SameSite y (x i))
    (hm : 2 ≤ s.card) : 2 * s.card < n := by
  by_contra! h
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hm
  have at_a (i) (hi : i ∈ s) : SameSite (x a) (x i) := by
    obtain ⟨u, hu⟩ := hs a ha
    obtain ⟨v, hv⟩ := hs i hi
    refine ⟨v-u, ?_⟩
    push_cast
    linarith
  have ht := cluster_negative hk x (x a) s at_a hm h
  have hp := hx.2 (split a b)
  rw [collision k x a b hab (at_a b hb)] at hp
  have hn : 0 < n := a.pos
  exact (mul_neg_of_pos_of_neg (by positivity) ht).not_ge hp

theorem c_le_four {k : ℝ} (hk : 0 < k) (hn : n ≤ 4) : C n k := by
  rintro x _ ⟨a, b, hab, hs⟩
  refine ⟨a, b, hab, hs, cluster_negative hk x (x a) {a, b} ?_ ?_ ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro i (rfl | rfl)
    · exact ⟨0, by simp⟩
    · exact hs
  · simp [hab]
  · simpa [hab] using hn

#print axioms kernelD
#print axioms forceD
#print axioms pathD
#print axioms variation
#print axioms local_second
#print axioms part_a_of_p2
#print axioms force_swap
#print axioms curvature_swap
#print axioms p2_two
#print axioms part_a_two
#print axioms potentialD2
#print axioms collision
#print axioms p2_of_p3_and_c
#print axioms critical_iff_grad_zero
#print axioms antipodes_second
#print axioms hessian
#print axioms secondOrder_iff
#print axioms curvature_lt
#print axioms cluster_negative
#print axioms no_majority
#print axioms c_le_four
end Variation
end Minilab.Conjectures.VonMisesCircle
