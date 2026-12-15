import conjectures.bench_plain_1.g_bdcbaf0c_von_mises_foundations

/-! The finite identity (1) of doc-r6e §1, including arbitrary consistent period lifts. -/
noncomputable section
open Real
namespace Minilab.Conjectures.VonMisesCircle.Cyclic

def K (s t : ℝ) := exp (-(s^2) * (1 - cos (t / s)))
def F (s : ℝ) := deriv (K s)
def H (s : ℝ) := deriv (F s)

theorem force_formula (s t : ℝ) :
    F s t = K s t * (-(s^2) * (0 - -sin (t/s) * (1/s))) := by
  have h := (hasDerivAt_id' t).div_const s
  rw [zero_sub]
  exact (((((Real.hasDerivAt_cos _).comp t h).const_sub 1).const_mul (-(s^2))).exp).deriv

theorem force_period {s : ℝ} (hs : 0 < s) (t : ℝ) (m : ℤ) :
    F s (t + m * (2 * π * s)) = F s t := by
  rw [force_formula, force_formula, K, K,
    show (t + m * (2 * π * s)) / s = t/s + m * (2 * π) by field_simp,
    cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]

theorem force_odd (s t : ℝ) : F s (-t) = -F s t := by
  rw [force_formula, force_formula, K, K, neg_div, cos_neg, sin_neg]
  ring

private theorem smooth (s : ℝ) : ContDiff ℝ 1 (F s) := by
  rw [show F s = fun t => K s t * (-(s^2) * (0 - -sin (t/s) * (1/s))) from
    funext (force_formula s)]
  unfold K
  fun_prop

theorem even_H (s t : ℝ) : H s (-t) = H s t := by
  have d (u : ℝ) : HasDerivAt (F s) (H s u) u :=
    ((smooth s).differentiable (by norm_num) u).hasDerivAt
  have h := (d (-t)).comp t (hasDerivAt_id' t).neg
  have he : F s ∘ (Neg.neg : ℝ → ℝ) = -F s := funext (force_odd s)
  rw [he] at h
  have hh := h.unique (d t).neg
  simpa using hh

def A (s a b : ℝ) := ∫ u in (0:ℝ)..1, H s ((1-u)*a + u*b)

theorem secant (s a b : ℝ) : A s a b * (b-a) = F s b - F s a := by
  let g := fun u : ℝ => (1-u)*a + u*b
  have dg (u : ℝ) : HasDerivAt g (b-a) u := by
    simpa [g, sub_eq_add_neg, add_comm] using
      (((hasDerivAt_id' u).const_sub 1).mul_const a).fun_add ((hasDerivAt_id' u).mul_const b)
  have df (u : ℝ) : HasDerivAt (F s ∘ g) (H s (g u) * (b-a)) u :=
    (((smooth s).differentiable (by norm_num) (g u)).hasDerivAt).comp u (dg u)
  have ch : Continuous (H s) := (smooth s).continuous_deriv (by norm_num)
  have ci : Continuous (fun u => H s (g u) * (b-a)) :=
    (ch.comp (show Continuous g by unfold g; fun_prop)).mul continuous_const
  unfold A
  rw [← intervalIntegral.integral_mul_const]
  simpa [g] using intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => df u) (ci.intervalIntegrable 0 1)

variable {n : ℕ}

def coeff (s : ℝ) (y z : Fin n → ℝ) (i j : Fin n) :=
  A s (y i - y j) (z i - z j)

theorem symmetric (s : ℝ) (y z : Fin n → ℝ) (i j : Fin n) :
    coeff s y z i j = coeff s y z j i := by
  unfold coeff A
  refine intervalIntegral.integral_congr fun u _ => ?_
  rw [show (1-u)*(y i-y j)+u*(z i-z j) = -((1-u)*(y j-y i)+u*(z j-z i)) by ring,
    even_H]

def gap (y z : Fin n → ℝ) (i : Fin n) := z i - y i

def Stationary (s : ℝ) (y : Fin n → ℝ) := ∀ i, ∑ j, F s (y i - y j) = 0

theorem vector {s : ℝ} (hs : 0 < s) (y z : Fin n → ℝ) (p : Equiv.Perm (Fin n))
    (lift : ∀ i, ∃ m : ℤ, z i = y (p i) + m * (2 * π * s)) (hy : Stationary s y)
    (i : Fin n) :
    ∑ j, coeff s y z i j * (gap y z i - gap y z j) = 0 := by
  have hz (j) : F s (z i - z j) = F s (y (p i) - y (p j)) := by
    obtain ⟨a, ha⟩ := lift i
    obtain ⟨b, hb⟩ := lift j
    rw [show z i - z j = y (p i) - y (p j) + (↑(a-b : ℤ) : ℝ) * (2 * π * s) by
      push_cast; linarith, force_period hs]
  have term (j) : coeff s y z i j * (gap y z i - gap y z j) =
      F s (y (p i) - y (p j)) - F s (y i - y j) := by
    rw [show gap y z i - gap y z j = (z i - z j) - (y i - y j) by unfold gap; ring,
      coeff, secant, hz]
  unfold Stationary at hy
  simp_rw [term, Finset.sum_sub_distrib, hy]
  rw [Equiv.sum_comp p (fun j => F s (y (p i) - y j)), hy, sub_zero]

theorem quadratic {s : ℝ} (hs : 0 < s) (y z : Fin n → ℝ) (p : Equiv.Perm (Fin n))
    (lift : ∀ i, ∃ m : ℤ, z i = y (p i) + m * (2 * π * s)) (hy : Stationary s y) :
    0 = (1/2 : ℝ) * ∑ i, ∑ j, coeff s y z i j * (gap y z i - gap y z j)^2 := by
  let f := fun i j => gap y z i * (coeff s y z i j * (gap y z i - gap y z j))
  have hf : ∑ i, ∑ j, f i j = 0 := by
    unfold f
    simp_rw [← Finset.mul_sum, vector hs y z p lift hy, mul_zero, Finset.sum_const_zero]
  have he (i j) : coeff s y z i j * (gap y z i - gap y z j)^2 = f i j + f j i := by
    unfold f
    rw [symmetric s y z i j]
    ring
  simp_rw [he, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => f j i), hf, add_zero, mul_zero]

theorem directed (s : ℝ) (y z : Fin n → ℝ) (i j : Fin n) :
    coeff s y z i j * (gap y z i - gap y z j)^2 =
      ((z j - z i) - (y j - y i)) * (F s (z j - z i) - F s (y j - y i)) := by
  rw [symmetric s y z i j, coeff, ← secant]
  unfold gap
  ring


theorem rows {k : ℝ} {x : Fin n → ℝ} (hc : Variation.Critical k x) (i : Fin n) :
    ∑ j, Variation.force k (x i - x j) = 0 := by
  let v := fun j => if j = i then (1 : ℝ) else 0
  have h := hc v
  rw [(Variation.pathD k x v 0).deriv] at h
  have hn : 0 < n := i.pos
  unfold Variation.velocity at h
  replace h := (mul_eq_zero.mp h).resolve_left (by positivity)
  simp only [zero_mul, add_zero, mul_sub, Finset.sum_sub_distrib] at h
  rw [Finset.sum_comm (f := fun a b => Variation.force k (x a - x b) * v b)] at h
  simp only [← Finset.sum_mul] at h
  simp [v, mul_ite] at h
  have he : (∑ j, Variation.force k (x j - x i)) = -∑ j, Variation.force k (x i - x j) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => Variation.force_swap _ _ _
  linarith

theorem scale_force {s : ℝ} (hs : 0 < s) (t : ℝ) :
    F s (s*t) = (exp (-(s^2)) / s) * Variation.force (s^2) t := by
  rw [force_formula, K, Variation.force, mul_div_cancel_left₀ _ hs.ne',
    show -(s^2)*(1-cos t) = -(s^2) + s^2*cos t by ring, exp_add]
  field_simp
  ring

theorem scaled_stationary {s : ℝ} (hs : 0 < s) {x : Fin n → ℝ}
    (hc : Variation.Critical (s^2) x) : Stationary s (fun i => s*x i) := by
  intro i
  simp_rw [← mul_sub, scale_force hs, ← Finset.mul_sum, rows hc, mul_zero]

/-- One cyclic step, with the last lift advanced by one circumference. -/
def nextLift (s : ℝ) (y : Fin n → ℝ) (i : Fin n) :=
  y (finRotate n i) + if i.val + 1 = n then 2 * π * s else 0

theorem cyclic_identity {s : ℝ} (hs : 0 < s) (y : Fin n → ℝ) (hy : Stationary s y) :
    let z := nextLift s y
    (∀ i, ∑ j, coeff s y z i j * (gap y z i - gap y z j) = 0) ∧
    0 = (1/2 : ℝ) * ∑ i, ∑ j, coeff s y z i j * (gap y z i - gap y z j)^2 := by
  have lift (i : Fin n) : ∃ m : ℤ, nextLift s y i = y (finRotate n i) + m * (2 * π * s) := by
    by_cases h : i.val + 1 = n
    · exact ⟨1, by simp [nextLift, h]⟩
    · exact ⟨0, by simp [nextLift, h]⟩
  exact ⟨vector hs y _ _ lift hy, quadratic hs y _ _ lift hy⟩


theorem from_gradient {s : ℝ} (hs : 0 < s) (x : Fin n → ℝ)
    (hx : gradEnergy n (s^2) x = 0) :
    let y := fun i => s * x i
    let z := nextLift s y
    (∀ i, ∑ j, coeff s y z i j * (gap y z i - gap y z j) = 0) ∧
    0 = (1/2 : ℝ) * ∑ i, ∑ j, coeff s y z i j * (gap y z i - gap y z j)^2 :=
  cyclic_identity hs _ (scaled_stationary hs ((Variation.critical_iff_grad_zero _ _).mpr hx))

#print axioms force_formula
#print axioms force_period
#print axioms force_odd
#print axioms even_H
#print axioms secant
#print axioms symmetric
#print axioms vector
#print axioms quadratic
#print axioms directed
#print axioms rows
#print axioms scale_force
#print axioms scaled_stationary
#print axioms cyclic_identity
#print axioms from_gradient
end Minilab.Conjectures.VonMisesCircle.Cyclic
