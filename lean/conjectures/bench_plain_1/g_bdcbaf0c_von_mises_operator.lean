import conjectures.bench_plain_1.g_bdcbaf0c_von_mises_foundations
import conjectures.bench_plain_1.g_bdcbaf0c_von_mises_part_b

/-! doc-uvx and doc-7jg. The real coordinate operator of the actual second derivative. -/
noncomputable section
open Real
namespace Minilab.Conjectures.VonMisesCircle.Spectral
open Variation
variable {n : ℕ}

def H (k : ℝ) (x v : Fin n → ℝ) (i : Fin n) :=
  fderiv ℝ (fderiv ℝ (energy n k)) x v (Pi.single i 1)

theorem pairing (k : ℝ) (x v w : Fin n → ℝ) :
    (∑ i, w i * H k x v i) = fderiv ℝ (fderiv ℝ (energy n k)) x v w := by
  let B := fderiv ℝ (fderiv ℝ (energy n k)) x v
  have hw : (∑ i, w i • (Pi.single i (1 : ℝ) : Fin n → ℝ)) = w := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  calc
    _ = B (∑ i, w i • (Pi.single i (1 : ℝ) : Fin n → ℝ)) := by
      simp only [map_sum, map_smul, smul_eq_mul, H, B]
    _ = _ := by rw [hw]

theorem symmetric (k : ℝ) (x v w : Fin n → ℝ) :
    (∑ i, w i * H k x v i) = ∑ i, v i * H k x w i := by
  rw [pairing, pairing]
  have h : ContDiff ℝ 2 (energy n k) := by unfold energy vonMises; fun_prop
  exact h.contDiffAt.isSymmSndFDerivAt (by simp) v w

theorem mixed (k : ℝ) (x v w : Fin n → ℝ) :
    fderiv ℝ (fderiv ℝ (energy n k)) x v w =
      (1 / (n : ℝ)^2) * ∑ i, ∑ j, curvature k (x i - x j) * (v i - v j) * (w i - w j) := by
  let B := fderiv ℝ (fderiv ℝ (energy n k)) x
  have eq (u : Fin n → ℝ) : B u u =
      (1 / (n : ℝ)^2) * ∑ i, ∑ j, curvature k (x i - x j) * (u i - u j)^2 :=
    (hessian k x u).symm.trans (variation k x u)
  have hs : B w v = B v w := by
    unfold B
    rw [← pairing, ← pairing, symmetric]
  have e : B (v+w) (v+w) - B v v - B w w = 2 * B v w := by
    simp only [map_add, add_apply, hs]
    ring
  rw [eq, eq, eq, ← mul_sub, ← mul_sub, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib] at e
  apply mul_left_cancel₀ (show (2:ℝ) ≠ 0 by norm_num)
  rw [← e, mul_left_comm]
  apply congrArg (fun a : ℝ => 1 / (n:ℝ)^2 * a)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.add_apply]
  ring

theorem action (k : ℝ) (x v : Fin n → ℝ) (i : Fin n) :
    H k x v i = 2 / (n : ℝ)^2 * ∑ j, curvature k (x i - x j) * (v i - v j) := by
  let f := fun a b => curvature k (x a - x b) * (v a - v b)
  have he (j) : f j i = -f i j := by unfold f; rw [curvature_swap k (x j) (x i)]; ring
  have e : (∑ a, ∑ b, f a b * ((Pi.single i (1:ℝ) : Fin n → ℝ) a - (Pi.single i (1:ℝ) : Fin n → ℝ) b)) =
      2 * ∑ j, f i j := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [Finset.sum_comm (f := fun a b => f a b * (Pi.single i (1:ℝ) : Fin n → ℝ) b)]
    simp only [← Finset.sum_mul]
    simp [Pi.single_apply, mul_ite]
    simp_rw [he, Finset.sum_neg_distrib]
    ring
  unfold H
  rw [mixed, e]
  unfold f
  ring

theorem diagonal_split (k : ℝ) (x v : Fin n → ℝ) (i : Fin n) :
    H k x v i = 2 / (n : ℝ)^2 *
      (deriv (deriv (potential k x)) (x i) * v i - ∑ j, curvature k (x i-x j) * v j) := by
  rw [action, potentialD2]
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  ring

theorem rotation (k : ℝ) (x : Fin n → ℝ) (c : ℝ) : H k x (fun _ => c) = 0 := by
  funext i
  simp [action]

def angle (i : Fin n) : ℝ := 2 * π * i.val / n

def Regular (x : Fin n → ℝ) (p : Equiv.Perm (Fin n)) :=
  ∃ (c : ℝ) (m : Fin n → ℤ), ∀ i, x (p i) = c + angle i + 2*π*m i

theorem regular_iff (x : Fin n → ℝ) : IsEquispacedRotation n x ↔ ∃ p, Regular x p := Iff.rfl

variable [NeZero n]

theorem wrap (i j : Fin n) :
    ∃ m : ℤ, angle (i-j) = angle i - angle j + m * (2*π) := by
  have h := Fin.val_add_eq_ite (i-j) j
  rw [sub_add_cancel] at h
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  split at h
  · have eq : ((i-j).val : ℝ) + j.val = i.val + (n : ℝ) := by
      exact_mod_cast (show (i-j).val + j.val = i.val+n by omega)
    refine ⟨1, ?_⟩
    unfold angle
    push_cast
    field_simp
    linarith [congrArg (fun u : ℝ => π * u) eq]
  · have eq : (i.val : ℝ) = (↑(i-j).val : ℝ) + j.val := by exact_mod_cast h
    refine ⟨0, ?_⟩
    unfold angle
    rw [eq]
    push_cast
    ring

set_option maxHeartbeats 700000 in
theorem circulant {x : Fin n → ℝ} {p : Equiv.Perm (Fin n)} (hx : Regular x p)
    (k : ℝ) (v : Fin n → ℝ) (i : Fin n) :
    H k x v (p i) = 2 / (n : ℝ)^2 * ∑ j, curvature k (angle j) * (v (p i) - v (p (i-j))) := by
  obtain ⟨c,m,he⟩ := hx
  rw [action, ← Equiv.sum_comp ((Equiv.subLeft i).trans p) (fun j => curvature k (x (p i) - x j) * (v (p i) - v j))]
  apply congrArg (fun a : ℝ => 2 / (n:ℝ)^2 * a)
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Equiv.trans_apply, Equiv.subLeft_apply]
  apply congrArg (fun a : ℝ => a * (v (p i) - v (p (i-j))))
  obtain ⟨a,ha⟩ := wrap i j
  have eq : x (p i) - x (p (i-j)) =
      angle j + (↑(m i - m (i-j) - a : ℤ) : ℝ) * (2*π) := by
    rw [he, he, ha]
    push_cast
    ring
  rw [eq, curvature, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]
  rfl

#print axioms pairing
#print axioms symmetric
#print axioms mixed
#print axioms action
#print axioms diagonal_split
#print axioms rotation
#print axioms regular_iff
#print axioms wrap
#print axioms circulant
end Minilab.Conjectures.VonMisesCircle.Spectral
