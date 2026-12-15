import conjectures.bench_plain_1.g_bdcbaf0c_von_mises_four

/-! doc-uvx. Transfer local minimality and regularity through the actual circle quotient. -/
noncomputable section
open Real Filter Topology
namespace Minilab.Conjectures.VonMisesCircle.Variation
variable {n : ℕ}

def project (x : Fin n → ℝ) : Fin n → Angle := fun i => (x i : Angle)

def torusEnergy (k : ℝ) (z : Fin n → Angle) :=
  (1 / (n : ℝ)^2) * ∑ i, ∑ j, exp (k * Angle.cos (z i - z j))

def torusRegular (z : Fin n → Angle) :=
  ∃ (p : Equiv.Perm (Fin n)) (a : Angle), ∀ i,
    z (p i) = a + ((2 * π * (i.val : ℝ) / n : ℝ) : Angle)

theorem site_iff (x y : ℝ) : SameSite x y ↔ (x : Angle) = (y : Angle) := by
  rw [← sub_eq_zero, ← Angle.coe_sub, Angle.coe_eq_zero_iff]
  simp only [SameSite, zsmul_eq_mul]
  exact exists_congr fun m => by constructor <;> intro h <;> linarith

theorem project_regular (x : Fin n → ℝ) :
    torusRegular (project x) ↔ IsEquispacedRotation n x := by
  constructor
  · rintro ⟨p,a,h⟩
    have hs (i : Fin n) : SameSite (x (p i)) (a.toReal + 2*π*i.val/n) := by
      rw [site_iff, Angle.coe_add, Angle.coe_toReal]
      exact h i
    unfold SameSite at hs
    choose m hm using hs
    exact ⟨p,a.toReal,m,fun i => by rw [hm i]; ring⟩
  · rintro ⟨p,a,m,h⟩
    refine ⟨p,(a : Angle),fun i => ?_⟩
    rw [← Angle.coe_add]
    exact (site_iff _ _).mp ⟨m i, by rw [h i]; ring⟩

theorem pullback (k : ℝ) (x : Fin n → ℝ) : torusEnergy k (project x) = energy n k x := by
  simp only [torusEnergy, project, ← Angle.coe_sub, Angle.cos_coe, energy, vonMises]

theorem local_iff (k : ℝ) (x : Fin n → ℝ) :
    IsLocalMin (torusEnergy k) (project x) ↔ IsLocalMin (energy n k) x := by
  have ho : IsOpenMap (@project n) := by
    exact IsOpenMap.piMap (f := fun _ : Fin n => (fun a : ℝ => (a : Angle)))
      (fun _ => QuotientAddGroup.isOpenMap_coe)
      (Eventually.of_forall fun _ a => ⟨a.toReal, Angle.coe_toReal a⟩)
  have hc : Continuous (@project n) :=
    continuous_pi fun i => Angle.continuous_coe.comp (continuous_apply i)
  unfold IsLocalMin IsMinFilter
  rw [← ho.map_nhds_eq (hc.continuousAt (x := x)), eventually_map]
  simp only [pullback]

theorem part_a_torus_of_p2 {k : ℝ} (h : P2 n k) (z : Fin n → Angle)
    (hm : IsLocalMin (torusEnergy k) z) : torusRegular z := by
  let x := fun i => (z i).toReal
  have he : project x = z := funext fun i => Angle.coe_toReal _
  rw [← he] at hm ⊢
  exact (project_regular x).mpr (part_a_of_p2 h x ((local_iff k x).mp hm))

theorem part_a_four_torus {k : ℝ} (hk : 0 < k) (z : Fin 4 → Angle)
    (hm : IsLocalMin (torusEnergy k) z) : torusRegular z :=
  part_a_torus_of_p2 (p2_four hk) z hm

#print axioms site_iff
#print axioms project_regular
#print axioms pullback
#print axioms local_iff
#print axioms part_a_torus_of_p2
#print axioms part_a_four_torus
end Minilab.Conjectures.VonMisesCircle.Variation
