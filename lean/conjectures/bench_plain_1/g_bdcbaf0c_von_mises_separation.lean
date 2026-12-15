import conjectures.bench_plain_1.g_bdcbaf0c_von_mises_four
import conjectures.bench_plain_1.g_bdcbaf0c_von_mises_operator

/-! doc-7jg Theorem 2. Compare the row at a maximum displacement to the regular row. -/
noncomputable section
open Real Set
namespace Minilab.Conjectures.VonMisesCircle.Separation
open Variation Spectral
variable {n : ℕ}

def arc (y : Fin n → ℝ) (i j : Fin n) :=
  y j - y i + if j < i then 2*π else 0

def step (n : ℕ) : ℝ := 2*π/n

private theorem cycle (k x : ℝ) (m : ℤ) :
    repulsion k (x + m * (2*π)) = repulsion k x := by
  rw [repulsion_eq, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi, repulsion_eq]

private theorem oddR (k x : ℝ) : repulsion k (-x) = -repulsion k x := by
  rw [repulsion_eq, repulsion_eq, cos_neg, sin_neg]
  ring

private theorem on_arc (k : ℝ) (y : Fin n → ℝ) (i j : Fin n) :
    repulsion k (arc y i j) = repulsion k (y j-y i) := by
  unfold arc
  split
  · simpa using cycle k (y j-y i) 1
  · rw [add_zero]

private theorem reverse_arc (y : Fin n → ℝ) {i j : Fin n} (h : i ≠ j) :
    arc y i j + arc y j i = 2*π := by
  unfold arc
  rcases lt_or_gt_of_ne h with e | e
  · rw [ite_eq_right e.not_gt, ite_eq_left e]; ring
  · rw [ite_eq_left e, ite_eq_right e.not_gt]; ring

theorem regular_row [NeZero n] (k : ℝ) (i : Fin n) :
    (∑ j : Fin n, repulsion k (angle j - angle i)) = 0 := by
  have e (a b : Fin n) : repulsion k (angle (a-b)) = repulsion k (angle a-angle b) := by
    obtain ⟨m,h⟩ := wrap a b
    rw [h, cycle]
  have h (j : Fin n) : repulsion k (angle (-j)) = -repulsion k (angle j) := by
    simpa [show angle (0:Fin n) = 0 by simp [angle], oddR] using e 0 j
  have he := Equiv.sum_comp (Equiv.neg (Fin n)) (fun j => repulsion k (angle j))
  change (∑ j : Fin n, repulsion k (angle (-j))) = _ at he
  simp_rw [h, Finset.sum_neg_distrib] at he
  simp_rw [← e]
  have eq : (∑ j : Fin n, repulsion k (angle (j-i))) = ∑ j : Fin n, repulsion k (angle j) :=
    Equiv.sum_comp (Equiv.subRight i) (fun j => repulsion k (angle j))
  rw [eq]
  linarith

theorem decreasing {k t : ℝ} (ht : t ≤ π)
    (ha : StrictAntiOn (repulsion k) (Icc t π)) :
    StrictAntiOn (repulsion k) (Icc t (2*π-t)) := by
  have e (z : ℝ) : repulsion k (2*π-z) = -repulsion k z := by
    rw [repulsion_eq, repulsion_eq, cos_two_pi_sub, sin_two_pi_sub]; ring
  intro x hx y hy h
  rcases le_or_gt y π with h1 | h1
  · exact ha ⟨hx.1, by linarith⟩ ⟨hy.1,h1⟩ h
  rcases le_or_gt π x with h2 | h2
  · have g := ha (show 2*π-y ∈ Icc t π from ⟨by linarith [hy.2], by linarith⟩)
      (show 2*π-x ∈ Icc t π from ⟨by linarith [hx.2], by linarith⟩) (by linarith)
    rw [e,e] at g
    linarith
  · have g := ha (show 2*π-y ∈ Icc t π from ⟨by linarith [hy.2], by linarith⟩)
      (show π ∈ Icc t π from ⟨ht,le_rfl⟩) (by linarith)
    rw [e] at g
    linarith [ha (show x ∈ Icc t π from ⟨hx.1,h2.le⟩) ⟨ht,le_rfl⟩ h2,
      show repulsion k π = 0 by simp [repulsion_eq]]

private theorem angle_lower [NeZero n] {i j : Fin n} (h : i ≠ j) :
    step n ≤ arc angle i j := by
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  unfold step arc angle
  split
  · have he : (i.val:ℝ) + 1 ≤ j.val + (n:ℝ) := by
      exact_mod_cast (show i.val + 1 ≤ j.val + n by omega)
    field_simp
    linarith [mul_le_mul_of_nonneg_left he pi_pos.le]
  · have he : (i.val:ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val by omega)
    field_simp
    linarith [mul_le_mul_of_nonneg_left he pi_pos.le]

private theorem packing {y : Fin (n+1) → ℝ}
    (hs : ∀ i j, i ≠ j → step (n+1) ≤ arc y i j) :
    ∃ c, ∀ i, y i = c + angle i := by
  let d := fun i => y i - angle i
  have hm : Monotone d := by
    apply Fin.monotone_iff_le_succ.mpr
    intro i
    have h := hs _ _ (Fin.castSucc_lt_succ (i := i)).ne
    rw [arc, ite_eq_right Fin.castSucc_lt_succ.not_gt] at h
    unfold d angle
    unfold step at h
    simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one, mul_add, mul_one, add_div]
    push_cast at h ⊢
    linarith
  have he : d (Fin.last n) ≤ d 0 := by
    by_cases hn : Fin.last n = 0
    · rw [hn]
    have h := hs _ _ hn
    rw [arc, ite_eq_left (Fin.pos_of_ne_zero hn)] at h
    have he : angle (Fin.last n) + step (n+1) = 2*π := by
      unfold angle step
      push_cast
      field_simp
    unfold d
    rw [show angle (0 : Fin (n+1)) = 0 by simp [angle]]
    linarith
  refine ⟨d 0, fun i => ?_⟩
  have e := le_antisymm ((hm (Fin.le_last i)).trans he) (hm (Fin.zero_le i))
  exact sub_eq_iff_eq_add.mp e

theorem rigidity [NeZero n] {k t : ℝ} (ht : t ≤ π)
    (ha : StrictAntiOn (repulsion k) (Icc t π)) (y : Fin n → ℝ)
    (hb : ∀ i, ∑ j, repulsion k (y j-y i) = 0)
    (hs : ∀ i j, i ≠ j → min t (step n) ≤ arc y i j) :
    ∃ c, ∀ i, y i = c + angle i := by
  rcases le_total (step n) t with h | h
  · simp only [min_eq_right h] at hs
    cases n with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ m => exact packing hs
  simp only [min_eq_left h] at hs
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun i => y i - angle i)
    Finset.univ_nonempty
  have le (j) : arc y i j ≤ arc angle i j := by
    unfold arc
    linarith [hi j (Finset.mem_univ _)]
  have mem (j) (hne : i ≠ j) :
      arc y i j ∈ Icc t (2*π-t) ∧ arc angle i j ∈ Icc t (2*π-t) := by
    have a := angle_lower hne.symm
    have b := hs i j hne
    have c := reverse_arc angle hne
    have d := le j
    exact ⟨⟨b, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have cmp (j : Fin n) (_ : j ∈ Finset.univ) :
      repulsion k (arc angle i j) ≤ repulsion k (arc y i j) := by
    by_cases e : i = j
    · subst j; simp [arc]
    exact (decreasing ht ha).antitoneOn (mem j e).1 (mem j e).2 (le j)
  have eq := (Finset.sum_eq_sum_iff_of_le cmp).mp (by
    simp_rw [on_arc, regular_row, hb])
  refine ⟨y i-angle i, fun j => ?_⟩
  by_cases e : i = j
  · subst j; ring
  have ar := (decreasing ht ha).injOn (mem j e).2 (mem j e).1 (eq j (Finset.mem_univ _))
  unfold arc at ar
  linarith

#print axioms regular_row
#print axioms decreasing
#print axioms rigidity

private theorem arc_pos {y : Fin n → ℝ} (hy : StrictMono y)
    (hr : ∀ i, y i ∈ Ico 0 (2*π)) {i j} (h : i ≠ j) : 0 < arc y i j := by
  unfold arc
  split
  · linarith [(hr j).1, (hr i).2]
  · rename_i e
    linarith [hy (lt_of_le_of_ne (le_of_not_gt e) h)]

private theorem coord (y : Fin n → ℝ) (i j : Fin n) :
    ∃ m : ℤ, arc y i j = y j-y i + m * (2*π) := by
  unfold arc
  split
  · exact ⟨1, by simp⟩
  · exact ⟨0, by simp⟩

private theorem separated {y : Fin n → ℝ} {s : ℝ}
    (hs : ∀ i j, i ≠ j → s ≤ arc y i j) (a : Fin n) {i j} (h : i ≠ j) :
    s ≤ arc y a i - arc y a j ∨ s ≤ arc y a j - arc y a i := by
  have h1 := hs i j h
  have h2 := hs j i h.symm
  unfold arc at *
  rcases lt_or_gt_of_ne h with hij | hij
  · rw [ite_eq_right hij.not_gt] at h1
    rw [ite_eq_left hij] at h2
    split_ifs <;> first | omega | left; linarith | right; linarith
  · rw [ite_eq_left hij] at h1
    rw [ite_eq_right hij.not_gt] at h2
    split_ifs <;> first | omega | left; linarith | right; linarith

/-- A concrete collection of n−2 disjoint-interior windows and the exact force sum. -/
def Packed (k s : ℝ) (S : Finset (Fin n)) (q : Fin n → ℝ) :=
  S.card = n-2 ∧
    (∀ j ∈ S, 2*s ≤ q j ∧ q j ≤ 2*π-s) ∧
    (∀ i ∈ S, ∀ j ∈ S, i ≠ j → q i ≤ q j-s ∨ q j ≤ q i-s) ∧
    2 * repulsion k s = ∑ j ∈ S, (repulsion k (q j-s) - repulsion k (q j))

def Windows (n : ℕ) (k s : ℝ) :=
  ∃ (S : Finset (Fin n)) (q : Fin n → ℝ), Packed k s S q

private theorem windows_of_pair {k s : ℝ} {y : Fin n → ℝ}
    (hb : ∀ i, ∑ j, repulsion k (y j-y i) = 0)
    (hs : ∀ i j, i ≠ j → s ≤ arc y i j) (a b : Fin n) (hab : a ≠ b)
    (he : arc y a b = s) (hp : 0 < s) :
    Packed k s ({a,b} : Finset (Fin n))ᶜ (arc y a) := by
  let q := arc y a
  change Packed k s ({a,b} : Finset (Fin n))ᶜ q
  have qa : q a = 0 := by simp [q,arc]
  have qb : q b = s := he
  have row (i) : ∑ j, repulsion k (q j - q i) = 0 := by
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (hb i)
    obtain ⟨m,hm⟩ := coord y a j
    obtain ⟨l,hl⟩ := coord y a i
    rw [show q j - q i = y j - y i + (↑(m-l : ℤ) : ℝ)*(2*π) by
      unfold q; push_cast; linarith, cycle]
  refine ⟨by rw [Finset.card_compl]; simp [hab], ?_, ?_, ?_⟩
  · intro j hj
    simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    unfold q
    have hl := hs a j (Ne.symm hj.1)
    have hu := hs j a hj.1
    rcases separated hs a hj.2 with h | h <;>
      constructor <;> linarith [reverse_arc y hj.1]
  · intro i _ j _ h
    unfold q
    rcases separated hs a h with h | h
    · right; linarith
    · left; linarith
  · have ra := row a
    have rb := row b
    rw [← Finset.sum_add_sum_compl {a,b}, Finset.sum_pair hab, qa, qb] at ra rb
    have hz : repulsion k 0 = 0 := by simp [repulsion_eq]
    simp only [sub_self, sub_zero, zero_sub, oddR, hz] at ra rb
    rw [Finset.sum_sub_distrib]
    linarith

theorem minimum_windows (hn : 2 ≤ n) {k : ℝ} (hk : 0 < k) {x : Fin n → ℝ}
    (hc : Critical k x) (hd : ∀ i j, i ≠ j → ¬ SameSite (x i) (x j))
    (hi : ¬IsEquispacedRotation n x) :
    ∃ t ∈ Ioo 0 (π/2), k * sin t ^ 2 = cos t ∧
      ∃ (p : Equiv.Perm (Fin n)) (y : Fin n → ℝ) (m : Fin n → ℤ),
        StrictMono y ∧ (∀ i, y i ∈ Ico 0 (2*π)) ∧ (∀ i, x (p i) = y i + m i * (2*π)) ∧
        ∃ a b, a ≠ b ∧ 0 < arc y a b ∧ arc y a b < min t (step n) ∧
          (∀ i j, i ≠ j → arc y a b ≤ arc y i j) ∧
          Packed k (arc y a b) ({a,b} : Finset (Fin n))ᶜ (arc y a) := by
  let _ : NeZero n := ⟨by omega⟩
  obtain ⟨p,y,m,hy,hr,he⟩ := ordered_lifts x hd
  obtain ⟨t,ht,heq,_,ha⟩ := inflection hk
  have hb (i) : ∑ j, repulsion k (y j-y i) = 0 := by
    have e (j) : repulsion k (y j-y i) = -repulsion k (y i-y j) := by
      rw [← neg_sub, oddR]
    simp_rw [e, Finset.sum_neg_distrib, lifted_balance hc p m he, neg_zero]
  let S := Finset.univ.filter (fun ij : Fin n × Fin n => ij.1 ≠ ij.2)
  have hS : S.Nonempty := by
    refine ⟨(⟨0, by omega⟩,⟨1,by omega⟩), ?_⟩
    simp [S, Fin.ext_iff]
  obtain ⟨⟨a,b⟩,hab,hm⟩ := Finset.exists_min_image S (fun ij => arc y ij.1 ij.2) hS
  have hne : a ≠ b := (Finset.mem_filter.mp hab).2
  have low (i j) (h : i ≠ j) : arc y a b ≤ arc y i j :=
    hm (i,j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  have hp := arc_pos hy hr hne
  refine ⟨t,ht,heq,p,y,m,hy,hr,he,a,b,hne,hp,?_,low,windows_of_pair hb low a b hne rfl hp⟩
  by_contra! h
  obtain ⟨c,hc'⟩ := rigidity (by linarith [ht.1,ht.2] : t ≤ π) ha y hb
    (fun i j hij => h.trans (low i j hij))
  apply hi
  refine ⟨p,c,m,fun i => ?_⟩
  rw [he, hc', angle]
  ring

theorem short_windows (hn : 2 ≤ n) {k : ℝ} (hk : 0 < k) {x : Fin n → ℝ}
    (hc : Critical k x) (hd : ∀ i j, i ≠ j → ¬ SameSite (x i) (x j))
    (hi : ¬IsEquispacedRotation n x) :
    ∃ t ∈ Ioo 0 (π/2), k * sin t ^ 2 = cos t ∧
      ∃ s, 0 < s ∧ s < min t (step n) ∧ Windows n k s := by
  obtain ⟨t,ht,e,_,y,_,_,_,_,a,b,_,hp,hl,_,hw⟩ := minimum_windows hn hk hc hd hi
  exact ⟨t,ht,e,arc y a b,hp,hl,_,_,hw⟩

#print axioms minimum_windows
#print axioms short_windows
end Minilab.Conjectures.VonMisesCircle.Separation
