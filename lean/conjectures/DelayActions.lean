import conjectures.Crossed
import Mathlib.GroupTheory.Perm.Closure
import Mathlib.GroupTheory.Perm.Fin

/-! Feedback at delays 1 and n+1. A block has n ticks. -/
open Crossed
namespace DelayActions

abbrev Tape (n : ℕ) := Fin (n+1) → Bit
variable {n : ℕ}

def get (x : Tape n) (j : ℕ) : Bit := if h : j ≤ n then x ⟨j,by omega⟩ else 0

def step (a b : Bit) (x : Tape n) : Tape n := fun j =>
  if j.val < n then get x (j.val+1) else (a+get x n)*(b+get x 0)

/-- The oldest bit is position zero. Labels 0 through n have a unary string
in positions 1 through n. Label n+1 is the isolated oldest bit. -/
def label (n i : ℕ) : Tape n := fun j =>
  if j.val = 0 then (if i = n+1 then 1 else 0)
  else if j.val ≤ i ∧ i ≤ n then 1 else 0

lemma get_label (i j : ℕ) (le : j ≤ n) :
    get (label n i) j = if j = 0 then (if i = n+1 then 1 else 0)
      else if j ≤ i ∧ i ≤ n then 1 else 0 := by
  simp [get, le, label]

theorem distinct {i k : ℕ} (hi : i ≤ n+1) (hk : k ≤ n+1) (eq : label n i = label n k) :
    i = k := by
  have e (j : ℕ) (le : j ≤ n) := congrArg (fun x => get x j) eq
  by_cases a : i = n+1 ∨ k = n+1
  · have h := e 0 (by omega)
    simp only [get_label _ _ (Nat.zero_le n),ite_true] at h
    split_ifs at h <;> first | omega | contradiction
  by_contra ne
  have h := e (max i k) (by omega)
  simp only [get_label _ _ (show max i k ≤ n by omega)] at h
  split_ifs at h <;> first | omega | contradiction

/-- Only the second input at the last tick varies. -/
def run (b : Bit) (x : Tape n) : ℕ → Tape n
  | 0 => x
  | t+1 => if t = 0 then step 1 1 (run b x t)
    else step 0 (if t+1 = n then b else 0) (run b x t)

lemma transport (b : Bit) (x : Tape n) (a k j : ℕ) (h : j+k ≤ n) :
    get (run b x (a+k)) j = get (run b x a) (j+k) := by
  induction k generalizing j with
  | zero => simp
  | succ k ih =>
    have move (c d : Bit) (y : Tape n) : get (step c d y) j = get y (j+1) := by
      simp [get,step,show j ≤ n by omega,show j < n by omega]
    rw [← Nat.add_assoc,run]
    split <;> rw [move,ih (j+1) (by omega),show j+1+k = j+(k+1) by omega]

lemma front (b : Bit) (x : Tape n) (t : ℕ) (h : t ≤ n) :
    get (run b x t) 0 = get x t := by
  simpa only [zero_add,run] using transport b x 0 t 0 (by omega)

lemma emit (b : Bit) (x : Tape n) (t : ℕ) (h : t < n) :
    get (run b x (t+1)) n =
      if t = 0 then (1+get x n)*(1+get x 0)
      else get (run b x t) n * ((if t+1 = n then b else 0) + get x t) := by
  have back (c d : Bit) (y : Tape n) :
      get (step c d y) n = (c+get y n)*(d+get y 0) := by simp [get,step]
  rw [run]
  split
  · subst t; rw [back,run]
  · rw [back,zero_add,front _ _ _ (by omega)]

lemma pulse (b : Bit) (i t : ℕ) (hi : i ≤ n+1) (ht : t+1 < n) :
    get (run b (label n i) (t+1)) n = if t ≤ i ∧ i < n then 1 else 0 := by
  induction t with
  | zero =>
    rw [emit _ _ _ (by omega),ite_eq_left rfl, get_label _ _ le_rfl,
      get_label _ _ (by omega)]
    split_ifs <;> first | contradiction | omega | decide
  | succ t ih =>
    rw [emit _ _ _ (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
      ih (by omega),get_label _ _ (by omega)]
    split_ifs <;> first | contradiction | omega | decide

def cycle (n i : ℕ) := if i = n+1 then 0 else i+1

def swap (n k : ℕ) := if k = n-1 then n else if k = n then n-1 else k

def target (n i : ℕ) (b : Bit) :=
  if b = 0 then cycle n i else swap n (cycle n i)


lemma final (hn : 2 ≤ n) (i : ℕ) (hi : i ≤ n+1) (b : Bit) :
    get (run b (label n i) n) n = get (label n (target n i b)) n := by
  have e := emit b (label n i) (n-1) (by omega)
  rw [show n-1+1 = n by omega,ite_eq_right (by omega),ite_eq_left rfl,
    get_label _ _ (by omega),ite_eq_right (by omega)] at e
  have p := pulse b i (n-2) hi (by omega)
  rw [show n-2+1=n-1 by omega] at p
  rw [e,p,get_label _ _ le_rfl,ite_eq_right (show n ≠ 0 by omega)]
  have bits : b = 0 ∨ b = 1 := (by decide : ∀ c : Bit, c = 0 ∨ c = 1) b
  rcases bits with rfl|rfl <;> simp only [target,cycle,swap,ite_true,one_ne_zero,ite_false] <;>
    split_ifs <;> first | omega | decide

theorem action (hn : 2 ≤ n) (i : ℕ) (hi : i ≤ n+1) (b : Bit) :
    run b (label n i) n = label n (target n i b) := by
  funext j
  have eq : get (run b (label n i) n) j.val = get (label n (target n i b)) j.val := by
    have hj : j.val ≤ n := by omega
    by_cases top : j.val = n
    · rw [top,final hn i hi b]
    by_cases bot : j.val = 0
    · rw [bot,front _ _ _ le_rfl,get_label _ _ le_rfl,get_label _ _ (by omega)]
      unfold target cycle swap
      split_ifs <;> first | contradiction | omega | decide
    have e := transport b (label n i) j.val (n-j.val) j.val (by omega)
    rw [show j.val+(n-j.val)=n by omega] at e
    have p := pulse b i (j.val-1) hi (by omega)
    rw [show j.val-1+1=j.val by omega] at p
    rw [e,p,get_label _ _ hj,ite_eq_right bot]
    unfold target cycle swap
    split_ifs <;> first | omega | decide
  simpa [get,show j.val ≤ n by omega] using eq


open Equiv.Perm
abbrev Point (n : ℕ) := Fin (n+2)
abbrev rot (n : ℕ) := finRotate (n+2)
def pivot (n : ℕ) : Point n := ⟨n-1,by omega⟩
def trans (n : ℕ) := Equiv.swap (pivot n) (rot n (pivot n))

lemma rot_val (i : Point n) : (rot n i).val = cycle n i.val := by
  rw [rot,coe_finRotate]
  simp [cycle,Fin.ext_iff]

lemma trans_val (hn : 2 ≤ n) (i : Point n) : (trans n i).val = swap n i.val := by
  have h : (rot n (pivot n)).val = n := by
    rw [rot_val,cycle,ite_eq_right (show (pivot n).val ≠ n+1 by unfold pivot; simp)]
    change n-1+1 = n
    omega
  unfold trans
  rw [Equiv.swap_apply_def]
  split_ifs with a b
  · rw [h,swap,ite_eq_left (by rw [a]; rfl)]
  · rw [swap,ite_eq_right (by exact fun e => a (Fin.ext e)),
      ite_eq_left (by rw [b,h])]
    rfl
  · have ne : i.val ≠ n := fun e => b (Fin.ext (e.trans h.symm))
    rw [swap,ite_eq_right (by exact fun e => a (Fin.ext e)),ite_eq_right ne]

def program (x : Tape n) (w : List Bit) : Tape n :=
  w.foldl (fun y b => run b y n) x

def realizes (σ : Equiv.Perm (Point n)) : Prop :=
  ∃ w : List Bit, ∀ i : Point n, program (label n i.val) w = label n (σ i).val

lemma unit : realizes (1 : Equiv.Perm (Point n)) := ⟨[],fun _ => rfl⟩

lemma compose {σ τ : Equiv.Perm (Point n)} (u : realizes σ) (v : realizes τ) :
    realizes (σ * τ) := by
  obtain ⟨x,hx⟩ := u
  obtain ⟨y,hy⟩ := v
  refine ⟨y++x,fun i => ?_⟩
  unfold program at *
  rw [List.foldl_append,hy,hx]
  rfl

lemma inverse {σ : Equiv.Perm (Point n)} (u : realizes σ) : realizes σ⁻¹ := by
  have pow (k : ℕ) : realizes (σ^k) := by
    induction k with
    | zero => rw [pow_zero]; exact unit
    | succ k ih => rw [pow_succ]; exact compose ih u
  have hp := pow_orderOf_eq_one σ
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (orderOf_pos σ).ne'
  rw [hk,pow_succ] at hp
  rw [← eq_inv_of_mul_eq_one_left hp]
  exact pow k

/-- Each permutation is implemented by a forward word, without an inverse oracle. -/
theorem universal (hn : 2 ≤ n) (σ : Equiv.Perm (Point n)) : realizes σ := by
  have r : realizes (rot n) := by
    refine ⟨[0],fun i => ?_⟩
    change run 0 (label n i.val) n = _
    rw [action hn _ (by omega),rot_val,target,ite_eq_left rfl]
  have sr : realizes (trans n * rot n) := by
    refine ⟨[1],fun i => ?_⟩
    change run 1 (label n i.val) n = label n (trans n (rot n i)).val
    rw [action hn _ (by omega),trans_val hn,rot_val,target,ite_eq_right one_ne_zero]
  have s : realizes (trans n) := by
    simpa only [mul_inv_cancel_right] using compose sr (inverse r)
  have mem : σ ∈ Subgroup.closure ({rot n,trans n} : Set (Equiv.Perm (Point n))) := by
    rw [trans,rot,closure_cycle_adjacent_swap isCycle_finRotate support_finRotate]
    trivial
  induction mem using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with h|h
    · rw [h]; exact r
    · change x = trans n at h
      rw [h]; exact s
  | one => exact unit
  | mul _ _ _ _ u v => exact compose u v
  | inv _ _ u => exact inverse u


theorem controlled (hn : 2 ≤ n) (i : Point n) (b : Bit) :
    program (label n i.val) (List.replicate (n+1) 0 ++ [b]) =
      label n (if b = 0 then i.val else (trans n i).val) := by
  have many (k : ℕ) : program (label n i.val) (List.replicate k 0) =
      label n ((rot n ^ k) i).val := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ',program,List.foldl_append]
      unfold program at ih
      rw [ih,pow_succ',mul_apply,rot_val]
      change run 0 (label n _) n = _
      rw [action hn _ (by omega),target,ite_eq_left rfl]
  have order : orderOf (rot n) = n+2 := by
    rw [rot,isCycle_finRotate.orderOf,support_finRotate,Finset.card_univ,Fintype.card_fin]
  have turn := pow_orderOf_eq_one (rot n)
  rw [order,pow_succ'] at turn
  have e : cycle n ((rot n ^ (n+1)) i).val = i.val := by
    rw [← rot_val,← mul_apply,turn]; rfl
  rw [program,List.foldl_append]
  unfold program at many
  rw [many]
  change run b (label n _) n = _
  rw [action hn _ (by omega),target,e,trans_val hn]

#print axioms distinct
#print axioms action
#print axioms universal
#print axioms controlled
end DelayActions
