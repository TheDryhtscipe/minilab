import conjectures.DelayActions

/-! Pure delays 1 and 4. Independent periodic instructions, each with its own clock.
The compilation of QBF to these instructions and its time cost are outside this file. -/
open Crossed DelayActions
namespace ClockedFive
abbrev Five := Point 3
abbrev H := Tape 3

/-- Chronological NOR identity from the S5 leaf-language construction
(Vollmer, arXiv:cs/9809115, Theorem 3.2, padded by one identity). All constants are zero-based. -/
def table (a b c d e : Five) (i : Five) : Five :=
  match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | _ => e

def truth (b : Bool) : Five → Five :=
  if b then table 1 2 3 4 0 else id

def norWord (x y : Five → Five) : List (Five → Five) :=
  [id,table 0 2 1 4 3,x,x,x,x,table 1 3 4 2 0,y,y,y,y,
    table 0 3 1 2 4,x,table 0 1 3 4 2,y,table 4 0 2 3 1]

theorem nor_gate : ∀ a b : Bool, ∀ i : Five,
    (norWord (truth a) (truth b)).foldl (fun j f => f j) i = truth (!(a || b)) i := by
  decide

/-- Equal-depth children allow a fixed radix of 16 in a padded word. -/
inductive Tree : ℕ → Type
  | leaf (a : Bool) : Tree 0
  | gate {k : ℕ} (x y : Tree k) : Tree (k+1)

def eval : {k : ℕ} → Tree k → Bool
  | _, .leaf a => a
  | _, .gate x y => !(eval x || eval y)

abbrev Word := List (Five → Five)
def applyWord (w : Word) (i : Five) := w.foldl (fun j f => f j) i
def pad (k : ℕ) (f : Five → Five) : Word := f :: List.replicate (16^k - 1) id

def compile : {k : ℕ} → Tree k → Word
  | _, .leaf a => [truth a]
  | _, @Tree.gate k x y =>
    let a := compile x
    let b := compile y
    [pad k id,pad k (table 0 2 1 4 3),a,a,a,a,pad k (table 1 3 4 2 0),
      b,b,b,b,pad k (table 0 3 1 2 4),a,pad k (table 0 1 3 4 2),b,
      pad k (table 4 0 2 3 1)].flatten

lemma pad_value (k : ℕ) (f : Five → Five) (i : Five) : applyWord (pad k f) i = f i := by
  have e (n : ℕ) : applyWord (List.replicate n id) (f i) = f i := by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ]; exact ih
  exact e _

lemma pad_len (k : ℕ) (f : Five → Five) : (pad k f).length = 16^k := by
  have h : 0 < 16^k := Nat.pow_pos (by decide)
  simp only [pad,List.length_cons,List.length_replicate]
  omega

lemma join (u v : Word) (i : Five) : applyWord (u++v) i = applyWord v (applyWord u i) :=
  List.foldl_append

theorem tree_word {k : ℕ} (t : Tree k) :
    (compile t).length = 16^k ∧ ∀ i, applyWord (compile t) i = truth (eval t) i := by
  induction t with
  | leaf a => exact ⟨rfl,fun _ => rfl⟩
  | @gate k x y ix iy =>
    constructor
    · simp only [compile,List.flatten_cons,List.flatten_nil,List.length_append,
        List.length_nil,pad_len,ix.1,iy.1]
      ring
    · intro i
      simp only [compile,List.flatten_cons,List.flatten_nil,List.append_nil,
        join,pad_value,ix.2,iy.2,eval]
      exact nor_gate (eval x) (eval y) i

section Clocks
variable {m : ℕ} (p : Fin m → ℕ) (mask : ∀ j, ZMod (p j) → Bit)

/-- A single variable bit on the last tick of each three-tick block. -/
def sound (r : ℕ) (v : Bit) : Pair :=
  if r = 0 then (1,1) else if r = 2 then (0,v) else (0,0)

def len (j : Fin m) := 3*m*p j
abbrev Bank5 := ∀ j, ZMod (len p j) → Pair

def init : Bank5 p := fun j z =>
  let t := z.val
  if t % (3*m) / 3 = j.val then sound (t%3) (mask j (t/(3*m) : ℕ)) else 0

def rotate5 : Bank5 p →ₗ[Bit] Bank5 p where
  toFun x j z := x j (z+1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def sense5 : Bank5 p →ₗ[Bit] Pair where
  toFun x := ∑ j, x j 0
  map_add' _ _ := Finset.sum_add_distrib
  map_smul' _ _ := by simp [Finset.smul_sum]

def stream (t : ℕ) := sense5 p ((rotate5 p)^[t] (init p mask))

lemma turning5 (x : Bank5 p) (t : ℕ) (j) (z : ZMod (len p j)) :
    ((rotate5 p)^[t] x) j z = x j (z+t) := by
  induction t generalizing z with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    change ((rotate5 p)^[t] x) j (z+1) = _
    rw [ih, Nat.cast_succ, add_assoc, add_comm (1 : ZMod _)]

variable [∀ j, NeZero (p j)]

lemma symbol (k : ℕ) (j : Fin m) (r : ℕ) (hr : r < 3) :
    stream p mask (3*(m*k+j.val)+r) = sound r (mask j k) := by
  let t := 3*(m*k+j.val)+r
  have pos : 0 < 3*m := by have := j.isLt; omega
  have : ∀ i, NeZero (len p i) := fun i =>
    ⟨ne_of_gt (Nat.mul_pos pos (NeZero.pos (p i)))⟩
  have tm : t % (3*m) = 3*j.val+r := by
    unfold t
    rw [mul_add,← mul_assoc,add_assoc,Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega)]
  have td : t / (3*m) = k := by
    unfold t
    rw [mul_add,← mul_assoc,add_assoc,Nat.mul_add_div pos,Nat.div_eq_of_lt (by omega),add_zero]
  have tr (i : Fin m) : t % (3*m*p i) % 3 = r := by
    rw [mul_assoc,Nat.mod_mul_right_mod]
    exact (Nat.mul_add_mod 3 _ r).trans (Nat.mod_eq_of_lt hr)
  change (∑ i, ((rotate5 p)^[t] (init p mask)) i 0) = _
  simp only [turning5,zero_add,init,ZMod.val_natCast]
  have slot (i : Fin m) : t % (len p i) % (3*m) / 3 = j.val := by
    rw [len,Nat.mod_mul_right_mod,tm,Nat.mul_add_div (by decide),Nat.div_eq_of_lt hr,add_zero]
  have quo (i : Fin m) : t % (len p i) / (3*m) = k % p i := by
    rw [len,Nat.mod_mul_right_div_self,td]
  simp only [slot,quo]
  rw [Finset.sum_eq_single j]
  · rw [ite_eq_left rfl,show t % len p j % 3 = r from tr j]
    have h := ZMod.natCast_zmod_val (k : ZMod (p j))
    rw [ZMod.val_natCast] at h
    rw [h]
  · intro i _ ne
    rw [ite_eq_right (show j.val ≠ i.val from fun e => ne (Fin.ext e.symm))]
  · simp


abbrev Total := Bank5 p × H

def lin : Total p →ₗ[Bit] Total p where
  toFun x := (rotate5 p x.1,fun j => if j.val < 3 then DelayActions.get x.2 (j.val+1) else 0)
  map_add' x y := by
    apply Prod.ext (map_add (rotate5 p) _ _)
    funext j
    by_cases h : j.val < 3 <;> simp [DelayActions.get,h,show j.val+1 ≤ 3 ↔ j.val < 3 by omega]
  map_smul' a x := by
    apply Prod.ext (map_smul (rotate5 p) _ _)
    funext j
    by_cases h : j.val < 3 <;> simp [DelayActions.get,h,show j.val+1 ≤ 3 ↔ j.val < 3 by omega]

def impulse : Total p := (0,fun j => if j.val < 3 then 0 else 1)
def u5 : Total p →ₗ[Bit] Bit where
  toFun x := (sense5 p x.1).1 + x.2 3
  map_add' _ _ := by simp; ac_rfl
  map_smul' _ _ := by simp [mul_add]
def v5 : Total p →ₗ[Bit] Bit where
  toFun x := (sense5 p x.1).2 + x.2 0
  map_add' _ _ := by simp; ac_rfl
  map_smul' _ _ := by simp [mul_add]

def tick (x : Total p) := lin p x + (u5 p x * v5 p x) • impulse p

omit [∀ j, NeZero (p j)] in
lemma direct (x : Total p) : tick p x =
    (rotate5 p x.1, DelayActions.step (sense5 p x.1).1 (sense5 p x.1).2 x.2) := by
  apply Prod.ext
  · simp [tick,lin,impulse]
  funext j
  by_cases h : j.val < 3
  · simp [tick,lin,impulse,DelayActions.step,h]
  · simp [tick,lin,impulse,DelayActions.step,h,u5,v5,DelayActions.get]

def machine (x : H) (t : ℕ) := (tick p)^[t] (init p mask,x)

omit [∀ j, NeZero (p j)] in
lemma advance (x : H) (t : ℕ) :
    (machine p mask x (t+1)).2 =
      DelayActions.step (stream p mask t).1 (stream p mask t).2 (machine p mask x t).2 := by
  have e (k : ℕ) : (machine p mask x k).1 = (rotate5 p)^[k] (init p mask) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      unfold machine at *
      rw [Function.iterate_succ_apply',direct,Function.iterate_succ_apply' (rotate5 p)]
      exact congrArg (rotate5 p) ih
  unfold stream
  rw [← e]
  unfold machine
  rw [Function.iterate_succ_apply',direct]

variable [NeZero m]

def control (t : ℕ) : Bit :=
  mask ⟨t % m,Nat.mod_lt _ (NeZero.pos _)⟩ (t/m : ℕ)
def letter (b : Bit) : Equiv.Perm Five :=
  if b = 0 then rot 3 else trans 3 * rot 3

def product (i : Five) : ℕ → Five
  | 0 => i
  | t+1 => letter (control p mask t) (product i t)

/-- Exact ordered evaluation with one small period for each instruction. -/
theorem clocked (i : Five) (t : ℕ) :
    (machine p mask (label 3 i.val) (3*t)).2 = label 3 (product p mask i t).val := by
  have sig (a r : ℕ) (hr : r < 3) :
      stream p mask (3*a+r) = sound r (control p mask a) := by
    have h := symbol p mask (a/m) ⟨a%m,Nat.mod_lt _ (NeZero.pos _)⟩ r hr
    simp only [Nat.div_add_mod] at h
    exact h
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Nat.mul_succ,advance,advance,advance,ih,sig t 2 (by decide),sig t 1 (by decide),
        show stream p mask (3*t) = _ from sig t 0 (by decide)]
    let j := product p mask i t
    change run (control p mask t) (label 3 j.val) 3 =
      label 3 (letter (control p mask t) j).val
    rw [action (by decide) _ (by omega),target,letter]
    split
    · rw [rot_val]
    · rw [Equiv.Perm.mul_apply,trans_val (by decide),rot_val]

theorem observation (i : Five) (t : ℕ) :
    (machine p mask (label 3 i.val) (3*t)).2 0 = 1 ↔ (product p mask i t).val = 4 := by
  rw [clocked]
  simp [label]
end Clocks


def fly (w : List Bit) (i : Five) := w.foldl (fun j b => letter b j) i

def choose (j : Fin 4) : List Bit :=
  match j.val with
  | 0 => [0,1,0,0,0]
  | 1 => [1,0,0,0,0]
  | 2 => [0,0,0,0,1]
  | _ => [0,0,0,1,0]

theorem switches : ∀ j : Fin 4, (choose j).length = 5 ∧
    ∀ i : Five, fly [0,0,0,0,0] i = i ∧
      fly (choose j) i = Equiv.swap j.castSucc j.succ i := by
  decide

/-- The two outcomes of a test must take the same time. -/
def select (σ : Equiv.Perm Five) :=
  ∃ u v : List Bit, u.length = v.length ∧
    (∀ i : Five, fly u i = i) ∧ (∀ i : Five, fly v i = σ i)

lemma together (u v : List Bit) (i : Five) : fly (u++v) i = fly v (fly u i) :=
  List.foldl_append

lemma selectable (σ : Equiv.Perm Five) : select σ := by
  have mem : σ ∈ Submonoid.closure
      (Set.range fun j : Fin 4 => Equiv.swap j.castSucc j.succ) := by
    rw [Equiv.Perm.mclosure_swap_castSucc_succ]
    trivial
  induction mem using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨j,rfl⟩ := hx
    exact ⟨[0,0,0,0,0],choose j,(switches j).1.symm,fun i => ((switches j).2 i).1,
      fun i => ((switches j).2 i).2⟩
  | one => exact ⟨[],[],rfl,fun _ => rfl,fun _ => rfl⟩
  | mul x y _ _ ix iy =>
    obtain ⟨a,b,hab,ha,hb⟩ := ix
    obtain ⟨c,d,hcd,hc,hd⟩ := iy
    refine ⟨c++a,d++b,by simp [hab,hcd],fun i => ?_,fun i => ?_⟩
    · rw [together,hc,ha]
    · rw [together,hd,hb]; rfl

theorem equal_time (σ τ : Equiv.Perm Five) :
    ∃ u v : List Bit, u.length = v.length ∧
      (∀ i : Five, fly u i = σ i) ∧ (∀ i : Five, fly v i = τ i) := by
  obtain ⟨a,b,hab,ha,hb⟩ := selectable σ
  obtain ⟨c,d,hcd,hc,hd⟩ := selectable τ
  refine ⟨b++c,a++d,by simp [hab,hcd],fun i => ?_,fun i => ?_⟩
  · rw [together,hb,hc]
  · rw [together,ha,hd]

section Ordered
variable {m : ℕ} [NeZero m] (p : Fin m → ℕ) [∀ j, NeZero (p j)]
    (mask : ∀ j, ZMod (p j) → Bit)

def leading (k r : ℕ) := (List.range r).map (fun j => control p mask (m*k+j))

omit [∀ j, NeZero (p j)] in
lemma within_frame (i : Five) (k r : ℕ) :
    product p mask i (m*k+r) = fly (leading p mask k r) (product p mask i (m*k)) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [← Nat.add_assoc,product,ih]
    simp only [leading,List.range_succ,List.map_append,List.map_singleton,together]
    rfl

/-- A frame is a list of periodic choices, with no shared-period expansion. -/
def frameAt (k : ℕ) := List.ofFn (fun j : Fin m => mask j k)

omit [∀ j, NeZero (p j)] in
lemma prefix_full (k : ℕ) : leading p mask k m = frameAt p mask k := by
  apply List.ext_getElem
  · simp [leading,frameAt]
  · intro j hj _
    have lt : j < m := by simpa [leading] using hj
    simp only [leading,List.getElem_map,List.getElem_range,frameAt,List.getElem_ofFn]
    have slot : (⟨(m*k+j)%m,Nat.mod_lt _ (NeZero.pos _)⟩ : Fin m) = ⟨j,lt⟩ := by
      apply Fin.ext; simp [Nat.mod_eq_of_lt lt]
    unfold control
    rw [slot,Nat.mul_add_div (NeZero.pos m),Nat.div_eq_of_lt lt,add_zero]

def frames (N : ℕ) : Word := (List.range N).map fun k => fly (frameAt p mask k)

omit [∀ j, NeZero (p j)] in
lemma ordered (i : Five) (N : ℕ) :
    product p mask i (m*N) = applyWord (frames p mask N) i := by
  induction N with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ,within_frame,prefix_full,ih]
    simp only [frames,List.range_succ,List.map_append,List.map_singleton,join]
    rfl

theorem ordered_read (i : Five) (N : ℕ) :
    (machine p mask (label 3 i.val) (3*(m*N))).2 0 = 1 ↔
      (applyWord (frames p mask N) i).val = 4 := by
  rw [observation,ordered]

/-- Interface to the missing efficient compiler. The hypothesis is the
per-frame letter specification, NOT a proof of its efficient synthesis. -/
theorem tree_read {k : ℕ} (t : Tree k) (spec : frames p mask (16^k) = compile t) :
    (machine p mask (label 3 3) (3*(m*16^k))).2 0 = 1 ↔ eval t = true := by
  have h := ordered_read p mask 3 (16^k)
  rw [spec,(tree_word t).2] at h
  exact h.trans (by cases eval t <;> decide)
end Ordered

#print axioms nor_gate
#print axioms tree_word
#print axioms symbol
#print axioms direct
#print axioms clocked
#print axioms observation
#print axioms switches
#print axioms equal_time
#print axioms ordered_read
#print axioms tree_read
end ClockedFive
