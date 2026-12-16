import conjectures.ClockedFive
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Dimension.Finite

/-! Ordered dyadic products via common linear recurrences of the 25 entries.
The rank bound concerns this representation of a stream on all natural indices.
It does not bound the cost of answering one query by other means. -/

namespace FiveFold
open ClockedFive Finset
variable {K : Type} [Field K] {I J : Type} [Fintype I] [Fintype J]
abbrev M (K : Type) := Matrix Five Five K

/-- A factorization of the block Hankel matrix at every pair of offsets. -/
def Factors (I : Type) [Fintype I] (f : ℕ → M K) : Prop :=
  ∃ a : ℕ → I → K, ∃ b : ℕ → I → M K, ∀ n k, f (n+k) = ∑ i, a n i • b k i

def Fits (f : ℕ → M K) {d : ℕ} (c : Fin d → K) (k : ℕ) : Prop :=
  f (d+k) = ∑ i, c i • f (i.val+k)

variable {f g : ℕ → M K} {d : ℕ}

lemma dependence (a : ℕ → I → K) :
    ∃ d ≤ Fintype.card I, ∃ c : Fin d → K, a d = ∑ i, c i • a i.val := by
  classical
  let D := Fintype.card I
  have h : ¬LinearIndependent K (fun i : Fin (D+1) => a i.val) := by
    intro h
    have l := h.fintype_card_le_finrank
    rw [Module.finrank_pi,Fintype.card_fin] at l
    exact Nat.not_succ_le_self _ l
  obtain ⟨u,hu,j,hj⟩ := Fintype.not_linearIndependent_iff.mp h
  let v (i : ℕ) : K := if h : i < D+1 then u ⟨i,h⟩ else 0
  have z : ∑ i ∈ range (D+1), v i • a i = 0 := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => v i • a i)]
    simpa only [v, dite_eq_left (Fin.isLt _), Fin.eta] using hu
  let s := (range (D+1)).filter (fun i => v i ≠ 0)
  have hs : s.Nonempty := ⟨j.val,mem_filter.mpr ⟨mem_range.mpr j.isLt, by simpa only [v,dite_eq_left j.isLt] using hj⟩⟩
  let r := s.max' hs
  obtain ⟨hr,ne⟩ := mem_filter.mp (max'_mem s hs)
  have le := mem_range.mp hr
  change r < D+1 at le
  change v r ≠ 0 at ne
  have tr : ∑ i ∈ range (r+1), v i • a i = 0 := by
    refine Eq.trans (sum_subset (range_mono (by omega : r+1 ≤ D+1)) ?_) z
    intro i hi hi'
    have e : v i = 0 := by
      by_contra e
      exact hi' (mem_range.mpr (Nat.lt_succ_of_le (le_max' s i (mem_filter.mpr ⟨hi,e⟩))))
    rw [e, zero_smul]
  rw [sum_range_succ] at tr
  refine ⟨r,by omega,fun i => -(v r)⁻¹ * v i.val,?_⟩
  simp only [mul_smul,← Finset.smul_sum]
  rw [Fin.sum_univ_eq_sum_range (fun i => v i • a i),eq_neg_of_add_eq_zero_left tr,
      neg_smul,smul_neg,neg_neg,inv_smul_smul₀ ne]

theorem exists_fit (h : Factors I f) :
    ∃ d ≤ Fintype.card I, ∃ c : Fin d → K, ∀ k, Fits f c k := by
  obtain ⟨a,b,e⟩ := h
  obtain ⟨r,le,c,rel⟩ := dependence a
  refine ⟨r,le,c,fun k => ?_⟩
  simp only [Fits,e,rel,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_smul,
    Finset.sum_smul,Finset.smul_sum]
  rw [sum_comm]

theorem from_fit {c : Fin d → K} (h : ∀ k, Fits f c k) : Factors (Fin d) f := by
  have rows (n : ℕ) : ∃ u : Fin d → K, ∀ k, f (n+k) = ∑ i, u i • f (i.val+k) := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases l : n < d
      · refine ⟨fun i => if i = ⟨n,l⟩ then 1 else 0,fun k => ?_⟩
        simp
      obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt l)
      choose u hu using fun i : Fin d => ih (i.val+t) (by omega)
      refine ⟨fun j => ∑ i, c i * u i j,fun k => ?_⟩
      rw [Nat.add_assoc,h (t+k)]
      simp only [← Nat.add_assoc,hu,Finset.smul_sum,Finset.sum_smul,mul_smul]
      rw [sum_comm]
  choose a ha using rows
  exact ⟨a,fun k i => f (i.val+k),ha⟩

/-- A failed prediction after D successful checks is impossible. -/
theorem certify (h : Factors I f) {c : Fin d → K}
    (check : ∀ k < Fintype.card I, Fits f c k) : ∀ k, Fits f c k := by
  let err (k : ℕ) := f (d+k) - ∑ i, c i • f (i.val+k)
  have he : Factors I err := by
    obtain ⟨a,b,e⟩ := h
    refine ⟨a,fun k j => b (d+k) j - ∑ i, c i • b (i.val+k) j,fun n k => ?_⟩
    have eq (t : ℕ) : f (t+(n+k)) = ∑ i, a n i • b (t+k) i := by
      rw [Nat.add_left_comm,e]
    simp only [err,eq,smul_sub,Finset.smul_sum,sum_sub_distrib]
    congr 1
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => smul_comm _ _ _
  obtain ⟨r,le,v,hv⟩ := exists_fit he
  have zero (k : ℕ) : err k = 0 := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      by_cases l : k < r
      · exact sub_eq_zero.mpr (check k (l.trans_le le))
      obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt l)
      rw [hv t]
      exact sum_eq_zero fun i _ => by rw [ih (i.val+t) (by omega),smul_zero]
  exact fun k => sub_eq_zero.mp (zero k)

theorem compose (h : Factors I f) (l : Factors J g) :
    Factors (I × J) (fun k => g k * f k) := by
  obtain ⟨a,b,e⟩ := h
  obtain ⟨u,v,w⟩ := l
  refine ⟨fun n ij => a n ij.1 * u n ij.2,fun k ij => v k ij.2 * b k ij.1,fun n k => ?_⟩
  simp only [e,w,Finset.sum_mul_sum,Matrix.smul_mul,Matrix.mul_smul,mul_smul,
    Fintype.sum_prod_type]
  rw [sum_comm]

lemma stride (h : Factors I f) (r : ℕ) : Factors I (fun k => f (2*k+r)) := by
  obtain ⟨a,b,e⟩ := h
  refine ⟨fun n => a (2*n),fun k => b (2*k+r),fun n k => ?_⟩
  dsimp only
  rw [Nat.mul_add,Nat.add_assoc,e]

def pair (f : ℕ → M K) (k : ℕ) := f (2*k+1) * f (2*k)

theorem pair_bound (h : Factors I f) : Factors (I × I) (pair f) :=
  compose (stride h 0) (stride h 1)

/-- Chronological action written with destination as matrix row. -/
def enc (K : Type) [Field K] (u : Five → Five) : M K :=
  Matrix.of fun i j => if u j = i then 1 else 0

lemma mult (u v : Five → Five) :
    enc K (v ∘ u) = enc K v * enc K u := by
  ext i j
  simp [enc,Matrix.mul_apply]

lemma neutral : enc K id = 1 := by
  ext i j
  simp [enc,Matrix.one_apply,eq_comm]

def orderedProd (f : ℕ → M K) : ℕ → M K
  | 0 => 1
  | n+1 => f n * orderedProd f n

theorem halve (f : ℕ → M K) (q : ℕ) :
    orderedProd f (2*q) = orderedProd (pair f) q := by
  induction q with
  | zero => rfl
  | succ q ih => rw [Nat.mul_succ,orderedProd,orderedProd,ih,orderedProd,pair,mul_assoc]

theorem odd (f : ℕ → M K) (q : ℕ) :
    orderedProd f (2*q+1) = f (2*q) * orderedProd (pair f) q := by
  rw [orderedProd,halve]

lemma tail_bound (h : Factors I f) : Factors I (fun k => f (k+1)) := by
  obtain ⟨a,b,e⟩ := h
  refine ⟨a,fun k => b (k+1),fun n k => ?_⟩
  dsimp only
  rw [Nat.add_assoc,e]

lemma drop_first (f : ℕ → M K) (n : ℕ) :
    orderedProd f (n+1) = orderedProd (fun k => f (k+1)) n * f 0 := by
  induction n with
  | zero => simp [orderedProd]
  | succ n ih => rw [orderedProd,ih,orderedProd,mul_assoc]

theorem odd_first (f : ℕ → M K) (q : ℕ) :
    orderedProd f (2*q+1) = orderedProd (pair (fun k => f (k+1))) q * f 0 := by
  rw [drop_first,halve]

theorem periodic_bound {P : ℕ} (pos : 0 < P) (per : ∀ k, f (k+P) = f k) :
    Factors (Fin P) f := by
  let c (i : Fin P) : K := if i.val = 0 then 1 else 0
  apply from_fit (c := c)
  intro k
  unfold Fits
  let z : Fin P := ⟨0,pos⟩
  rw [Nat.add_comm,per,sum_eq_single z]
  · simp [z,c]
  · intro i _ ne
    have h : i.val ≠ 0 := fun e => ne (Fin.ext e)
    simp [c,h]
  · simp

variable {m : ℕ} (p : Fin m → ℕ) (mask : ∀ j, ZMod (p j) → Crossed.Bit)

def slot (K : Type) [Field K] (j : Fin m) (k : ℕ) : M K :=
  enc K (letter (mask j k))

lemma slot_bound [∀ j, NeZero (p j)] (j : Fin m) :
    Factors (Fin (p j)) (slot p mask K j) := by
  refine ⟨fun n i => if i = Fin.ofNat (p j) n then 1 else 0,
    fun k i => slot p mask K j (i.val+k),fun n k => ?_⟩
  simp [slot]

def frame (K : Type) [Field K] (k : ℕ) : M K :=
  enc K (fly (frameAt p mask k))

lemma add_slot (w : List Crossed.Bit) (b : Crossed.Bit) :
    enc K (fly (w ++ [b])) = enc K (letter b) * enc K (fly w) := by
  rw [← mult]
  congr 1
  funext i
  exact together _ _ _

theorem frame_slots (k : ℕ) :
    frame p mask K k =
    ((List.ofFn (fun j : Fin m => slot p mask K j k))).foldl (fun x y => y*x) 1 := by
  have aux (w : List Crossed.Bit) :
      enc K (fly w) = (w.map fun b => enc K (letter b)).foldl (fun x y => y*x) 1 := by
    induction w using List.reverseRecOn with
    | nil => exact neutral
    | append_singleton w b ih => rw [add_slot,ih,List.map_append,List.foldl_append]; rfl
  rw [frame,frameAt,aux,List.map_ofFn]
  rfl

theorem evaluation (n : ℕ) :
    orderedProd (frame p mask K) n = enc K (applyWord (frames p mask n)) := by
  induction n with
  | zero => exact neutral.symm
  | succ n ih =>
    rw [orderedProd,ih,frame,← mult]
    congr 1
    funext i
    simp only [frames,List.range_succ,List.map_append,join]
    rfl

theorem readout [NeZero m] [∀ j, NeZero (p j)] (n : ℕ) (i : Five) :
    (machine p mask (DelayActions.label 3 i.val) (3*(m*n))).2 0 = 1 ↔
    orderedProd (frame p mask K) n 4 i = 1 := by
  rw [ordered_read,evaluation]
  simp [enc,Fin.ext_iff]

/-- Even a single off-diagonal entry can force the full period in any field.
Only the first P samples are needed if the pulse is placed last. -/
theorem late_pulse {P : ℕ} {i j : Five}
    (single : ∀ k < P, f k i j = if k+1 = P then 1 else 0)
    (h : Factors I f) : P ≤ Fintype.card I := by
  by_contra! l
  obtain ⟨r,le,c,fit⟩ := exists_fit h
  let k := P-1-r
  have e := congrArg (fun a : M K => a i j) (fit k)
  rw [single _ (by unfold k; omega),ite_eq_left (by unfold k; omega),Matrix.sum_apply] at e
  apply one_ne_zero (α := K)
  refine e.trans (sum_eq_zero fun t _ => ?_)
  rw [Matrix.smul_apply,single _ (by unfold k; omega),
    ite_eq_right (by unfold k; omega),smul_zero]

/-- The first child copies are at slots 2 and 7. Only their leaves are read.
The second output counts the number of frame accesses in strict evaluation. -/
def probe (get : ℕ → Five → Five) : ℕ → ℕ → Bool × ℕ
  | 0, base => (decide (get base 3 = 4),1)
  | h+1, base =>
    let x := probe get h (base + 2*16^h)
    let y := probe get h (base + 7*16^h)
    (!(x.1 || y.1),x.2+y.2)

lemma child {h : ℕ} (x y : Tree h) {k : ℕ} (hk : k < 16^h) :
    (compile (.gate x y))[2*16^h+k]? = (compile x)[k]? ∧
    (compile (.gate x y))[7*16^h+k]? = (compile y)[k]? := by
  have hx := (tree_word x).1
  have hy := (tree_word y).1
  simp only [compile,List.flatten_cons]
  constructor
  · rw [List.getElem?_append_right (by rw [pad_len]; omega),pad_len,
        List.getElem?_append_right (by rw [pad_len]; omega),pad_len,
        show 2*16^h+k-16^h-16^h = k by omega,List.getElem?_append_left (by omega)]
  · rw [List.getElem?_append_right (by rw [pad_len]; omega),pad_len,
        List.getElem?_append_right (by rw [pad_len]; omega),pad_len,
        List.getElem?_append_right (by omega),hx,List.getElem?_append_right (by omega),hx,
        List.getElem?_append_right (by omega),hx,List.getElem?_append_right (by omega),hx,
        List.getElem?_append_right (by rw [pad_len]; omega),pad_len,
        show 7*16^h+k-16^h-16^h-16^h-16^h-16^h-16^h-16^h = k by omega,
        List.getElem?_append_left (by omega)]

lemma probe_spec (get : ℕ → Five → Five) {h : ℕ} (t : Tree h) (base : ℕ)
    (e : ∀ k < 16^h, (compile t)[k]? = some (get (base+k))) :
    probe get h base = (eval t,2^h) := by
  induction t generalizing base with
  | leaf a =>
    have z := e 0 (by decide)
    simp [compile] at z
    rw [probe,← z]
    cases a <;> decide
  | @gate h x y ix iy =>
    rw [probe,ix _ (fun k hk => ?_),iy _ (fun k hk => ?_),eval,pow_succ,mul_two]
    · rw [← (child x y hk).2,Nat.add_assoc,e _ (by rw [pow_succ]; omega)]
    · rw [← (child x y hk).1,Nat.add_assoc,e _ (by rw [pow_succ]; omega)]

def access (k : ℕ) := fly (frameAt p mask k)

lemma address {h : ℕ} {t : Tree h} (spec : frames p mask (16^h) = compile t)
    (k : ℕ) (hk : k < 16^h) :
    (compile t)[k]? = some (access p mask k) := by
  rw [← spec,frames,List.getElem?_map,List.getElem?_range hk]
  rfl

theorem shortcut {h : ℕ} {t : Tree h} (spec : frames p mask (16^h) = compile t) :
    (probe (access p mask) h 0).2 = 2^h ∧
    applyWord (frames p mask (16^h)) = truth (probe (access p mask) h 0).1 := by
  have e := probe_spec (access p mask) t 0 (by simpa using address p mask spec)
  rw [e,spec]
  exact ⟨rfl,funext (tree_word t).2⟩

/-- The very same promise forces a long recurrence, even over a larger field. -/
theorem padding_bound {h : ℕ} (x y : Tree h)
    (spec : frames p mask (16^(h+1)) = compile (.gate x y))
    (rank : Factors I (frame p mask K)) : 16^h+1 ≤ Fintype.card I := by
  apply late_pulse (i := 2) (j := 1) _ rank
  intro k hk
  have nz : 0 < 16^h := Nat.pow_pos (by decide)
  have eq := (address p mask spec k (by rw [pow_succ]; omega)).symm
  simp only [compile,List.flatten_cons] at eq
  change enc K (access p mask k) 2 1 = _
  by_cases lt : k < 16^h
  · rw [List.getElem?_append_left (by rw [pad_len]; omega)] at eq
    have ep : pad h id = List.replicate (16^h) (@id Five) := by
      unfold pad
      exact (List.replicate_succ (n := 16^h-1) (a := @id Five)).symm.trans
        (by rw [Nat.sub_add_cancel nz])
    rw [ep,List.getElem?_replicate,ite_eq_left lt] at eq
    rw [Option.some.inj eq,ite_eq_right (by omega)]
    simp [enc]
  · have he : k = 16^h := by omega
    subst k
    rw [List.getElem?_append_right (by rw [pad_len]),pad_len,Nat.sub_self] at eq
    have ef : access p mask (16^h) = table 0 2 1 4 3 := Option.some.inj eq
    rw [ef,ite_eq_left rfl]
    simp [enc,show table 0 2 1 4 3 1 = 2 by decide]

/-- One fair ordering bit per level, shared between siblings. -/
abbrev Coins := ℕ → Bool
def put (b : Bool) (w : Coins) : Coins
  | 0 => b
  | k+1 => w k

def total : ℕ → (Coins → ℕ) → ℕ
  | 0, u => u (fun _ => false)
  | h+1, u => total h (fun w => u (put false w)) + total h (fun w => u (put true w))

lemma total_add (h : ℕ) (u v : Coins → ℕ) :
    total h (fun w => u w + v w) = total h u + total h v := by
  induction h generalizing u v with
  | zero => rfl
  | succ h ih =>
    simp only [total,ih (fun w => u (put false w)) (fun w => v (put false w)),
      ih (fun w => u (put true w)) (fun w => v (put true w))]
    omega

def stop (x : Bool × ℕ) (y : Unit → Bool × ℕ) : Bool × ℕ :=
  if x.1 then (false,x.2) else
    let z := y ()
    (!z.1,x.2+z.2)

def search (get : ℕ → Five → Five) : ℕ → ℕ → Coins → Bool × ℕ
  | 0, base, _ => (decide (get base 3 = 4),1)
  | h+1, base, w =>
    let x := fun _ : Unit => search get h (base + 2*16^h) (fun k => w (k+1))
    let y := fun _ : Unit => search get h (base + 7*16^h) (fun k => w (k+1))
    if w 0 then stop (y ()) x else stop (x ()) y

theorem exact_search (get : ℕ → Five → Five) (h base : ℕ) (w : Coins) :
    (search get h base w).1 = (probe get h base).1 := by
  induction h generalizing base w with
  | zero => rfl
  | succ h ih =>
    simp only [search,probe,stop,apply_ite Prod.fst,ih]
    cases w 0 <;> cases (probe get h (base + 2*16^h)).1 <;>
      cases (probe get h (base + 7*16^h)).1 <;> rfl

/-- Divide by 16 * 8^h * 2^h to obtain an expected bound of
(19/16) * (27/16)^h. The sum is over all 2^h seeds. -/
theorem expected (get : ℕ → Five → Five) (h base : ℕ) :
    total h (fun w => (search get h base w).2) * 16 * 8^h ≤
      (if (probe get h base).1 then 19 else 16) * 27^h := by
  induction h generalizing base with
  | zero => simp [total,search,probe]; split <;> decide
  | succ h ih =>
    have l := ih (base + 2*16^h)
    have r := ih (base + 7*16^h)
    rw [total,probe]
    simp only [search,put,stop,exact_search,Bool.false_eq_true,ite_false,ite_true]
    by_cases x : (probe get h (base + 2*16^h)).1 = true <;>
      by_cases y : (probe get h (base + 7*16^h)).1 = true <;>
      simp_all only [Bool.not_eq_true] <;>
      simp [total_add,pow_succ] at l r ⊢ <;>
      ring_nf at l r ⊢ <;> omega

theorem fast_product {h : ℕ} {t : Tree h} (spec : frames p mask (16^h) = compile t)
    (w : Coins) :
    applyWord (frames p mask (16^h)) = truth (search (access p mask) h 0 w).1 := by
  rw [exact_search]
  exact (shortcut p mask spec).2

#print axioms fast_product
#print axioms expected

#print axioms shortcut
#print axioms padding_bound

#print axioms exists_fit
#print axioms from_fit
#print axioms certify
#print axioms compose
#print axioms pair_bound
#print axioms halve
#print axioms odd_first
#print axioms tail_bound
#print axioms periodic_bound
#print axioms slot_bound
#print axioms frame_slots
#print axioms readout
#print axioms late_pulse
/-! A separate obstruction with small explicit periods. No tree_word promise,
no binary address decoder. The four fixed sandwiches implement a commutator. -/
namespace Pulse
open Crossed

structure Cmd where
  period : ℕ
  pos : 0 < period
  test : ZMod period → Bit

abbrev Bank := List Cmd

def run (w : Bank) (k : ℕ) : Five → Five :=
  fly (w.map fun c => c.test k)

def fixed (w : List Bit) : Bank := w.map fun b => ⟨1,by decide,fun _ => b⟩
def wrap (a : List Bit) (u : Bank) (b : List Bit) : Bank :=
  fixed a ++ u ++ fixed b

def combine (u v : Bank) : Bank :=
  wrap [1,0,0,1] u [0,1,0,0,1,0] ++ wrap [1,1] v [1,1] ++
  wrap [0,0,1,1] u [1,1,0,0,0] ++ wrap [0,1,0,1] v [0,0,1,0,1,0]

lemma joined (u v : Bank) (k : ℕ) (i : Five) :
    run (u++v) k i = run v k (run u k i) := by
  simp only [run,List.map_append,together]

lemma literal (w : List Bit) (k : ℕ) : run (fixed w) k = fly w := by
  simp [run,fixed,Function.comp_def]

def sandwich (a : List Bit) (g : Five → Five) (b : List Bit) (i : Five) :=
  fly b (g (fly a i))

set_option maxRecDepth 4096 in
lemma gadget : ∀ x y : Bool, ∀ i : Five,
    let a := sandwich [1,0,0,1] (truth x) [0,1,0,0,1,0]
    let b := sandwich [1,1] (truth y) [1,1]
    let c := sandwich [0,0,1,1] (truth x) [1,1,0,0,0]
    let e := sandwich [0,1,0,1] (truth y) [0,0,1,0,1,0]
    e (c (b (a i))) = truth (x && y) i := by decide

lemma conjunction {u v : Bank} {k : ℕ} {x y : Bool}
    (l : run u k = truth x) (r : run v k = truth y) :
    run (combine u v) k = truth (x && y) := by
  funext i
  simp only [combine,wrap,joined,literal,l,r]
  exact gadget x y i

/-- Exactly four copies of the congruence test and one fixed zero. -/
def leaf (q : ℕ) (hq : 0 < q) : Bank :=
  List.replicate 4 ⟨q,hq,fun z => if z+1 = 0 then 1 else 0⟩ ++ fixed [0]

lemma test_leaf (q : ℕ) (hq : 0 < q) (k : ℕ) :
    run (leaf q hq) k = truth (decide (q ∣ k+1)) := by
  have e : ((k : ZMod q)+1 = 0) ↔ q ∣ k+1 := by
    rw [← Nat.cast_succ,ZMod.natCast_eq_zero_iff]
  simp only [leaf,run,List.map_append,List.map_replicate,e,fixed,List.map_cons,List.map_nil]
  funext i
  by_cases h : q ∣ k+1
  · simp only [h,ite_true,decide_true]
    revert i
    decide
  · simp only [h,ite_false,decide_false]
    revert i
    decide

inductive Plan (B : ℕ) : ℕ → Type
  | atom (q : ℕ) (pos : 0 < q) (le : q ≤ B) : Plan B 0
  | both {h : ℕ} (x y : Plan B h) : Plan B (h+1)

variable {B h : ℕ}

def bank : {h : ℕ} → Plan B h → Bank
  | _,.atom q hq _ => leaf q hq
  | _,.both x y => combine (bank x) (bank y)

def modulus : {h : ℕ} → Plan B h → ℕ
  | _,.atom q _ _ => q
  | _,.both x y => Nat.lcm (modulus x) (modulus y)

theorem realizes (t : Plan B h) (k : ℕ) :
    run (bank t) k = truth (decide (modulus t ∣ k+1)) := by
  induction t with
  | atom q hq _ => exact test_leaf q hq k
  | both x y ix iy =>
    rw [bank,conjunction ix iy,modulus]
    by_cases l : modulus x ∣ k+1 <;> by_cases r : modulus y ∣ k+1 <;>
      simp [Nat.lcm_dvd_iff,l,r]

def Small (B : ℕ) (u : Bank) := ∀ c ∈ u, c.period ≤ B

lemma Small.join {u v : Bank} (l : Small B u) (r : Small B v) :
    Small B (u++v) := by
  intro c hc
  exact (List.mem_append.mp hc).elim (l c) (r c)

lemma Small.wrapSmall {u : Bank} (l : Small B u) (pos : 0 < B)
    (a b : List Bit) : Small B (wrap a u b) := by
  have lit (w : List Bit) : Small B (fixed w) := by
    intro c hc
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hc
    exact pos
  exact ((lit a).join l).join (lit b)

lemma costs (t : Plan B h) :
    (bank t).length + 11 = 16*4^h ∧ Small B (bank t) := by
  induction t with
  | atom q hq le =>
    constructor
    · rfl
    · intro c hc
      simp [bank,leaf,fixed] at hc
      rcases hc with rfl | rfl
      · exact le
      · exact hq.trans_le le
  | @both h x y ix iy =>
    have pos : 0 < B := by
      have ex : (bank x) ≠ [] := by
        intro eq
        have z := ix.1
        rw [eq,List.length_nil] at z
        have : 0 < 4^h := Nat.pow_pos (by decide)
        omega
      obtain ⟨c,hc⟩ := List.exists_mem_of_ne_nil _ ex
      exact c.pos.trans_le (ix.2 c hc)
    constructor
    · simp only [bank,combine,wrap,List.length_append,fixed,List.length_map,
        List.length_cons,List.length_nil,pow_succ]
      omega
    · exact (((ix.2.wrapSmall pos _ _).join (iy.2.wrapSmall pos _ _)).join
        (ix.2.wrapSmall pos _ _)).join (iy.2.wrapSmall pos _ _)

def period (t : Plan B h) (i : Fin (bank t).length) := ((bank t).get i).period
def masks (t : Plan B h) (i : Fin (bank t).length) : ZMod (period t i) → Bit :=
  ((bank t).get i).test

lemma as_frame (t : Plan B h) (k : ℕ) :
    access (period t) (masks t) k = run (bank t) k := by
  unfold access frameAt run
  congr 1
  apply List.ext_getElem
  · simp
  · intros
    rw [List.getElem_ofFn,List.getElem_map]
    rfl

theorem obstruction (t : Plan B h) (rank : Factors I (frame (period t) (masks t) K)) :
    modulus t ≤ Fintype.card I := by
  apply late_pulse (i := 1) (j := 0) _ rank
  intro k lt
  change enc K (access (period t) (masks t) k) 1 0 = _
  rw [as_frame,realizes]
  by_cases e : k+1 = modulus t
  · rw [e,ite_eq_left rfl,decide_eq_true (dvd_refl _)]
    simp [enc,show truth true 0 = 1 by decide]
  · have ne : ¬modulus t ∣ k+1 := by
      intro hd
      have := Nat.le_of_dvd (by omega) hd
      omega
    rw [ite_eq_right e,decide_eq_false ne]
    simp [enc,truth]

/-- Large frame order can coexist with a single power for the answer. -/
theorem jump (t : Plan B h) (n : ℕ) :
    orderedProd (frame (period t) (masks t) K) n =
      (enc K (truth true))^(n / modulus t) := by
  induction n with
  | zero => simp [orderedProd]
  | succ n ih =>
    rw [orderedProd,ih]
    have e : frame (period t) (masks t) K n =
        enc K (truth (decide (modulus t ∣ n+1))) :=
      congrArg (enc K) ((as_frame t n).trans (realizes t n))
    rw [e]
    by_cases a : modulus t ∣ n+1
    · rw [Nat.succ_div_of_dvd a,pow_succ',decide_eq_true a]
    · rw [Nat.succ_div_of_not_dvd a,decide_eq_false a,show truth false = id by rfl,
        neutral,one_mul]

#print axioms jump
#print axioms realizes
#print axioms costs
#print axioms obstruction
end Pulse

end FiveFold
