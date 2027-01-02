import AntiPlateauWindow
namespace Fusion196.AntiPlateauMany
open Lychrel196 DecimalDigits
open Fusion196.AntiPlateauWindow
open Fusion196.BinaryPalBorrowGauge (value_lt_pow value_ge_pow)
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 10000
set_option maxHeartbeats 0

structure Spot where
  p : Nat
  s : Nat
  useA : Bool

def payload (t : Nat) (x : Spot) : Nat→Nat :=
  if x.useA then Aword t else Bword t

def touch (t : Nat) (x : Spot) (i : Nat) : Prop :=
  (x.p≤i ∧ i<x.p+capLen t) ∨ (x.s≤i ∧ i<x.s+capLen t)
def apart (t : Nat) (x y : Spot) : Prop :=
  ∀ i,touch t x i→ ¬touch t y i

def legal (d : Nat→Nat) (L t : Nat) (x : Spot) : Prop :=
  len x.p (capLen t) x.s=L ∧ Windows d x.p (capLen t) x.s

def applySpot (d : Nat→Nat) (t : Nat) (x : Spot) :=
  patch d (payload t x) x.p (capLen t) x.s

def run (d : Nat→Nat) (t : Nat) : List Spot→Nat→Nat
  | []=>d
  | x::xs=>run (applySpot d t x) t xs

def changeValue (t : Nat) (x : Spot) : Int :=
  (10^x.p:Nat)*value (payload t x) (capLen t)-
    (10^x.s:Nat)*value (reflected (payload t x) (capLen t)) (capLen t)

def sumChange (t : Nat) : List Spot→Int
  | []=>0
  | x::xs=>changeValue t x+sumChange t xs

theorem payload_bound (t : Nat) (x : Spot) (ht:3≤t) :
    ∀ i,i<capLen t→payload t x i≤9 := by
  rcases cap_bounded t ht with ⟨ha,hb⟩
  unfold payload
  split <;> assumption

theorem spot_value (d : Nat→Nat) (L t : Nat) (x : Spot) (ht:3≤t)
    (hl:legal d L t x) :
    (value (applySpot d t x) L:Int)=value d L+changeValue t x := by
  have hv:=patch_value d (payload t x) x.p (capLen t) x.s hl.2 (payload_bound t x ht)
  rw [hl.1] at hv
  unfold applySpot changeValue
  omega

theorem spot_next (d : Nat→Nat) (L t : Nat) (x : Spot) (ht:3≤t)
    (hl:legal d L t x) :
    step (value (applySpot d t x) L)=step (value d L) := by
  have h:=same_next d (payload t x) x.p (capLen t) x.s hl.2 (payload_bound t x ht)
  rw [hl.1] at h
  exact h

theorem spot_ends (d : Nat→Nat) (L t : Nat) (x : Spot) (hl:legal d L t x) :
    applySpot d t x 0=d 0 ∧ applySpot d t x (L-1)=d (L-1) := by
  have h:=patch_ends d (payload t x) x.p (capLen t) x.s hl.2
  rw [hl.1] at h
  exact h

theorem spot_bound (d : Nat→Nat) (L t : Nat) (x : Spot) (ht:3≤t)
    (hl:legal d L t x) :
    ∀ i,i<L→applySpot d t x i≤9 := by
  intro i hi
  exact (patch_balance d (payload t x) x.p (capLen t) x.s i hl.2
    (payload_bound t x ht) (by rw [hl.1];exact hi)).2

theorem spot_outside (d : Nat→Nat) (L t : Nat) (x : Spot)
    (hl:legal d L t x) (i : Nat) (hi:i<L) (ho:¬touch t x i) :
    applySpot d t x i=d i := by
  have h1:¬(x.p≤i ∧ i<x.p+capLen t):=fun h=>ho (Or.inl h)
  have h2:¬(x.s≤i ∧ i<x.s+capLen t):=fun h=>ho (Or.inr h)
  exact patch_outside d (payload t x) x.p (capLen t) x.s i
    (by rw [hl.1];exact hi) h1 h2

theorem legal_preserved (d : Nat→Nat) (L t : Nat) (x y : Spot) (ht:3≤t)
    (hx:legal d L t x) (hy:legal d L t y) (ha:apart t x y) :
    legal (applySpot d t x) L t y := by
  refine ⟨hy.1,hy.2.ppos,hy.2.spos,hy.2.hpos,hy.2.separate,?_,?_,?_,?_⟩
  · intro i h1 h2
    have hi:i<L:=by rw [←hy.1];unfold len;omega
    have ho:¬touch t x i:=fun h=>ha i h (Or.inl ⟨h1,h2⟩)
    rw [spot_outside d L t x hx i hi ho]
    exact hy.2.zeros i h1 h2
  · intro i h1 h2
    have hi:i<L:=by rw [←hy.1];unfold len;omega
    have ho:¬touch t x i:=fun h=>ha i h (Or.inr ⟨h1,h2⟩)
    rw [spot_outside d L t x hx i hi ho]
    exact hy.2.nines i h1 h2
  · intro i hi
    rw [hy.1] at hi
    exact spot_bound d L t x ht hx i hi
  · rw [hy.1,(spot_ends d L t x hx).2,←hy.1]
    exact hy.2.lead

structure RunFacts (d e : Nat→Nat) (L t : Nat) (xs : List Spot) : Prop where
  next : step (value e L)=step (value d L)
  val : (value e L:Int)=value d L+sumChange t xs
  bounded : ∀ i,i<L→e i≤9
  ends : e 0=d 0 ∧ e (L-1)=d (L-1)

theorem run_facts (d : Nat→Nat) (L t : Nat) (xs : List Spot) (ht:3≤t)
    (hd:∀ i,i<L→d i≤9) (hlegal:∀ x,x∈xs→legal d L t x)
    (hpair:xs.Pairwise (apart t)) : RunFacts d (run d t xs) L t xs := by
  induction xs generalizing d with
  | nil => exact ⟨rfl,by simp [run,sumChange],hd,⟨rfl,rfl⟩⟩
  | cons x xs ih =>
    have hx:=hlegal x (by simp)
    have hp:=List.pairwise_cons.mp hpair
    have htail:∀ y,y∈xs→legal (applySpot d t x) L t y:=by
      intro y hy
      exact legal_preserved d L t x y ht hx (hlegal y (by simp [hy])) (hp.1 y hy)
    have hf:=ih (applySpot d t x) (spot_bound d L t x ht hx) htail hp.2
    have hv:=spot_value d L t x ht hx
    have he:=spot_ends d L t x hx
    refine ⟨hf.next.trans (spot_next d L t x ht hx),?_,hf.bounded,?_⟩
    · change (value (run (applySpot d t x) t xs) L:Int)=value d L+_
      rw [hf.val,hv,sumChange]
      omega
    · exact ⟨hf.ends.1.trans he.1,hf.ends.2.trans he.2⟩

#print axioms run_facts
end Fusion196.AntiPlateauMany
