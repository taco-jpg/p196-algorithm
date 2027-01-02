import AdjacentBlockAlias
import BinaryPalBorrowGauge
import P196.Foundations.SafeComponent

/-! Actual paired-window digit gauges. Width and original reverse-and-add
are retained. A finite same-component edge is not a recurrence. -/
namespace Fusion196.AntiPlateauWindow
open Lychrel196 DecimalDigits
open Fusion196.AdjacentBlockAlias
open Fusion196.BinaryPalBorrowGauge (value_lt_pow value_ge_pow)
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 10000
set_option maxHeartbeats 0

def len (p h s : Nat) := p+h+s

def mask (a : Nat → Nat) (p h : Nat) := cat zeroD p (cat a h zeroD)
def patch (d a : Nat → Nat) (p h s : Nat) (i : Nat) :=
  d i+mask a p h i-reflected (mask a p h) (len p h s) i

structure Windows (d : Nat → Nat) (p h s : Nat) : Prop where
  ppos : 0<p
  spos : 0<s
  hpos : 0<h
  separate : p+h≤s ∨ s+h≤p
  zeros : ∀ i, p≤i → i<p+h → d i=0
  nines : ∀ i, s≤i → i<s+h → d i=9
  bounded : ∀ i, i<len p h s → d i≤9
  lead : 0<d (len p h s-1)

theorem mask_def (a : Nat→Nat) (p h i : Nat) :
    mask a p h i = if p≤i ∧ i<p+h then a (i-p) else 0 := by
  unfold mask cat
  by_cases hp:i<p
  · simp [hp,zeroD,show ¬p≤i by omega]
  · have hn:p≤i:=by omega
    by_cases hh:i-p<h
    · simp [hp,hh,hn,show i<p+h by omega]
    · simp [hp,hh,hn,zeroD,show ¬i<p+h by omega]

theorem refl_def (a : Nat→Nat) (p h s i : Nat) (hi:i<len p h s) :
    reflected (mask a p h) (len p h s) i =
      if s≤i ∧ i<s+h then a (h-1-(i-s)) else 0 := by
  unfold reflected
  rw [mask_def]
  by_cases he:s≤i ∧ i<s+h
  · rw [if_pos he,if_pos (by unfold len at hi ⊢; omega)]
    congr 1
    unfold len
    omega
  · rw [if_neg he,if_neg (by unfold len at hi ⊢; omega)]

theorem both_val (a : Nat→Nat) (p h s : Nat) :
    value (mask a p h) (len p h s)=10^p*value a h ∧
    value (reflected (mask a p h) (len p h s)) (len p h s)=
      10^s*value (reflected a h) h := by
  have hl : len p h s=p+(h+s):=by simp [len,Nat.add_assoc]
  rw [hl]
  constructor
  · simp [mask,valCat,zeroVal]
  · simp only [mask,revValCat,zeroRev,Nat.mul_zero,Nat.add_zero,Nat.zero_add]

theorem patch_balance (d a : Nat→Nat) (p h s i : Nat)
    (hw:Windows d p h s) (ha:∀ j,j<h → a j≤9) (hi:i<len p h s) :
    patch d a p h s i+reflected (mask a p h) (len p h s) i =
        d i+mask a p h i ∧ patch d a p h s i≤9 := by
  unfold patch
  rw [mask_def,refl_def _ _ _ _ _ hi]
  by_cases hp:p≤i ∧ i<p+h
  · have hs:¬(s≤i ∧ i<s+h):=by have :=hw.separate; omega
    rw [if_pos hp,if_neg hs,hw.zeros i hp.1 hp.2]
    have h1:=ha (i-p) (by omega)
    omega
  · by_cases hs:s≤i ∧ i<s+h
    · rw [if_neg hp,if_pos hs,hw.nines i hs.1 hs.2]
      have h1:=ha (h-1-(i-s)) (by omega)
      omega
    · rw [if_neg hp,if_neg hs]
      have h1:=hw.bounded i hi
      omega

theorem patch_outside (d a : Nat→Nat) (p h s i : Nat)
    (hi:i<len p h s) (hp:¬(p≤i ∧ i<p+h)) (hs:¬(s≤i ∧ i<s+h)) :
    patch d a p h s i=d i := by
  unfold patch
  rw [mask_def,refl_def _ _ _ _ _ hi,if_neg hp,if_neg hs]
  simp

theorem patch_ends (d a : Nat→Nat) (p h s : Nat) (hw:Windows d p h s) :
    patch d a p h s 0=d 0 ∧
    patch d a p h s (len p h s-1)=d (len p h s-1) := by
  have hp:=hw.ppos
  have hs:=hw.spos
  constructor <;> apply patch_outside <;> (try unfold len) <;> omega

theorem patch_columns (d a : Nat→Nat) (p h s : Nat)
    (hw:Windows d p h s) (ha:∀ j,j<h → a j≤9) :
    ∀ i,i<len p h s → columnSum (patch d a p h s) (len p h s) i=
      columnSum d (len p h s) i := by
  intro i hi
  let L:=len p h s
  let j:=L-1-i
  have hj:j<L:=by unfold j;omega
  have hji:L-1-j=i:=by unfold j;omega
  have h1:=(patch_balance d a p h s i hw ha hi).1
  have h2:=(patch_balance d a p h s j hw ha hj).1
  change patch d a p h s i+mask a p h j=d i+mask a p h i at h1
  change patch d a p h s j+mask a p h (L-1-j)=d j+mask a p h j at h2
  rw [hji] at h2
  change patch d a p h s i+patch d a p h s j=d i+d j
  omega

theorem patch_value (d a : Nat→Nat) (p h s : Nat)
    (hw:Windows d p h s) (ha:∀ j,j<h → a j≤9) :
    value (patch d a p h s) (len p h s)+10^s*value (reflected a h) h=
      value d (len p h s)+10^p*value a h := by
  have hv:=both_val a p h s
  rw [←hv.1,←hv.2,←value_add,←value_add]
  apply value_congr
  exact fun i hi=>(patch_balance d a p h s i hw ha hi).1

theorem same_next (d a : Nat→Nat) (p h s : Nat)
    (hw:Windows d p h s) (ha:∀ j,j<h → a j≤9) :
    step (value (patch d a p h s) (len p h s))=
      step (value d (len p h s)) := by
  have hb:∀ i,i<len p h s→patch d a p h s i≤9:=
    fun i hi=>(patch_balance d a p h s i hw ha hi).2
  have hl:0<patch d a p h s (len p h s-1):=by
    rw [(patch_ends d a p h s hw).2];exact hw.lead
  rw [step,step,reverse10_value _ _ hb (Or.inr hl),
    reverse10_value _ _ hw.bounded (Or.inr hw.lead),←value_add,←value_add]
  apply value_congr
  exact patch_columns d a p h s hw ha

theorem patch_safe_width (d a : Nat→Nat) (p h s : Nat)
    (hw:Windows d p h s) (ha:∀ j,j<h → a j≤9)
    (ho:(d 0+d (len p h s-1))%2=1) :
    10^(len p h s-1)≤value (patch d a p h s) (len p h s) ∧
    value (patch d a p h s) (len p h s)<10^(len p h s) ∧
    ¬Palindrome (value (patch d a p h s) (len p h s)) := by
  have hb:∀ i,i<len p h s→patch d a p h s i≤9:=
    fun i hi=>(patch_balance d a p h s i hw ha hi).2
  have he:=patch_ends d a p h s hw
  have hl:0<patch d a p h s (len p h s-1):=by
    rw [he.2];exact hw.lead
  have hL:0<len p h s:=by have :=hw.ppos;unfold len;omega
  refine ⟨value_ge_pow _ _ hL hl,value_lt_pow _ _ hb,?_⟩
  rw [palindrome_value_iff _ _ hb (Or.inr hl)]
  intro H
  have hf:=H 0 hL
  rw [show len p h s-1-0=len p h s-1 by omega,he.1,he.2] at hf
  omega

def capLen (t : Nat) := t+3
def Aword (t : Nat) := cat (blk 395) 3 (cat nineD (t-3) (blk 505))
def Bword (t : Nat) := reflected (Aword t) (capLen t)

private theorem lit395 : value (blk 395) 3=395 := by decide
private theorem lit505 : value (blk 505) 3=505 := by decide
private theorem rev395 : value (reflected (blk 395) 3) 3=593 := by decide
private theorem rev505 : value (reflected (blk 505) 3) 3=505 := by decide

theorem cap_bounded (t : Nat) (ht:3≤t) :
    (∀ i,i<capLen t→Aword t i≤9) ∧
    (∀ i,i<capLen t→Bword t i≤9) := by
  have h1:capLen t=3+((t-3)+3):=by unfold capLen;omega
  have ha:∀ i,i<capLen t→Aword t i≤9:=by
    rw [h1]
    unfold Aword
    exact catBound (blkBound 395 3) (catBound (by simp [nineD]) (blkBound 505 3))
  refine ⟨ha,?_⟩
  intro i hi
  unfold Bword reflected
  exact ha _ (by omega)

theorem cap_reverse (t : Nat) :
    ∀ i,i<capLen t → reflected (Bword t) (capLen t) i=Aword t i := by
  intro i hi
  unfold Bword reflected
  congr 1
  omega

theorem cap_values (t : Nat) (ht:3≤t) :
    value (Aword t) (capLen t)+605=506*10^t ∧
    value (Bword t) (capLen t)+495=594*10^t := by
  have hL:capLen t=3+((t-3)+3):=by unfold capLen;omega
  have hh:10^3*10^(t-3)=10^t:=by
    rw [←Nat.pow_add,show 3+(t-3)=t by omega]
  have h9:=nineVal (t-3)
  have h9r:=nineRev (t-3)
  have hmul:=congrArg (fun x=>10^3*x) h9
  simp only [Nat.mul_add,Nat.mul_one] at hmul
  rw [hh] at hmul
  have hmulr:=congrArg (fun x=>10^3*x) h9r
  simp only [Nat.mul_add,Nat.mul_one] at hmulr
  rw [hh] at hmulr
  constructor
  · rw [hL]
    simp only [Aword,valCat,lit395,lit505,Nat.mul_add,←Nat.mul_assoc,hh]
    omega
  · unfold Bword
    rw [hL]
    simp only [Aword,revValCat,rev395,rev505,Nat.pow_add,Nat.mul_add,←Nat.mul_assoc]
    omega

#print axioms cap_bounded
#print axioms cap_reverse
#print axioms cap_values
#print axioms patch_value
#print axioms same_next
#print axioms patch_safe_width
end Fusion196.AntiPlateauWindow
