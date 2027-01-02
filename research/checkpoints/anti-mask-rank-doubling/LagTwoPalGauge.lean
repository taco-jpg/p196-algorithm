import BinaryPalBorrowGauge
import P196.Foundations.SafeComponent

namespace Fusion196.LagTwoPalGauge
open Lychrel196 DecimalDigits
open Fusion196.BinaryPalBorrowGauge (shift shift_value padded_value value_lt_pow value_ge_pow)
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

def br (e : Nat→Nat) : Nat→Nat
  | 0 => 0
  | i+1 => if shift e 2 i < e i+br e i then 1 else 0

def digit (e : Nat→Nat) (i : Nat) := shift e 2 i+10*br e (i+1)-(e i+br e i)

theorem br_bit (e : Nat→Nat) (i : Nat) : br e i≤1 := by
  cases i with
  | zero => simp [br]
  | succ i => simp only [br];split <;> decide

private theorem sh_bound (e : Nat→Nat) (i : Nat) (he:∀ j,e j≤9) : shift e 2 i≤9 := by
  unfold shift
  split
  · exact he _
  · decide

theorem digit_balance (e : Nat→Nat) (i : Nat) (he:∀ j,e j≤9) :
    digit e i+e i+br e i=shift e 2 i+10*br e (i+1) := by
  have hs:=sh_bound e i he
  have hb:=br_bit e i
  have hh:=he i
  unfold digit
  simp only [br]
  split <;> omega

theorem digit_bound (e : Nat→Nat) (i : Nat) (he:∀ j,e j≤9) :
    digit e i≤9 := by
  have hs:=sh_bound e i he
  have hb:=br_bit e i
  have hh:=he i
  unfold digit
  simp only [br]
  split <;> omega

theorem balanced (e : Nat→Nat) (L : Nat) (he:∀ j,e j≤9) :
    value (digit e) L+value e L=value (shift e 2) L+br e L*10^L := by
  induction L with
  | zero => simp [value,br]
  | succ L ih =>
    have hh:=congrArg (fun z=>z*10^L) (digit_balance e L he)
    simp only [Nat.add_mul] at hh
    rw [show 10*br e (L+1)*10^L=br e (L+1)*10^(L+1) by rw [Nat.pow_succ];ac_rfl] at hh
    simp only [value]
    omega

structure FullWord (e : Nat→Nat) (t : Nat) : Prop where
  size : 2≤t
  bounded : ∀ i,e i≤9
  zero : ∀ i,t≤i → e i=0
  top : e (t-1)=1
  second : 0<e (t-2)
  low : e 0=4

theorem top_br (e : Nat→Nat) (t : Nat) (h:FullWord e t) :
    br e (t+1)=0 ∧ br e (t+2)=0 := by
  have hs:shift e 2 t=e (t-2):=by unfold shift;rw [if_pos h.size]
  have h1:br e (t+1)=0:=by
    simp only [br,hs,h.zero t (by omega)]
    have hb:=br_bit e t
    have hh:=h.second
    rw [if_neg (by omega)]
  have h2:shift e 2 (t+1)=1:=by
    unfold shift
    rw [if_pos (by have :=h.size;omega),show t+1-2=t-1 by omega,h.top]
  have h3:br e (t+2)=0:=by
    rw [show t+2=(t+1)+1 by omega,br,h2,h.zero (t+1) (by omega),h1]
    decide
  exact ⟨h1,h3⟩

theorem actual_value (e : Nat→Nat) (t : Nat) (h:FullWord e t) :
    value (digit e) (t+2)=99*value e t := by
  have hb:=balanced e (t+2) h.bounded
  rw [padded_value e t 2 h.zero,shift_value e t 2,(top_br e t h).2,Nat.zero_mul,Nat.add_zero] at hb
  change value (digit e) (t+2)+value e t=100*value e t at hb
  omega

theorem top_digit (e : Nat→Nat) (t : Nat) (h:FullWord e t) :
    digit e (t+2-1)=1 := by
  have hh:=top_br e t h
  have he:shift e 2 (t+1)=1:=by
    unfold shift
    rw [if_pos (by have :=h.size;omega),show t+1-2=t-1 by omega,h.top]
  rw [show t+2-1=t+1 by omega]
  unfold digit
  rw [he,h.zero (t+1) (by omega),hh.1,show (t+1)+1=t+2 by omega,hh.2]

theorem low_digit (e : Nat→Nat) (t : Nat) (h:FullWord e t) : digit e 0=6 := by
  have hs:shift e 2 0=0:=by simp [shift]
  simp [digit,br,hs,h.low]

theorem true_width (e : Nat→Nat) (t : Nat) (h:FullWord e t) :
    10^(t+1)≤99*value e t ∧ 99*value e t<10^(t+2) := by
  have hl:=value_ge_pow (digit e) (t+2) (by omega) (by rw [top_digit e t h];decide)
  have hh:=value_lt_pow (digit e) (t+2) (fun i _=>digit_bound e i h.bounded)
  rw [actual_value e t h] at hl hh
  exact ⟨by simpa only [show t+2-1=t+1 by omega] using hl,hh⟩

theorem safe (e : Nat→Nat) (t : Nat) (h:FullWord e t) :
    ¬Palindrome (99*value e t) := by
  rw [←actual_value e t h,palindrome_value_iff _ _
    (fun i _=>digit_bound e i h.bounded) (Or.inr (by rw [top_digit e t h];decide))]
  intro hp
  have hh:=hp 0 (by omega)
  rw [low_digit e t h,show t+2-1-0=t+2-1 by omega,top_digit e t h] at hh
  contradiction

private theorem paired_shift_balance (e f : Nat→Nat) (t i : Nat)
    (he:FullWord e t) (hf:FullWord f t) (hi:i<t+2)
    (hpal:∀ j,j<t → e j+f (t-1-j)=f j+e (t-1-j)) :
    e i+shift f 2 (t+2-1-i)=f i+shift e 2 (t+2-1-i) := by
  by_cases h:i<t
  · unfold shift
    rw [if_pos (by omega),if_pos (by omega),show t+2-1-i-2=t-1-i by omega]
    exact hpal i h
  · unfold shift
    rw [if_neg (by omega),if_neg (by omega),he.zero i (by omega),hf.zero i (by omega)]

theorem same_next (e f : Nat→Nat) (t : Nat)
    (he:FullWord e t) (hf:FullWord f t)
    (hb:∀ i,br e i=br f i)
    (hpal:∀ i,i<t → e i+f (t-1-i)=f i+e (t-1-i)) :
    step (99*value e t)=step (99*value f t) := by
  have hq:∀ i,i<t+2 → columnSum (digit e) (t+2) i=columnSum (digit f) (t+2) i := by
    intro i hi
    let j:=t+2-1-i
    have hji:t+2-1-j=i:=by unfold j;omega
    have h1:=paired_shift_balance e f t i he hf hi hpal
    have h2:=paired_shift_balance e f t j he hf (by unfold j;omega) hpal
    change e i+shift f 2 j=f i+shift e 2 j at h1
    rw [hji] at h2
    have a:=digit_balance e i he.bounded
    have b:=digit_balance e j he.bounded
    have c:=digit_balance f i hf.bounded
    have d:=digit_balance f j hf.bounded
    rw [←hb i,←hb (i+1)] at c
    rw [←hb j,←hb (j+1)] at d
    change digit e i+digit e j=digit f i+digit f j
    omega
  rw [←actual_value e t he,←actual_value f t hf,step,step,
    reverse10_value _ _ (fun i _=>digit_bound e i he.bounded) (Or.inr (by rw [top_digit e t he];decide)),
    reverse10_value _ _ (fun i _=>digit_bound f i hf.bounded) (Or.inr (by rw [top_digit f t hf];decide))]
  rw [←value_add,←value_add]
  apply value_congr
  exact hq

#print axioms same_next
#print axioms true_width
#print axioms safe
end Fusion196.LagTwoPalGauge