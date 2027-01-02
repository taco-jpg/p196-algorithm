import BinaryPalBorrowGauge
import P196.Foundations.SafeComponent

namespace Fusion196.BinaryPalBorrowWord
open Lychrel196 DecimalDigits Fusion196.BinaryPalBorrowGauge
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Numerical reversed borrow word; its top padded digit is borrow zero. -/
def B (c : Nat → Nat) (t r : Nat) :=
  value (reflected (borrow c r) (t+r)) (t+r)

theorem reflected_borrow_next (c : Nat → Nat) (r L : Nat)
    (hL : borrow c r L=0) :
    value (reflected (fun i=>borrow c r (i+1)) L) L =
      10*value (reflected (borrow c r) L) L := by
  have h1:=reflected_value_shift (borrow c r) L
  rw [show borrow c r 0=0 by rfl,Nat.zero_mul,Nat.add_zero] at h1
  have h2:=value_shift (reflected (borrow c r) (L+1)) L
  have ht : value (fun i=>reflected (borrow c r) (L+1) (i+1)) L =
      value (reflected (borrow c r) L) L := by
    apply value_congr
    intro i hi
    simp only [reflected]
    congr 1
    omega
  rw [ht,show reflected (borrow c r) (L+1) 0=borrow c r L by simp [reflected],
    hL,Nat.zero_add] at h2
  rw [h1] at h2
  exact h2

theorem reflected_digit_balance (c : Nat → Nat) (t r : Nat)
    (hc : ∀ j,c j≤1) (hz : ∀ j,t≤j → c j=0)
    (hp : ∀ j,j<t → c j=c (t-1-j)) :
    value (reflected (digit c r 1) (t+r)) (t+r)+
      value (shift c r) (t+r)+B c t r =
      value c (t+r)+
      10*value (reflected (fun i=>borrow c r (i+1)) (t+r)) (t+r) := by
  let L:=t+r
  let d:=digit c r 1
  let b:=borrow c r
  let s:=shift c r
  have hpoint : ∀ i,i<L → reflected d L i+s i+reflected b L i =
      c i+10*reflected (fun j=>b (j+1)) L i := by
    intro i hi
    have h:=digit_balance c r 1 (L-1-i) hc (Or.inl rfl)
    simp only [Nat.one_mul] at h
    change reflected d L i+reflected c L i+reflected b L i=
      reflected s L i+10*reflected (fun j=>b (j+1)) L i at h
    have h1 : reflected c L i=s i := reflected_c c t r i hz hp hi
    have h2 : reflected s L i=c i := reflected_shift c t r i hz hp hi
    rw [h1,h2] at h
    exact h
  have hv:=value_congr
    (fun i=>reflected d L i+s i+reflected b L i)
    (fun i=>c i+10*reflected (fun j=>b (j+1)) L i) L hpoint
  simp only [value_add,AstraModular.value_scale] at hv
  exact hv

theorem step_borrow_word (c : Nat → Nat) (t r : Nat)
    (ht : 2≤t) (hr : 0<r)
    (hc : ∀ j,c j≤1) (hz : ∀ j,t≤j → c j=0)
    (hp : ∀ j,j<t → c j=c (t-1-j)) (hl : c (t-1)=1)
    (hw : 10^(t+r-1)≤N c t r) :
    step (N c t r)=99*B c t r := by
  let L:=t+r
  let d:=digit c r 1
  have h1:=value_balanced c r 1 L hc (Or.inl rfl)
  have h2 : borrow c r L=0 := top_borrow c t r ht hr hz hl
  rw [h2] at h1
  simp only [Nat.one_mul,Nat.zero_mul,Nat.add_zero] at h1
  have h3:=reflected_digit_balance c t r hc hz hp
  have h4:=reflected_borrow_next c r L h2
  change value (reflected (fun i=>borrow c r (i+1)) L) L=10*B c t r at h4
  change value (reflected d L) L+value (shift c r) L+B c t r=
      value c L+10*value (reflected (fun i=>borrow c r (i+1)) L) L at h3
  rw [h4] at h3
  have hcanon:Canonical (N c t r) d L :=
    (binary_pal_mask_gauge c t r ht hr hc hz hp hl hw).1
  rw [←hcanon.2.2.2,step,reverse10_value d L hcanon.2.1 (Or.inr hcanon.2.2.1)]
  change value d L+value (reflected d L) L=99*B c t r
  change value d L+value c L=value (shift c r) L at h1
  omega

theorem mask_connected (c : Nat → Nat) (t r : Nat)
    (ht : 2≤t) (hr : 0<r)
    (hc : ∀ j,c j≤1) (hz : ∀ j,t≤j → c j=0)
    (hp : ∀ j,j<t → c j=c (t-1-j)) (hl : c (t-1)=1)
    (hw : 10^(t+r-1)≤N c t r) :
    SafeComponent.Connected step Palindrome (N c t r) (9*N c t r) := by
  obtain ⟨_,_,_,hs,hN,h9,_,_⟩:=binary_pal_mask_gauge c t r ht hr hc hz hp hl hw
  apply SafeComponent.Connected.backward
  · rw [←hs]
    exact SafeComponent.Connected.forward SafeComponent.Connected.refl hN
  · exact h9

#print axioms mask_connected
#print axioms reflected_borrow_next
#print axioms reflected_digit_balance
#print axioms step_borrow_word
end Fusion196.BinaryPalBorrowWord
