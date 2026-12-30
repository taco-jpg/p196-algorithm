import P196.W20ScalarT240.Terminal17RemainingFutureAlgebra
import P196.W20ScalarT240.Terminal17ThreeFutureActual
import P196.W20ScalarT240.ExceptionalHead
import P196.W20ScalarT240.ActualPrefixForward
import P196.W20ScalarT240.ColumnNormalization

/-! The remaining phase17 family preserves eight distinct actual suffixes.
The established bulk-head theorem supplies head25=8 and selects the true
phase21 cut2 inlet. No independent head or carry premise is added. -/
namespace W20ScalarT240.Terminal17RemainingFuture
open ExceptionalPrefix ActualPrefixForward Terminal76Boundary ColumnNormalization
open Terminal17ThreeFuture
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

private theorem take_head (q : List Nat) (n : Nat) (hn : 0<n) :
    headDigit (q.take n)=headDigit q := by
  cases n with
  | zero => omega
  | succ n => cases q <;> rfl

private theorem phase_lt (base t : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (ht : t≤25) : base+t<240 := by omega

def ActualRemainingProfile (rows : List (List Nat)) (base r : Nat) : Prop :=
  highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 3=
    (if r=9 then 0 else 1) ∧
  highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 2=1 ∧
  highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 2=1 ∧
  (rows.getD (base+18) []).take 3=[1,15,if r=2 then 4 else if r=6 then 13 else 18] ∧
  (rows.getD (base+19) []).take 3=[6,7,if r=9 then 15 else 10] ∧
  (rows.getD (base+20) []).take 3=[12,15,if r=9 then 10 else 1] ∧
  (rows.getD (base+21) []).take 2=[9,7] ∧
  (rows.getD (base+22) []).take 2=[18,15] ∧
  (rows.getD (base+23) []).take 2=[16,15] ∧
  (rows.getD (base+24) []).take 2=[14,12] ∧
  (rows.getD (base+25) []).take 1=[8]

theorem caps_phase17_remaining_future
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 3≤width)
    (r : Nat) (hentry : (rows.getD (base+17) []).take 3=[10,7,r])
    (hcases :
      (r=2 ∧ highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 3=0) ∨
      (r=6 ∧ highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 3=1) ∨
      (r=9 ∧ highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 3=0)) :
    ActualRemainingProfile rows base r := by
  have hw2 : 2≤width := Nat.le_trans (by decide : 2≤3) hw
  have rb : r≤18 := by
    rcases hcases with ⟨hr,_⟩ | ⟨hr,_⟩ | ⟨hr,_⟩ <;> omega
  let K : Fin 19 := 7
  let R : Fin 19 := ⟨r,Nat.lt_succ_of_le rb⟩
  obtain ⟨a,aa,e17⟩ := caps_forward_prefix width rows hc base hb
    17 (by decide) 3 (by decide) hw 3 (by decide)
  have q18 : (rows.getD (base+18) []).take 3=row18 K R a := by
    change (rows.getD (base+18) []).take 3=
      (step 17 ((rows.getD (base+17) []).take 3) a.val).take 3 at e17
    simpa only [hentry,row18] using e17
  obtain ⟨b,ba,e18⟩ := caps_forward_prefix width rows hc base hb
    18 (by decide) 3 (by decide) hw 3 (by decide)
  have q19 : (rows.getD (base+19) []).take 3=row19 K R a b := by
    change (rows.getD (base+19) []).take 3=
      (step 18 ((rows.getD (base+18) []).take 3) b.val).take 3 at e18
    simpa only [q18,row19] using e18
  obtain ⟨c,ca,e19⟩ := caps_forward_prefix width rows hc base hb
    19 (by decide) 3 (by decide) hw 3 (by decide)
  have q20 : (rows.getD (base+20) []).take 3=row20 K R a b c := by
    change (rows.getD (base+20) []).take 3=
      (step 19 ((rows.getD (base+19) []).take 3) c.val).take 3 at e19
    simpa only [q19,row20] using e19
  obtain ⟨d,da,e20⟩ := caps_forward_prefix width rows hc base hb
    20 (by decide) 3 (by decide) hw 2 (by decide)
  have q21 : (rows.getD (base+21) []).take 2=row21 K R a b c d := by
    change (rows.getD (base+21) []).take 2=
      (step 20 ((rows.getD (base+20) []).take 3) d.val).take 2 at e20
    simpa only [q20,row21] using e20
  obtain ⟨e,ea,e21⟩ := caps_forward_prefix width rows hc base hb
    21 (by decide) 2 (by decide) hw2 2 (by decide)
  have q22 : (rows.getD (base+22) []).take 2=row22 K R a b c d e := by
    change (rows.getD (base+22) []).take 2=
      (step 21 ((rows.getD (base+21) []).take 2) e.val).take 2 at e21
    simpa only [q21,row22] using e21
  obtain ⟨f,fa,e22⟩ := caps_forward_prefix width rows hc base hb
    22 (by decide) 2 (by decide) hw2 2 (by decide)
  have q23 : (rows.getD (base+23) []).take 2=row23 K R a b c d e f := by
    change (rows.getD (base+23) []).take 2=
      (step 22 ((rows.getD (base+22) []).take 2) f.val).take 2 at e22
    simpa only [q22,row23] using e22
  obtain ⟨g,ga,e23⟩ := caps_forward_prefix width rows hc base hb
    23 (by decide) 2 (by decide) hw2 2 (by decide)
  have q24 : (rows.getD (base+24) []).take 2=row24 K R a b c d e f g := by
    change (rows.getD (base+24) []).take 2=
      (step 23 ((rows.getD (base+23) []).take 2) g.val).take 2 at e23
    simpa only [q23,row24] using e23
  obtain ⟨h,ha,e24⟩ := caps_forward_prefix width rows hc base hb
    24 (by decide) 2 (by decide) hw2 1 (by decide)
  have q25 : (rows.getD (base+25) []).take 1=row25 K R a b c d e f g h := by
    change (rows.getD (base+25) []).take 1=
      (step 24 ((rows.getD (base+24) []).take 2) h.val).take 1 at e24
    simpa only [q24,row25] using e24
  have acut : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 3=a.val :=
    aa.symm
  have entry : (R.val=2 ∧ a.val=0) ∨ (R.val=6 ∧ a.val=1) ∨ (R.val=9 ∧ a.val=0) := by
    rcases hcases with ⟨hr,ha⟩ | ⟨hr,ha⟩ | ⟨hr,ha⟩
    · exact Or.inl ⟨hr,acut.symm.trans ha⟩
    · exact Or.inr (Or.inl ⟨hr,acut.symm.trans ha⟩)
    · exact Or.inr (Or.inr ⟨hr,acut.symm.trans ha⟩)
  have not45 : (base+25)%80≠45 := by
    rcases hb with rfl | rfl | rfl <;> decide
  have bulk := caps_head_bulk_except45 width rows hc (base+25)
    (phase_lt base 25 hb (by decide)) not45
  have rooted : (leftRow (base+25)).getD (cut (base+25)%20) 0=8 := by
    rcases hb with rfl | rfl | rfl <;> rfl
  have actual25 : headDigit (rows.getD (base+25) [])=8 := bulk.trans rooted
  have eq25 := congrArg headDigit q25
  rw [take_head _ 1 (by decide)] at eq25
  have finite25 : headDigit (row25 K R a b c d e f g h)=8 :=
    eq25.symm.trans actual25
  have result := remaining_future_head_eight R a b c d e f g h entry finite25
  rcases result with ⟨⟨cc,g1,p18,p19,p20,p21,p22,p23,p24,p25⟩,e1⟩
  refine ⟨ca.symm.trans cc,ea.symm.trans e1,ga.symm.trans g1,
    q18.trans p18,q19.trans p19,q20.trans p20,q21.trans p21,?_,?_,?_,?_⟩
  · simpa only [e1] using q22.trans p22
  · simpa only [e1] using q23.trans p23
  · simpa only [e1] using q24.trans p24
  · simpa only [e1] using q25.trans p25

theorem caps_phase17_1072_future
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 3≤width)
    (hentry : (rows.getD (base+17) []).take 3=[10,7,2]) :
    ActualRemainingProfile rows base 2 := by
  have prior := caps_phase17_seven_third_profile width rows hc base hb hw 2 hentry
  have hcut : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 3=0 := by
    unfold SevenProfile at prior
    omega
  exact caps_phase17_remaining_future width rows hc base hb hw 2 hentry
    (Or.inl ⟨rfl,hcut⟩)

theorem caps_phase17_1076_one_future
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 3≤width)
    (hentry : (rows.getD (base+17) []).take 3=[10,7,6])
    (hcut : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 3=1) :
    ActualRemainingProfile rows base 6 := by
  exact caps_phase17_remaining_future width rows hc base hb hw 6 hentry
    (Or.inr (Or.inl ⟨rfl,hcut⟩))

theorem caps_phase17_1079_future
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 3≤width)
    (hentry : (rows.getD (base+17) []).take 3=[10,7,9]) :
    ActualRemainingProfile rows base 9 := by
  have prior := caps_phase17_seven_third_profile width rows hc base hb hw 9 hentry
  have hcut : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 3=0 := by
    unfold SevenProfile at prior
    omega
  exact caps_phase17_remaining_future width rows hc base hb hw 9 hentry
    (Or.inr (Or.inr ⟨rfl,hcut⟩))

#print axioms caps_phase17_remaining_future
#print axioms caps_phase17_1072_future
#print axioms caps_phase17_1076_one_future
#print axioms caps_phase17_1079_future
end W20ScalarT240.Terminal17RemainingFuture
