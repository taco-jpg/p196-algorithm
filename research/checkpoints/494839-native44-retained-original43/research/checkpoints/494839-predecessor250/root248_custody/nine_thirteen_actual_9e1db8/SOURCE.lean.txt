import P196.W20ScalarT240.Terminal9FiveThirteenAlgebra
import P196.W20ScalarT240.Terminal5SevenSecond

/-! Actual phase9 [5,13] exclusion, retaining every actual early edge. -/
namespace W20ScalarT240.Terminal9FiveThirteen
open ExceptionalPrefix ActualPrefixForward Terminal76Boundary PrefixNextBaseTransport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
set_option profiler true
set_option profiler.threshold 100

private theorem take_head (q : List Nat) (n : Nat) (hn : 0<n) :
    headDigit (q.take n)=headDigit q := by
  cases n with
  | zero => omega
  | succ n => cases q <;> rfl

private theorem phase_lt (base t : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (ht : t≤13) : base+t<240 := by omega

theorem caps_phase9_513_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 2≤width)
    (hentry : (rows.getD (base+9) []).take 2=[5,13]) : False := by
  obtain ⟨a,_aa,e9⟩ := caps_forward_prefix width rows hc base hb
    9 (by decide) 2 (by decide) hw 2 (by decide)
  have ab : a.val≤1 := Nat.le_of_lt_succ a.isLt
  have q10 : (rows.getD (base+10) []).take 2=[11,6+a.val] := by
    change (rows.getD (base+10) []).take 2=
      (step 9 ((rows.getD (base+9) []).take 2) a.val).take 2 at e9
    rw [hentry,step9_513 a.val ab] at e9
    exact e9
  obtain ⟨b,_ba,e10⟩ := caps_forward_prefix width rows hc base hb
    10 (by decide) 2 (by decide) hw 2 (by decide)
  have bb : b.val≤1 := Nat.le_of_lt_succ b.isLt
  have q11 : (rows.getD (base+11) []).take 2=[1,8+a.val] := by
    change (rows.getD (base+11) []).take 2=
      (step 10 ((rows.getD (base+10) []).take 2) b.val).take 2 at e10
    rw [q10,step10_116 a.val b.val ab bb] at e10
    exact e10
  obtain ⟨c,_ca,e11⟩ := caps_forward_prefix width rows hc base hb
    11 (by decide) 2 (by decide) hw 2 (by decide)
  have cb : c.val≤1 := Nat.le_of_lt_succ c.isLt
  change (rows.getD (base+12) []).take 2=
    (step 11 ((rows.getD (base+11) []).take 2) c.val).take 2 at e11
  rw [q11] at e11
  have q12raw : (rows.getD (base+12) []).take 2=
      [3+(8+a.val+c.val)/10,(8+a.val)%10+(8+a.val+c.val)%10] := by
    rw [step11_18_raw a.val c.val ab cb] at e11
    exact e11
  have hd12 := caps_head_domain width rows hc (base+12) (phase_lt base 12 hb (by decide))
  have dom12 : headDomain (base+12)=[3] := by
    rcases hb with rfl | rfl | rfl <;> rfl
  have actual12 : headDigit (rows.getD (base+12) [])=3 := by
    simpa only [dom12,List.mem_singleton] using hd12
  have out12 : headDigit ((rows.getD (base+12) []).take 2)=3+(8+a.val+c.val)/10 :=
    congrArg headDigit q12raw
  rw [take_head _ 2 (by decide)] at out12
  have cut : (8+a.val+c.val)/10=0 :=
    Nat.add_left_cancel (show 3+(8+a.val+c.val)/10=3+0 from out12.symm.trans actual12)
  have q12 : (rows.getD (base+12) []).take 2=[3,16+2*a.val+c.val] := by
    rw [step11_18_zero a.val c.val ab cb cut] at e11
    exact e11
  obtain ⟨d,_da,e12⟩ := caps_forward_prefix width rows hc base hb
    12 (by decide) 2 (by decide) hw 1 (by decide)
  have db : d.val≤1 := Nat.le_of_lt_succ d.isLt
  have q13 : (rows.getD (base+13) []).take 1=[10+2*a.val+c.val] := by
    change (rows.getD (base+13) []).take 1=
      (step 12 ((rows.getD (base+12) []).take 2) d.val).take 1 at e12
    rw [q12,step12_3high a.val c.val d.val ab cb db cut] at e12
    exact e12
  have hd13 := caps_head_domain width rows hc (base+13) (phase_lt base 13 hb (by decide))
  have dom13 : headDomain (base+13)=[8] := by
    rcases hb with rfl | rfl | rfl <;> rfl
  have actual13 : headDigit (rows.getD (base+13) [])=8 := by
    simpa only [dom13,List.mem_singleton] using hd13
  have out13 : headDigit ((rows.getD (base+13) []).take 1)=10+2*a.val+c.val :=
    congrArg headDigit q13
  rw [take_head _ 1 (by decide)] at out13
  exact high_head_ne_eight a.val c.val (out13.symm.trans actual13)

#print axioms caps_phase9_513_excluded
end W20ScalarT240.Terminal9FiveThirteen
