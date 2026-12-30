import P196.W20ScalarT240.Terminal5TenThreeZeroAlgebra
import P196.W20ScalarT240.Terminal9FiveThirteenActual

/-! Actual phase5 fourth-zero obstruction with all SAME row transitions. -/
namespace W20ScalarT240.Terminal5TenThreeZero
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

private theorem phase13_lt (base : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) : base+13<240 := by omega

theorem caps_phase11_11_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 2≤width)
    (hentry : (rows.getD (base+11) []).take 2=[1,1]) : False := by
  obtain ⟨g,_ga,e11⟩ := caps_forward_prefix width rows hc base hb
    11 (by decide) 2 (by decide) hw 2 (by decide)
  have gb : g.val≤1 := Nat.le_of_lt_succ g.isLt
  have q12 : (rows.getD (base+12) []).take 2=[3,2+g.val] := by
    change (rows.getD (base+12) []).take 2=
      (step 11 ((rows.getD (base+11) []).take 2) g.val).take 2 at e11
    rw [hentry,step11_one g.val gb] at e11
    exact e11
  obtain ⟨h,_ha,e12⟩ := caps_forward_prefix width rows hc base hb
    12 (by decide) 2 (by decide) hw 1 (by decide)
  have hbd : h.val≤1 := Nat.le_of_lt_succ h.isLt
  have q13 : (rows.getD (base+13) []).take 1=[5+g.val] := by
    change (rows.getD (base+13) []).take 1=
      (step 12 ((rows.getD (base+12) []).take 2) h.val).take 1 at e12
    rw [q12,step12_low g.val h.val gb hbd] at e12
    exact e12
  have hd13 := caps_head_domain width rows hc (base+13) (phase13_lt base hb)
  have dom13 : headDomain (base+13)=[8] := by
    rcases hb with rfl | rfl | rfl <;> rfl
  have actual13 : headDigit (rows.getD (base+13) [])=8 := by
    simpa only [dom13,List.mem_singleton] using hd13
  have out13 : headDigit ((rows.getD (base+13) []).take 1)=5+g.val :=
    congrArg headDigit q13
  rw [take_head _ 1 (by decide)] at out13
  exact low_head_ne_eight g.val gb (out13.symm.trans actual13)

#print axioms caps_phase11_11_excluded

theorem caps_phase10_119low_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 3≤width)
    (u : Nat) (hu : u≤7)
    (hentry : (rows.getD (base+10) []).take 3=[11,9,u]) : False := by
  obtain ⟨f,_fa,e10⟩ := caps_forward_prefix width rows hc base hb
    10 (by decide) 3 (by decide) hw 2 (by decide)
  have fb : f.val≤1 := Nat.le_of_lt_succ f.isLt
  have q11 : (rows.getD (base+11) []).take 2=[1,1] := by
    change (rows.getD (base+11) []).take 2=
      (step 10 ((rows.getD (base+10) []).take 3) f.val).take 2 at e10
    rw [hentry,step10_low u f.val hu fb] at e10
    exact e10
  exact caps_phase11_11_excluded width rows hc base hb
    (Nat.le_trans (by decide : 2≤3) hw) q11

#print axioms caps_phase10_119low_excluded

theorem caps_phase5_71030_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 4≤width)
    (hentry : (rows.getD (base+5) []).take 4=[7,10,3,0]) : False := by
  obtain ⟨a,_aa,e5⟩ := caps_forward_prefix width rows hc base hb
    5 (by decide) 4 (by decide) hw 4 (by decide)
  have ab : a.val≤1 := Nat.le_of_lt_succ a.isLt
  have q6 : (rows.getD (base+6) []).take 4=[15,0,7,a.val] := by
    change (rows.getD (base+6) []).take 4=
      (step 5 ((rows.getD (base+5) []).take 4) a.val).take 4 at e5
    rw [hentry,step5_zero a.val ab] at e5
    exact e5
  obtain ⟨b,_ba,e6⟩ := caps_forward_prefix width rows hc base hb
    6 (by decide) 4 (by decide) hw 4 (by decide)
  have bb : b.val≤1 := Nat.le_of_lt_succ b.isLt
  have q7 : (rows.getD (base+7) []).take 4=[10,6,7,7+a.val] := by
    change (rows.getD (base+7) []).take 4=
      (step 6 ((rows.getD (base+6) []).take 4) b.val).take 4 at e6
    rw [q6,step6_zero a.val b.val ab bb] at e6
    exact e6
  obtain ⟨c,_ca,e7⟩ := caps_forward_prefix width rows hc base hb
    7 (by decide) 4 (by decide) hw 4 (by decide)
  have cb : c.val≤1 := Nat.le_of_lt_succ c.isLt
  have q8 : (rows.getD (base+8) []).take 4=[1,13,14,14+2*a.val+c.val] := by
    change (rows.getD (base+8) []).take 4=
      (step 7 ((rows.getD (base+7) []).take 4) c.val).take 4 at e7
    rw [q7,step7_zero a.val c.val ab cb] at e7
    exact e7
  obtain ⟨d,_da,e8⟩ := caps_forward_prefix width rows hc base hb
    8 (by decide) 4 (by decide) hw 3 (by decide)
  have db : d.val≤1 := Nat.le_of_lt_succ d.isLt
  have q9 : (rows.getD (base+9) []).take 3=[5,9,10+2*a.val+c.val] := by
    change (rows.getD (base+9) []).take 3=
      (step 8 ((rows.getD (base+8) []).take 4) d.val).take 3 at e8
    rw [q8,step8_zero a.val c.val d.val ab cb db] at e8
    exact e8
  obtain ⟨e,_ea,e9⟩ := caps_forward_prefix width rows hc base hb
    9 (by decide) 3 (by decide) (Nat.le_trans (by decide : 3≤4) hw) 3 (by decide)
  have eb : e.val≤1 := Nat.le_of_lt_succ e.isLt
  have q10 : (rows.getD (base+10) []).take 3=[11,9,4*a.val+2*c.val+e.val] := by
    change (rows.getD (base+10) []).take 3=
      (step 9 ((rows.getD (base+9) []).take 3) e.val).take 3 at e9
    rw [q9,step9_zero a.val c.val e.val ab cb eb] at e9
    exact e9
  have low : 4*a.val+2*c.val+e.val≤7 := by omega
  exact caps_phase10_119low_excluded width rows hc base hb
    (Nat.le_trans (by decide : 3≤4) hw) (4*a.val+2*c.val+e.val) low q10

#print axioms caps_phase5_71030_excluded
end W20ScalarT240.Terminal5TenThreeZero
