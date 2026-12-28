import P196.W20ScalarT240.Terminal5TenFourExcludedAlgebra
import P196.W20ScalarT240.Terminal9FiveThirteenActual
import P196.W20ScalarT240.Terminal5LowThirdObstructionAlgebra

/-! Actual phase5 [7,10,4] exclusion by exact early head constraints. -/
namespace W20ScalarT240.Terminal5TenFourExcluded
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

private theorem bit_cases (a : Nat) (ha : a≤1) : a=0 ∨ a=1 := by omega
private theorem six_bit_bound (a : Nat) (ha : a≤1) : 6+a≤8 := by omega

theorem caps_phase8_114_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 3≤width)
    (p : Nat) (hp : p≤18)
    (hentry : (rows.getD (base+8) []).take 3=[1,14,p]) : False := by
  obtain ⟨c,_ca,e8⟩ := caps_forward_prefix width rows hc base hb
    8 (by decide) 3 (by decide) hw 1 (by decide)
  have cb : c.val≤1 := Nat.le_of_lt_succ c.isLt
  have q9 : (rows.getD (base+9) []).take 1=[6] := by
    change (rows.getD (base+9) []).take 1=
      (step 8 ((rows.getD (base+8) []).take 3) c.val).take 1 at e8
    rw [hentry,step8_114_head p c.val hp cb] at e8
    exact e8
  have hd := caps_head_domain width rows hc (base+9) (phase_lt base 9 hb (by decide))
  have dom : headDomain (base+9)=[5] := by
    rcases hb with rfl | rfl | rfl <;> rfl
  have actual : headDigit (rows.getD (base+9) [])=5 := by
    simpa only [dom,List.mem_singleton] using hd
  have out : headDigit ((rows.getD (base+9) []).take 1)=6 := congrArg headDigit q9
  rw [take_head _ 1 (by decide)] at out
  exact (by decide : (6:Nat)≠5) (out.symm.trans actual)

#print axioms caps_phase8_114_excluded

theorem caps_phase9_five_low_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 2≤width)
    (v : Nat) (hv : v≤8)
    (hentry : (rows.getD (base+9) []).take 2=[5,v]) : False := by
  obtain ⟨c,_ca,e9⟩ := caps_forward_prefix width rows hc base hb
    9 (by decide) 2 (by decide) hw 1 (by decide)
  have cb : c.val≤1 := Nat.le_of_lt_succ c.isLt
  have q10 : (rows.getD (base+10) []).take 1=[10] := by
    change (rows.getD (base+10) []).take 1=
      (step 9 ((rows.getD (base+9) []).take 2) c.val).take 1 at e9
    rw [hentry,Terminal5LowThirdObstruction.step9_five_low_head v c.val hv cb] at e9
    exact e9
  have hd := caps_head_domain width rows hc (base+10) (phase_lt base 10 hb (by decide))
  have dom : headDomain (base+10)=[11] := by
    rcases hb with rfl | rfl | rfl <;> rfl
  have actual : headDigit (rows.getD (base+10) [])=11 := by
    simpa only [dom,List.mem_singleton] using hd
  have out : headDigit ((rows.getD (base+10) []).take 1)=10 := congrArg headDigit q10
  rw [take_head _ 1 (by decide)] at out
  exact (by decide : (10:Nat)≠11) (out.symm.trans actual)

#print axioms caps_phase9_five_low_excluded

theorem caps_phase5_7104_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 3≤width)
    (hentry : (rows.getD (base+5) []).take 3=[7,10,4]) : False := by
  have hw2 : 2≤width := Nat.le_trans (by decide : 2≤3) hw
  obtain ⟨a,_aa,e5⟩ := caps_forward_prefix width rows hc base hb
    5 (by decide) 3 (by decide) hw 3 (by decide)
  obtain ⟨b,_ba,e6⟩ := caps_forward_prefix width rows hc base hb
    6 (by decide) 3 (by decide) hw 3 (by decide)
  obtain ⟨c,_ca,e7⟩ := caps_forward_prefix width rows hc base hb
    7 (by decide) 3 (by decide) hw 3 (by decide)
  obtain ⟨d,_da,e8⟩ := caps_forward_prefix width rows hc base hb
    8 (by decide) 3 (by decide) hw 2 (by decide)
  have ab : a.val≤1 := Nat.le_of_lt_succ a.isLt
  have bb : b.val≤1 := Nat.le_of_lt_succ b.isLt
  have cb : c.val≤1 := Nat.le_of_lt_succ c.isLt
  have db : d.val≤1 := Nat.le_of_lt_succ d.isLt
  change (rows.getD (base+6) []).take 3=
    (step 5 ((rows.getD (base+5) []).take 3) a.val).take 3 at e5
  change (rows.getD (base+7) []).take 3=
    (step 6 ((rows.getD (base+6) []).take 3) b.val).take 3 at e6
  change (rows.getD (base+8) []).take 3=
    (step 7 ((rows.getD (base+7) []).take 3) c.val).take 3 at e7
  change (rows.getD (base+9) []).take 2=
    (step 8 ((rows.getD (base+8) []).take 3) d.val).take 2 at e8
  rw [hentry,step5_7104 a.val ab] at e5
  rcases bit_cases a.val ab with az | ao
  · have q6 : (rows.getD (base+6) []).take 3=[15,0,9] := by
      simpa only [az] using e5
    rw [q6,step6_1509 b.val bb] at e6
    rcases bit_cases b.val bb with bz | bo
    · have q7 : (rows.getD (base+7) []).take 3=[10,6,9] := by
        simpa only [bz] using e6
      rw [q7] at e7
      rcases bit_cases c.val cb with cz | co
      · rw [cz,step7_1069_zero] at e7
        have q8 : (rows.getD (base+8) []).take 3=[1,13,18] := e7
        rw [q8,step8_11318 d.val db] at e8
        have q9 : (rows.getD (base+9) []).take 2=[5,13] := e8
        exact Terminal9FiveThirteen.caps_phase9_513_excluded width rows hc base hb hw2 q9
      · rw [co,step7_1069_one] at e7
        have q8 : (rows.getD (base+8) []).take 3=[1,14,9] := e7
        exact caps_phase8_114_excluded width rows hc base hb hw 9 (by decide) q8
    · have q7 : (rows.getD (base+7) []).take 3=[10,6,10] := by
        simpa only [bo] using e6
      rw [q7,step7_10610 c.val cb] at e7
      have q8 : (rows.getD (base+8) []).take 3=[1,14,c.val] := e7
      exact caps_phase8_114_excluded width rows hc base hb hw c.val
        (Nat.le_trans cb (by decide : 1≤18)) q8
  · have q6 : (rows.getD (base+6) []).take 3=[15,0,10] := by
      simpa only [ao] using e5
    rw [q6,step6_15010 b.val bb] at e6
    have q7 : (rows.getD (base+7) []).take 3=[10,6,1] := e6
    rw [q7,step7_1061 c.val cb] at e7
    have q8 : (rows.getD (base+8) []).take 3=[1,13,2+c.val] := e7
    rw [q8,step8_1132 c.val d.val cb db] at e8
    have q9 : (rows.getD (base+9) []).take 2=[5,6+c.val] := e8
    exact caps_phase9_five_low_excluded width rows hc base hb hw2
      (6+c.val) (six_bit_bound c.val cb) q9

#print axioms caps_phase5_7104_excluded
end W20ScalarT240.Terminal5TenFourExcluded
