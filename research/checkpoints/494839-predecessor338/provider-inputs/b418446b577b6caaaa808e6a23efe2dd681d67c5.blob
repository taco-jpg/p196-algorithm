import P196.W20ScalarT240.Terminal11OneTwoNineExcluded
import P196.W20ScalarT240.Terminal5TenThreeZeroActual

/-! The accepted phase11 lower bound excludes every actual phase10 [11,9,u]. -/
namespace W20ScalarT240.Terminal10ElevenNineExcluded
open ExceptionalPrefix ActualPrefixForward Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

theorem step10_nine (u c : Nat) (hu : u≤18) (hc : c≤1) :
    step 10 [11,9,u] c=
      [1,1+(u+c)/10,(u+1)%10+(9+(u+c)/10)%10] := by
  change [1,0+(11+(9+(u+c)/10)/10)%10,(u+1)%10+(9+(u+c)/10)%10]=_
  have q : (u+c)/10≤1 := by omega
  have h : (9+(u+c)/10)/10=(u+c)/10 := by omega
  have r : (11+(u+c)/10)%10=1+(u+c)/10 := by omega
  rw [h,r,Nat.zero_add]

private theorem cut_cases (u c : Nat) (hu : u≤18) (hc : c≤1) :
    (u+c)/10=0 ∨ (u+c)/10=1 := by omega

theorem caps_phase10_119_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 3≤width)
    (u : Nat) (hu : u≤18)
    (hentry : (rows.getD (base+10) []).take 3=[11,9,u]) : False := by
  obtain ⟨c,_ca,e10⟩ := caps_forward_prefix width rows hc base hb
    10 (by decide) 3 (by decide) hw 3 (by decide)
  have cb : c.val≤1 := Nat.le_of_lt_succ c.isLt
  change (rows.getD (base+11) []).take 3=
    (step 10 ((rows.getD (base+10) []).take 3) c.val).take 3 at e10
  rw [hentry,step10_nine u c.val hu cb] at e10
  rcases cut_cases u c.val hu cb with zero | one
  · have q11 : (rows.getD (base+11) []).take 2=[1,1] := by
      have h := congrArg (fun q : List Nat => q.take 2) e10
      simpa only [zero,List.take_take] using h
    exact Terminal5TenThreeZero.caps_phase11_11_excluded width rows hc base hb
      (Nat.le_trans (by decide : 2≤3) hw) q11
  · have q11 : (rows.getD (base+11) []).take 3=[1,2,(u+1)%10] := by
      simpa only [one,Nat.add_zero] using e10
    have low := Terminal11OneTwoNineExcluded.caps_phase11_12_third_at_least_ten
      width rows hc base hb hw ((u+1)%10) q11
    have high := Nat.mod_lt (u+1) (by decide : 0<10)
    omega

#print axioms step10_nine
#print axioms caps_phase10_119_excluded
end W20ScalarT240.Terminal10ElevenNineExcluded
