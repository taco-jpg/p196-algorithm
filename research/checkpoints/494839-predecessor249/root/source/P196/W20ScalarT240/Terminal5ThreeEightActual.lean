import P196.W20ScalarT240.Terminal5ThreeEightGate
import P196.W20ScalarT240.Terminal11OneTwoNineExcluded

/-! Attach the checked scalar certificate to the SAME actual row/carry family. -/
namespace W20ScalarT240.Terminal5ThreeFourthGate
open ExceptionalPrefix ActualPrefixForward Terminal76Boundary ColumnNormalization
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

private theorem take_getD (q : List Nat) (n i : Nat) (hi : i<n) :
    (q.take n).getD i 0=q.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte]

private theorem phase_lt (base t : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (ht : t≤13) : base+t<240 := by omega

theorem caps_phase5_71038_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 4≤width)
    (hentry : (rows.getD (base+5) []).take 4=[7,10,3,8]) : False := by
  obtain ⟨a,_aa,e5⟩ := caps_forward_prefix width rows hc base hb
    5 (by decide) 4 (by decide) hw 4 (by decide)
  have q6 : (rows.getD (base+6) []).take 4=row6 8 a := by
    change (rows.getD (base+6) []).take 4=
      (step 5 ((rows.getD (base+5) []).take 4) a.val).take 4 at e5
    simpa only [hentry,row6] using e5
  obtain ⟨b,_ba,e6⟩ := caps_forward_prefix width rows hc base hb
    6 (by decide) 4 (by decide) hw 4 (by decide)
  have q7 : (rows.getD (base+7) []).take 4=row7 8 a b := by
    change (rows.getD (base+7) []).take 4=
      (step 6 ((rows.getD (base+6) []).take 4) b.val).take 4 at e6
    simpa only [q6,row7] using e6
  obtain ⟨c,_ca,e7⟩ := caps_forward_prefix width rows hc base hb
    7 (by decide) 4 (by decide) hw 4 (by decide)
  have q8 : (rows.getD (base+8) []).take 4=row8 8 a b c := by
    change (rows.getD (base+8) []).take 4=
      (step 7 ((rows.getD (base+7) []).take 4) c.val).take 4 at e7
    simpa only [q7,row8] using e7
  obtain ⟨d,_da,e8⟩ := caps_forward_prefix width rows hc base hb
    8 (by decide) 4 (by decide) hw 3 (by decide)
  have q9 : (rows.getD (base+9) []).take 3=row9 8 a b c d := by
    change (rows.getD (base+9) []).take 3=
      (step 8 ((rows.getD (base+8) []).take 4) d.val).take 3 at e8
    simpa only [q8,row9] using e8
  obtain ⟨e,_ea,e9⟩ := caps_forward_prefix width rows hc base hb
    9 (by decide) 3 (by decide) (Nat.le_trans (by decide : 3≤4) hw) 3 (by decide)
  have q10 : (rows.getD (base+10) []).take 3=row10 8 a b c d e := by
    change (rows.getD (base+10) []).take 3=
      (step 9 ((rows.getD (base+9) []).take 3) e.val).take 3 at e9
    simpa only [q9,row10] using e9
  obtain ⟨f,_fa,e10⟩ := caps_forward_prefix width rows hc base hb
    10 (by decide) 3 (by decide) (Nat.le_trans (by decide : 3≤4) hw) 3 (by decide)
  have q11 : (rows.getD (base+11) []).take 3=row11 8 a b c d e f := by
    change (rows.getD (base+11) []).take 3=
      (step 10 ((rows.getD (base+10) []).take 3) f.val).take 3 at e10
    simpa only [q10,row11] using e10
  obtain ⟨g,g_actual,_e11⟩ := caps_forward_prefix width rows hc base hb
    11 (by decide) 3 (by decide) (Nat.le_trans (by decide : 3≤4) hw) 3 (by decide)
  obtain ⟨shape,bound,reduce⟩ := eight_certificate a b c d e f g
  have pair : (rows.getD (base+11) []).take 2=[1,(row11 8 a b c d e f).getD 1 0] := by
    have h := congrArg (fun q : List Nat => q.take 2) q11
    have h2 : (rows.getD (base+11) []).take 2=(row11 8 a b c d e f).take 2 := by
      simpa only [List.take_take] using h
    exact h2.trans shape
  have prof := Terminal11OneSecond.caps_phase11_one_second_profile width rows hc base hb
    (Nat.le_trans (by decide : 2≤4) hw) ((row11 8 a b c d e f).getD 1 0) bound pair
  have value : (rows.getD (base+11) []).getD 2 0=(row11 8 a b c d e f).getD 2 0 := by
    have h := congrArg (fun q : List Nat => q.getD 2 0) q11
    dsimp only at h
    rw [take_getD _ 3 2 (by decide)] at h
    exact h
  have len11 := (caps_head_data width rows hc (base+11)
    (phase_lt base 11 hb (by decide))).source_length
  have cut := highCarryAt_eq (rows.getD (base+11) []) (scalarCarry (base+11)) 2
    (by rw [len11]; exact Nat.lt_of_lt_of_le (by decide : 2<4) hw)
  have gEq : highCarryAt (rows.getD (base+11) []) (scalarCarry (base+11)) 3=g.val :=
    g_actual.symm
  rw [value,gEq] at cut
  have gate : compatible (row11 8 a b c d e f) g := by
    rcases prof with two | seven
    · exact Or.inl ⟨two.1,cut.symm.trans two.2⟩
    · exact Or.inr ⟨seven.1,cut.symm.trans seven.2⟩
  have hd10 := caps_head_domain width rows hc (base+10)
    (phase_lt base 10 hb (by decide))
  have dom10 : headDomain (base+10)=[11] := by
    rcases hb with rfl | rfl | rfl <;> rfl
  have actual10 : headDigit (rows.getD (base+10) [])=11 := by
    simpa only [dom10,List.mem_singleton] using hd10
  have out10 := congrArg headDigit q10
  rw [take_head _ 3 (by decide)] at out10
  have final : (rows.getD (base+11) []).take 3=[1,2,9] :=
    q11.trans (reduce (out10.symm.trans actual10) gate)
  exact Terminal11OneTwoNineExcluded.caps_phase11_129_excluded
    width rows hc base hb (Nat.le_trans (by decide : 3≤4) hw) final

#print axioms caps_phase5_71038_excluded
end W20ScalarT240.Terminal5ThreeFourthGate
