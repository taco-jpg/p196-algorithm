import Lean
import P196.W20ScalarT240.Terminal69FourteenThirteenNineFifthAlgebra
import P196.W20ScalarT240.Terminal65SeventeenTwoThreeFutureActual
import P196.W20ScalarT240.Terminal73TwelveFourthPortsActual
import P196.W20ScalarT240.Terminal73ThirteenFourFiveClosedActual
import P196.W20ScalarT240.Terminal73ThirteenSelectedClosedActual
import P196.W20ScalarT240.Terminal73FourteenClosedActual

namespace W20ScalarT240.Terminal69FourteenThirteenNineFifth
open ColumnNormalization Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

abbrev Q (rows : List (List Nat)) (base s : Nat) : List Nat := rows.getD (base+s) []
abbrev H (rows : List (List Nat)) (base s i : Nat) : Nat :=
  highCarryAt (Q rows base s) (scalarCarry (base+s)) i

private abbrev actual_edge := p196SeventeenTwoThreeEdge
private abbrev take_value := p196SeventeenTwoThreeValue
private abbrev take_succ_getD := p196SeventeenTwoThreeTakeSucc
private abbrev actual_cut := p196SeventeenTwoThreeCut

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (v : Fin 10) (a b c d : Fin 2) : Prop where
  prior : ∃ A B C D : Fin 2,
    Terminal65SeventeenTwoThreeFuture.Late69Profile width rows base (1 : Fin 2) 9 A B C D
  width_five : 5≤width
  vval : v.val=(Q rows base 69).getD 4 0
  acut : a.val=H rows base 69 5
  bcut : b.val=H rows base 70 5
  ccut : c.val=H rows base 71 5
  dcut : d.val=H rows base 72 5
  cut69_four : H rows base 69 4=0
  source_link : (v.val+a.val)/10=0
  q69 : (Q rows base 69).take 5=[12,14,13,9,v.val]
  q70 : (Q rows base 70).take 5=row70 v a
  q71 : (Q rows base 71).take 5=row71 v a b
  q72 : (Q rows base 72).take 5=row72 v a b c
  q73 : (Q rows base 73).take 4=row73 v a b c d
  gate : Gate v a b c d
  selected : Port v a b c d

theorem caps_phase69_fourteen_thirteen_nine_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 69).take 4=[12,14,13,9]) :
    ∃ v : Fin 10, ∃ a b c d : Fin 2, ActualProfile width rows base v a b c d := by
  have entryMode : (Q rows base 69).take 4=[12,14,11+2*(1 : Fin 2).val,9] := entry
  have sourcePort : Terminal65SeventeenTwoThreeFuture.SourcePort (1 : Fin 2).val 9 := by
    decide
  obtain ⟨A0,B0,C0,D0,old⟩ :=
    Terminal65SeventeenTwoThreeFuture.caps_phase69_fourteen_small_late_profile
      width rows hc base hb (1 : Fin 2) 9 entryMode sourcePort
  have A0zero : A0.val=0 := by
    have bound := A0.isLt
    have link := old.source_link
    omega
  have cut69zero : H rows base 69 4=0 := old.acut.symm.trans A0zero
  have hw5 : 5≤width := caps_width_five width rows hc
  have hw4 : 4≤width := Nat.le_trans (by decide : 4≤5) hw5
  have ports69 := edge_ports width (base+69) _ _
    (actual_edge width rows hc (base+69) (by omega))
  let v0 := (Q rows base 69).getD 4 0
  have raw69 : (Q rows base 69).take 5=[12,14,13,9,v0] := by
    have extension := take_succ_getD (Q rows base 69) 4 (by rw [ports69.1]; omega)
    rw [entry] at extension
    exact extension
  obtain ⟨a,acut,out69⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 69 (by decide) (by decide) 5 (by decide) hw5 5 (by decide)
  have cut69 := actual_cut width rows hc (base+69) (by omega) 4 hw5 _ raw69 a acut
  change H rows base 69 4=(v0+a.val)/10 at cut69
  have source : (v0+a.val)/10=0 := cut69.symm.trans cut69zero
  have upper : v0≤9 := by omega
  let v : Fin 10 := ⟨v0,Nat.lt_succ_of_le upper⟩
  have q69 : (Q rows base 69).take 5=[12,14,13,9,v.val] := raw69
  have q70 : (Q rows base 70).take 5=row70 v a := by
    simpa only [q69,row70] using out69
  obtain ⟨b,bcut,out70⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 70 (by decide) (by decide) 5 (by decide) hw5 5 (by decide)
  have q71 : (Q rows base 71).take 5=row71 v a b := by
    simpa only [q70,row71] using out70
  obtain ⟨c,ccut,out71⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 71 (by decide) (by decide) 5 (by decide) hw5 5 (by decide)
  have q72 : (Q rows base 72).take 5=row72 v a b c := by
    simpa only [q71,row72] using out71
  obtain ⟨d,dcut,out72⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 72 (by decide) (by decide) 5 (by decide) hw5 4 (by decide)
  have q73 : (Q rows base 73).take 4=row73 v a b c d := by
    simpa only [q72,row73] using out72
  have value2 : (Q rows base 73).getD 2 0=(row73 v a b c d).getD 2 0 :=
    take_value _ _ 4 2 (by decide) q73
  have value3 : (Q rows base 73).getD 3 0=(row73 v a b c d).getD 3 0 :=
    take_value _ _ 4 3 (by decide) q73
  obtain ⟨z73,A73,B74,C75,lower73⟩ := old.later73
  have head73 : (Q rows base 73).take 3=
      [11,12,(Q rows base 73).getD 2 0] := by
    simpa only [lower73.zval] using lower73.q73
  have not14 : (row73 v a b c d).getD 2 0≠14 := by
    have result := Terminal73FourteenClosed.caps_phase73_third_ne_fourteen
      width rows hc base hb
    simpa only [value2] using result
  have no13 : (row73 v a b c d).getD 2 0=13 →
      ¬ (4≤(row73 v a b c d).getD 3 0 ∧
        (row73 v a b c d).getD 3 0≤14) := by
    intro h13 bounds
    have actual13 : (Q rows base 73).getD 2 0=13 := value2.trans h13
    have entry13 : (Q rows base 73).take 3=[11,12,13] := by
      simpa only [actual13] using head73
    have lo : 4≤(Q rows base 73).getD 3 0 := by rw [value3]; exact bounds.1
    have hi : (Q rows base 73).getD 3 0≤14 := by rw [value3]; exact bounds.2
    by_cases six : 6≤(Q rows base 73).getD 3 0
    · exact Terminal73ThirteenSelectedClosed.caps_phase73_thirteen_interval_excluded
        width rows hc base hb entry13 six hi
    · have ports73 := edge_ports width (base+73) _ _
        (actual_edge width rows hc (base+73) (by omega))
      have entry4 : (Q rows base 73).take 4=
          [11,12,13,(Q rows base 73).getD 3 0] := by
        have extension := take_succ_getD (Q rows base 73) 3 (by rw [ports73.1]; omega)
        rw [entry13] at extension
        exact extension
      exact Terminal73ThirteenFourFiveClosed.caps_phase73_thirteen_four_five_excluded
        width rows hc base hb _ (by omega) entry4
  have twelve : (row73 v a b c d).getD 2 0=12 →
      (row73 v a b c d).getD 3 0∈[4,8,9] := by
    intro h12
    have actual12 : (Q rows base 73).getD 2 0=12 := value2.trans h12
    have entry12 : (Q rows base 73).take 3=[11,12,12] := by
      simpa only [actual12] using head73
    have result := Terminal73TwelveFourthPorts.caps_phase73_twelve_fourths
      width rows hc base hb entry12
    simpa only [value3] using result
  have gate : Gate v a b c d := ⟨source,not14,no13,twelve⟩
  exact ⟨v,a,b,c,d,{
    prior := ⟨A0,B0,C0,D0,old⟩
    width_five := hw5
    vval := rfl
    acut := acut
    bcut := bcut
    ccut := ccut
    dcut := dcut
    cut69_four := cut69zero
    source_link := source
    q69 := q69
    q70 := q70
    q71 := q71
    q72 := q72
    q73 := q73
    gate := gate
    selected := certificate v a b c d gate }⟩

structure RefinedProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (v : Fin 10) (a b c d : Fin 2) : Prop where
  prior : ActualProfile width rows base v a b c d
  cases : Cases v.val a.val c.val d.val
  q73three : (Q rows base 73).take 3=[11,12,12]
  later73 : ∃ w : Fin 19, ∃ A B C D E F G : Fin 2,
    Terminal73TwelveFourthPorts.RefinedProfile width rows base w A B C D E F G
  qnext : (rows.getD ((base+80)%240) []).take 3=[17,3,6]

theorem caps_phase69_fourteen_thirteen_nine_refined_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 69).take 4=[12,14,13,9]) :
    ∃ v : Fin 10, ∃ a b c d : Fin 2, RefinedProfile width rows base v a b c d := by
  obtain ⟨v,a,b,c,d,p⟩ :=
    caps_phase69_fourteen_thirteen_nine_profile width rows hc base hb entry
  have three : (Q rows base 73).take 3=(row73 v a b c d).take 3 := by
    simpa only [List.take_take] using congrArg (List.take 3) p.q73
  have entry12 : (Q rows base 73).take 3=[11,12,12] := three.trans p.selected.2.1
  obtain ⟨w,A,B,C,D,E,F,G,late⟩ :=
    Terminal73TwelveFourthPorts.caps_phase73_twelve_refined_profile
      width rows hc base hb entry12
  exact ⟨v,a,b,c,d,{
    prior := p
    cases := p.selected.1
    q73three := entry12
    later73 := ⟨w,A,B,C,D,E,F,G,late⟩
    qnext := late.qnext }⟩

theorem caps_phase69_fourteen_thirteen_nine_fifths
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 69).take 4=[12,14,13,9]) :
    (Q rows base 69).getD 4 0∈[0,1,2,3] := by
  obtain ⟨v,a,b,c,d,p⟩ :=
    caps_phase69_fourteen_thirteen_nine_refined_profile width rows hc base hb entry
  have result := fifth_values v.val a.val c.val d.val p.cases
  simpa only [p.prior.vval] using result

theorem caps_phase69_fourteen_thirteen_nine_next_base
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 69).take 4=[12,14,13,9]) :
    (rows.getD ((base+80)%240) []).take 3=[17,3,6] := by
  obtain ⟨v,a,b,c,d,p⟩ :=
    caps_phase69_fourteen_thirteen_nine_refined_profile width rows hc base hb entry
  exact p.qnext

#print axioms caps_phase69_fourteen_thirteen_nine_profile
#print axioms caps_phase69_fourteen_thirteen_nine_refined_profile
#print axioms caps_phase69_fourteen_thirteen_nine_fifths
#print axioms caps_phase69_fourteen_thirteen_nine_next_base
end W20ScalarT240.Terminal69FourteenThirteenNineFifth
