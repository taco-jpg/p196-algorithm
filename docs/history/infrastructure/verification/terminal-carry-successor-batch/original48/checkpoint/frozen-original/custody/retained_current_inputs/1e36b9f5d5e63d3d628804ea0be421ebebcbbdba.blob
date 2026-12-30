import Lean
import P196.W20ScalarT240.Tail
import P196.W20ScalarT240.Terminal73TwelveEightTailClosedAlgebra
import P196.W20ScalarT240.Terminal73TwelveEightFifthActual

namespace W20ScalarT240.Terminal73TwelveEightTailClosed
open ColumnNormalization Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

abbrev Q (rows : List (List Nat)) (base s : Nat) : List Nat := rows.getD (base+s) []
abbrev H (rows : List (List Nat)) (base s i : Nat) : Nat :=
  highCarryAt (Q rows base s) (scalarCarry (base+s)) i

private abbrev actual_edge := p196TwelvePortsEdge
private abbrev take_value := p196TwelvePortsValue
private abbrev take_succ_getD := p196TwelvePortsTakeSucc
private abbrev actual_cut := p196TwelvePortsCut

theorem profile_width_six
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (x : Fin 19) (a b c d e f g : Fin 2)
    (prior : Terminal73TwelveEightFifth.ActualProfile width rows base x a b c d e f g) :
    6≤width := by
  have hw5 := prior.late.width5
  have values := prior.xvalues
  have xval := prior.xval
  by_cases enough : 6≤width
  · exact enough
  · have fixed : width=5 := by omega
    have tail := caps_scalar_tail width rows hc (base+73) (by omega)
    rw [fixed] at tail
    change (Q rows base 73).getD 4 0=scalar (base+73) at tail
    rcases hb with rfl | rfl | rfl
    · change (Q rows 0 73).getD 4 0=16 at tail
      omega
    · change (Q rows 80 73).getD 4 0=10 at tail
      omega
    · change (Q rows 160 73).getD 4 0=4 at tail
      omega

theorem profile_tail_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (x : Fin 19) (a b c d e f g : Fin 2)
    (prior : Terminal73TwelveEightFifth.ActualProfile width rows base x a b c d e f g) :
    False := by
  have hw6 := profile_width_six width rows hc base hb x a b c d e f g prior
  have hw5 : 5≤width := by omega
  have ports74 := edge_ports width (base+74) _ _
    (actual_edge width rows hc (base+74) (by omega))
  have ports75 := edge_ports width (base+75) _ _
    (actual_edge width rows hc (base+75) (by omega))
  have ports76 := edge_ports width (base+76) _ _
    (actual_edge width rows hc (base+76) (by omega))
  have ports77 := edge_ports width (base+77) _ _
    (actual_edge width rows hc (base+77) (by omega))
  have ports78 := edge_ports width (base+78) _ _
    (actual_edge width rows hc (base+78) (by omega))
  have ports79 := edge_ports width (base+79) _ _
    (actual_edge width rows hc (base+79) (by omega))
  let p := (Q rows base 74).getD 5 0
  let q := (Q rows base 75).getD 5 0
  let r := (Q rows base 76).getD 5 0
  have q74six : (Q rows base 74).take 6=[4,6,5,18,9,p] := by
    have extension := take_succ_getD (Q rows base 74) 5 (by rw [ports74.1]; omega)
    rw [prior.q74] at extension
    exact extension
  have q75six : (Q rows base 75).take 6=[10,10,11,14,8,q] := by
    have extension := take_succ_getD (Q rows base 75) 5 (by rw [ports75.1]; omega)
    rw [prior.q75] at extension
    exact extension
  obtain ⟨B,Bcut,out74⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 74 (by decide) (by decide) 6 (by decide) hw6 6 (by decide)
  have q75image : (Q rows base 75).take 6=
      (step 74 [4,6,5,18,9,p] B.val).take 6 := by
    simpa only [q74six] using out74
  have rec74 := actual_cut width rows hc (base+74) (by omega) 5 hw6 _ q74six B Bcut
  change H rows base 74 5=(p+B.val)/10 at rec74
  have sourceZero : (p+B.val)/10=0 := rec74.symm.trans prior.cut74_five
  have qImage : q=(p+1)%10+9 := by
    have value := (take_value _ _ 6 5 (by decide) q75image).trans (image75 p B.val)
    rw [sourceZero] at value
    exact value
  obtain ⟨C,Ccut,out75⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 75 (by decide) (by decide) 6 (by decide) hw6 6 (by decide)
  have rec75 := actual_cut width rows hc (base+75) (by omega) 5 hw6 _ q75six C Ccut
  change H rows base 75 5=(q+C.val)/10 at rec75
  have targetZero : (q+C.val)/10=0 := rec75.symm.trans prior.cut75_five
  have forced := early_forced p B.val q C.val
    (Nat.le_of_lt_succ B.isLt) (Nat.le_of_lt_succ C.isLt)
    sourceZero targetZero qImage
  have pNine := forced.1
  have Bzero := forced.2.1
  have qNine := forced.2.2.1
  have Czero := forced.2.2.2
  have q75nine : (Q rows base 75).take 6=[10,10,11,14,8,9] := by
    simpa only [qNine] using q75six
  have q76image : (Q rows base 76).take 6=
      (step 75 [10,10,11,14,8,9] 0).take 6 := by
    simpa only [q75nine,Czero] using out75
  have rEighteen : r=18 :=
    (take_value _ _ 6 5 (by decide) q76image).trans image76
  have q76six : (Q rows base 76).take 6=[1,2,4,9,17,18] := by
    have extension := take_succ_getD (Q rows base 76) 5 (by rw [ports76.1]; omega)
    rw [prior.q76] at extension
    simpa only [rEighteen] using extension
  obtain ⟨D,Dcut,out76⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 76 (by decide) (by decide) 6 (by decide) hw6 5 (by decide)
  have rec76 := actual_cut width rows hc (base+76) (by omega) 5 hw6 _ q76six D Dcut
  change H rows base 76 5=(18+D.val)/10 at rec76
  have cut76one : H rows base 76 5=1 := by
    have bound := D.isLt
    omega
  have q77image : (Q rows base 77).take 5=
      (step 76 [1,2,4,9,17,18] D.val).take 5 := by
    simpa only [q76six] using out76
  have fifth77 : (Q rows base 77).getD 4 0=17 :=
    (take_value _ _ 5 4 (by decide) q77image).trans
      (image77 D.val (Nat.le_of_lt_succ D.isLt))
  have q77five : (Q rows base 77).take 5=[3,6,14,7,17] := by
    have extension := take_succ_getD (Q rows base 77) 4 (by rw [ports77.1]; omega)
    rw [prior.q77] at extension
    simpa only [fifth77] using extension
  obtain ⟨A77,A77cut,out77⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 77 (by decide) (by decide) 5 (by decide) hw5 5 (by decide)
  have rec77 := actual_cut width rows hc (base+77) (by omega) 4 hw5 _ q77five A77 A77cut
  change H rows base 77 4=(17+A77.val)/10 at rec77
  have cut77one : H rows base 77 4=1 := by
    have bound := A77.isLt
    omega
  have eOne : e.val=1 := prior.late.ecut.trans cut77one
  have q78four : (Q rows base 78).take 4=[7,13,8,16] := by
    simpa only [eOne] using prior.q78
  have q78image : (Q rows base 78).take 5=
      (step 77 [3,6,14,7,17] A77.val).take 5 := by
    simpa only [q77five] using out77
  have fifth78 : (Q rows base 78).getD 4 0=14+A77.val :=
    (take_value _ _ 5 4 (by decide) q78image).trans
      (image78 A77.val (Nat.le_of_lt_succ A77.isLt))
  have q78five : (Q rows base 78).take 5=[7,13,8,16,14+A77.val] := by
    have extension := take_succ_getD (Q rows base 78) 4 (by rw [ports78.1]; omega)
    rw [q78four] at extension
    simpa only [fifth78] using extension
  obtain ⟨B78,B78cut,out78⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 78 (by decide) (by decide) 5 (by decide) hw5 5 (by decide)
  have rec78 := actual_cut width rows hc (base+78) (by omega) 4 hw5 _ q78five B78 B78cut
  change H rows base 78 4=(14+A77.val+B78.val)/10 at rec78
  have cut78one : H rows base 78 4=1 := by
    have boundA := A77.isLt
    have boundB := B78.isLt
    omega
  have q79image : (Q rows base 79).take 5=
      (step 78 [7,13,8,16,14+A77.val] B78.val).take 5 := by
    simpa only [q78five] using out78
  have fifth79 : (Q rows base 79).getD 4 0=12+A77.val :=
    (take_value _ _ 5 4 (by decide) q79image).trans
      (image79 A77.val B78.val (Nat.le_of_lt_succ A77.isLt)
        (Nat.le_of_lt_succ B78.isLt))
  have q79four : (Q rows base 79).take 4=[8,11,12,15] := by
    simpa only [eOne] using prior.q79
  have q79five : (Q rows base 79).take 5=[8,11,12,15,12+A77.val] := by
    have extension := take_succ_getD (Q rows base 79) 4 (by rw [ports79.1]; omega)
    rw [q79four] at extension
    simpa only [fifth79] using extension
  obtain ⟨C79,C79cut,edge79⟩ := LatePrefixBoundary.caps_phase79_inlet
    width rows hc base hb 5 (by decide) hw5
  have rec79 := actual_cut width rows hc (base+79) (by omega) 4 hw5 _ q79five C79 C79cut
  change H rows base 79 4=(12+A77.val+C79.val)/10 at rec79
  have cut79one : H rows base 79 4=1 := by
    have boundA := A77.isLt
    have boundC := C79.isLt
    omega
  have gOne : g.val=1 := prior.late.gcut.trans cut79one
  have paired := prior.paired
  rcases paired with left | right
  · omega
  · omega

theorem caps_phase73_twelve_eight_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 73).take 4=[11,12,12,8]) : False := by
  obtain ⟨x,a,b,c,d,e,f,g,prior⟩ :=
    Terminal73TwelveEightFifth.caps_phase73_twelve_eight_fifth_profile
      width rows hc base hb entry
  exact profile_tail_excluded width rows hc base hb x a b c d e f g prior

theorem caps_phase73_twelve_eight_nine_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 73).take 5=[11,12,12,8,9]) : False := by
  have four : (Q rows base 73).take 4=[11,12,12,8] := by
    simpa only [List.take_take] using congrArg (List.take 4) entry
  exact caps_phase73_twelve_eight_excluded width rows hc base hb four

theorem caps_phase73_twelve_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 73).take 3=[11,12,12]) : False := by
  have eight := Terminal73TwelveFourClosed.caps_phase73_twelve_eight_profile
    width rows hc base hb entry
  exact caps_phase73_twelve_eight_excluded width rows hc base hb eight.q73

#print axioms profile_width_six
#print axioms profile_tail_excluded
#print axioms caps_phase73_twelve_eight_excluded
#print axioms caps_phase73_twelve_eight_nine_excluded
#print axioms caps_phase73_twelve_excluded
end W20ScalarT240.Terminal73TwelveEightTailClosed
