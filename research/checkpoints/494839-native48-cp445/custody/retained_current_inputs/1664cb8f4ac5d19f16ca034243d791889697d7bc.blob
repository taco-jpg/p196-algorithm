import Lean
import P196.W20ScalarT240.Tail
import P196.W20ScalarT240.Terminal61EightElevenFifteenSevenClosedAlgebra
import P196.W20ScalarT240.Terminal61EightElevenFifteenRefinedActual
import P196.W20ScalarT240.Terminal61SixFourFourthActual

namespace W20ScalarT240.Terminal61EightElevenFifteenSevenClosed
open ColumnNormalization Terminal76Boundary Terminal61EightElevenFifteen
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private abbrev actual_edge := p196ElevenFifteenEdge
private abbrev actual_forward := p196ElevenFifteenForward
private abbrev take_value := p196ElevenFifteenValue
private abbrev take_succ_getD := p196ElevenFifteenExtend

elab "p196ElevenFifteenSevenCut" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61SixFourFourthActual
    `W20ScalarT240.Terminal61SixFourFourth.actual_cut)
private abbrev actual_cut := p196ElevenFifteenSevenCut

private theorem profile_source60
    (width : Nat) (rows : List (List Nat)) (base : Nat)
    (x : Fin 19) (a b c d e : Fin 2)
    (prior : Terminal61EightElevenFifteenRefined.ActualProfile
      width rows base x a b c d e)
    (hx : x.val=7) (u : Fin 19) (k : Fin 2)
    (incoming : IncomingTrace rows base u k) :
    u.val=0 ∨ (u.val=9 ∧ k.val=1) := by
  have image := (take_value _ _ 5 4 (by decide) incoming.q61).trans
    (source60_image u.val k.val)
  have value : (Q rows base 61).getD 4 0=7 := prior.prior.xval.symm.trans hx
  exact source60_preimage u.val k.val
    (Nat.le_of_lt_succ u.isLt) (Nat.le_of_lt_succ k.isLt)
    (image.symm.trans value)

theorem profile_width_seven
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (x : Fin 19) (a b c d e : Fin 2)
    (prior : Terminal61EightElevenFifteenRefined.ActualProfile
      width rows base x a b c d e)
    (hx : x.val=7) : 7≤width := by
  have hw6 := prior.prior.width_six
  obtain ⟨u,k,incoming⟩ := prior.prior.source60
  have selected := profile_source60 width rows base x a b c d e prior hx u k incoming
  have value := incoming.uval
  by_cases enough : 7≤width
  · exact enough
  · have fixed : width=6 := by omega
    have tail := caps_scalar_tail width rows hc (base+60) (by omega)
    rw [fixed] at tail
    change (Q rows base 60).getD 5 0=scalar (base+60) at tail
    rcases hb with rfl | rfl | rfl
    · change (Q rows 0 60).getD 5 0=8 at tail
      omega
    · change (Q rows 80 60).getD 5 0=14 at tail
      omega
    · change (Q rows 160 60).getD 5 0=2 at tail
      omega

theorem profile_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (x : Fin 19) (a b c d e : Fin 2)
    (prior : Terminal61EightElevenFifteenRefined.ActualProfile
      width rows base x a b c d e)
    (hx : x.val=7) : False := by
  have hw7 := profile_width_seven width rows hc base hb x a b c d e prior hx
  have hw6 := prior.prior.width_six
  have selected := Terminal61EightElevenFifteenRefined.seven_conditions
    x.val a b c d e prior.prior.selected hx
  have aOne : a=(1 : Fin 2) := Fin.ext selected.1
  have cut61 : H rows base 61 5=1 := prior.prior.acut.symm.trans selected.1
  have cut63 : H rows base 63 5=1 := prior.prior.ccut.symm.trans selected.2.1
  obtain ⟨u,k,incoming⟩ := prior.prior.source60
  have sourceCases := profile_source60 width rows base x a b c d e prior hx u k incoming
  have ports60 := edge_ports width (base+60) _ _
    (actual_edge width rows hc (base+60) (by omega))
  have ports61 := edge_ports width (base+61) _ _
    (actual_edge width rows hc (base+61) (by omega))
  have ports62 := edge_ports width (base+62) _ _
    (actual_edge width rows hc (base+62) (by omega))
  have ports63 := edge_ports width (base+63) _ _
    (actual_edge width rows hc (base+63) (by omega))
  let s := (Q rows base 60).getD 6 0
  let r := (Q rows base 61).getD 5 0
  let t := (Q rows base 62).getD 5 0
  let v := (Q rows base 63).getD 5 0
  have q60seven : (Q rows base 60).take 7=[11,14,3,17,16,u.val,s] := by
    have extension := take_succ_getD (Q rows base 60) 6 (by rw [ports60.1]; omega)
    rw [incoming.q60] at extension
    exact extension
  obtain ⟨eta,etaCut,out60⟩ := actual_forward width rows hc base hb
    60 (by decide) 7 (by decide) hw7 6 (by decide)
  have q61image : (Q rows base 61).take 6=
      (step 60 [11,14,3,17,16,u.val,s] eta.val).take 6 := by
    change (Q rows base 61).take 6=
      (step 60 ((Q rows base 60).take 7) eta.val).take 6 at out60
    simpa only [q60seven] using out60
  have rec60 := actual_cut width rows hc (base+60) (by omega) 6 hw7
    _ q60seven eta etaCut
  change H rows base 60 6=(s+eta.val)/10 at rec60
  have sameCut : k.val=(s+eta.val)/10 := incoming.kcut.trans rec60
  have rImage : r=(s+(u.val+1)/10)%10+(u.val+(s+eta.val)/10)%10 :=
    (take_value _ _ 6 5 (by decide) q61image).trans (moving60_image u.val s eta.val)
  have rUpper : r≤10 := by
    rw [rImage]
    exact moving60_upper u.val k.val s eta.val
      (Nat.le_of_lt_succ k.isLt) sourceCases sameCut
  have q61five : (Q rows base 61).take 5=[7,8,11,15,7] := by
    simpa only [hx] using prior.prior.q61
  have q61six : (Q rows base 61).take 6=[7,8,11,15,7,r] := by
    have extension := take_succ_getD (Q rows base 61) 5 (by rw [ports61.1]; omega)
    rw [q61five] at extension
    exact extension
  have q62five : (Q rows base 62).take 5=[15,17,3,11,16] := by
    have q := prior.prior.q62
    rw [hx,aOne] at q
    exact q.trans row62_seven
  have q62six : (Q rows base 62).take 6=[15,17,3,11,16,t] := by
    have extension := take_succ_getD (Q rows base 62) 5 (by rw [ports62.1]; omega)
    rw [q62five] at extension
    exact extension
  have q63five : (Q rows base 63).take 5=[7,14,11,5,9] := by
    have q := prior.prior.q63
    rw [hx,aOne] at q
    exact q.trans (Terminal61EightElevenFifteenRefined.seven_row63 b)
  have q63six : (Q rows base 63).take 6=[7,14,11,5,9,v] := by
    have extension := take_succ_getD (Q rows base 63) 5 (by rw [ports63.1]; omega)
    rw [q63five] at extension
    exact extension
  obtain ⟨A,Acut,out61⟩ := actual_forward width rows hc base hb
    61 (by decide) 6 (by decide) hw6 6 (by decide)
  obtain ⟨B,Bcut,out62⟩ := actual_forward width rows hc base hb
    62 (by decide) 6 (by decide) hw6 6 (by decide)
  obtain ⟨C,Ccut,_⟩ := actual_forward width rows hc base hb
    63 (by decide) 6 (by decide) hw6 6 (by decide)
  have rec61 := actual_cut width rows hc (base+61) (by omega) 5 hw6
    _ q61six A Acut
  change H rows base 61 5=(r+A.val)/10 at rec61
  have sourceOne : (r+A.val)/10=1 := rec61.symm.trans cut61
  have q62image : (Q rows base 62).take 6=
      (step 61 [7,8,11,15,7,r] A.val).take 6 := by
    change (Q rows base 62).take 6=
      (step 61 ((Q rows base 61).take 6) A.val).take 6 at out61
    simpa only [q61six] using out61
  have tImage : t=r%10+(r+A.val)%10 :=
    (take_value _ _ 6 5 (by decide) q62image).trans (image62 r A.val)
  have q63image : (Q rows base 63).take 6=
      (step 62 [15,17,3,11,16,t] B.val).take 6 := by
    change (Q rows base 63).take 6=
      (step 62 ((Q rows base 62).take 6) B.val).take 6 at out62
    simpa only [q62six] using out62
  have vImage : v=(t+1)%10+(16+(t+B.val)/10)%10 :=
    (take_value _ _ 6 5 (by decide) q63image).trans (image63 t B.val)
  have rec63 := actual_cut width rows hc (base+63) (by omega) 5 hw6
    _ q63six C Ccut
  change H rows base 63 5=(v+C.val)/10 at rec63
  have targetOne : (v+C.val)/10=1 := rec63.symm.trans cut63
  exact late_excluded r A.val t B.val v C.val rUpper
    (Nat.le_of_lt_succ A.isLt) (Nat.le_of_lt_succ B.isLt)
    (Nat.le_of_lt_succ C.isLt) sourceOne tImage vImage targetOne

theorem caps_phase57_thirteen_eleven_fifth_seven_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (Q rows base 57).getD 2 0=5)
    (hthirteen : (Q rows base 57).getD 3 0=13)
    (heleven : (Q rows base 61).getD 2 0=11)
    (hseven : (Q rows base 61).getD 4 0=7) : False := by
  obtain ⟨x,a,b,c,d,e,prior⟩ :=
    Terminal61EightElevenFifteenRefined.caps_phase57_thirteen_eleven_refined_profile
      width rows hc base hb hfive hthirteen heleven
  have hx : x.val=7 := prior.prior.xval.trans hseven
  exact profile_excluded width rows hc base hb x a b c d e prior hx

#print axioms profile_width_seven
#print axioms profile_excluded
#print axioms caps_phase57_thirteen_eleven_fifth_seven_excluded
end W20ScalarT240.Terminal61EightElevenFifteenSevenClosed
