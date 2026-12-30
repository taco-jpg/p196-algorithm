import P196.W20ScalarT240.Terminal57FiveSeventeenFifthSeventeenElevenClosedAlgebra
import P196.W20ScalarT240.Terminal57FiveSeventeenFifthSeventeenIncomingActual
import P196.W20ScalarT240.MovingColumnDeadEnds

namespace W20ScalarT240.Terminal57FiveSeventeenFifthSeventeenElevenClosed
open ExceptionalPrefix ColumnNormalization Terminal76Boundary
open Terminal57FiveFourteenNineClosed Terminal57FiveSeventeenSeventh
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

abbrev Q (rows : List (List Nat)) (base s : Nat) : List Nat := rows.getD (base+s) []
abbrev H (rows : List (List Nat)) (base s i : Nat) : Nat :=
  highCarryAt (Q rows base s) (scalarCarry (base+s)) i

private abbrev actual_edge := p196LateLowerEdge
private abbrev take_succ_getD := p196LateLowerTakeSucc
private abbrev take_value := p196FiveSeventeenIncomingValue

private theorem phase_lt (base s : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s≤78) : base+s<240 := by
  rcases hb with rfl | rfl | rfl <;> omega

private theorem phase_next (base s : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s≤78) :
    (base+s+1)%240=base+(s+1) := by
  rcases hb with rfl | rfl | rfl <;> omega

private theorem phase_before56 (base : Nat) : base+56-1=base+55 := by omega

private theorem image_value (q model : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=model.take n) : q.getD i 0=model.getD i 0 := by
  have left := take_value q (model.take n) n i hi hp
  have right := take_value model (model.take n) n i hi rfl
  exact left.trans right.symm

/-- This preserves the complete existing61/65/69 profile and uses only its
actual61/63 cut5s; the new61/62/63 cut6s remain independent. -/
theorem profile_sixth61_upper
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 6≤width)
    (x : Fin 16) (a b c d : Fin 2)
    (old : Terminal61EightTwelveFourteenFifth.ActualProfile rows base x a b c d)
    (eleven : x.val=11) : (Q rows base 61).getD 5 0≤7 := by
  obtain ⟨aZero,cZero⟩ := selected_eleven x.val a.val c.val
    ((Q rows base 65).getD 3 0) old.selected eleven
  have len61 : (Q rows base 61).length=width :=
    (edge_ports width (base+61) _ _
      (actual_edge width rows hc (base+61) (phase_lt base 61 hb (by decide)))).1
  have entry61 : (Q rows base 61).take 5=[7,8,12,14,11] := by
    simpa only [eleven] using old.q61
  let y := (Q rows base 61).getD 5 0
  have raw61 : (Q rows base 61).take 6=[7,8,12,14,11,y] := by
    simpa only [entry61,List.cons_append,List.nil_append] using
      (take_succ_getD (Q rows base 61) 5 (by rw [len61]; exact Nat.lt_of_lt_of_le (by decide : 5<6) hw))
  obtain ⟨E,Ecut,out61⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 61 (by decide) (by decide)
      6 (by decide) hw 6 (by decide)
  have forward61 : (Q rows base 62).take 6=
      (step 61 [7,8,12,14,11,y] E.val).take 6 := by
    simpa only [raw61] using out61
  have sixth62 : (Q rows base 62).getD 5 0=U61 y E.val :=
    (image_value _ _ 6 5 (by decide) forward61).trans (image61 y E.val)
  have link61 := highCarryAt_eq (Q rows base 61) (scalarCarry (base+61))
    5 (by rw [len61]; exact Nat.lt_of_lt_of_le (by decide : 5<6) hw)
  rw [←Ecut] at link61
  have source : (y+E.val)/10=0 := link61.symm.trans (old.acut.symm.trans aZero)
  have len62 : (Q rows base 62).length=width :=
    (edge_ports width (base+62) _ _
      (actual_edge width rows hc (base+62) (phase_lt base 62 hb (by decide)))).1
  have entry62 : (Q rows base 62).take 5=[15,17,5,10,3] :=
    old.q62.trans (row62_eleven x a eleven aZero)
  have raw62 : (Q rows base 62).take 6=[15,17,5,10,3,U61 y E.val] := by
    simpa only [entry62,sixth62,List.cons_append,List.nil_append] using
      (take_succ_getD (Q rows base 62) 5 (by rw [len62]; exact Nat.lt_of_lt_of_le (by decide : 5<6) hw))
  obtain ⟨F,Fcut,out62⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 62 (by decide) (by decide)
      6 (by decide) hw 6 (by decide)
  have forward62 : (Q rows base 63).take 6=
      (step 62 [15,17,5,10,3,U61 y E.val] F.val).take 6 := by
    simpa only [raw62] using out62
  have sixth63 : (Q rows base 63).getD 5 0=V62 (U61 y E.val) F.val :=
    (image_value _ _ 6 5 (by decide) forward62).trans (image62 (U61 y E.val) F.val)
  obtain ⟨G,Gcut,_⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 63 (by decide) (by decide)
      6 (by decide) hw 6 (by decide)
  have len63 : (Q rows base 63).length=width :=
    (edge_ports width (base+63) _ _
      (actual_edge width rows hc (base+63) (phase_lt base 63 hb (by decide)))).1
  have link63 := highCarryAt_eq (Q rows base 63) (scalarCarry (base+63))
    5 (by rw [len63]; exact Nat.lt_of_lt_of_le (by decide : 5<6) hw)
  rw [sixth63,←Gcut] at link63
  have target : (V62 (U61 y E.val) F.val+G.val)/10=0 :=
    link63.symm.trans (old.ccut.symm.trans cZero)
  exact sixth61_upper y E.val F.val G.val
    (Nat.le_of_lt_succ E.isLt) (Nat.le_of_lt_succ F.isLt)
    (Nat.le_of_lt_succ G.isLt) source target

/-- The same earlier54/55 history supplies the actual55 eighth used below.
No projected substitute of the original caller is used. -/
theorem profile_fifth61_eleven_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (m y v z u r s k : Fin 19) (A B a b e alpha beta gamma f g h : Fin 2)
    (p : Terminal57FiveSeventeenFifthSeventeenIncoming.ActualProfile
      width rows base m y v z u r s k A B a b e alpha beta gamma f g h)
    (eleven : (Q rows base 61).getD 4 0=11) : False := by
  have old := p.prior
  have incoming : Terminal57FiveSeventeenIncoming.ActualProfile
      width rows base m y v z u r s k A B a b e alpha beta gamma :=
    p.prior.prior.prior.prior.prior.prior
  have earlier := old.prior.prior.prior.prior
  have seven : Terminal55SevenSeventh.ActualProfile
      width rows base m y v z u r s k A B a b e alpha beta gamma :=
    incoming.prior.prior.prior
  have hw8 : 8≤width := incoming.prior.width_eight
  have kGamma : k.val=7 ∧ gamma.val=0 := by
    rcases p.ports.2 with three | sevenZero | sevenOne
    · exact False.elim ((by decide : (13 : Nat)≠11) (three.2.2.symm.trans eleven))
    · exact ⟨sevenZero.1,sevenZero.2.1⟩
    · exact False.elim ((by decide : (13 : Nat)≠11) (sevenOne.2.2.symm.trans eleven))
  have rs : r.val=8 ∧ s.val=17 := by
    rcases p.earlier_seventh with six | eight
    · omega
    · exact ⟨eight.1,eight.2.2.1⟩
  obtain ⟨x,a61,b62,c63,d64,later⟩ := old.prior.forward
  have sixthUpper := profile_sixth61_upper width rows hc base hb
    (Nat.le_trans (by decide : 6≤8) hw8)
    x a61 b62 c63 d64 later (later.xval.trans eleven)
  obtain ⟨j,x54,p54,Y,K,R,eta,prior54⟩ := earlier.earlier54
  have ports54 := edge_ports width (base+54) _ _
    (actual_edge width rows hc (base+54) (phase_lt base 54 hb (by decide)))
  have len54 : (Q rows base 54).length=width := ports54.1
  have Rbound : R≤18 := ports54.2.2.1 R
    (List.mem_of_mem_take (by rw [prior54.q54]; simp))
  have offset : (Y.val+(Y.val+K.val)/10)%10+5=9 :=
    prior54.offset.trans old.sixth55_nine
  have image : 8=(R+low6 j x54.val p54.val Y.val)%10+(Y.val+K.val)%10 := by
    simpa only [prior54.same_cut] using rs.1.symm.trans prior54.seventh
  have Rvalues := earlier_eight j x54.val p54.val Y.val K.val R eta.val
    (Nat.le_of_lt_succ x54.isLt) (Nat.le_of_lt_succ p54.isLt)
    (Nat.le_of_lt_succ Y.isLt) (Nat.le_of_lt_succ K.isLt) Rbound
    (Nat.le_of_lt_succ eta.isLt) offset prior54.same_cut image
  let S := (Q rows base 54).getD 7 0
  have h7 : 7<(Q rows base 54).length := by
    rw [len54]
    exact Nat.lt_of_lt_of_le (by decide : 7<8) hw8
  have raw54 : (Q rows base 54).take 8=
      source54 j x54.val p54.val Y.val++[R,S] := by
    simpa only [prior54.q54,List.append_assoc,List.cons_append,List.nil_append] using
      (take_succ_getD (Q rows base 54) 7 h7)
  obtain ⟨theta,thetaCut,out54⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 54 (by decide) (by decide)
      8 (by decide) hw8 8 (by decide)
  have forward54 : (Q rows base 55).take 8=
      (step 54 (source54 j x54.val p54.val Y.val++[R,S]) theta.val).take 8 := by
    simpa only [raw54] using out54
  have link54 := highCarryAt_eq (Q rows base 54) (scalarCarry (base+54)) 7 h7
  rw [←thetaCut] at link54
  have etaEq : (S+theta.val)/10=eta.val :=
    link54.symm.trans prior54.eta_cut.symm
  let w := (Q rows base 55).getD 7 0
  have eighth55 : w=
      (S+(R+low6 j x54.val p54.val Y.val)/10)%10+(R+eta.val)%10 := by
    have value := (image_value _ _ 8 7 (by decide) forward54).trans
      (Terminal57FiveSeventeenFifthSeventeenIncoming.eighth_image54
        j x54.val p54.val Y.val R S theta.val)
    simpa only [etaEq] using value
  have wlower : 3≤w := by
    rw [eighth55]
    exact eighth_lower j x54.val p54.val Y.val R S eta.val
      Rvalues (Nat.le_of_lt_succ eta.isLt)
  have len55 : (Q rows base 55).length=width :=
    (edge_ports width (base+55) _ _
      (actual_edge width rows hc (base+55) (phase_lt base 55 hb (by decide)))).1
  have raw55seven : (Q rows base 55).take 7=[7,6,7,14,13,9,8] := by
    simpa only [incoming.m_fourteen,incoming.y_thirteen,old.sixth55_nine,rs.1]
      using seven.q55
  have raw55 : (Q rows base 55).take 8=[7,6,7,14,13,9,8,w] := by
    simpa only [raw55seven,List.cons_append,List.nil_append] using
      (take_succ_getD (Q rows base 55) 7 (by rw [len55]; exact Nat.lt_of_lt_of_le (by decide : 7<8) hw8))
  obtain ⟨d55,d55cut,out55⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 55 (by decide) (by decide)
      8 (by decide) hw8 8 (by decide)
  have forward55 : (Q rows base 56).take 8=
      (step 55 [7,6,7,14,13,9,8,w] d55.val).take 8 := by
    simpa only [raw55] using out55
  have eighth56 : (Q rows base 56).getD 7 0=P55 w d55.val :=
    (image_value _ _ 8 7 (by decide) forward55).trans (image55 w d55.val)
  have link55 := highCarryAt_eq (Q rows base 55) (scalarCarry (base+55))
    7 (by rw [len55]; exact Nat.lt_of_lt_of_le (by decide : 7<8) hw8)
  rw [←d55cut] at link55
  have source55 : (w+d55.val)/10=0 :=
    link55.symm.trans (seven.alpha_cut.symm.trans p.cut55seven_zero)
  have len56 : (Q rows base 56).length=width :=
    (edge_ports width (base+56) _ _
      (actual_edge width rows hc (base+56) (phase_lt base 56 hb (by decide)))).1
  have raw56seven : (Q rows base 56).take 7=[14,12,15,9,7,9,17] := by
    simpa only [incoming.v_seven,old.prior.prior.u_nine,rs.2] using seven.q56
  have raw56 : (Q rows base 56).take 8=[14,12,15,9,7,9,17,P55 w d55.val] := by
    simpa only [raw56seven,eighth56,List.cons_append,List.nil_append] using
      (take_succ_getD (Q rows base 56) 7 (by rw [len56]; exact Nat.lt_of_lt_of_le (by decide : 7<8) hw8))
  obtain ⟨e56,e56cut,out56⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 56 (by decide) (by decide)
      8 (by decide) hw8 7 (by decide)
  have forward56 : (Q rows base 57).take 7=
      (step 56 [14,12,15,9,7,9,17,P55 w d55.val] e56.val).take 7 := by
    simpa only [raw56] using out56
  let q := (Q rows base 57).getD 6 0
  have qeq : q=Q56 (P55 w d55.val) e56.val :=
    (take_value _ _ 7 6 (by decide) forward56).trans (image56 (P55 w d55.val) e56.val)
  have qlower : 7≤q := by
    rw [qeq]
    exact incoming_lower w d55.val e56.val (Nat.le_of_lt_succ e56.isLt)
  have hw7 : 7≤width := Nat.le_trans (by decide : 7≤8) hw8
  have len57 : (Q rows base 57).length=width :=
    (edge_ports width (base+57) _ _
      (actual_edge width rows hc (base+57) (phase_lt base 57 hb (by decide)))).1
  have raw57six : (Q rows base 57).take 6=[8,9,5,17,17,7] := by
    simpa only [kGamma.1] using old.q57
  have raw57 : (Q rows base 57).take 7=[8,9,5,17,17,7,q] := by
    simpa only [raw57six,List.cons_append,List.nil_append] using
      (take_succ_getD (Q rows base 57) 6
        (by rw [len57]; exact Nat.lt_of_lt_of_le (by decide : 6<8) hw8))
  obtain ⟨a57,a57cut,out57⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 57 (by decide) (by decide)
      7 (by decide) hw7 7 (by decide)
  have forward57 : (Q rows base 58).take 7=
      (step 57 [8,9,5,17,17,7,q] a57.val).take 7 := by
    simpa only [raw57] using out57
  have seventh58 : (Q rows base 58).getD 6 0=R57 q a57.val :=
    (image_value _ _ 7 6 (by decide) forward57).trans (image57 q a57.val)
  have link57 := highCarryAt_eq (Q rows base 57) (scalarCarry (base+57))
    6 (by rw [len57]; exact Nat.lt_of_lt_of_le (by decide : 6<8) hw8)
  rw [←a57cut] at link57
  have source57 : (q+a57.val)/10=0 :=
    link57.symm.trans (seven.gamma_cut.symm.trans kGamma.2)
  have Rvalue : Terminal57FiveSeventeenFifthSeventeenTail.R k.val gamma.val=15 := by
    rw [kGamma.1,kGamma.2]; rfl
  have Vvalue : Terminal57FiveSeventeenFifthSeventeenTail.V
      (Terminal57FiveSeventeenFifthSeventeenTail.R k.val gamma.val) f.val=12 := by
    rw [Rvalue]
    exact tail_v_twelve f.val (Nat.le_of_lt_succ f.isLt)
  have Wvalue : Terminal57FiveSeventeenFifthSeventeenTail.W
      (Terminal57FiveSeventeenFifthSeventeenTail.V
        (Terminal57FiveSeventeenFifthSeventeenTail.R k.val gamma.val) f.val) g.val=6 := by
    rw [Vvalue,p.ports.1]; rfl
  have raw58six : (Q rows base 58).take 6=[16,18,11,15,15,15] := by
    simpa only [Rvalue] using old.q58
  have raw59six : (Q rows base 59).take 6=[15,16,11,8,12,12] := by
    simpa only [Vvalue] using old.q59
  have raw60six : (Q rows base 60).take 6=[11,14,3,18,5,6] := by
    simpa only [Wvalue] using old.q60
  have len58 : (Q rows base 58).length=width :=
    (edge_ports width (base+58) _ _
      (actual_edge width rows hc (base+58) (phase_lt base 58 hb (by decide)))).1
  have raw58 : (Q rows base 58).take 7=[16,18,11,15,15,15,R57 q a57.val] := by
    simpa only [raw58six,seventh58,List.cons_append,List.nil_append] using
      (take_succ_getD (Q rows base 58) 6
        (by rw [len58]; exact Nat.lt_of_lt_of_le (by decide : 6<8) hw8))
  obtain ⟨b58,b58cut,out58⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 58 (by decide) (by decide)
      7 (by decide) hw7 7 (by decide)
  have forward58 : (Q rows base 59).take 7=
      (step 58 [16,18,11,15,15,15,R57 q a57.val] b58.val).take 7 := by
    simpa only [raw58] using out58
  have seventh59 : (Q rows base 59).getD 6 0=S58 (R57 q a57.val) b58.val :=
    (image_value _ _ 7 6 (by decide) forward58).trans (image58 (R57 q a57.val) b58.val)
  have len59 : (Q rows base 59).length=width :=
    (edge_ports width (base+59) _ _
      (actual_edge width rows hc (base+59) (phase_lt base 59 hb (by decide)))).1
  have raw59 : (Q rows base 59).take 7=
      [15,16,11,8,12,12,S58 (R57 q a57.val) b58.val] := by
    simpa only [raw59six,seventh59,List.cons_append,List.nil_append] using
      (take_succ_getD (Q rows base 59) 6
        (by rw [len59]; exact Nat.lt_of_lt_of_le (by decide : 6<8) hw8))
  obtain ⟨c59,c59cut,out59⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 59 (by decide) (by decide)
      7 (by decide) hw7 7 (by decide)
  have forward59 : (Q rows base 60).take 7=
      (step 59 [15,16,11,8,12,12,S58 (R57 q a57.val) b58.val] c59.val).take 7 := by
    simpa only [raw59] using out59
  have seventh60 : (Q rows base 60).getD 6 0=
      T59 (S58 (R57 q a57.val) b58.val) c59.val :=
    (image_value _ _ 7 6 (by decide) forward59).trans
      (image59 (S58 (R57 q a57.val) b58.val) c59.val)
  have len60 : (Q rows base 60).length=width :=
    (edge_ports width (base+60) _ _
      (actual_edge width rows hc (base+60) (phase_lt base 60 hb (by decide)))).1
  have raw60 : (Q rows base 60).take 7=
      [11,14,3,18,5,6,T59 (S58 (R57 q a57.val) b58.val) c59.val] := by
    simpa only [raw60six,seventh60,List.cons_append,List.nil_append] using
      (take_succ_getD (Q rows base 60) 6
        (by rw [len60]; exact Nat.lt_of_lt_of_le (by decide : 6<8) hw8))
  obtain ⟨d60,d60cut,out60⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 60 (by decide) (by decide)
      7 (by decide) hw7 6 (by decide)
  have forward60 : (Q rows base 61).take 6=
      (step 60 [11,14,3,18,5,6,T59 (S58 (R57 q a57.val) b58.val) c59.val]
        d60.val).take 6 := by
    simpa only [raw60] using out60
  have sixth61 : (Q rows base 61).getD 5 0=
      X60 (T59 (S58 (R57 q a57.val) b58.val) c59.val) d60.val :=
    (take_value _ _ 6 5 (by decide) forward60).trans
      (image60 (T59 (S58 (R57 q a57.val) b58.val) c59.val) d60.val)
  have scalarUpper : X60 (T59 (S58 (R57 q a57.val) b58.val) c59.val) d60.val≤7 := by
    rw [←sixth61]
    exact sixthUpper
  have selected := seven_forced q a57.val b58.val c59.val d60.val
    (Nat.le_of_lt_succ a57.isLt) (Nat.le_of_lt_succ b58.isLt)
    (Nat.le_of_lt_succ c59.isLt) (Nat.le_of_lt_succ d60.isLt)
    qlower source57 scalarUpper
  have entry := incoming_eight w d55.val e56.val wlower
    (Nat.le_of_lt_succ d55.isLt) (Nat.le_of_lt_succ e56.isLt)
    source55 (qeq.symm.trans selected.1)
  have literal55 : (Q rows base 55).take 8=[7,6,7,14,13,9,8,4] := by
    simpa only [entry.1] using raw55
  have literal56 : (Q rows base 56).take 8=[14,12,15,9,7,9,17,9] := by
    simpa only [entry.2.2.1] using raw56
  have high55 : H rows base 55 8=1 := d55cut.symm.trans entry.2.1
  have high56 : H rows base 56 8=1 := e56cut.symm.trans entry.2.2.2
  have high57 : H rows base 57 7=1 := a57cut.symm.trans selected.2.1
  have low55 : lowCarryAt (Q rows base 55)
      (leftLow (base+55) (cut (base+55))) 8=0 := by
    unfold lowCarryAt
    rw [literal55]
    rcases hb with rfl | rfl | rfl <;> decide
  have low56 : lowCarryAt (Q rows base 56)
      (leftLow (base+56) (cut (base+56))) 8=1 := by
    unfold lowCarryAt
    rw [literal56]
    rcases hb with rfl | rfl | rfl <;> decide
  have value56 : (Q rows base 56).getD 7 0=9 :=
    take_value _ _ 8 7 (by decide) literal56
  have previous : highDigitAt (Q rows base 56) (scalarCarry (base+56)) (8-1)=0 := by
    change highDigitAt (Q rows base 56) (scalarCarry (base+56)) 7=0
    rw [highDigitAt_eq _ _ 7
      (by rw [len56]; exact Nat.lt_of_lt_of_le (by decide : 7<8) hw8)]
    change ((Q rows base 56).getD 7 0+H rows base 56 8)%10=0
    rw [value56,high56]
  have edge55 := actual_edge width rows hc (base+55) (phase_lt base 55 hb (by decide))
  have edge56 := actual_edge width rows hc (base+56) (phase_lt base 56 hb (by decide))
  have next55 : (base+55+1)%240=base+56 := phase_next base 55 hb (by decide)
  have next56 : (base+56+1)%240=base+57 := phase_next base 56 hb (by decide)
  have before : base+56-1=base+55 := phase_before56 base
  rw [next55] at edge55
  rw [next56] at edge56
  have edgeA : edgeB width (base+56-1) (Q rows base 55) (Q rows base 56)=true := by
    simpa only [before] using edge55
  have clockA : clock (base+56-1)=0 := by
    rcases hb with rfl | rfl | rfl <;> rfl
  have advanceA : advance (base+56-1)≠1 := by
    rcases hb with rfl | rfl | rfl <;> decide
  have clockB : clock (base+56)=1 := by
    rcases hb with rfl | rfl | rfl <;> rfl
  have advanceB : advance (base+56)=1 := by
    rcases hb with rfl | rfl | rfl <;> rfl
  have sourceLow : lowCarryAt (Q rows base 55)
      (leftLow (base+56-1) (cut (base+56-1))) 8=0 := by
    simpa only [before] using low55
  have sourceHigh : highCarryAt (Q rows base 55) (scalarCarry (base+56-1)) 8=1 := by
    simpa only [before] using high55
  have target : highCarryAt (Q rows base 57)
      (scalarCarry ((base+56+1)%240)) (8-1)=1 := by
    simpa only [next56] using high57
  exact MovingColumnDeadEnds.moving_no_high_dead_end width (base+56)
    (Q rows base 55) (Q rows base 56) (Q rows base 57)
    edgeA edge56 clockA advanceA clockB advanceB 8 (by decide) hw8
    sourceLow sourceHigh low56 high56 target previous

/-- The complete Incoming, Tail, corrected earlier54, and existing late61/65/69
histories remain available. Only the eleven arm is removed. -/
structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (m y v z u r s k : Fin 19) (A B a b e alpha beta gamma f g h : Fin 2) : Prop where
  prior : Terminal57FiveSeventeenFifthSeventeenIncoming.ActualProfile
    width rows base m y v z u r s k A B a b e alpha beta gamma f g h
  fifth61_thirteen : (Q rows base 61).getD 4 0=13
  ports :
    (r.val=6 ∧ s.val=13 ∧ k.val=3 ∧ gamma.val=0) ∨
    (r.val=8 ∧ s.val=17 ∧ k.val=7 ∧ gamma.val=1)

theorem caps_phase57_five_seventeen_fifth_seventeen_eleven_closed_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (Q rows base 57).getD 2 0=5)
    (hseventeen : (Q rows base 57).getD 3 0=17)
    (hfifth : (Q rows base 57).getD 4 0=17) :
    ∃ m y v z u r s k : Fin 19, ∃ A B a b e alpha beta gamma f g h : Fin 2,
      ActualProfile width rows base m y v z u r s k A B a b e alpha beta gamma f g h := by
  obtain ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,f,g,h,prior⟩ :=
    Terminal57FiveSeventeenFifthSeventeenIncoming.caps_phase57_five_seventeen_fifth_seventeen_incoming_profile
      width rows hc base hb hfive hseventeen hfifth
  have notEleven : (Q rows base 61).getD 4 0≠11 := by
    intro eleven
    exact profile_fifth61_eleven_excluded width rows hc base hb
      m y v z u r s k A B a b e alpha beta gamma f g h prior eleven
  have thirteen : (Q rows base 61).getD 4 0=13 := by
    rcases prior.prior.fifth61_values with eleven | thirteen
    · exact False.elim (notEleven eleven)
    · exact thirteen
  have ports :
      (r.val=6 ∧ s.val=13 ∧ k.val=3 ∧ gamma.val=0) ∨
      (r.val=8 ∧ s.val=17 ∧ k.val=7 ∧ gamma.val=1) := by
    rcases prior.ports.2 with three | sevenZero | sevenOne
    · rcases prior.earlier_seventh with six | eight
      · exact Or.inl ⟨six.1,six.2.2.1,three.1,three.2.1⟩
      · omega
    · exact False.elim (notEleven sevenZero.2.2)
    · rcases prior.earlier_seventh with six | eight
      · omega
      · exact Or.inr ⟨eight.1,eight.2.2.1,sevenOne.1,sevenOne.2.1⟩
  exact ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,f,g,h,⟨prior,thirteen,ports⟩⟩

theorem caps_phase57_five_seventeen_fifth_seventeen_eleven_closed_ports
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (Q rows base 57).getD 2 0=5)
    (hseventeen : (Q rows base 57).getD 3 0=17)
    (hfifth : (Q rows base 57).getD 4 0=17) :
    (Q rows base 61).getD 4 0=13 ∧ H rows base 55 7=0 ∧ H rows base 59 6=1 ∧
      (((Q rows base 55).getD 6 0=6 ∧ (Q rows base 56).getD 6 0=13 ∧
          (Q rows base 57).getD 5 0=3 ∧ H rows base 57 6=0) ∨
        ((Q rows base 55).getD 6 0=8 ∧ (Q rows base 56).getD 6 0=17 ∧
          (Q rows base 57).getD 5 0=7 ∧ H rows base 57 6=1)) := by
  obtain ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,f,g,h,p⟩ :=
    caps_phase57_five_seventeen_fifth_seventeen_eleven_closed_profile
      width rows hc base hb hfive hseventeen hfifth
  have prior := p.prior
  have incoming : Terminal57FiveSeventeenIncoming.ActualProfile
      width rows base m y v z u r s k A B a b e alpha beta gamma :=
    prior.prior.prior.prior.prior.prior.prior
  have seven : Terminal55SevenSeventh.ActualProfile
      width rows base m y v z u r s k A B a b e alpha beta gamma :=
    incoming.prior.prior.prior
  refine ⟨p.fifth61_thirteen,seven.alpha_cut.symm.trans prior.cut55seven_zero,
    prior.prior.cut59six_one,?_⟩
  simpa only [seven.rval,seven.sval,seven.kval,seven.gamma_cut] using p.ports

theorem caps_phase57_five_seventeen_fifth_seventeen_eleven_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (Q rows base 57).getD 2 0=5)
    (hseventeen : (Q rows base 57).getD 3 0=17)
    (hfifth : (Q rows base 57).getD 4 0=17)
    (eleven : (Q rows base 61).getD 4 0=11) : False := by
  obtain ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,f,g,h,p⟩ :=
    caps_phase57_five_seventeen_fifth_seventeen_eleven_closed_profile
      width rows hc base hb hfive hseventeen hfifth
  have thirteen := p.fifth61_thirteen
  omega

#print axioms profile_sixth61_upper
#print axioms profile_fifth61_eleven_excluded
#print axioms caps_phase57_five_seventeen_fifth_seventeen_eleven_closed_profile
#print axioms caps_phase57_five_seventeen_fifth_seventeen_eleven_closed_ports
#print axioms caps_phase57_five_seventeen_fifth_seventeen_eleven_excluded
end W20ScalarT240.Terminal57FiveSeventeenFifthSeventeenElevenClosed
