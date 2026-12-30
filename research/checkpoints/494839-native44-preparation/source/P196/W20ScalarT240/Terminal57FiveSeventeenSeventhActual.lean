import Lean
import P196.W20ScalarT240.Terminal57FiveSeventeenSeventhAlgebra
import P196.W20ScalarT240.Terminal57FiveSeventeenIncomingActual

namespace W20ScalarT240.Terminal57FiveSeventeenSeventh
open ExceptionalPrefix ColumnNormalization Terminal76Boundary ActualPrefixForward
open Terminal57FiveFourteenNineClosed
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

elab "p196FiveSeventeenSeventhEdge" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal55SevenFifthActual
    `W20ScalarT240.Terminal55SevenFifth.actual_edge)
private abbrev actual_edge := p196FiveSeventeenSeventhEdge

elab "p196FiveSeventeenSeventhPhaseLt" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal55SevenFifthActual
    `W20ScalarT240.Terminal55SevenFifth.phase_lt)
private abbrev phase_lt := p196FiveSeventeenSeventhPhaseLt

elab "p196FiveSeventeenSeventhForward" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal55SevenFifthActual
    `W20ScalarT240.Terminal55SevenFifth.actual_forward)
private abbrev actual_forward := p196FiveSeventeenSeventhForward

elab "p196FiveSeventeenSeventhValue" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal55SevenFifthActual
    `W20ScalarT240.Terminal55SevenFifth.take_value)
private abbrev take_value := p196FiveSeventeenSeventhValue

elab "p196FiveSeventeenSeventhTakeSucc" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal55SevenFifthActual
    `W20ScalarT240.Terminal55SevenFifth.take_succ_getD)
private abbrev take_succ_getD := p196FiveSeventeenSeventhTakeSucc

structure Earlier54Profile (rows : List (List Nat)) (base z r : Nat)
    (j : Fin 3) (x p y : Fin 19) (K : Fin 2) (R : Nat) (eta : Fin 2) : Prop where
  prior : Terminal57FiveIncoming54Conditional.Incoming54Profile rows base j x p y K
  fourth_values : x.val=8 ∨ x.val=17
  fifth_values : p.val=5 ∨ p.val=14
  Rval : R=(rows.getD (base+54) []).getD 6 0
  eta_cut : eta.val=highCarryAt (rows.getD (base+54) []) (scalarCarry (base+54)) 7
  q54 : (rows.getD (base+54) []).take 7=source54 j x.val p.val y.val ++ [R]
  q55 : (rows.getD (base+55) []).take 7=
    (step 54 (source54 j x.val p.val y.val ++ [R]) eta.val).take 7
  same_cut : (R+eta.val)/10=K.val
  offset : (y.val+K.val)%10+5=z
  seventh : r=(R+low6 j x.val p.val y.val)%10+(y.val+(R+eta.val)/10)%10

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (m y v z u r s k : Fin 19) (A B a b e alpha beta gamma : Fin 2) : Prop where
  prior : Terminal57FiveSeventeenIncoming.ActualProfile width rows base m y v z u r s k
    A B a b e alpha beta gamma
  earlier54 : ∃ j : Fin 3, ∃ x p Y : Fin 19, ∃ K : Fin 2, ∃ R : Nat, ∃ eta : Fin 2,
    Earlier54Profile rows base z.val r.val j x p Y K R eta
  adjacent55 : (rows.getD (base+55) []).getD 5 0≤
      (rows.getD (base+55) []).getD 6 0+5 ∧
    (rows.getD (base+55) []).getD 6 0≤(rows.getD (base+55) []).getD 5 0+4
  sixth56_not_twelve : (rows.getD (base+56) []).getD 5 0≠12
  fifth57 : 9≤(rows.getD (base+57) []).getD 4 0 ∧
    (rows.getD (base+57) []).getD 4 0≤17 ∧
    (rows.getD (base+57) []).getD 4 0≠10

/-- The next incoming54 column is attached to the same original fourth17
caller. Its source55 window removes u56=12 through the accepted old Joint
projection; no saved classifier is reconstructed. -/
theorem caps_phase57_five_seventeen_seventh_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (hseventeen : (rows.getD (base+57) []).getD 3 0=17) :
    ∃ m y v z u r s k : Fin 19, ∃ A B a b e alpha beta gamma : Fin 2,
      ActualProfile width rows base m y v z u r s k A B a b e alpha beta gamma := by
  obtain ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,old⟩ :=
    Terminal57FiveSeventeenIncoming.caps_phase57_five_seventeen_incoming_profile
      width rows hc base hb hfive hseventeen
  have seven : Terminal55SevenSeventh.ActualProfile width rows base m y v z u r s k
      A B a b e alpha beta gamma := old.prior.prior.prior
  have six : Terminal55SevenSixth.ActualProfile rows base m y v z u A B a b e :=
    seven.prior.prior
  obtain ⟨j,x,p,Y,K,incoming,xvalues,pvalues⟩ := old.earlier54
  have hw8 := old.prior.width_eight
  have ports54 := edge_ports width (base+54) _ _
    (actual_edge width rows hc _ (phase_lt base 54 hb (by decide)))
  have h6 : 6<(rows.getD (base+54) []).length := by rw [ports54.1]; omega
  let R := (rows.getD (base+54) []).getD 6 0
  have q54 : (rows.getD (base+54) []).take 7=source54 j x.val p.val Y.val ++ [R] := by
    rw [take_succ_getD _ 6 h6,incoming.q54]
  obtain ⟨eta,eta_cut,out54⟩ := actual_forward width rows hc base hb
    54 (by decide) 7 (by decide) (by omega) 7 (by decide)
  have q55 : (rows.getD (base+55) []).take 7=
      (step 54 (source54 j x.val p.val Y.val ++ [R]) eta.val).take 7 := by
    change (rows.getD (base+55) []).take 7=
      (step 54 ((rows.getD (base+54) []).take 7) eta.val).take 7 at out54
    simpa only [q54] using out54
  have cut := highCarryAt_eq (rows.getD (base+54) []) (scalarCarry (base+54)) 6 h6
  rw [←eta_cut] at cut
  have same_cut : (R+eta.val)/10=K.val := cut.symm.trans incoming.acut.symm
  have sixth := (take_value _ _ 6 5 (by decide) incoming.q55).symm.trans
    (take_value _ _ 6 5 (by decide) old.q55)
  have zLower : 5≤z.val := by simpa only [six.zval] using old.sixth55.1
  have zUpper : z.val≤9 := by simpa only [six.zval] using old.sixth55.2
  have offset := delayed_offset j x.val p.val Y.val K.val z.val
    xvalues pvalues (Nat.le_of_lt_succ Y.isLt) (Nat.le_of_lt_succ K.isLt)
    zLower zUpper sixth
  have getter : (rows.getD (base+55) []).getD 6 0=
      (step 54 (source54 j x.val p.val Y.val ++ [R]) eta.val).getD 6 0 := by
    have value := take_value _ _ 7 6 (by decide) q55
    simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,
      show 6<7 by decide,↓reduceIte] using value
  have image : r.val=(R+low6 j x.val p.val Y.val)%10+
      (Y.val+(R+eta.val)/10)%10 :=
    seven.rval.trans (getter.trans (seventh_image j x.val p.val Y.val R eta.val))
  have adjacent := adjacent_bounds j x.val p.val Y.val K.val R eta.val z.val r.val
    offset same_cut image
  have uNotTwelve : u.val≠12 := by
    intro twelve
    have old5 : (z.val+a.val)/10=0 := six.cut55_link.trans old.A_zero
    have selected := twelve_forces_nine z.val a.val r.val alpha.val
      zLower zUpper (Nat.le_of_lt_succ a.isLt) (Nat.le_of_lt_succ alpha.isLt)
      old5 (six.u_eq.symm.trans twelve) seven.cut55_link adjacent.2
    have sNine : s.val=9 := seven.s_eq.trans selected.2.2.2.2
    have joint : Terminal55SevenForwardJoin.Joint 7 u.val 9 := by
      simpa only [old.v_seven,sNine] using old.prior.prior.selected
    have allowed := Terminal55SevenForwardJoin.nine_values 7 u (Or.inr rfl) joint
    simp [Terminal55SevenForwardJoin.Nine,twelve] at allowed
  have uCover : u.val=9 ∨ (11≤u.val ∧ u.val≤18) := by
    simpa only [six.uval] using old.sixth56
  have fifthValue : (rows.getD (base+57) []).getD 4 0=
      Terminal55SevenSixth.fifth57 7 u.val b.val := by
    simpa only [old.v_seven] using six.fifth_val
  have fifthBound := fifth_projection u.val b.val (Nat.le_of_lt_succ b.isLt)
    uCover uNotTwelve
  exact ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,{
    prior := old
    earlier54 := ⟨j,x,p,Y,K,R,eta,{
      prior := incoming
      fourth_values := xvalues
      fifth_values := pvalues
      Rval := rfl
      eta_cut := eta_cut
      q54 := q54
      q55 := q55
      same_cut := same_cut
      offset := offset
      seventh := image }⟩
    adjacent55 := by simpa only [six.zval,seven.rval] using adjacent
    sixth56_not_twelve := by simpa only [six.uval] using uNotTwelve
    fifth57 := by simpa only [←fifthValue] using fifthBound }⟩

theorem caps_phase57_five_seventeen_seventh_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (hseventeen : (rows.getD (base+57) []).getD 3 0=17) :
    ((rows.getD (base+55) []).getD 5 0≤(rows.getD (base+55) []).getD 6 0+5 ∧
      (rows.getD (base+55) []).getD 6 0≤(rows.getD (base+55) []).getD 5 0+4) ∧
    (rows.getD (base+56) []).getD 5 0≠12 ∧
    (9≤(rows.getD (base+57) []).getD 4 0 ∧
      (rows.getD (base+57) []).getD 4 0≤17 ∧
      (rows.getD (base+57) []).getD 4 0≠10) := by
  obtain ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,p⟩ :=
    caps_phase57_five_seventeen_seventh_profile width rows hc base hb hfive hseventeen
  exact ⟨p.adjacent55,p.sixth56_not_twelve,p.fifth57⟩

theorem caps_phase57_five_seventeen_ten_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (hseventeen : (rows.getD (base+57) []).getD 3 0=17)
    (hten : (rows.getD (base+57) []).getD 4 0=10) : False :=
  (caps_phase57_five_seventeen_seventh_values width rows hc base hb hfive hseventeen).2.2.2.2 hten

#print axioms caps_phase57_five_seventeen_seventh_profile
#print axioms caps_phase57_five_seventeen_seventh_values
#print axioms caps_phase57_five_seventeen_ten_excluded
end W20ScalarT240.Terminal57FiveSeventeenSeventh
