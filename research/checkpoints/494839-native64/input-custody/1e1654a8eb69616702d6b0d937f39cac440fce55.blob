import P196.W20ScalarT240.Terminal57FiveSeventeenFifthSeventeenIncomingAlgebra
import P196.W20ScalarT240.Terminal57FiveSeventeenFifthSeventeenTailActual

namespace W20ScalarT240.Terminal57FiveSeventeenFifthSeventeenIncoming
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

private theorem image_value (q model : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=model.take n) : q.getD i 0=model.getD i 0 := by
  have left := take_value q (model.take n) n i hi hp
  have right := take_value model (model.take n) n i hi rfl
  exact left.trans right.symm

/-- This consumes the whole pending Tail profile. The next actual column at54
bounds the same eighth55 used at55 and56; every new inlet remains separate. -/
theorem profile_seventh_five_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (m y v z u r s k : Fin 19) (A B a b e alpha beta gamma f g h : Fin 2)
    (old : Terminal57FiveSeventeenFifthSeventeenTail.ActualProfile
      width rows base m y v z u r s k A B a b e alpha beta gamma f g h)
    (rFive : r.val=5) : False := by
  have incoming : Terminal57FiveSeventeenIncoming.ActualProfile
      width rows base m y v z u r s k A B a b e alpha beta gamma :=
    old.prior.prior.prior.prior.prior
  have earlier := old.prior.prior.prior.prior
  have seven : Terminal55SevenSeventh.ActualProfile
      width rows base m y v z u r s k A B a b e alpha beta gamma :=
    incoming.prior.prior.prior
  have hw8 : 8≤width := incoming.prior.width_eight
  have selected : alpha.val=1 ∧ s.val=12 ∧ k.val=2 := by
    rcases old.earlier_seventh with five | six | eight
    · exact ⟨five.2.1,five.2.2.1,five.2.2.2⟩
    · omega
    · omega
  have gammaOne : gamma.val=1 := by
    rcases old.ports.2 with two | three | sevenZero | sevenOne
    · exact two.2.1
    · omega
    · omega
    · omega
  obtain ⟨j,x,p,Y,K,R,eta,prior54⟩ := earlier.earlier54
  have ports54 := edge_ports width (base+54) _ _
    (actual_edge width rows hc (base+54) (by omega))
  have len54 : (Q rows base 54).length=width := ports54.1
  have Rbound : R≤18 := ports54.2.2.1 R
    (List.mem_of_mem_take (by rw [prior54.q54]; simp))
  have offset : (Y.val+(Y.val+K.val)/10)%10+5=9 :=
    prior54.offset.trans old.sixth55_nine
  have image : 5=(R+low6 j x.val p.val Y.val)%10+(Y.val+K.val)%10 := by
    simpa only [prior54.same_cut] using rFive.symm.trans prior54.seventh
  have Rvalues := earlier_five j x.val p.val Y.val K.val R eta.val
    (Nat.le_of_lt_succ x.isLt) (Nat.le_of_lt_succ p.isLt)
    (Nat.le_of_lt_succ Y.isLt) (Nat.le_of_lt_succ K.isLt) Rbound
    (Nat.le_of_lt_succ eta.isLt) offset prior54.same_cut image
  let S := (Q rows base 54).getD 7 0
  have h7 : 7<(Q rows base 54).length := by rw [len54]; omega
  have raw54 : (Q rows base 54).take 8=
      source54 j x.val p.val Y.val++[R,S] := by
    simpa only [prior54.q54,List.append_assoc,List.cons_append,List.nil_append] using
      (take_succ_getD (Q rows base 54) 7 h7)
  obtain ⟨theta,thetaCut,out54⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 54 (by decide) (by decide)
      8 (by decide) hw8 8 (by decide)
  have forward54 : (Q rows base 55).take 8=
      (step 54 (source54 j x.val p.val Y.val++[R,S]) theta.val).take 8 := by
    simpa only [raw54] using out54
  have link54 := highCarryAt_eq (Q rows base 54) (scalarCarry (base+54)) 7 h7
  rw [←thetaCut] at link54
  have etaEq : (S+theta.val)/10=eta.val :=
    link54.symm.trans prior54.eta_cut.symm
  let w := (Q rows base 55).getD 7 0
  have eighth55 : w=
      (S+(R+low6 j x.val p.val Y.val)/10)%10+(R+eta.val)%10 := by
    have value := (image_value _ _ 8 7 (by decide) forward54).trans
      (eighth_image54 j x.val p.val Y.val R S theta.val)
    simpa only [etaEq] using value
  have wbound : w≤11 := by
    rw [eighth55]
    exact eighth_bound j x.val p.val Y.val R S eta.val
      Rvalues (Nat.le_of_lt_succ eta.isLt)
  have ports55 := edge_ports width (base+55) _ _
    (actual_edge width rows hc (base+55) (by omega))
  have len55 : (Q rows base 55).length=width := ports55.1
  have raw55seven : (Q rows base 55).take 7=[7,6,7,14,13,9,5] := by
    simpa only [incoming.m_fourteen,incoming.y_thirteen,old.sixth55_nine,rFive]
      using seven.q55
  have raw55 : (Q rows base 55).take 8=[7,6,7,14,13,9,5,w] := by
    simpa only [raw55seven,List.cons_append,List.nil_append] using
      (take_succ_getD (Q rows base 55) 7 (by rw [len55]; omega))
  obtain ⟨d,dcut,out55⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 55 (by decide) (by decide)
      8 (by decide) hw8 8 (by decide)
  have forward55 : (Q rows base 56).take 8=
      (step 55 [7,6,7,14,13,9,5,w] d.val).take 8 := by
    simpa only [raw55] using out55
  have eighth56 : (Q rows base 56).getD 7 0=U w d.val :=
    (image_value _ _ 8 7 (by decide) forward55).trans (eighth_image55 w d.val)
  have link55 := highCarryAt_eq (Q rows base 55) (scalarCarry (base+55))
    7 (by rw [len55]; omega)
  rw [←dcut] at link55
  have sourceOne : (w+d.val)/10=1 :=
    link55.symm.trans (seven.alpha_cut.symm.trans selected.1)
  have reflected : U w d.val=9 ∨ U w d.val≤3 :=
    small_reflected w d.val wbound (Nat.le_of_lt_succ d.isLt) sourceOne
  have ports56 := edge_ports width (base+56) _ _
    (actual_edge width rows hc (base+56) (by omega))
  have len56 : (Q rows base 56).length=width := ports56.1
  have raw56seven : (Q rows base 56).take 7=[14,12,15,9,7,9,12] := by
    simpa only [incoming.v_seven,old.prior.prior.u_nine,selected.2.1]
      using seven.q56
  have raw56 : (Q rows base 56).take 8=[14,12,15,9,7,9,12,U w d.val] := by
    simpa only [raw56seven,eighth56,List.cons_append,List.nil_append] using
      (take_succ_getD (Q rows base 56) 7 (by rw [len56]; omega))
  obtain ⟨epsilon,epsilonCut,out56⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 56 (by decide) (by decide)
      8 (by decide) hw8 7 (by decide)
  have forward56 : (Q rows base 57).take 7=
      (step 56 [14,12,15,9,7,9,12,U w d.val] epsilon.val).take 7 := by
    simpa only [raw56] using out56
  have seventh57 : (Q rows base 57).getD 6 0=T (U w d.val) epsilon.val :=
    (take_value _ _ 7 6 (by decide) forward56).trans
      (seventh_image56 (U w d.val) epsilon.val)
  have seventhUpper : (Q rows base 57).getD 6 0≤6 := by
    rw [seventh57]
    exact small_moving (U w d.val) epsilon.val
      (Nat.le_of_lt_succ epsilon.isLt) reflected
  obtain ⟨G,Gcut,_⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 57 (by decide) (by decide)
      7 (by decide) (by omega) 7 (by decide)
  have len57 : (Q rows base 57).length=width :=
    (edge_ports width (base+57) _ _
      (actual_edge width rows hc (base+57) (by omega))).1
  have link57 := highCarryAt_eq (Q rows base 57) (scalarCarry (base+57))
    6 (by rw [len57]; omega)
  rw [←Gcut] at link57
  have smallQuotient : ((Q rows base 57).getD 6 0+G.val)/10=0 :=
    Nat.div_eq_of_lt (by have bound := G.isLt; omega)
  have high57 : H rows base 57 6=1 := seven.gamma_cut.symm.trans gammaOne
  rw [smallQuotient] at link57
  change H rows base 57 6=0 at link57
  omega

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (m y v z u r s k : Fin 19) (A B a b e alpha beta gamma f g h : Fin 2) : Prop where
  prior : Terminal57FiveSeventeenFifthSeventeenTail.ActualProfile
    width rows base m y v z u r s k A B a b e alpha beta gamma f g h
  sixth57_values : k.val=3 ∨ k.val=7
  seventh55_values : r.val=6 ∨ r.val=8
  cut55seven_zero : alpha.val=0
  earlier_seventh :
    (r.val=6 ∧ alpha.val=0 ∧ s.val=13 ∧ k.val=3) ∨
    (r.val=8 ∧ alpha.val=0 ∧ s.val=17 ∧ k.val=7)
  ports : RemainingPorts k.val gamma.val g.val ((Q rows base 61).getD 4 0)

theorem caps_phase57_five_seventeen_fifth_seventeen_incoming_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (Q rows base 57).getD 2 0=5)
    (hseventeen : (Q rows base 57).getD 3 0=17)
    (hfifth : (Q rows base 57).getD 4 0=17) :
    ∃ m y v z u r s k : Fin 19, ∃ A B a b e alpha beta gamma f g h : Fin 2,
      ActualProfile width rows base m y v z u r s k A B a b e alpha beta gamma f g h := by
  obtain ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,f,g,h,old⟩ :=
    Terminal57FiveSeventeenFifthSeventeenTail.caps_phase57_five_seventeen_fifth_seventeen_tail_profile
      width rows hc base hb hfive hseventeen hfifth
  have notFive : r.val≠5 := by
    intro five
    exact profile_seventh_five_excluded width rows hc base hb
      m y v z u r s k A B a b e alpha beta gamma f g h old five
  have earlier :
      (r.val=6 ∧ alpha.val=0 ∧ s.val=13 ∧ k.val=3) ∨
      (r.val=8 ∧ alpha.val=0 ∧ s.val=17 ∧ k.val=7) := by
    rcases old.earlier_seventh with five | six | eight
    · exact False.elim (notFive five.1)
    · exact Or.inl six
    · exact Or.inr eight
  have kvalues : k.val=3 ∨ k.val=7 := by
    rcases earlier with six | eight
    · exact Or.inl six.2.2.2
    · exact Or.inr eight.2.2.2
  have rvalues : r.val=6 ∨ r.val=8 := by
    rcases earlier with six | eight
    · exact Or.inl six.1
    · exact Or.inr eight.1
  have alphaZero : alpha.val=0 := by
    rcases earlier with six | eight
    · exact six.2.1
    · exact eight.2.1
  have notTwo : k.val≠2 := by rcases kvalues with three | seven <;> omega
  exact ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,f,g,h,{
    prior := old
    sixth57_values := kvalues
    seventh55_values := rvalues
    cut55seven_zero := alphaZero
    earlier_seventh := earlier
    ports := remaining_ports k.val gamma.val g.val
      ((Q rows base 61).getD 4 0) old.ports notTwo }⟩

theorem caps_phase57_five_seventeen_fifth_seventeen_incoming_ports
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (Q rows base 57).getD 2 0=5)
    (hseventeen : (Q rows base 57).getD 3 0=17)
    (hfifth : (Q rows base 57).getD 4 0=17) :
    RemainingPorts ((Q rows base 57).getD 5 0) (H rows base 57 6)
      (H rows base 59 6) ((Q rows base 61).getD 4 0) ∧
    H rows base 55 7=0 ∧
    (((Q rows base 55).getD 6 0=6 ∧ (Q rows base 56).getD 6 0=13 ∧
        (Q rows base 57).getD 5 0=3) ∨
      ((Q rows base 55).getD 6 0=8 ∧ (Q rows base 56).getD 6 0=17 ∧
        (Q rows base 57).getD 5 0=7)) := by
  obtain ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,f,g,h,p⟩ :=
    caps_phase57_five_seventeen_fifth_seventeen_incoming_profile
      width rows hc base hb hfive hseventeen hfifth
  have incoming : Terminal57FiveSeventeenIncoming.ActualProfile
      width rows base m y v z u r s k A B a b e alpha beta gamma :=
    p.prior.prior.prior.prior.prior.prior
  have seven : Terminal55SevenSeventh.ActualProfile
      width rows base m y v z u r s k A B a b e alpha beta gamma :=
    incoming.prior.prior.prior
  refine ⟨?_,seven.alpha_cut.symm.trans p.cut55seven_zero,?_⟩
  · simpa only [seven.kval,seven.gamma_cut,p.prior.gcut] using p.ports
  · have values :
        (r.val=6 ∧ s.val=13 ∧ k.val=3) ∨
        (r.val=8 ∧ s.val=17 ∧ k.val=7) := by
      rcases p.earlier_seventh with six | eight
      · exact Or.inl ⟨six.1,six.2.2.1,six.2.2.2⟩
      · exact Or.inr ⟨eight.1,eight.2.2.1,eight.2.2.2⟩
    simpa only [seven.rval,seven.sval,seven.kval] using values

#print axioms profile_seventh_five_excluded
#print axioms caps_phase57_five_seventeen_fifth_seventeen_incoming_profile
#print axioms caps_phase57_five_seventeen_fifth_seventeen_incoming_ports
end W20ScalarT240.Terminal57FiveSeventeenFifthSeventeenIncoming
