import P196.W20ScalarT240.Terminal56SixSixteenSixteenIncomingActual
import P196.W20ScalarT240.Terminal56SixSixteenSixteenCut58Actual

namespace W20ScalarT240.Terminal56SixSixteenSixteenWidthEight
open ExceptionalPrefix ColumnNormalization Terminal76Boundary ActualPrefixForward
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem last_base (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (zero : (scalar (base+55)+scalarCarry (base+55))/10=0) : base=160 := by
  rcases hb with rfl | rfl | rfl
  · have nonzero : (scalar 55+scalarCarry 55)/10≠0 := by decide +kernel
    exact False.elim (nonzero zero)
  · have nonzero : (scalar 135+scalarCarry 135)/10≠0 := by decide +kernel
    exact False.elim (nonzero zero)
  · rfl

theorem physical160 :
    scalar 215=4 ∧ scalarCarry 215=0 ∧ scalarCarry 216=0 ∧
      scalar 217=16 ∧ scalarCarry 217=1 := by decide +kernel

theorem seventh57_image :
    (step 57 [8,9,7,8,14,15,16] 1).take 6=[16,18,14,17,9,12] := by rfl

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem phase_lt (base s : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s≤69) : base+s<240 := by
  omega

private theorem phase_facts (base s : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s≤68) :
    base+s<240 ∧ (base+s+1)%240=base+(s+1) ∧ (base+s)%4=s%4 := by
  omega

private theorem shifted_checker (base s : Nat) (q z : List Nat) (inward : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s<80) :
    partialEdgeB (base+s) q z inward=partialEdgeB s q z inward := by
  rcases hb with rfl | rfl | rfl
  · simp only [Nat.zero_add]
  · simpa only [Nat.add_comm] using partialEdgeB_add80 s q z inward (by omega)
  · simpa only [Nat.add_comm] using partialEdgeB_add160 s q z inward hs

private theorem actual_forward
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (s : Nat) (hs : s≤68) (k : Nat) (hk : 0<k) (hkw : k≤width)
    (r : Nat) (hr : r≤k-advance s) :
    ∃ a : Fin 2,
      a.val=highCarryAt (rows.getD (base+s) []) (scalarCarry (base+s)) k ∧
      (rows.getD (base+(s+1)) []).take r=
        forwardPrefix s ((rows.getD (base+s) []).take k) a.val r := by
  have facts := phase_facts base s hb hs
  have he := actual_edge width rows hc (base+s) facts.1
  have hp := edge_partial_prefix width (base+s) (rows.getD (base+s) [])
    (rows.getD ((base+s+1)%240) []) k he facts.1 hk hkw
  have ha : advance (base+s)=advance s := by
    simp only [advance,facts.2.2]
  rw [facts.2.1,ha] at hp
  rw [shifted_checker base s _ _ _ hb (Nat.lt_of_le_of_lt hs (by decide))] at hp
  let inward := highCarryAt (rows.getD (base+s) []) (scalarCarry (base+s)) k
  have hf := partial_edge_forward s _ _ inward hp
  refine ⟨⟨inward,Nat.lt_succ_of_le hf.1⟩,rfl,?_⟩
  have cropped := congrArg (List.take r) hf.2
  simpa only [forwardPrefix,List.take_take,Nat.min_eq_left hr] using cropped

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte] using value

private theorem take_succ_getD (q : List Nat) (n : Nat) (hn : n<q.length) :
    q.take (n+1)=q.take n ++ [q.getD n 0] := by
  induction q generalizing n with
  | nil => simp at hn
  | cons z zs ih =>
    cases n with
    | zero => rfl
    | succ n =>
      exact congrArg (fun p : List Nat => z::p)
        (ih n (by simpa only [List.length_cons,Nat.succ_lt_succ_iff] using hn))

private theorem quotient_twelve (c : Nat) (hc : c≤1) : (12+c)/10=1 := by omega

private theorem width_seven_eq (width : Nat) (lower : 7≤width)
    (notEight : ¬8≤width) : width=7 := by omega

private theorem at_width_seven
    (rows : List (List Nat)) (hc : capsB 7 rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (p s k : Fin 19) (C D E : Fin 2)
    (incoming : Terminal56SixSixteenSixteenIncoming.ActualProfile 7 rows base p s k C D E)
    (zero58 : highCarryAt (rows.getD (base+58) []) (scalarCarry (base+58)) 5=0) :
    False := by
  have ports55 := edge_ports 7 (base+55) _ _
    (actual_edge 7 rows hc (base+55) (phase_lt base 55 hb (by decide)))
  have ports56 := edge_ports 7 (base+56) _ _
    (actual_edge 7 rows hc (base+56) (phase_lt base 56 hb (by decide)))
  have ports57 := edge_ports 7 (base+57) _ _
    (actual_edge 7 rows hc (base+57) (phase_lt base 57 hb (by decide)))
  have tail55 : (rows.getD (base+55) []).getD 6 0=scalar (base+55) := by
    simpa only [tailDigit] using
      caps_scalar_tail 7 rows hc (base+55) (phase_lt base 55 hb (by decide))
  have end55 : highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 7=
      scalarCarry (base+55) := by
    simpa only [ports55.1] using
      highCarryAt_length (rows.getD (base+55) []) (scalarCarry (base+55))
  have pPhysical : p.val=scalar (base+55) := incoming.pval.trans tail55
  have CPhysical : C.val=scalarCarry (base+55) := incoming.Ccut.trans end55
  have zeroPhysical : (scalar (base+55)+scalarCarry (base+55))/10=0 := by
    simpa only [pPhysical,CPhysical] using incoming.gate55
  have baseValue := last_base base hb zeroPhysical
  have scalar55 : scalar (base+55)=4 := by
    simpa only [baseValue] using physical160.1
  have carry55 : scalarCarry (base+55)=0 := by
    simpa only [baseValue] using physical160.2.1
  have carry56 : scalarCarry (base+56)=0 := by
    simpa only [baseValue] using physical160.2.2.1
  have scalar57 : scalar (base+57)=16 := by
    simpa only [baseValue] using physical160.2.2.2.1
  have carry57 : scalarCarry (base+57)=1 := by
    simpa only [baseValue] using physical160.2.2.2.2
  have pFour : p.val=4 := pPhysical.trans scalar55
  have CZero : C.val=0 := CPhysical.trans carry55
  have end56 : highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 7=
      scalarCarry (base+56) := by
    simpa only [ports56.1] using
      highCarryAt_length (rows.getD (base+56) []) (scalarCarry (base+56))
  have DZero : D.val=0 := incoming.Dcut.trans (end56.trans carry56)
  have sEight : s.val=8 := by
    simpa only [pFour,CZero] using incoming.incoming_image
  have kFifteen : k.val=15 := by
    simpa only [sEight,DZero] using incoming.formula57
  have q57six : (rows.getD (base+57) []).take 6=[8,9,7,8,14,15] := by
    simpa only [kFifteen] using incoming.q57
  have tail57 : (rows.getD (base+57) []).getD 6 0=scalar (base+57) := by
    simpa only [tailDigit] using
      caps_scalar_tail 7 rows hc (base+57) (phase_lt base 57 hb (by decide))
  have last57 : (rows.getD (base+57) []).getD 6 0=16 := tail57.trans scalar57
  have q57 : (rows.getD (base+57) []).take 7=[8,9,7,8,14,15,16] := by
    simpa only [q57six,last57] using
      (take_succ_getD (rows.getD (base+57) []) 6 (by rw [ports57.1]; decide))
  have end57 : highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 7=
      scalarCarry (base+57) := by
    simpa only [ports57.1] using
      highCarryAt_length (rows.getD (base+57) []) (scalarCarry (base+57))
  obtain ⟨F,Fcut,out57⟩ := actual_forward 7 rows hc base hb
    57 (by decide) 7 (by decide) (by decide) 6 (by decide)
  have FOne : F.val=1 := Fcut.trans (end57.trans carry57)
  change (rows.getD (base+58) []).take 6=
    (step 57 ((rows.getD (base+57) []).take 7) F.val).take 6 at out57
  rw [q57,FOne] at out57
  have q58 : (rows.getD (base+58) []).take 6=[16,18,14,17,9,12] :=
    out57.trans seventh57_image
  have value58 : (rows.getD (base+58) []).getD 5 0=12 :=
    take_value _ _ 6 5 (by decide) q58
  have ports58 := edge_ports 7 (base+58) _ _
    (actual_edge 7 rows hc (base+58) (phase_lt base 58 hb (by decide)))
  have gate58 := highCarryAt_eq (rows.getD (base+58) []) (scalarCarry (base+58)) 5
    (by rw [ports58.1]; decide)
  have one58 : highCarryAt (rows.getD (base+58) []) (scalarCarry (base+58)) 5=1 := by
    calc
      _=((rows.getD (base+58) []).getD 5 0+
          highCarryAt (rows.getD (base+58) []) (scalarCarry (base+58)) 6)/10 := gate58
      _=(12+highCarryAt (rows.getD (base+58) []) (scalarCarry (base+58)) 6)/10 := by
        rw [value58]
      _=1 := quotient_twelve _ (ports58.2.2.2.2.1 6)
  exact Nat.zero_ne_one (zero58.symm.trans one58)


structure WidthProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (p s k : Fin 19) (C D E : Fin 2) : Prop where
  incoming : Terminal56SixSixteenSixteenIncoming.ActualProfile width rows base p s k C D E
  outgoing : ∃ (u y : Fin 19) (t a b c d e f g h : Fin 2),
    Terminal57EightHighCarryProjection.ActualProfile width rows base u y t a b c d e f g h ∧
      b.val=0 ∧ c.val=1 ∧ (rows.getD (base+61) []).take 4=[7,6,8,14]
  cut58_zero : highCarryAt (rows.getD (base+58) []) (scalarCarry (base+58)) 5=0
  width_eight : 8≤width

theorem caps_phase56_six_sixteen_sixteen_width_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (hSixteen : (rows.getD (base+56) []).getD 5 0=16) :
    ∃ (p s k : Fin 19) (C D E : Fin 2), WidthProfile width rows base p s k C D E := by
  obtain ⟨p,s,k,C,D,E,incoming⟩ :=
    Terminal56SixSixteenSixteenIncoming.caps_phase56_six_sixteen_sixteen_incoming_profile
      width rows hc base hb h56 h16 hSixteen
  obtain ⟨u,y,t,a,b,c,d,e,f,g,h,outgoing,bZero,cOne,q61⟩ :=
    Terminal56SixSixteenSixteenCut58.caps_phase56_six_sixteen_sixteen_cut58_profile
      width rows hc base hb h56 h16 hSixteen
  have cut58 : highCarryAt (rows.getD (base+58) []) (scalarCarry (base+58)) 5=0 :=
    outgoing.prior.bcut.symm.trans bZero
  have widthEight : 8≤width := by
    by_cases hwidth : 8≤width
    · exact hwidth
    · have value := width_seven_eq width incoming.width_seven hwidth
      subst width
      exact False.elim (at_width_seven rows hc base hb p s k C D E incoming cut58)
  exact ⟨p,s,k,C,D,E,
    { incoming := incoming
      outgoing := ⟨u,y,t,a,b,c,d,e,f,g,h,outgoing,bZero,cOne,q61⟩
      cut58_zero := cut58
      width_eight := widthEight }⟩

theorem caps_phase56_six_sixteen_sixteen_width_eight
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (hSixteen : (rows.getD (base+56) []).getD 5 0=16) : 8≤width := by
  obtain ⟨p,s,k,C,D,E,profile⟩ :=
    caps_phase56_six_sixteen_sixteen_width_profile width rows hc base hb h56 h16 hSixteen
  exact profile.width_eight

#print axioms last_base
#print axioms physical160
#print axioms seventh57_image
#print axioms caps_phase56_six_sixteen_sixteen_width_profile
#print axioms caps_phase56_six_sixteen_sixteen_width_eight
end W20ScalarT240.Terminal56SixSixteenSixteenWidthEight
