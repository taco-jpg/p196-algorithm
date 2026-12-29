import P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoFutureAlgebra
import P196.W20ScalarT240.Terminal56SixSixteenSixteenSeventhTwo
import P196.W20ScalarT240.Terminal61EightHighFifthActual
import P196.W20ScalarT240.ShiftedColumnTrap

namespace W20ScalarT240.Terminal56SixSixteenSixteenTwoFuture
open ExceptionalPrefix ColumnNormalization Terminal76Boundary ActualPrefixForward
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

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

private theorem actual_cut
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (t : Nat) (ht : t<240) (n : Nat) (hw : n+1≤width)
    (p : List Nat) (hp : (rows.getD t []).take (n+1)=p)
    (a : Fin 2) (ha : a.val=highCarryAt (rows.getD t []) (scalarCarry t) (n+1)) :
    highCarryAt (rows.getD t []) (scalarCarry t) n=(p.getD n 0+a.val)/10 := by
  have ports := edge_ports width t _ _ (actual_edge width rows hc t ht)
  have hi : n<(rows.getD t []).length := by
    rw [ports.1]
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hw
  calc
    highCarryAt (rows.getD t []) (scalarCarry t) n =
        ((rows.getD t []).getD n 0+
          highCarryAt (rows.getD t []) (scalarCarry t) (n+1))/10 :=
      highCarryAt_eq _ _ n hi
    _ = (p.getD n 0+a.val)/10 := by
      rw [take_value _ _ (n+1) n (Nat.lt_succ_self n) hp,←ha]

private theorem eight_low_zero (l : Nat) (hl : l≤1) : (8+l)/10=0 := by omega

private theorem nine_cut_zero (a : Nat) (cut : (9+a)/10=0) : a=0 := by omega

theorem profile_fourteen_nine_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (w x : Fin 19) (a b c d k : Fin 2)
    (p : Terminal61EightHighFifth.ActualProfile width rows base w x a b c d k)
    (hw : w.val=14) (hx : x.val=9) : False := by
  have actualW : (rows.getD (base+61) []).getD 3 0=14 := p.wval.symm.trans hw
  have zero := fourteen_cut_zero _ _ (by simpa only [actualW] using p.selected)
  have quotient : (9+a.val)/10=0 := by
    simpa only [hx] using p.cut61four.symm.trans zero
  have azero := nine_cut_zero a.val quotient
  have ew : w=(14 : Fin 19) := Fin.ext hw
  have ex : x=(9 : Fin 19) := Fin.ext hx
  have ea : a=(0 : Fin 2) := Fin.ext azero
  have literal := nine_rows b c d
  have q62 : (rows.getD (base+62) []).take 5=[15,12,17,8,9] := by
    simpa only [ew,ex,ea,literal.1] using p.q62
  have q65 : (rows.getD (base+65) []).take 4=[5,13,8,11+2*b.val+c.val] := by
    simpa only [ew,ex,ea,literal.2.2.2] using p.q65
  have third65 : (rows.getD (base+65) []).getD 2 0=8 :=
    take_value _ _ 4 2 (by decide) q65
  have fourth65 : (rows.getD (base+65) []).getD 3 0=11+2*b.val+c.val :=
    take_value _ _ 4 3 (by decide) q65
  have port : Terminal65ThirteenFourthPorts.Port 8 (11+2*b.val+c.val) k.val := by
    simpa only [third65,fourth65,←p.kcut] using p.later65.port
  obtain ⟨bone,cone⟩ := nine_ports b.val c.val k.val
    (Nat.le_of_lt_succ b.isLt) (Nat.le_of_lt_succ c.isLt) port
  have hw5 : 5≤width := Nat.le_trans (by decide : 5≤7) p.width_seven
  have before := phase_facts base 61 hb (by decide)
  have after := phase_facts base 62 hb (by decide)
  have edgeBefore : edgeB width (base+61) (rows.getD (base+61) [])
      (rows.getD (base+62) [])=true := by
    simpa only [before.2.1] using actual_edge width rows hc (base+61) before.1
  have edgeAfter : edgeB width (base+62) (rows.getD (base+62) [])
      (rows.getD (base+63) [])=true := by
    simpa only [after.2.1] using actual_edge width rows hc (base+62) after.1
  have previousPhase : base+62-1=base+61 := by omega
  have edgeA : edgeB width (base+62-1) (rows.getD (base+61) [])
      (rows.getD (base+62) [])=true := by simpa only [previousPhase] using edgeBefore
  have ports := edge_ports width (base+62) _ _ edgeAfter
  have i4 : 4<(rows.getD (base+62) []).length := by
    rw [ports.1]
    exact Nat.lt_of_lt_of_le (by decide : 4<5) hw5
  have i3 : 3<(rows.getD (base+62) []).length :=
    Nat.lt_trans (by decide : 3<4) i4
  have value8 : (rows.getD (base+62) []).getD 3 0=8 :=
    take_value _ _ 5 3 (by decide) q62
  have value9 : (rows.getD (base+62) []).getD 4 0=9 :=
    take_value _ _ 5 4 (by decide) q62
  have low4 : lowCarryAt (rows.getD (base+62) []) (leftLow (base+62) (cut (base+62))) 4=0 := by
    calc
      _=((rows.getD (base+62) []).getD 3 0+
          lowCarryAt (rows.getD (base+62) []) (leftLow (base+62) (cut (base+62))) 3)/10 :=
        lowCarryAt_succ _ _ 3 i3
      _=(8+lowCarryAt (rows.getD (base+62) []) (leftLow (base+62) (cut (base+62))) 3)/10 := by
        rw [value8]
      _=0 := eight_low_zero _ (ports.2.2.2.1 3)
  have low5 : lowCarryAt (rows.getD (base+62) []) (leftLow (base+62) (cut (base+62))) 5=0 := by
    simpa only [value9,low4] using
      lowCarryAt_succ (rows.getD (base+62) []) (leftLow (base+62) (cut (base+62))) 4 i4
  have cut62 : highCarryAt (rows.getD (base+62) []) (scalarCarry (base+62)) 5=1 :=
    p.bcut.symm.trans bone
  have cut63 : highCarryAt (rows.getD (base+63) []) (scalarCarry ((base+62+1)%240)) 5=1 := by
    simpa only [after.2.1] using p.ccut.symm.trans cone
  have previous : highDigitAt (rows.getD (base+62) []) (scalarCarry (base+62)) 4=0 := by
    simpa only [value9,cut62] using
      highDigitAt_eq (rows.getD (base+62) []) (scalarCarry (base+62)) 4 i4
  exact ShiftedColumnTrap.shifted_no_trap width (base+62)
    (rows.getD (base+61) []) (rows.getD (base+62) []) (rows.getD (base+63) [])
    edgeA edgeAfter
    (by rcases hb with rfl | rfl | rfl <;> decide)
    (by rcases hb with rfl | rfl | rfl <;> decide)
    (by rcases hb with rfl | rfl | rfl <;> decide)
    (by rcases hb with rfl | rfl | rfl <;> decide)
    5 (by decide) hw5 low5 cut62 cut63 previous


private theorem bit_cases (a : Nat) (ha : a≤1) : a=0 ∨ a=1 := by omega

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (j : Fin 3) (x y u t p s k : Fin 19)
    (a b c A B C D E F G H : Fin 2) : Prop where
  prior : Terminal56SixSixteenSixteenSeventh.ActualProfile
    width rows base j x y u t p s k a b c A B C D E
  source_two : p.val=2
  cut55_seven : C.val=1
  seventh56 : s.val=5
  sixth57 : k.val=12
  Fcut : F.val=highCarryAt (rows.getD (base+58) []) (scalarCarry (base+58)) 6
  Gcut : G.val=highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 6
  Hcut : H.val=highCarryAt (rows.getD (base+60) []) (scalarCarry (base+60)) 6
  Ezero : E.val=0
  Gzero : G.val=0
  q58 : (rows.getD (base+58) []).take 6=[16,18,14,17,9,5]
  q59 : (rows.getD (base+59) []).take 6=[15,16,14,13,7,15]
  q60 : (rows.getD (base+60) []).take 6=[11,14,10,7,16,10]
  q61 : (rows.getD (base+61) []).take 5=[7,6,8,14,8]
  cut60_five : highCarryAt (rows.getD (base+60) []) (scalarCarry (base+60)) 5=1
  high_history : ∃ (w z : Fin 19) (a61 b62 c63 d64 k65 : Fin 2),
    Terminal61EightHighFifth.ActualProfile width rows base w z a61 b62 c63 d64 k65 ∧
      w.val=14 ∧ z.val=8 ∧ a61.val=0 ∧
      ((c63.val=0 ∧ k65.val=1) ∨ (c63.val=1 ∧ k65.val=0))

theorem caps_phase56_six_sixteen_sixteen_two_future_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (hSixteen : (rows.getD (base+56) []).getD 5 0=16)
    (hTwo : (rows.getD (base+55) []).getD 6 0=2) :
    ∃ (j : Fin 3) (x y u t p s k : Fin 19)
      (a b c A B C D E F G H : Fin 2),
      ActualProfile width rows base j x y u t p s k a b c A B C D E F G H := by
  obtain ⟨j,x,y,u,t,p,s,k,a,b,c,A,B,C,D,E,prior,whenTwo⟩ :=
    Terminal56SixSixteenSixteenSeventhTwo.caps_phase56_six_sixteen_sixteen_seventh_two_profile
      width rows hc base hb h56 h16 hSixteen
  have pTwo : p.val=2 := prior.columns.boundary.incoming.pval.trans hTwo
  obtain ⟨Cone,sFive,kTwelve⟩ := whenTwo pTwo
  obtain ⟨uf,yf,tf,af,bf,cf,df,ef,ff,gf,hf,outgoing,_,_,four61⟩ :=
    prior.columns.boundary.outgoing
  obtain ⟨w,z,a61,b62,c63,d64,k65,high⟩ := outgoing.high_history
  have actualFourteen : (rows.getD (base+61) []).getD 3 0=14 :=
    take_value _ _ 4 3 (by decide) four61
  have wFourteen : w.val=14 := high.wval.trans actualFourteen
  have cut61zero : highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 4=0 :=
    fourteen_cut_zero _ _ (by simpa only [actualFourteen] using high.selected)
  have hw8 := prior.columns.boundary.width_eight
  have hw6 : 6≤width := Nat.le_trans (by decide : 6≤8) hw8
  have q57 : (rows.getD (base+57) []).take 6=[8,9,7,8,14,12] := by
    simpa only [kTwelve] using prior.columns.boundary.incoming.q57
  obtain ⟨e57,e57cut,out57⟩ := actual_forward width rows hc base hb
    57 (by decide) 6 (by decide) hw6 6 (by decide)
  have sameE : e57.val=E.val :=
    e57cut.trans prior.columns.boundary.incoming.Ecut.symm
  have image58 : (rows.getD (base+58) []).take 6=future58 E := by
    simpa only [forwardPrefix,q57,sameE,future58] using out57
  obtain ⟨F,Fcut,out58⟩ := actual_forward width rows hc base hb
    58 (by decide) 6 (by decide) hw6 6 (by decide)
  have image59 : (rows.getD (base+59) []).take 6=future59 E F := by
    simpa only [forwardPrefix,image58,future59] using out58
  obtain ⟨G,Gcut,out59⟩ := actual_forward width rows hc base hb
    59 (by decide) 6 (by decide) hw6 6 (by decide)
  have image60 : (rows.getD (base+60) []).take 6=future60 E F G := by
    simpa only [forwardPrefix,image59,future60] using out59
  obtain ⟨H,Hcut,out60⟩ := actual_forward width rows hc base hb
    60 (by decide) 6 (by decide) hw6 5 (by decide)
  have image61 : (rows.getD (base+61) []).take 5=future61 E F G H := by
    simpa only [forwardPrefix,image60,future61] using out60
  have literal := twelve_rows E F G H
  have value61 : (rows.getD (base+61) []).getD 4 0=8+2*E.val+G.val :=
    take_value _ _ 5 4 (by decide) (image61.trans literal.2.2.2)
  have zvalue : z.val=8+2*E.val+G.val := high.xval.trans value61
  have quotient : (8+2*E.val+G.val+a61.val)/10=0 := by
    simpa only [zvalue] using high.cut61four.symm.trans cut61zero
  have Ezero := twelve_first_zero E.val G.val a61.val quotient
  have Gzero : G.val=0 := by
    rcases bit_cases G.val (Nat.le_of_lt_succ G.isLt) with hz | ho
    · exact hz
    · have zNine : z.val=9 := by simpa only [Ezero,ho] using zvalue
      exact False.elim
        (profile_fourteen_nine_excluded width rows hc base hb
          w z a61 b62 c63 d64 k65 high wFourteen zNine)
  have zEight : z.val=8 := by simpa only [Ezero,Gzero] using zvalue
  have q58 : (rows.getD (base+58) []).take 6=[16,18,14,17,9,5] := by
    simpa only [Ezero] using image58.trans literal.1
  have q59 : (rows.getD (base+59) []).take 6=[15,16,14,13,7,15] := by
    simpa only [Ezero] using image59.trans literal.2.1
  have q60 : (rows.getD (base+60) []).take 6=[11,14,10,7,16,10] := by
    simpa only [Ezero,Gzero] using image60.trans literal.2.2.1
  have q61 : (rows.getD (base+61) []).take 5=[7,6,8,14,8] := by
    simpa only [Ezero,Gzero] using image61.trans literal.2.2.2
  have rawCut60 := actual_cut width rows hc (base+60)
    (phase_lt base 60 hb (by decide)) 5 hw6 _ image60 H Hcut
  have quotient60 : ((future60 E F G).getD 5 0+H.val)/10=1 := by
    rw [literal.2.2.1]
    exact sixty_cut_one E G H
  have cut60one := rawCut60.trans quotient60
  have ew : w=(14 : Fin 19) := Fin.ext wFourteen
  have ez : z=(8 : Fin 19) := Fin.ext zEight
  have later := eight_rows a61 b62 c63 d64
  have q65 : (rows.getD (base+65) []).take 4=[5,13,8,9+2*a61.val+c63.val] := by
    simpa only [ew,ez,later.2.2.2] using high.q65
  have third65 : (rows.getD (base+65) []).getD 2 0=8 :=
    take_value _ _ 4 2 (by decide) q65
  have fourth65 : (rows.getD (base+65) []).getD 3 0=9+2*a61.val+c63.val :=
    take_value _ _ 4 3 (by decide) q65
  have port65 : Terminal65ThirteenFourthPorts.Port 8 (9+2*a61.val+c63.val) k65.val := by
    simpa only [third65,fourth65,←high.kcut] using high.later65.port
  obtain ⟨a61zero,cut65⟩ := eight_ports a61.val c63.val k65.val
    (Nat.le_of_lt_succ a61.isLt) (Nat.le_of_lt_succ c63.isLt) port65
  exact ⟨j,x,y,u,t,p,s,k,a,b,c,A,B,C,D,E,F,G,H,{
    prior := prior
    source_two := pTwo
    cut55_seven := Cone
    seventh56 := sFive
    sixth57 := kTwelve
    Fcut := Fcut
    Gcut := Gcut
    Hcut := Hcut
    Ezero := Ezero
    Gzero := Gzero
    q58 := q58
    q59 := q59
    q60 := q60
    q61 := q61
    cut60_five := cut60one
    high_history := ⟨w,z,a61,b62,c63,d64,k65,high,wFourteen,zEight,a61zero,cut65⟩ }⟩

theorem caps_phase56_six_sixteen_sixteen_two_future_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (hSixteen : (rows.getD (base+56) []).getD 5 0=16)
    (hTwo : (rows.getD (base+55) []).getD 6 0=2) :
    highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 6=0 ∧
      highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 6=0 ∧
      (rows.getD (base+61) []).take 5=[7,6,8,14,8] ∧
      highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 5=0 := by
  obtain ⟨j,x,y,u,t,p,s,k,a,b,c,A,B,C,D,E,F,G,H,profile⟩ :=
    caps_phase56_six_sixteen_sixteen_two_future_profile
      width rows hc base hb h56 h16 hSixteen hTwo
  obtain ⟨w,z,a61,b62,c63,d64,k65,high,_,_,a61zero,_⟩ := profile.high_history
  exact ⟨profile.prior.columns.boundary.incoming.Ecut.symm.trans profile.Ezero,
    profile.Gcut.symm.trans profile.Gzero,profile.q61,high.acut.symm.trans a61zero⟩

#print axioms profile_fourteen_nine_excluded
#print axioms caps_phase56_six_sixteen_sixteen_two_future_profile
#print axioms caps_phase56_six_sixteen_sixteen_two_future_values
end W20ScalarT240.Terminal56SixSixteenSixteenTwoFuture
