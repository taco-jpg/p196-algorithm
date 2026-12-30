import Lean
import P196.W20ScalarT240.Terminal57FiveSeventeenSixteenTailAlgebra
import P196.W20ScalarT240.Terminal57FiveSeventeenSixteenHighActual
import P196.W20ScalarT240.Terminal57FiveFifteenFourteenNextActual
import P196.W20ScalarT240.Terminal57FiveFifteenFourteenClosedActual

namespace W20ScalarT240.Terminal57FiveSeventeenSixteenTail
open ExceptionalPrefix ColumnNormalization Terminal76Boundary ActualPrefixForward
open Terminal57FiveSeventeenSixteenLow
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

elab "p196SeventeenSixteenTailLowLate" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal57FiveFifteenFourteenNextActual
    `W20ScalarT240.Terminal57FiveFifteenFourteenNext.low_late_profile)
private abbrev low_late_profile := p196SeventeenSixteenTailLowLate

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem phase_lt (base s : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s≤65) : base+s<240 := by
  omega

private theorem phase_facts (base s : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s≤64) :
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
    (s : Nat) (hs : s≤64) (k : Nat) (hk : 0<k) (hkw : k≤width)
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


theorem caps_phase58_four_nine_nine_tail_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hw : 7≤width)
    (entry58 : (rows.getD (base+58) []).take 6=[16,18,11,15,14,4])
    (entry59 : (rows.getD (base+59) []).take 6=[15,16,11,8,11,9])
    (entry60 : (rows.getD (base+60) []).take 6=[11,14,3,18,2,9])
    (cut59 : highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 6=0)
    (cut60 : highCarryAt (rows.getD (base+60) []) (scalarCarry (base+60)) 6=0)
    (cut63 : highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 5=0) :
    False := by
  have ports58 := edge_ports width (base+58) _ _
    (actual_edge width rows hc _ (phase_lt base 58 hb (by decide)))
  let R := (rows.getD (base+58) []).getD 6 0
  have q58 : (rows.getD (base+58) []).take 7=[16,18,11,15,14,4,R] := by
    calc
      _ = (rows.getD (base+58) []).take 6 ++ [R] :=
        take_succ_getD _ 6 (by rw [ports58.1]; omega)
      _ = [16,18,11,15,14,4,R] := congrArg (fun q : List Nat => q ++ [R]) entry58
  have rb : R≤18 := ports58.2.2.1 R
    (List.mem_of_mem_take (by rw [q58]; simp))
  obtain ⟨a,acut,out58⟩ := actual_forward width rows hc base hb
    58 (by decide) 7 (by decide) hw 7 (by decide)
  change (rows.getD (base+59) []).take 7=
    (step 58 ((rows.getD (base+58) []).take 7) a.val).take 7 at out58
  have image58 : (rows.getD (base+59) []).take 7=
      (step 58 [16,18,11,15,14,4,R] a.val).take 7 := by
    simpa only [q58] using out58
  let S := (rows.getD (base+59) []).getD 6 0
  have svalue : S=next59 R a.val :=
    (take_value _ _ 7 6 (by decide) image58).trans (tail58_image R a.val)
  have ports59 := edge_ports width (base+59) _ _
    (actual_edge width rows hc _ (phase_lt base 59 hb (by decide)))
  have q59 : (rows.getD (base+59) []).take 7=[15,16,11,8,11,9,S] := by
    calc
      _ = (rows.getD (base+59) []).take 6 ++ [S] :=
        take_succ_getD _ 6 (by rw [ports59.1]; omega)
      _ = [15,16,11,8,11,9,S] := congrArg (fun q : List Nat => q ++ [S]) entry59
  obtain ⟨b,bcut,out59⟩ := actual_forward width rows hc base hb
    59 (by decide) 7 (by decide) hw 7 (by decide)
  have rec59 := actual_cut width rows hc (base+59)
    (phase_lt base 59 hb (by decide)) 6 hw _ q59 b bcut
  change highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 6=
    (S+b.val)/10 at rec59
  have gate59 : (S+b.val)/10=0 := rec59.symm.trans cut59
  change (rows.getD (base+60) []).take 7=
    (step 59 ((rows.getD (base+59) []).take 7) b.val).take 7 at out59
  have image59 : (rows.getD (base+60) []).take 7=
      (step 59 [15,16,11,8,11,9,S] b.val).take 7 := by
    simpa only [q59] using out59
  let T := (rows.getD (base+60) []).getD 6 0
  have tvalue : T=next60 S b.val :=
    (take_value _ _ 7 6 (by decide) image59).trans (tail59_image S b.val)
  have ports60 := edge_ports width (base+60) _ _
    (actual_edge width rows hc _ (phase_lt base 60 hb (by decide)))
  have q60 : (rows.getD (base+60) []).take 7=[11,14,3,18,2,9,T] := by
    calc
      _ = (rows.getD (base+60) []).take 6 ++ [T] :=
        take_succ_getD _ 6 (by rw [ports60.1]; omega)
      _ = [11,14,3,18,2,9,T] := congrArg (fun q : List Nat => q ++ [T]) entry60
  obtain ⟨d,dcut,out60⟩ := actual_forward width rows hc base hb
    60 (by decide) 7 (by decide) hw 6 (by decide)
  have rec60 := actual_cut width rows hc (base+60)
    (phase_lt base 60 hb (by decide)) 6 hw _ q60 d dcut
  change highCarryAt (rows.getD (base+60) []) (scalarCarry (base+60)) 6=
    (T+d.val)/10 at rec60
  have gate60 : (T+d.val)/10=0 := rec60.symm.trans cut60
  have fixed := tail_forced R a.val S b.val T d.val rb
    (Nat.le_of_lt_succ a.isLt) svalue gate59 tvalue gate60
  change (rows.getD (base+61) []).take 6=
    (step 60 ((rows.getD (base+60) []).take 7) d.val).take 6 at out60
  have image60 : (rows.getD (base+61) []).take 6=
      (step 60 [11,14,3,18,2,9,T] d.val).take 6 := by
    simpa only [q60] using out60
  have last : (step 60 [11,14,3,18,2,9,T] d.val).take 6=
      [7,8,12,11,11,18] := by
    simpa only [fixed.1,fixed.2] using tail60_row
  exact Terminal57FiveFifteenFourteenClosed.caps_phase61_eight_twelve_eleven_eighteen_excluded
    width rows hc base hb (image60.trans last) cut63


private theorem profile_eleven_one_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (m y v z u r s k : Fin 19)
    (A B a b e alpha beta gamma b58 c59 d60 : Fin 2)
    (p : Terminal57FiveSeventeenSixteenHigh.ActualProfile
      width rows base m y v z u r s k A B a b e alpha beta gamma b58 c59 d60)
    (kEleven : k.val=11) (gammaOne : gamma.val=1) : False := by
  have gOne : gamma=(1:Fin 2) := Fin.ext gammaOne
  have fixed := eleven_one_ports b58 c59 d60
    (by simpa only [kEleven,gOne] using p.future_cases)
  have cZero : c59=(0:Fin 2) := Fin.ext fixed.1
  have dZero : d60=(0:Fin 2) := Fin.ext fixed.2
  have literal := eleven_one_rows b58
  have q58 : (rows.getD (base+58) []).take 6=[16,18,11,15,14,4] :=
    p.q58.trans (by simpa only [kEleven,gOne] using literal.1)
  have q59 : (rows.getD (base+59) []).take 6=[15,16,11,8,11,9] :=
    p.q59.trans (by simpa only [kEleven,gOne] using literal.2.1)
  have q60 : (rows.getD (base+60) []).take 6=[11,14,3,18,2,9] :=
    p.q60.trans (by simpa only [kEleven,gOne,cZero] using literal.2.2.1)
  have q61 : (rows.getD (base+61) []).take 5=[7,8,12,11,11] :=
    p.q61.trans (by simpa only [kEleven,gOne,cZero,dZero] using literal.2.2.2)
  have hw5 : 5≤width := Nat.le_trans (by decide : 5≤7) p.width_seven
  obtain ⟨L61,M62,N63,P64,later⟩ := low_late_profile
    width rows hc base hb hw5 q61
  have cut63 : highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 5=0 :=
    later.ccut.symm.trans later.selected.2.1
  have cut59 : highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 6=0 :=
    p.c59_cut.symm.trans fixed.1
  have cut60 : highCarryAt (rows.getD (base+60) []) (scalarCarry (base+60)) 6=0 :=
    p.d60_cut.symm.trans fixed.2
  exact caps_phase58_four_nine_nine_tail_excluded
    width rows hc base hb p.width_seven q58 q59 q60 cut59 cut60 cut63

theorem caps_phase57_five_seventeen_sixteen_eleven_one_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (hseventeen : (rows.getD (base+57) []).getD 3 0=17)
    (hsixteen : (rows.getD (base+57) []).getD 4 0=16)
    (heleven : (rows.getD (base+57) []).getD 5 0=11)
    (hone : highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 6=1) :
    False := by
  obtain ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,b58,c59,d60,p⟩ :=
    Terminal57FiveSeventeenSixteenHigh.caps_phase57_five_seventeen_sixteen_high_profile
      width rows hc base hb hfive hseventeen hsixteen
  exact profile_eleven_one_excluded width rows hc base hb m y v z u r s k
    A B a b e alpha beta gamma b58 c59 d60 p
    (p.kval.trans heleven) (p.gamma_cut.trans hone)


structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (m y v z u r s k : Fin 19)
    (A B a b e alpha beta gamma b58 c59 d60 : Fin 2) : Prop where
  prior : Terminal57FiveSeventeenSixteenHigh.ActualProfile
    width rows base m y v z u r s k A B a b e alpha beta gamma b58 c59 d60
  chosen : Chosen r.val alpha.val k.val gamma.val
  q58 : (rows.getD (base+58) []).take 6=[16,18,11,15,14,3] ∨
    (rows.getD (base+58) []).take 6=[16,18,11,15,14,12]
  q59 : (rows.getD (base+59) []).take 6=[15,16,11,8,11,8]
  q60 : (rows.getD (base+60) []).take 6=[11,14,3,18,2,17+c59.val]
  q61 : (rows.getD (base+61) []).take 5=[7,8,12,11,10+c59.val]

theorem caps_phase57_five_seventeen_sixteen_tail_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (hseventeen : (rows.getD (base+57) []).getD 3 0=17)
    (hsixteen : (rows.getD (base+57) []).getD 4 0=16) :
    ∃ m y v z u r s k : Fin 19, ∃ A B a b e alpha beta gamma b58 c59 d60 : Fin 2,
      ActualProfile width rows base m y v z u r s k
        A B a b e alpha beta gamma b58 c59 d60 := by
  obtain ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,b58,c59,d60,p⟩ :=
    Terminal57FiveSeventeenSixteenHigh.caps_phase57_five_seventeen_sixteen_high_profile
      width rows hc base hb hfive hseventeen hsixteen
  have excluded : ¬(k.val=11 ∧ gamma.val=1) := by
    intro h
    exact profile_eleven_one_excluded width rows hc base hb m y v z u r s k
      A B a b e alpha beta gamma b58 c59 d60 p h.1 h.2
  have chosen := choose_source r.val alpha.val k.val gamma c59 d60 p.selected excluded
  have future :
      ((rows.getD (base+58) []).take 6=[16,18,11,15,14,3] ∨
        (rows.getD (base+58) []).take 6=[16,18,11,15,14,12]) ∧
      (rows.getD (base+59) []).take 6=[15,16,11,8,11,8] ∧
      (rows.getD (base+60) []).take 6=[11,14,3,18,2,17+c59.val] ∧
      (rows.getD (base+61) []).take 5=[7,8,12,11,10+c59.val] := by
    rcases chosen with left | right
    · have kEleven : k.val=11 := left.2.2.1
      have gZero : gamma=(0:Fin 2) := Fin.ext left.2.2.2
      have literal := (remaining_rows b58 c59 d60).1
      exact ⟨Or.inl (p.q58.trans
        (by simpa only [kEleven,gZero] using literal.1)),
        p.q59.trans (by simpa only [kEleven,gZero] using literal.2.1),
        p.q60.trans (by simpa only [kEleven,gZero] using literal.2.2.1),
        p.q61.trans (by simpa only [kEleven,gZero] using literal.2.2.2)⟩
    · have kFifteen : k.val=15 := right.2.2.1
      have gOne : gamma=(1:Fin 2) := Fin.ext right.2.2.2
      have literal := (remaining_rows b58 c59 d60).2
      exact ⟨Or.inr (p.q58.trans
        (by simpa only [kFifteen,gOne] using literal.1)),
        p.q59.trans (by simpa only [kFifteen,gOne] using literal.2.1),
        p.q60.trans (by simpa only [kFifteen,gOne] using literal.2.2.1),
        p.q61.trans (by simpa only [kFifteen,gOne] using literal.2.2.2)⟩
  exact ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,b58,c59,d60,{
    prior := p
    chosen := chosen
    q58 := future.1
    q59 := future.2.1
    q60 := future.2.2.1
    q61 := future.2.2.2 }⟩

theorem caps_phase57_five_seventeen_sixteen_tail_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (hseventeen : (rows.getD (base+57) []).getD 3 0=17)
    (hsixteen : (rows.getD (base+57) []).getD 4 0=16) :
    (((rows.getD (base+55) []).getD 6 0=11 ∧
      highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 7=0 ∧
      (rows.getD (base+57) []).getD 5 0=11 ∧
      highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 6=0) ∨
     ((rows.getD (base+55) []).getD 6 0=13 ∧
      highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 7=0 ∧
      (rows.getD (base+57) []).getD 5 0=15 ∧
      highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 6=1)) ∧
    ∃ c : Fin 2,
      c.val=highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 6 ∧
      (rows.getD (base+59) []).take 6=[15,16,11,8,11,8] ∧
      (rows.getD (base+60) []).take 6=[11,14,3,18,2,17+c.val] ∧
      (rows.getD (base+61) []).take 5=[7,8,12,11,10+c.val] := by
  obtain ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,b58,c59,d60,p⟩ :=
    caps_phase57_five_seventeen_sixteen_tail_profile
      width rows hc base hb hfive hseventeen hsixteen
  constructor
  · simpa only [Chosen,p.prior.rval,p.prior.alpha_cut,p.prior.kval,p.prior.gamma_cut]
      using p.chosen
  · exact ⟨c59,p.prior.c59_cut,p.q59,p.q60,p.q61⟩

#print axioms caps_phase58_four_nine_nine_tail_excluded
#print axioms caps_phase57_five_seventeen_sixteen_eleven_one_excluded
#print axioms caps_phase57_five_seventeen_sixteen_tail_profile
#print axioms caps_phase57_five_seventeen_sixteen_tail_values
end W20ScalarT240.Terminal57FiveSeventeenSixteenTail
