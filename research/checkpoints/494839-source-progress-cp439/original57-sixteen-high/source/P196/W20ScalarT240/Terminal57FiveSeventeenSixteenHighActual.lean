import Lean
import P196.W20ScalarT240.Terminal57FiveSeventeenSixteenHighAlgebra
import P196.W20ScalarT240.Terminal57FiveSeventeenSixteenLowActual
import P196.W20ScalarT240.Terminal61EightTwelveElevenSmallActual

namespace W20ScalarT240.Terminal57FiveSeventeenSixteenHigh
open ExceptionalPrefix ColumnNormalization Terminal76Boundary ActualPrefixForward
open Terminal57FiveSeventeenSixteenLow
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

theorem caps_phase58_fourteen_nine_zero_chain_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hw : 7≤width)
    (entry58 : (rows.getD (base+58) []).take 6=[16,18,11,15,14,9])
    (entry59 : (rows.getD (base+59) []).take 6=[15,16,11,8,11,4])
    (cut58 : highCarryAt (rows.getD (base+58) []) (scalarCarry (base+58)) 6=0)
    (cut59 : highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 6=0)
    (cut60 : highCarryAt (rows.getD (base+60) []) (scalarCarry (base+60)) 6=0) :
    False := by
  have ports58 := edge_ports width (base+58) _ _
    (actual_edge width rows hc _ (phase_lt base 58 hb (by decide)))
  let R := (rows.getD (base+58) []).getD 6 0
  have q58 : (rows.getD (base+58) []).take 7=[16,18,11,15,14,9,R] := by
    calc
      _ = (rows.getD (base+58) []).take 6 ++ [R] :=
        take_succ_getD _ 6 (by rw [ports58.1]; omega)
      _ = [16,18,11,15,14,9,R] := congrArg (fun q : List Nat => q ++ [R]) entry58
  obtain ⟨a,acut,out58⟩ := actual_forward width rows hc base hb
    58 (by decide) 7 (by decide) hw 7 (by decide)
  have rec58 := actual_cut width rows hc (base+58)
    (phase_lt base 58 hb (by decide)) 6 hw _ q58 a acut
  change highCarryAt (rows.getD (base+58) []) (scalarCarry (base+58)) 6=
    (R+a.val)/10 at rec58
  have gate58 : (R+a.val)/10=0 := rec58.symm.trans cut58
  change (rows.getD (base+59) []).take 7=
    (step 58 ((rows.getD (base+58) []).take 7) a.val).take 7 at out58
  have image58 : (rows.getD (base+59) []).take 7=
      (step 58 [16,18,11,15,14,9,R] a.val).take 7 := by
    simpa only [q58] using out58
  let S := (rows.getD (base+59) []).getD 6 0
  have svalue : S=next59 R a.val :=
    (take_value _ _ 7 6 (by decide) image58).trans (next58_image R a.val)
  have ports59 := edge_ports width (base+59) _ _
    (actual_edge width rows hc _ (phase_lt base 59 hb (by decide)))
  have q59 : (rows.getD (base+59) []).take 7=[15,16,11,8,11,4,S] := by
    calc
      _ = (rows.getD (base+59) []).take 6 ++ [S] :=
        take_succ_getD _ 6 (by rw [ports59.1]; omega)
      _ = [15,16,11,8,11,4,S] := congrArg (fun q : List Nat => q ++ [S]) entry59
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
      (step 59 [15,16,11,8,11,4,S] b.val).take 7 := by
    simpa only [q59] using out59
  let T := (rows.getD (base+60) []).getD 6 0
  have tvalue : T=next60 S b.val :=
    (take_value _ _ 7 6 (by decide) image59).trans (next59_image S b.val)
  have ports60 := edge_ports width (base+60) _ _
    (actual_edge width rows hc _ (phase_lt base 60 hb (by decide)))
  have index60 : 6<(rows.getD (base+60) []).length := by
    rw [ports60.1]
    exact Nat.lt_of_lt_of_le (by decide : 6<7) hw
  have rec60 := highCarryAt_eq (rows.getD (base+60) []) (scalarCarry (base+60)) 6 index60
  have gate60 : (T+
      highCarryAt (rows.getD (base+60) []) (scalarCarry (base+60)) 7)/10=0 :=
    rec60.symm.trans cut60
  exact zero_chain_excluded R a.val S b.val T
    (highCarryAt (rows.getD (base+60) []) (scalarCarry (base+60)) 7)
    gate58 svalue gate59 tvalue gate60

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (m y v z u r s k : Fin 19)
    (A B a b e alpha beta gamma b58 c59 d60 : Fin 2) : Prop where
  prior : Terminal57FiveSeventeenSixteenLow.ActualProfile
    width rows base m y v z u r s k A B a b e alpha beta gamma
  incoming60 : ∃ u60 : Fin 19, ∃ e60 : Fin 2,
    Terminal61EightTwelveElevenSmall.Incoming60Profile width rows base 2 u60 e60
  future61 : ∃ x61 : Fin 19, ∃ a61 b62 c63 d64 : Fin 2,
    Terminal61EightTwelveElevenSmall.ActualProfile width rows base x61 a61 b62 c63 d64 ∧
      (x61.val=10 ∨ x61.val=11)
  width_seven : 7≤width
  rval : r.val=(rows.getD (base+55) []).getD 6 0
  kval : k.val=(rows.getD (base+57) []).getD 5 0
  alpha_cut : alpha.val=
    highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 7
  gamma_cut : gamma.val=
    highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 6
  b58_cut : b58.val=
    highCarryAt (rows.getD (base+58) []) (scalarCarry (base+58)) 6
  c59_cut : c59.val=
    highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 6
  d60_cut : d60.val=
    highCarryAt (rows.getD (base+60) []) (scalarCarry (base+60)) 6
  q57 : (rows.getD (base+57) []).take 6=[8,9,5,17,16,k.val]
  q58 : (rows.getD (base+58) []).take 6=row58 k.val gamma
  q59 : (rows.getD (base+59) []).take 6=row59 k.val gamma b58
  q60 : (rows.getD (base+60) []).take 6=row60 k.val gamma b58 c59
  q61 : (rows.getD (base+61) []).take 5=row61 k.val gamma b58 c59 d60
  source60 : (rows.getD (base+60) []).take 5=[11,14,3,18,2]
  source_cases : SourceCases r.val alpha.val beta.val k.val gamma.val
  future_cases : FutureCases k.val gamma b58 c59 d60
  selected : Selected r.val alpha.val k.val gamma c59 d60

theorem caps_phase57_five_seventeen_sixteen_high_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (hseventeen : (rows.getD (base+57) []).getD 3 0=17)
    (hsixteen : (rows.getD (base+57) []).getD 4 0=16) :
    ∃ m y v z u r s k : Fin 19, ∃ A B a b e alpha beta gamma b58 c59 d60 : Fin 2,
      ActualProfile width rows base m y v z u r s k
        A B a b e alpha beta gamma b58 c59 d60 := by
  obtain ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,p⟩ :=
    Terminal57FiveSeventeenSixteenLow.caps_phase57_five_seventeen_sixteen_profile
      width rows hc base hb hfive hseventeen hsixteen
  have incoming : Terminal57FiveSeventeenIncoming.ActualProfile
      width rows base m y v z u r s k A B a b e alpha beta gamma :=
    p.prior.prior.prior
  have forward : Terminal55SevenForwardJoin.ActualProfile
      width rows base m y v z u r s k A B a b e alpha beta gamma :=
    incoming.prior.prior
  have seven : Terminal55SevenSeventh.ActualProfile
      width rows base m y v z u r s k A B a b e alpha beta gamma := forward.prior
  have six : Terminal55SevenSixth.ActualProfile rows base m y v z u A B a b e :=
    seven.prior.prior
  have hw7 : 7≤width := Nat.le_trans (by decide : 7≤8) incoming.prior.width_eight
  have hw6 : 6≤width := Nat.le_trans (by decide : 6≤7) hw7
  obtain ⟨u18,z8,a1,rLower,rUpper⟩ := p.prior.sixteen hsixteen
  have e1 : e.val=1 := six.ecut.trans p.cut57_five_one
  have gate57 : (k.val+gamma.val)/10=1 := seven.cut57_link.trans e1
  have gate55 : (r.val+alpha.val)/10=1 := seven.cut55_link.trans a1
  have sformula : s.val=sourceS r.val alpha.val := by
    simpa only [z8,sourceS] using seven.s_eq
  have kformula : k.val=sourceK r.val alpha.val beta.val := by
    simpa only [u18,sformula,sourceK] using seven.k_eq
  have joint : Terminal55SevenForwardJoin.Joint 7 18 (sourceS r.val alpha.val) := by
    simpa only [incoming.v_seven,u18,sformula] using forward.selected
  let r14 : Fin 14 := ⟨r.val,Nat.lt_succ_of_le rUpper⟩
  have selectedSource := source_select r14 alpha beta gamma rLower gate55
    (by simpa only [←kformula] using gate57) joint p.thirteen_boundary
  change SourceCases r.val alpha.val beta.val
    (sourceK r.val alpha.val beta.val) gamma.val at selectedSource
  have sourceCases : SourceCases r.val alpha.val beta.val k.val gamma.val := by
    simpa only [←kformula] using selectedSource
  obtain ⟨w,x,v59,F58,G59,D60,middle⟩ := p.middle
  have v11 : v59.val=11 := middle.vval.trans
    (take_value _ _ 5 4 (by decide) p.q59)
  have g0 : G59.val=0 := middle.ccut.trans p.cut59_five_zero
  have vEleven : v59=(11:Fin 19) := Fin.ext v11
  have gZero : G59=(0:Fin 2) := Fin.ext g0
  have source60 : (rows.getD (base+60) []).take 5=[11,14,3,18,2] := by
    calc
      _ = Terminal57FiveHighMiddle.row60 (11:Fin 19) (0:Fin 2) := by
        simpa only [vEleven,gZero] using middle.q60
      _ = [11,14,3,18,2] := Terminal61EightTwelveElevenSmall.middle_eleven_zero
  obtain ⟨u60,e60,p60⟩ :=
    Terminal61EightTwelveElevenSmall.caps_phase60_eighteen_small
      width rows hc base hb hw6 2 (Or.inl rfl) source60
  obtain ⟨x61,L61,M62,N63,P64,later,values⟩ :=
    Terminal61EightTwelveElevenSmall.caps_phase61_eight_twelve_eleven_small
      width rows hc base hb p.q61 p60.upper
  have actualValues : (rows.getD (base+61) []).getD 4 0=10 ∨
      (rows.getD (base+61) []).getD 4 0=11 := by
    simpa only [later.xval] using values
  have q57 : (rows.getD (base+57) []).take 6=[8,9,5,17,16,k.val] := by
    simpa only [←six.fourth_val,←six.fifth_val,hseventeen,hsixteen] using seven.q57
  obtain ⟨f57,f57cut,out57⟩ := actual_forward width rows hc base hb
    57 (by decide) 6 (by decide) hw6 6 (by decide)
  have fGamma : f57=gamma := Fin.ext (f57cut.trans seven.gamma_cut.symm)
  rw [fGamma] at out57
  change (rows.getD (base+58) []).take 6=
    (step 57 ((rows.getD (base+57) []).take 6) gamma.val).take 6 at out57
  have q58 : (rows.getD (base+58) []).take 6=row58 k.val gamma := by
    simpa only [q57,row58] using out57
  obtain ⟨b58,b58cut,out58⟩ := actual_forward width rows hc base hb
    58 (by decide) 6 (by decide) hw6 6 (by decide)
  change (rows.getD (base+59) []).take 6=
    (step 58 ((rows.getD (base+58) []).take 6) b58.val).take 6 at out58
  have q59 : (rows.getD (base+59) []).take 6=row59 k.val gamma b58 := by
    simpa only [q58,row59] using out58
  obtain ⟨c59,c59cut,out59⟩ := actual_forward width rows hc base hb
    59 (by decide) 6 (by decide) hw6 6 (by decide)
  have rec59 := actual_cut width rows hc (base+59)
    (phase_lt base 59 hb (by decide)) 5 hw6 _ q59 c59 c59cut
  have gate59 : ((row59 k.val gamma b58).getD 5 0+c59.val)/10=0 :=
    rec59.symm.trans p.cut59_five_zero
  change (rows.getD (base+60) []).take 6=
    (step 59 ((rows.getD (base+59) []).take 6) c59.val).take 6 at out59
  have q60 : (rows.getD (base+60) []).take 6=row60 k.val gamma b58 c59 := by
    simpa only [q59,row60] using out59
  obtain ⟨d60,d60cut,out60⟩ := actual_forward width rows hc base hb
    60 (by decide) 6 (by decide) hw6 5 (by decide)
  change (rows.getD (base+61) []).take 5=
    (step 60 ((rows.getD (base+60) []).take 6) d60.val).take 5 at out60
  have q61 : (rows.getD (base+61) []).take 5=row61 k.val gamma b58 c59 d60 := by
    simpa only [q60,row61] using out60
  have value61 : (rows.getD (base+61) []).getD 4 0=
      (row61 k.val gamma b58 c59 d60).getD 4 0 :=
    take_value _ _ 5 4 (by decide) q61
  have target : (row61 k.val gamma b58 c59 d60).getD 4 0=10 ∨
      (row61 k.val gamma b58 c59 d60).getD 4 0=11 := by
    simpa only [value61] using actualValues
  have futureCases : FutureCases k.val gamma b58 c59 d60 :=
    future_select k.val gamma b58 c59 d60
      (source_values r.val alpha.val beta.val k.val gamma.val sourceCases)
      gate57 gate59 target
  have notFourteen : k.val≠14 := by
    intro k14
    have fixed := fourteen_ports gamma b58 c59 d60
      (by simpa only [k14] using futureCases)
    have gammaZero : gamma=(0:Fin 2) := Fin.ext fixed.1
    have bZero : b58=(0:Fin 2) := Fin.ext fixed.2.1
    have q58fixed : (rows.getD (base+58) []).take 6=row58 14 0 := by
      simpa only [k14,gammaZero] using q58
    have q59fixed : (rows.getD (base+59) []).take 6=row59 14 0 0 := by
      simpa only [k14,gammaZero,bZero] using q59
    have actual58 : (rows.getD (base+58) []).take 6=[16,18,11,15,14,9] :=
      q58fixed.trans fourteen_rows.1
    have actual59 : (rows.getD (base+59) []).take 6=[15,16,11,8,11,4] :=
      q59fixed.trans fourteen_rows.2.1
    have zero58 : highCarryAt (rows.getD (base+58) []) (scalarCarry (base+58)) 6=0 :=
      b58cut.symm.trans fixed.2.1
    have zero59 : highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 6=0 :=
      c59cut.symm.trans fixed.2.2.1
    have zero60 : highCarryAt (rows.getD (base+60) []) (scalarCarry (base+60)) 6=0 :=
      d60cut.symm.trans fixed.2.2.2
    exact caps_phase58_fourteen_nine_zero_chain_excluded
      width rows hc base hb hw7 actual58 actual59 zero58 zero59 zero60
  have selected := original_selected r.val alpha.val beta.val k.val gamma b58 c59 d60
    sourceCases futureCases notFourteen
  exact ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,b58,c59,d60,{
    prior := p
    incoming60 := ⟨u60,e60,p60⟩
    future61 := ⟨x61,L61,M62,N63,P64,later,values⟩
    width_seven := hw7
    rval := seven.rval
    kval := seven.kval
    alpha_cut := seven.alpha_cut
    gamma_cut := seven.gamma_cut
    b58_cut := b58cut
    c59_cut := c59cut
    d60_cut := d60cut
    q57 := q57
    q58 := q58
    q59 := q59
    q60 := q60
    q61 := q61
    source60 := source60
    source_cases := sourceCases
    future_cases := futureCases
    selected := selected }⟩

theorem caps_phase57_five_seventeen_sixteen_high_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (hseventeen : (rows.getD (base+57) []).getD 3 0=17)
    (hsixteen : (rows.getD (base+57) []).getD 4 0=16) :
    ((rows.getD (base+55) []).getD 6 0=11 ∨
      (rows.getD (base+55) []).getD 6 0=13) ∧
    highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 7=0 ∧
    ((rows.getD (base+57) []).getD 5 0=11 ∨
      (rows.getD (base+57) []).getD 5 0=15) ∧
    ((rows.getD (base+57) []).getD 5 0=15 →
      highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 6=1) := by
  obtain ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,b58,c59,d60,p⟩ :=
    caps_phase57_five_seventeen_sixteen_high_profile
      width rows hc base hb hfive hseventeen hsixteen
  have values := selected_values r.val alpha.val k.val gamma c59 d60 p.selected
  simpa only [p.rval,p.kval,p.alpha_cut,p.gamma_cut] using values

#print axioms caps_phase58_fourteen_nine_zero_chain_excluded
#print axioms caps_phase57_five_seventeen_sixteen_high_profile
#print axioms caps_phase57_five_seventeen_sixteen_high_values
end W20ScalarT240.Terminal57FiveSeventeenSixteenHigh
