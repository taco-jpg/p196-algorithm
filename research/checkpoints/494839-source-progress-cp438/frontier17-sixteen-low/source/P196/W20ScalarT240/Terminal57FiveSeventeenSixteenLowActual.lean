import Lean
import P196.W20ScalarT240.Terminal57FiveSeventeenSixteenLowAlgebra
import P196.W20ScalarT240.Terminal57FiveSeventeenSixthNineActual
import P196.W20ScalarT240.Terminal55SevenEighthActual
import P196.W20ScalarT240.Terminal61EightTwelveTenActual

namespace W20ScalarT240.Terminal57FiveSeventeenSixteenLow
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

private theorem zero_bound (x y : Nat) (h : (x+y)/10=0) : x≤9 := by
  omega

private theorem bit_one_of_ne_zero (x : Nat) (h : x≤1) (hn : x≠0) : x=1 := by
  omega

theorem caps_phase58_sixth_eighteen_low_tail_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hw : 7≤width)
    (entry58 : (rows.getD (base+58) []).take 6=[16,18,11,15,13,18])
    (entry59 : (rows.getD (base+59) []).take 6=[15,16,11,8,10,13])
    (entry60 : (rows.getD (base+60) []).take 6=[11,14,3,18,1,7])
    (cut59 : highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 6=0)
    (cut61 : highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 5=0) :
    False := by
  have ports58 := edge_ports width (base+58) _ _
    (actual_edge width rows hc _ (phase_lt base 58 hb (by decide)))
  let R := (rows.getD (base+58) []).getD 6 0
  have q58 : (rows.getD (base+58) []).take 7=[16,18,11,15,13,18,R] := by
    calc
      _ = (rows.getD (base+58) []).take 6 ++ [R] :=
        take_succ_getD _ 6 (by rw [ports58.1]; omega)
      _ = [16,18,11,15,13,18,R] := congrArg (fun q : List Nat => q ++ [R]) entry58
  have rb : R≤18 := ports58.2.2.1 R
    (List.mem_of_mem_take (by rw [q58]; simp))
  obtain ⟨a,acut,out58⟩ := actual_forward width rows hc base hb
    58 (by decide) 7 (by decide) hw 7 (by decide)
  change (rows.getD (base+59) []).take 7=
    (step 58 ((rows.getD (base+58) []).take 7) a.val).take 7 at out58
  have image58 : (rows.getD (base+59) []).take 7=
      (step 58 [16,18,11,15,13,18,R] a.val).take 7 := by
    simpa only [q58] using out58
  let S := (rows.getD (base+59) []).getD 6 0
  have svalue : S=tail59 R a.val :=
    (take_value _ _ 7 6 (by decide) image58).trans (tail58_image R a.val)
  have ports59 := edge_ports width (base+59) _ _
    (actual_edge width rows hc _ (phase_lt base 59 hb (by decide)))
  have q59 : (rows.getD (base+59) []).take 7=[15,16,11,8,10,13,S] := by
    calc
      _ = (rows.getD (base+59) []).take 6 ++ [S] :=
        take_succ_getD _ 6 (by rw [ports59.1]; omega)
      _ = [15,16,11,8,10,13,S] := congrArg (fun q : List Nat => q ++ [S]) entry59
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
      (step 59 [15,16,11,8,10,13,S] b.val).take 7 := by
    simpa only [q59] using out59
  let T := (rows.getD (base+60) []).getD 6 0
  have tvalue : T=tail60 S b.val :=
    (take_value _ _ 7 6 (by decide) image59).trans (tail59_image S b.val)
  have ports60 := edge_ports width (base+60) _ _
    (actual_edge width rows hc _ (phase_lt base 60 hb (by decide)))
  have q60 : (rows.getD (base+60) []).take 7=[11,14,3,18,1,7,T] := by
    calc
      _ = (rows.getD (base+60) []).take 6 ++ [T] :=
        take_succ_getD _ 6 (by rw [ports60.1]; omega)
      _ = [11,14,3,18,1,7,T] := congrArg (fun q : List Nat => q ++ [T]) entry60
  obtain ⟨d,dcut,out60⟩ := actual_forward width rows hc base hb
    60 (by decide) 7 (by decide) hw 6 (by decide)
  change (rows.getD (base+61) []).take 6=
    (step 60 ((rows.getD (base+60) []).take 7) d.val).take 6 at out60
  have image60 : (rows.getD (base+61) []).take 6=
      (step 60 [11,14,3,18,1,7,T] d.val).take 6 := by
    simpa only [q60] using out60
  have last : (rows.getD (base+61) []).getD 5 0=tail61 T d.val :=
    (take_value _ _ 6 5 (by decide) image60).trans (tail60_image T d.val)
  have lower : 15≤(rows.getD (base+61) []).getD 5 0 := by
    rw [last]
    exact tail_lower R a.val S b.val T d.val rb
      (Nat.le_of_lt_succ a.isLt) (Nat.le_of_lt_succ b.isLt)
      (Nat.le_of_lt_succ d.isLt) svalue gate59 tvalue
  have ports61 := edge_ports width (base+61) _ _
    (actual_edge width rows hc _ (phase_lt base 61 hb (by decide)))
  have index61 : 5<(rows.getD (base+61) []).length := by
    rw [ports61.1]
    exact Nat.lt_of_lt_of_le (by decide : 5<7) hw
  have rec61 := highCarryAt_eq (rows.getD (base+61) []) (scalarCarry (base+61)) 5 index61
  have zero61 : ((rows.getD (base+61) []).getD 5 0+
      highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 6)/10=0 :=
    rec61.symm.trans cut61
  have upper := zero_bound _ _ zero61
  exact (Nat.not_le_of_lt (by decide : 9<15)) (Nat.le_trans lower upper)

theorem caps_phase57_five_seventeen_sixteen_low_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (hseventeen : (rows.getD (base+57) []).getD 3 0=17)
    (hsixteen : (rows.getD (base+57) []).getD 4 0=16)
    (hzero : highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 5=0) :
    False := by
  obtain ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,p⟩ :=
    Terminal57FiveSeventeenSixthNine.caps_phase57_five_seventeen_sixth_nine_profile
      width rows hc base hb hfive hseventeen
  have incoming : Terminal57FiveSeventeenIncoming.ActualProfile
      width rows base m y v z u r s k A B a b e alpha beta gamma := p.prior.prior
  have forward : Terminal55SevenForwardJoin.ActualProfile
      width rows base m y v z u r s k A B a b e alpha beta gamma := incoming.prior.prior
  have seven : Terminal55SevenSeventh.ActualProfile
      width rows base m y v z u r s k A B a b e alpha beta gamma := forward.prior
  have six : Terminal55SevenSixth.ActualProfile rows base m y v z u A B a b e :=
    seven.prior.prior
  have hw7 : 7≤width := Nat.le_trans (by decide : 7≤8) incoming.prior.width_eight
  have hw6 : 6≤width := Nat.le_trans (by decide : 6≤7) hw7
  obtain ⟨u18,z8,a1,rLower,rUpper⟩ := p.sixteen hsixteen
  have e0 : e.val=0 := six.ecut.trans hzero
  have cut57 : (k.val+gamma.val)/10=0 := seven.cut57_link.trans e0
  have cut55 : (r.val+alpha.val)/10=1 := seven.cut55_link.trans a1
  have sformula : s.val=sourceS r.val alpha.val := by
    simpa only [z8,sourceS] using seven.s_eq
  have kformula : k.val=sourceK r.val alpha.val beta.val := by
    simpa only [u18,sformula,sourceK] using seven.k_eq
  let r14 : Fin 14 := ⟨r.val,Nat.lt_succ_of_le rUpper⟩
  have sourceResult := source_low r14 alpha beta gamma rLower cut55
    (by simpa only [←kformula] using cut57)
  change (sourceK r.val alpha.val beta.val=8 ∨ sourceK r.val alpha.val beta.val=9) ∧
    (sourceK r.val alpha.val beta.val=8 →
      r.val=9 ∧ alpha.val=1 ∧ beta.val=0) at sourceResult
  have kcases : k.val=8 ∨ k.val=9 := by
    simpa only [←kformula] using sourceResult.1
  obtain ⟨w,x,v59,F58,G59,D60,middle⟩ := six.forward
  have w17 : w.val=17 := middle.wval.trans hseventeen
  have x16 : x=(16:Fin 19) := Fin.ext (middle.xval.trans hsixteen)
  have eZero : e=(0:Fin 2) := Fin.ext e0
  have q59five : (rows.getD (base+59) []).take 5=[15,16,11,8,10] := by
    calc
      _ = Terminal57FiveHighFifth.row59 17 (16:Fin 19) (0:Fin 2) F58 := by
        simpa only [w17,x16,eZero] using middle.q59raw
      _ = [15,16,11,8,10] := high_fifth_zero F58
  have v10 : v59.val=10 := middle.vval.trans
    (take_value _ _ 5 4 (by decide) q59five)
  have selected59 : Terminal57FiveHighMiddle.Selection 10 G59.val
      ((rows.getD (base+61) []).getD 2 0)
      ((rows.getD (base+61) []).getD 3 0) := by
    simpa only [v10] using middle.selection
  have middlePorts := middle_ports _ _ _ selected59
  have cut59five : highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 5=1 :=
    middle.ccut.symm.trans middlePorts.1
  have vTen : v59=(10:Fin 19) := Fin.ext v10
  have gOne : G59=(1:Fin 2) := Fin.ext middlePorts.1
  have entry61 : (rows.getD (base+61) []).take 4=[7,8,12,10] := by
    calc
      _ = Terminal57FiveHighMiddle.row61 (10:Fin 19) (1:Fin 2) D60 := by
        simpa only [vTen,gOne] using middle.q61
      _ = [7,8,12,10] := middle_row D60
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
  have gate59 : ((row59 k.val gamma b58).getD 5 0+c59.val)/10=1 :=
    rec59.symm.trans cut59five
  have k8 : k.val=8 := eight_forced k.val gamma b58 c59 kcases cut57 gate59
  obtain ⟨r9,alpha1,beta0⟩ := sourceResult.2 (kformula.symm.trans k8)
  have s9 : s.val=9 := by
    simpa only [r9,alpha1,sourceS,Terminal55SevenSeventh.seventh56] using sformula
  have gamma1 : gamma.val=1 := by
    by_cases gz : gamma.val=0
    · have equalZero := Terminal55SevenEighth.caps_phase57_five_incoming_nine_equal_zero
        width rows hc base hb hfive (Or.inr hseventeen)
        (seven.sval.symm.trans s9) (seven.beta_cut.symm.trans beta0)
        (seven.gamma_cut.symm.trans gz)
      have impossible : 18≤9 := by
        simpa only [←six.uval,u18] using equalZero.1
      exact False.elim ((Nat.not_le_of_lt (by decide : 9<18)) impossible)
    · exact bit_one_of_ne_zero gamma.val (Nat.le_of_lt_succ gamma.isLt) gz
  have gammaOne : gamma=(1:Fin 2) := Fin.ext gamma1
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
  have literal := eight_one_rows b58 c59 d60
  have actual58 : (rows.getD (base+58) []).take 6=[16,18,11,15,13,18] := by
    rw [k8,gammaOne] at q58
    exact q58.trans literal.1
  have actual59 : (rows.getD (base+59) []).take 6=[15,16,11,8,10,13] := by
    rw [k8,gammaOne] at q59
    exact q59.trans literal.2.1
  have actual60 : (rows.getD (base+60) []).take 6=[11,14,3,18,1,7+c59.val] := by
    rw [k8,gammaOne] at q60
    exact q60.trans literal.2.2.1
  have actual61 : (rows.getD (base+61) []).take 5=[7,8,12,10,8+c59.val] := by
    rw [k8,gammaOne] at q61
    exact q61.trans literal.2.2.2
  obtain ⟨x61,A61,B62,C63,D64,later⟩ :=
    Terminal61EightTwelveTen.caps_phase61_twelve_ten_profile width rows hc base hb entry61
  have xvalue : x61.val=8+c59.val := later.xval.trans
    (take_value _ _ 5 4 (by decide) actual61)
  have fixed := ten_eight_ports x61.val A61.val C63.val c59.val
    (Nat.le_of_lt_succ c59.isLt) xvalue later.selected.1
  have cut59six : highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 6=0 :=
    c59cut.symm.trans fixed.2.1
  have cut61five : highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 5=0 :=
    later.acut.symm.trans fixed.2.2.1
  have actual60fixed : (rows.getD (base+60) []).take 6=[11,14,3,18,1,7] := by
    simpa only [fixed.2.1] using actual60
  exact caps_phase58_sixth_eighteen_low_tail_excluded width rows hc base hb hw7
    actual58 actual59 actual60fixed cut59six cut61five

theorem caps_phase57_five_seventeen_sixteen_cut_one
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (hseventeen : (rows.getD (base+57) []).getD 3 0=17)
    (hsixteen : (rows.getD (base+57) []).getD 4 0=16) :
    highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 5=1 := by
  have ports := edge_ports width (base+57) _ _
    (actual_edge width rows hc _ (phase_lt base 57 hb (by decide)))
  by_cases zero :
      highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 5=0
  · exact False.elim (caps_phase57_five_seventeen_sixteen_low_excluded
      width rows hc base hb hfive hseventeen hsixteen zero)
  · exact bit_one_of_ne_zero _ (ports.2.2.2.2.1 5) zero

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (m y v z u r s k : Fin 19) (A B a b e alpha beta gamma : Fin 2) : Prop where
  prior : Terminal57FiveSeventeenSixthNine.ActualProfile
    width rows base m y v z u r s k A B a b e alpha beta gamma
  middle : ∃ w x v59 : Fin 19, ∃ F58 G59 D60 : Fin 2,
    Terminal57FiveHighMiddle.ActualProfile rows base w x v59 e F58 G59 D60
  cut57_five_one :
    highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 5=1
  q58 : (rows.getD (base+58) []).take 5=[16,18,11,15,14]
  q59 : (rows.getD (base+59) []).take 5=[15,16,11,8,11]
  q61 : (rows.getD (base+61) []).take 4=[7,8,12,11]
  cut59_five_zero :
    highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 5=0
  seventh55_bounds : 9≤r.val ∧ r.val≤13
  thirteen_boundary : r.val=13 → alpha.val=0

theorem caps_phase57_five_seventeen_sixteen_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (hseventeen : (rows.getD (base+57) []).getD 3 0=17)
    (hsixteen : (rows.getD (base+57) []).getD 4 0=16) :
    ∃ m y v z u r s k : Fin 19, ∃ A B a b e alpha beta gamma : Fin 2,
      ActualProfile width rows base m y v z u r s k A B a b e alpha beta gamma := by
  obtain ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,p⟩ :=
    Terminal57FiveSeventeenSixthNine.caps_phase57_five_seventeen_sixth_nine_profile
      width rows hc base hb hfive hseventeen
  have seven : Terminal55SevenSeventh.ActualProfile
      width rows base m y v z u r s k A B a b e alpha beta gamma :=
    p.prior.prior.prior.prior.prior
  have six : Terminal55SevenSixth.ActualProfile rows base m y v z u A B a b e :=
    seven.prior.prior
  have cut57one := caps_phase57_five_seventeen_sixteen_cut_one
    width rows hc base hb hfive hseventeen hsixteen
  have e1 : e=(1:Fin 2) := Fin.ext (six.ecut.trans cut57one)
  obtain ⟨w,x,v59,F58,G59,D60,middle⟩ := six.forward
  have w17 : w.val=17 := middle.wval.trans hseventeen
  have x16 : x=(16:Fin 19) := Fin.ext (middle.xval.trans hsixteen)
  have images := high_fifth_one F58
  have q58 : (rows.getD (base+58) []).take 5=[16,18,11,15,14] := by
    calc
      _ = Terminal57FiveHighFifth.row58 17 (16:Fin 19) (1:Fin 2) := by
        simpa only [w17,x16,e1] using middle.q58
      _ = [16,18,11,15,14] := images.1
  have q59 : (rows.getD (base+59) []).take 5=[15,16,11,8,11] := by
    calc
      _ = Terminal57FiveHighFifth.row59 17 (16:Fin 19) (1:Fin 2) F58 := by
        simpa only [w17,x16,e1] using middle.q59raw
      _ = [15,16,11,8,11] := images.2
  have v11 : v59.val=11 := middle.vval.trans
    (take_value _ _ 5 4 (by decide) q59)
  have selected59 : Terminal57FiveHighMiddle.Selection 11 G59.val
      ((rows.getD (base+61) []).getD 2 0)
      ((rows.getD (base+61) []).getD 3 0) := by
    simpa only [v11] using middle.selection
  have ports := middle_eleven_ports _ _ _ selected59
  have vEleven : v59=(11:Fin 19) := Fin.ext v11
  have gZero : G59=(0:Fin 2) := Fin.ext ports.1
  have q61 : (rows.getD (base+61) []).take 4=[7,8,12,11] := by
    calc
      _ = Terminal57FiveHighMiddle.row61 (11:Fin 19) (0:Fin 2) D60 := by
        simpa only [vEleven,gZero] using middle.q61
      _ = [7,8,12,11] := middle_eleven_row D60
  obtain ⟨u18,z8,a1,rLower,rUpper⟩ := p.sixteen hsixteen
  have boundary : r.val=13 → alpha.val=0 := by
    intro r13
    exact p.prior.upper_boundary (by simpa only [z8] using r13)
  exact ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,{
    prior := p
    middle := ⟨w,x,v59,F58,G59,D60,middle⟩
    cut57_five_one := cut57one
    q58 := q58
    q59 := q59
    q61 := q61
    cut59_five_zero := middle.ccut.symm.trans ports.1
    seventh55_bounds := ⟨rLower,rUpper⟩
    thirteen_boundary := boundary }⟩

#print axioms caps_phase58_sixth_eighteen_low_tail_excluded
#print axioms caps_phase57_five_seventeen_sixteen_low_excluded
#print axioms caps_phase57_five_seventeen_sixteen_cut_one
#print axioms caps_phase57_five_seventeen_sixteen_profile
end W20ScalarT240.Terminal57FiveSeventeenSixteenLow
