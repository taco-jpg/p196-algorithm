import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyThirtyEightTenSixCarryCouplingActual
import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyEightFortyFourFourteenWordPropagation
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenLaterSources
import Lean.PrivateName

/-! The zero phase32 carry contradicts the later constraints on the SAME
actual Q. Every earlier word and physical parent is retained.
SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseEightSixteenPrefix PhaseThirtyNinePrefixFilters
open PhaseFourteenThirtySmallOnePrefixInverse PhaseThirtyThreeTwelveCoupledTrace
open PhaseFortyHeadExclusion PhaseFortyOneFortyFiveComplete
open PhaseFortyThreeSevenLaterSources
open PhaseThirtyThirtySixTenSixWordPropagationActual
open PhaseThirtyThirtyEightTenSixCarryCoupling
open PhaseThirtyThirtyEightTenSixCarryCouplingActual
open PhaseThirtyEightFortyFourFourteenWordPropagation
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseThirtyThirtyEightTenSixPositiveCarry

macro "zero_carry_split_prefix" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyThirtySixTenSixWordPropagationActual
    `UniformCapLeftTailDynamics.PhaseThirtyThirtySixTenSixWordPropagationActual.split_before_terminal))

abbrev Phase32TenSixCarry (R : List Nat) : Nat :=
  let r := exitCarry R.reverse 1
  let M := aligned R 1 1
  let Z := paddedScan M 0 0 (4+r+exitCarry M.reverse 0) 2
  (8+r+exitCarry Z.reverse 0)/10

macro "positive_carry_zero_scalar" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyThirtyEightTenSixCarryCouplingActual
    `UniformCapLeftTailDynamics.PhaseThirtyThirtyEightTenSixCarryCouplingActual.carry_zero_scalar_facts))

macro "positive_carry_small_quotients" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyThirtyEightTenSixCarryCouplingActual
    `UniformCapLeftTailDynamics.PhaseThirtyThirtyEightTenSixCarryCouplingActual.carry_small_quotients))

private theorem phase32_ten_six_carry_eq
    (R M Z : List Nat) (r d : Nat)
    (hrdef : r=exitCarry R.reverse 1)
    (hMdef : M=N152CarrySeparation.NeutralRunInverse.aligned R 1 1)
    (hZdef : Z=paddedScan M 0 0 (4+r+exitCarry M.reverse 0) 2)
    (hddef : d=(8+r+exitCarry Z.reverse 0)/10) :
    Phase32TenSixCarry R=d := by
  change (8+exitCarry R.reverse 1+
    exitCarry (paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned R 1 1) 0 0
      (4+exitCarry R.reverse 1+
        exitCarry (N152CarrySeparation.NeutralRunInverse.aligned R 1 1).reverse 0) 2).reverse 0)/10=d
  rw [←hrdef,←hMdef,←hZdef]
  exact hddef.symm

private theorem positive_seven_not_four (f : Nat) : 7+f≠4 := by
  omega

private theorem positive_fourteen_bounds
    (f k : Nat) (hf : f≤1) (hk : k≤1) :
    14≤14+2*f+k ∧ 14+2*f+k≤17 := by
  constructor <;> omega

private theorem positive_high_quotient
    (a q : Nat) (ha0 : 14≤a) (ha1 : a≤17) (hq : q≤1) :
    (a+q)/10=1 := by
  omega

private theorem positive_low_quotient
    (n q : Nat) (hn : n≤1) (hq : q≤1) :
    (7+n+q)/10=0 := by
  omega

private theorem positive_later_reverse_one
    (c q r a b v z k : Nat) (hc : c=0) (hq : q=1)
    (hRows : SevenLaterRows c q r a b v z k) : r=1 := by
  rcases hRows with hRow | hRow | hRow
  · omega
  · exact hRow.2.2.1
  · omega

private theorem positive_nonzero_bit
    (d : Nat) (hd : d≤1) (hne : d≠0) : d=1 := by
  omega

private theorem positive_zero_bit (t : Nat) (ht : t+1=1) : t=0 := by
  omega

private theorem four_before_terminal
    (A B : List Nat) (a b c d z : Nat) (hd : d≠z)
    (he : A++[z]=a::b::c::d::B) :
    ∃ C, A=a::b::c::d::C ∧ C++[z]=B := by
  cases A with
  | nil =>
    have ht : ([] : List Nat)=b::c::d::B :=
      (List.cons.inj (by simpa only [List.nil_append] using he)).2
    cases ht
  | cons a0 A =>
    have ha : a0=a ∧ A++[z]=b::c::d::B :=
      List.cons.inj (by simpa only [List.cons_append] using he)
    cases A with
    | nil =>
      have ht : ([] : List Nat)=c::d::B :=
        (List.cons.inj (by simpa only [List.nil_append] using ha.2)).2
      cases ht
    | cons b0 B0 =>
      have hb : b0=b ∧ B0++[z]=c::d::B :=
        List.cons.inj (by simpa only [List.cons_append] using ha.2)
      cases B0 with
      | nil =>
        have ht : ([] : List Nat)=d::B :=
          (List.cons.inj (by simpa only [List.nil_append] using hb.2)).2
        cases ht
      | cons c0 C0 =>
        have hc : c0=c ∧ C0++[z]=d::B :=
          List.cons.inj (by simpa only [List.cons_append] using hb.2)
        have hh : (C0++[z]).headD 0=d := by
          simpa only [List.headD_cons] using
            congrArg (fun X : List Nat => X.headD 0) hc.2
        obtain ⟨C,hC0⟩ := head_before_terminal C0 d z hh hd
        have hC : C++[z]=B :=
          (List.cons.inj (by simpa only [hC0,List.cons_append] using hc.2)).2
        exact ⟨C,by simp only [ha.1,hb.1,hc.1,hC0],hC⟩

theorem phase39_fourteen_reverse_one_impossible
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hHead : Head12CompleteTrace Q) (S : List Nat)
    (hsix : (Q 37).tail.headD 0=6)
    (h39 : Q 39=11::6::10::14::S)
    (hSr : exitCarry S.reverse 1=1) : False := by
  have hTerminal : PhaseThirtySevenFortyTerminalTrace Q := hHead.2.2.1
  obtain ⟨T0,S0,A0,h37old,hT0,_,_,_,hS0word,hS0,h38,hA0word,hA0,
    h39old,hA0f,hA0r,h40old,h40bound,_⟩ := hTerminal
  have hA0shape : A0=11::6::10::14::S := h39old.symm.trans h39
  let J := aligned S 1 1
  have h40 : Q 40=2::14::1::10::J := by
    simpa only [hA0shape,phase40_fourteen_aligned_prefix S hSr,J] using h40old
  have hJ : bounded J := by
    intro x hx
    apply h40bound x
    rw [h40]
    simp [hx]
  have hForty : FortyHeadTrace Q := hHead.2.2.2.1
  obtain ⟨hb40,hb41,hmap40,_⟩ := hForty
  have h41map : Q 41++[10]=10::7::6::2::
      paddedScan J 1 1 (exitCarry J.reverse 1) 4 := by
    simpa only [h40,phase40_fourteen_scan_prefix J hJ] using hmap40.symm
  have hFsplit : ∃ F : List Nat, Q 41=10::7::6::2::F ∧
      F++[10]=paddedScan J 1 1 (exitCarry J.reverse 1) 4 :=
    four_before_terminal (Q 41)
      (paddedScan J 1 1 (exitCarry J.reverse 1) 4) 10 7 6 2 10 (by decide) h41map
  obtain ⟨F,h41,hFmap⟩ := hFsplit
  have hF : bounded F := by
    intro x hx
    apply hb41 x
    rw [h41]
    simp [hx]
  let f := exitCarry F.reverse 1
  have hf : f≤1 := exit_bound F.reverse 1 (by decide)
    (fun x hx => hF x (List.mem_reverse.mp hx))
  have hLate : FortyOneFortyFiveTrace Q := hHead.2.2.2.2.1
  obtain ⟨hEdges,U0,hb42,hb43,hb44,hb45,h41f,h42aligned,hmap42,
    h43f,h43r,h44aligned,hmap44,h45map,h45old,hU0,hU0ne,hU0r,
    h45r,h46old⟩ := hLate
  let G := aligned F 0 1
  have h42 : Q 42=1::15::12::(4+f)::G := by
    simpa only [h41,phase42_fourteen_aligned_prefix F hF,f,G] using h42aligned
  have hG : bounded G := by
    intro x hx
    apply hb42 x
    rw [h42]
    simp [hx]
  have h43map : Q 43++[4]=6::7::9::(7+f)::
      paddedScan G 0 0 (4+f+exitCarry G.reverse 0) 2 := by
    simpa only [h42,phase42_fourteen_scan_prefix G f hG hf] using hmap42.symm
  have hKsplit : ∃ K : List Nat, Q 43=6::7::9::(7+f)::K ∧
      K++[4]=paddedScan G 0 0 (4+f+exitCarry G.reverse 0) 2 :=
    four_before_terminal (Q 43)
      (paddedScan G 0 0 (4+f+exitCarry G.reverse 0) 2)
      6 7 9 (7+f) 4 (positive_seven_not_four f) h43map
  obtain ⟨K,h43,hKmap⟩ := hKsplit
  have hK : bounded K := by
    intro x hx
    apply hb43 x
    rw [h43]
    simp [hx]
  let k := exitCarry K.reverse 0
  have hk : k≤1 := exit_bound K.reverse 0 (by decide)
    (fun x hx => hK x (List.mem_reverse.mp hx))
  let L := aligned K 0 0
  let q := 14+2*f+k
  have hqb := positive_fourteen_bounds f k hf hk
  have hq0 : 14≤q := hqb.1
  have hq1 : q≤17 := hqb.2
  have h44 : Q 44=12::14::18::q::L := by
    simpa only [h43,phase44_fourteen_aligned_prefix K f hK hf,q,k,L] using h44aligned
  have hL : bounded L := by
    intro x hx
    apply hb44 x
    rw [h44]
    simp [hx]
  have h45cut : Q 45++[16]=8::8::14::q::
      paddedScan L 1 0 (q-10+exitCarry L.reverse 0) 8 := by
    simpa only [h44,phase44_fourteen_scan_prefix L q hL hq0 hq1] using hmap44.symm
  have h45split : Q 45++[16]=[8,8,14]++
      (q::paddedScan L 1 0 (q-10+exitCarry L.reverse 0) 8) := by
    simpa only [List.cons_append,List.nil_append] using h45cut
  have hAsplit : ∃ A : List Nat, Q 45=[8,8,14]++A ∧
      A++[16]=q::paddedScan L 1 0 (q-10+exitCarry L.reverse 0) 8 :=
    zero_carry_split_prefix [8,8,14] 16 (Q 45)
      (q::paddedScan L 1 0 (q-10+exitCarry L.reverse 0) 8)
      (by decide) h45split
  obtain ⟨A,h45prefix,hAmap⟩ := hAsplit
  have h45 : Q 45=8::8::14::A := by
    simpa only [List.cons_append,List.nil_append] using h45prefix
  have hA : bounded A := by
    intro x hx
    apply hb45 x
    rw [h45]
    simp [hx]
  have hAr : exitCarry A.reverse 1=1 := by
    cases A with
    | nil => rfl
    | cons a A1 =>
      have ha : a=q :=
        (List.cons.inj (by simpa only [List.cons_append] using hAmap)).1
      have hA1 : bounded A1 := by
        intro x hx
        exact hA x (List.mem_cons_of_mem _ hx)
      have ha1 : exitCarry A1.reverse 1≤1 := exit_bound A1.reverse 1 (by decide)
        (fun x hx => hA1 x (List.mem_reverse.mp hx))
      have hquot : (a+exitCarry A1.reverse 1)/10=1 := by
        simpa only [ha] using
          positive_high_quotient q (exitCarry A1.reverse 1) hq0 hq1 ha1
      simp only [List.reverse_cons,exit_append,exitCarry,hquot]
  have hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6 :=
    Or.inr (by simp only [h39,List.tail_cons,List.headD_cons])
  have hk7 : (Q 43).tail.headD 0=7 := by
    simp only [h43,List.tail_cons,List.headD_cons]
  have hSeven : SevenContinuationTrace Q :=
    returning_phase43_seven_later_sources Q h hsix hp hk7
  have hActual : SevenActualTrace Q := hSeven.2.2.2.2.2.2.2
  rcases hActual with
    ⟨hp6,hAinv,h41k7,hCinv,L0,U1,W0,V0,c,
      h43old,hL0,hL0ne,hcdef,hc,h44old,h45one,hU1,hUne,hUf,hUr,hUshape,
      hW0,hWne,hWf,hWr,hWc,hVdef,hV0,h46word,h46map,h47word,h48word,
      h48map,hFollow,h46,h48,hLaterRows⟩
  have hU1shape : U1=8::14::A := (List.cons.inj (h45one.symm.trans h45)).2
  have hUW : 8+c=8 ∧ W0=14::A :=
    List.cons.inj (hUshape.symm.trans hU1shape)
  have hc0 : c=0 := Nat.add_left_cancel hUW.1
  have hWshape : W0=14::A := hUW.2
  have hWr1 : exitCarry W0.reverse 1=1 := by
    simp only [hWshape,List.reverse_cons,exit_append,exitCarry,hAr,
      Nat.reduceAdd,Nat.reduceDiv]
  have hTailOne : exitCarry (Q 47).tail.reverse 1=1 :=
    positive_later_reverse_one c (exitCarry W0.reverse 1)
      (exitCarry (Q 47).tail.reverse 1) ((Q 47).headD 0)
      ((Q 48).headD 0) (exitCarry (Q 48).tail.reverse 0)
      ((Q 49).headD 0) (exitCarry (Q 49).tail.reverse 0)
      hc0 hWr1 hLaterRows
  rcases h46 with
    ⟨N,Z,hNdef,hN,hNne,hNlen,hVshape,hQ47,hZdef,hZ,hZtwo,hZlen,hZf⟩
  have hNshape : N=9::aligned A 1 1 := by
    simpa only [hWshape,aligned_cons,hAr,Nat.add_zero,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hNdef
  have hNr : exitCarry N.reverse 1≤1 := exit_bound N.reverse 1 (by decide)
    (fun x hx => hN x (List.mem_reverse.mp hx))
  have hZmap : Z=paddedScan N 1 1 (7+exitCarry N.reverse 1) 4 := by
    simpa only [sevenPhase46Residual,paddedScan,hc0,hWr1,
      Nat.mul_zero,Nat.add_zero,Nat.reduceAdd] using hZdef
  have hZhead : Z.headD 0=7+exitCarry N.reverse 1 := by
    have he := congrArg (fun X : List Nat => X.headD 0) hZmap
    rw [hNshape] at he
    simpa only [hNshape,padded_scan_cons,List.headD_cons,Nat.reduceAdd,
      Nat.reduceMod,Nat.zero_add] using he
  have hZr : exitCarry Z.reverse 1=0 := by
    cases Z with
    | nil =>
      change 2≤0 at hZtwo
      exact False.elim ((by decide : ¬(2≤0)) hZtwo)
    | cons z Z1 =>
      have hz : z=7+exitCarry N.reverse 1 := by
        simpa only [List.headD_cons] using hZhead
      have hZ1 : bounded Z1 := by
        intro x hx
        exact hZ x (List.mem_cons_of_mem _ hx)
      have hz1 : exitCarry Z1.reverse 1≤1 := exit_bound Z1.reverse 1 (by decide)
        (fun x hx => hZ1 x (List.mem_reverse.mp hx))
      have hquot : (z+exitCarry Z1.reverse 1)/10=0 := by
        simpa only [hz] using
          positive_low_quotient (exitCarry N.reverse 1) (exitCarry Z1.reverse 1) hNr hz1
      simp only [List.reverse_cons,exit_append,exitCarry,hquot]
  have hTailZero : exitCarry (Q 47).tail.reverse 1=0 := by
    simpa only [hQ47,List.tail_cons] using hZr
  exact (by decide : (0 : Nat)≠1) (hTailZero.symm.trans hTailOne)

theorem ten_six_phase32_zero_impossible
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) (R : List Nat)
    (hWords : TenSixForwardWords Q R)
    (hzero : Phase32TenSixCarry R=0) : False := by
  rcases hWords with
    ⟨r,M,Z,d,a,N,V,g,L,T,t,U,E,hrdef,hr,hR,hMdef,hM,h30,
      hZdef,hZ,h31,hddef,hd,hadef,ha,hNdef,hN,h32,hV,h33,hVscan,
      hgdef,hg,hLdef,hL,h34,hT,h35,hTscan,htdef,ht,hUdef,hU,h36,
      hE,h37,hEscan,hHead,hFour⟩
  have hcalc : Phase32TenSixCarry R=d :=
    phase32_ten_six_carry_eq R M Z r d hrdef hMdef hZdef hddef
  have hd0 : d=0 := hcalc.symm.trans hzero
  have hz : exitCarry Z.reverse 0≤1 := exit_bound Z.reverse 0 (by decide)
    (fun x hx => hZ x (List.mem_reverse.mp hx))
  have hn : exitCarry N.reverse 0≤1 := exit_bound N.reverse 0 (by decide)
    (fun x hx => hN x (List.mem_reverse.mp hx))
  obtain ⟨ha16,hqa,hma,hout,hVne,hqAfter⟩ :=
    positive_carry_zero_scalar r (exitCarry Z.reverse 0) a
      (exitCarry N.reverse 0) hr hz hn (hddef.symm.trans hd0) hadef ha
  have hvhead : (V++[16]).headD 0=a-4 := by
    have he := congrArg (fun X : List Nat => X.headD 0) hVscan
    simpa only [List.headD_cons,hd0,hqa,hma,Nat.add_zero,Nat.reduceAdd,hout] using he
  have hVsplit : ∃ V1 : List Nat, V=(a-4)::V1 :=
    head_before_terminal V (a-4) 16 hvhead hVne
  obtain ⟨V1,hVword⟩ := hVsplit
  have hV1 : bounded V1 := by
    intro x hx
    apply hV x
    rw [hVword]
    exact List.mem_cons_of_mem _ hx
  have hv1 : exitCarry V1.reverse 1≤1 := exit_bound V1.reverse 1 (by decide)
    (fun x hx => hV1 x (List.mem_reverse.mp hx))
  have hqV : (a-4+exitCarry V1.reverse 1)/10=1 :=
    hqAfter (exitCarry V1.reverse 1) hv1
  have hVr : exitCarry V.reverse 1=1 := by
    simp only [hVword,List.reverse_cons,exit_append,exitCarry,hqV]
  have hg8 : g=8 := by
    simpa only [hd0,hVr,Nat.reduceMul,Nat.reduceAdd] using hgdef
  have hl : exitCarry L.reverse 1≤1 := exit_bound L.reverse 1 (by decide)
    (fun x hx => hL x (List.mem_reverse.mp hx))
  have hq8 : (8+exitCarry L.reverse 1)/10=0 :=
    (positive_carry_small_quotients (exitCarry L.reverse 1) hl).1
  have hThead : (T++[10]).headD 0=15 := by
    have he := congrArg (fun X : List Nat => X.headD 0) hTscan
    simpa only [List.headD_cons,hg8,hq8,Nat.reduceAdd,Nat.reduceMod] using he
  have hTsplit : ∃ T1 : List Nat, T=15::T1 :=
    head_before_terminal T 15 10 hThead (by decide)
  obtain ⟨T1,hTword⟩ := hTsplit
  have hT1 : bounded T1 := by
    intro x hx
    apply hT x
    rw [hTword]
    exact List.mem_cons_of_mem _ hx
  have ht1 : exitCarry T1.reverse 1≤1 := exit_bound T1.reverse 1 (by decide)
    (fun x hx => hT1 x (List.mem_reverse.mp hx))
  have hqT : (15+exitCarry T1.reverse 1)/10=1 :=
    (positive_carry_small_quotients (exitCarry T1.reverse 1) ht1).2.1
  have htOne : t=1 := by
    simpa only [hTword,List.reverse_cons,exit_append,exitCarry,hqT] using htdef
  have hUr : U=aligned (15::T1) 1 1 := by simpa only [hTword] using hUdef
  have hEpad : E++[4]=paddedScan U 1 0 (4+exitCarry U.reverse 0) 2 := by
    simpa only [htOne,Nat.reduceAdd] using hEscan
  have hEsplit : ∃ (q : Nat) (C : List Nat),
      q≤1 ∧ bounded C ∧ E=(7+q)::C :=
    phase36_fifteen_image_head T1 U E hT1 hU hE hUr hEpad
  obtain ⟨q,C,hq,hC,hEshape⟩ := hEsplit
  have hEr : exitCarry E.reverse 0=0 :=
    phase36_fifteen_suffix_reverse_zero T1 U E hT1 hU hE hUr hEpad
  have h37new : Q 37=8::6::6::8::8::E := by
    simpa only [htOne,Nat.reduceAdd] using h37
  have hTerminal : PhaseThirtySevenFortyTerminalTrace Q := hHead.2.2.1
  obtain ⟨T0,S0,A0,h37old,hT0,_,_,_,hSword,hS0,h38old,hAword,hA0,h39old,_⟩ :=
    hTerminal
  have hT0word : T0=6::6::8::8::E :=
    (List.cons.inj (h37old.symm.trans h37new)).2
  let H := aligned E 0 0
  have hSwordNew : S0=12::12::16::16::H := by
    simpa only [hT0word,phase38_coupled_aligned_prefix E 0 (by decide) hEr,
      Nat.sub_zero,H] using hSword
  have hH : bounded H := by
    intro x hx
    apply hS0 x
    rw [hSwordNew]
    simp [hx]
  let S := paddedScan H 1 0 (6+exitCarry H.reverse 0) 8
  have h39new : Q 39=11::6::10::14::S := by
    have hm : phase8Prefix S0 8=Q 39 := hAword.symm.trans h39old.symm
    change paddedScan S0 1 0 (7+exitCarry S0.reverse 0) 8=Q 39 at hm
    rw [hSwordNew] at hm
    have hcut := phase38_coupled_scan_prefix H 0 hH (by decide)
    simp only [Nat.sub_zero] at hcut
    rw [hcut] at hm
    exact hm.symm
  have hS : bounded S := by
    intro x hx
    apply hA0 x
    have hA0shape : A0=11::6::10::14::S := h39old.symm.trans h39new
    rw [hA0shape]
    simp [hx]
  have hHword : H=aligned ((7+q)::C) 0 0 := by
    change aligned E 0 0=_
    rw [hEshape]
  have hSr : exitCarry S.reverse 1=1 :=
    phase38_fourteen_residual_reverse_one C H S q hC hH hS hq hHword rfl
  have hsix : (Q 37).tail.headD 0=6 := by
    simp only [h37new,List.tail_cons,List.headD_cons]
  exact phase39_fourteen_reverse_one_impossible Q h hHead S hsix h39new hSr

theorem returning_ten_six_positive_phase32_carry
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) (R : List Nat)
    (h29 : Q 29=10::6::5::4::5::6::6::12::R) :
    (((Q 29=10::6::5::4::5::6::6::12::R) ∧
      PhaseTwentySevenThirtyOneTrace Q (Q 27) ∧
      PhaseThirtyOneThirtyEightTrace Q ∧ TenSixForwardWords Q R) ∧
      TenSixThirteenFourteenWords Q R) ∧
    Phase32TenSixCarry R=1 ∧ exitCarry R.reverse 1=1 ∧
    ∃ M Z T U E H,
      M=aligned R 1 1 ∧
      Z=paddedScan M 0 0 (5+exitCarry M.reverse 0) 2 ∧
      exitCarry Z.reverse 0=1 ∧ Q 31=4::5::9::9::4::7::9::Z ∧
      Q 35=7::5::2::11::16::T ∧ U=aligned T 1 1 ∧
      bounded U ∧ bounded E ∧ bounded H ∧
      exitCarry T.reverse 1=0 ∧ exitCarry E.reverse 0=1 ∧
      H=aligned E 0 0 ∧ Q 37=8::6::6::8::7::E ∧
      E++[4]=paddedScan U 1 0 (3+exitCarry U.reverse 0) 2 ∧
      Q 38=(12::12::16::15::H)++[8] ∧
      Q 39=11::6::10::13::paddedScan H 1 0 (5+exitCarry H.reverse 0) 8 := by
  have hWhole :
      (((Q 29=10::6::5::4::5::6::6::12::R) ∧
        PhaseTwentySevenThirtyOneTrace Q (Q 27) ∧
        PhaseThirtyOneThirtyEightTrace Q ∧ TenSixForwardWords Q R) ∧
        TenSixThirteenFourteenWords Q R) :=
    returning_ten_six_complete_carry_coupling Q h R h29
  have hSaved := hWhole
  have hNotZero : Phase32TenSixCarry R≠0 :=
    fun h0 => ten_six_phase32_zero_impossible Q h R hWhole.1.2.2.2 h0
  rcases hWhole.2 with
    ⟨r,M,Z,d,T,U,E,H,hrdef,hr,hMdef,hZdef,hddef,hd,hChoice,h31,h35,
      hUdef,hU,hE,hH,hTd,hEd,hHdef,h37,hEscan,h38,h39⟩
  have hcalc : Phase32TenSixCarry R=d :=
    phase32_ten_six_carry_eq R M Z r d hrdef hMdef hZdef hddef
  have hdne : d≠0 := fun h0 => hNotZero (hcalc.trans h0)
  have hd1 : d=1 := positive_nonzero_bit d hd hdne
  have hcarry : Phase32TenSixCarry R=1 := hcalc.trans hd1
  have hBits := hChoice.mp hd1
  have hr1 : r=1 := hBits.1
  have hRr : exitCarry R.reverse 1=1 := hrdef.symm.trans hr1
  have hT0 : exitCarry T.reverse 1=0 :=
    positive_zero_bit (exitCarry T.reverse 1) (by simpa only [hd1] using hTd)
  have hE1 : exitCarry E.reverse 0=1 := hEd.trans hd1
  refine ⟨hSaved,hcarry,hRr,M,Z,T,U,E,H,hMdef,?_,hBits.2,?_,
    h35,hUdef,hU,hE,hH,hT0,hE1,hHdef,?_,?_,?_,?_⟩
  · simpa only [hr1,Nat.reduceAdd] using hZdef
  · simpa only [hr1,Nat.reduceAdd] using h31
  · simpa only [hd1,Nat.reduceSub] using h37
  · simpa only [hd1,Nat.reduceSub] using hEscan
  · simpa only [hd1,Nat.reduceSub] using h38
  · simpa only [hd1,Nat.reduceSub] using h39

#print axioms phase32_ten_six_carry_eq
#print axioms positive_seven_not_four
#print axioms positive_fourteen_bounds
#print axioms positive_high_quotient
#print axioms positive_low_quotient
#print axioms positive_later_reverse_one
#print axioms positive_nonzero_bit
#print axioms positive_zero_bit
#print axioms four_before_terminal
#print axioms phase39_fourteen_reverse_one_impossible
#print axioms ten_six_phase32_zero_impossible
#print axioms returning_ten_six_positive_phase32_carry
end PhaseThirtyThirtyEightTenSixPositiveCarry
end UniformCapLeftTailDynamics
