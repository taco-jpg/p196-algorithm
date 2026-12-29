import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyThirtyEightTenSixPositiveCarry
import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtySixSevenSmallTailSources

/-! The surviving positive carry retains the whole physical parent and
the SAME phase35, phase37, and phase39 suffixes. SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFourteenThirtySmallOnePrefixInverse PhaseThirtyThreeTwelveCoupledTrace
open PhaseThirtyThirtySixTenSixWordPropagationActual
open PhaseThirtyThirtyEightTenSixCarryCoupling
open PhaseThirtyThirtyEightTenSixCarryCouplingActual
open PhaseThirtyThirtyEightTenSixPositiveCarry
open PhaseThirtySixSevenSmallTailSources
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseThirtyThirtyNineTenSixSevenTenActual

abbrev TenSixPositiveCarryTrace (Q : Nat → List Nat) (R : List Nat) : Prop :=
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
    Q 39=11::6::10::13::paddedScan H 1 0 (5+exitCarry H.reverse 0) 8

theorem ten_six_positive_small_tail
    (Q : Nat → List Nat) (R : List Nat) (hWords : TenSixForwardWords Q R)
    (hcarry : Phase32TenSixCarry R=1) :
    TenSixForwardWords Q R ∧ Head12CompleteTrace Q ∧
    ∃ u B M C,
      bounded B ∧ 2≤u ∧ u≤5 ∧ Q 35=7::5::2::11::16::7::u::B ∧
      M=aligned (u::B) 0 1 ∧ bounded M ∧ bounded C ∧
      C≠[] ∧ C.headD 0≠9 ∧ Q 37=8::6::6::8::7::10::C ∧
      C++[4]=paddedScan M 1 0 (5+exitCarry M.reverse 0) 2 := by
  have hSaved := hWords
  rcases hWords with
    ⟨r,M,Z,d,a,N,V,g,L,T,t,U,E,hrdef,hr,hR,hMdef,hM,h30,
      hZdef,hZ,h31,hddef,hd,hadef,ha,hNdef,hN,h32,hV,h33,hVscan,
      hgdef,hg,hLdef,hL,h34,hT,h35,hTscan,htdef,ht,hUdef,hU,h36,
      hE,h37,hEscan,hHead,hFour⟩
  have hcalc : Phase32TenSixCarry R=d := by
    unfold Phase32TenSixCarry
    rw [←hrdef,←hMdef,←hZdef]
    exact hddef.symm
  have hd1 : d=1 := by omega
  have hz : exitCarry Z.reverse 0≤1 := exit_bound Z.reverse 0 (by decide)
    (fun x hx => hZ x (List.mem_reverse.mp hx))
  have hn : exitCarry N.reverse 0≤1 := exit_bound N.reverse 0 (by decide)
    (fun x hx => hN x (List.mem_reverse.mp hx))
  have hr1 : r=1 := by omega
  have hz1 : exitCarry Z.reverse 0=1 := by omega
  have ha9 : a=9 := by
    simpa only [hr1,hz1,Nat.reduceAdd,Nat.reduceMod] using hadef
  let n := exitCarry N.reverse 0
  have hnn : n≤1 := hn
  have hqa9 : (9+n)/10=n := by omega
  have hvhead : (V++[16]).headD 0=5+n := by
    have he := congrArg (fun X : List Nat => X.headD 0) hVscan
    simpa only [List.headD_cons,ha9,hd1,hqa9,Nat.reduceAdd,Nat.reduceMod,
      Nat.zero_add,n] using he
  obtain ⟨V1,hVword⟩ := head_before_terminal V (5+n) 16 hvhead (by omega)
  have hV1 : bounded V1 := by
    intro x hx
    apply hV x
    rw [hVword]
    exact List.mem_cons_of_mem _ hx
  let q := exitCarry V1.reverse 1
  have hq : q≤1 := exit_bound V1.reverse 1 (by decide)
    (fun x hx => hV1 x (List.mem_reverse.mp hx))
  have hqV : (5+n+q)/10=0 := Nat.div_eq_of_lt (by omega)
  have hVr : exitCarry V.reverse 1=0 := by
    simp only [hVword,List.reverse_cons,exit_append,exitCarry,hqV,q]
  have hg9 : g=9 := by omega
  let F := aligned V1 0 1
  have hqlo : (5+n+1)/10=0 := Nat.div_eq_of_lt (by omega)
  have hmlo : (5+n+1)%10=6+n := by omega
  have hmhi : (5+n+q)%10=5+n+q := Nat.mod_eq_of_lt (by omega)
  have hadd : (6+n)+(5+n+q)=11+2*n+q := by omega
  have hLword : L=(11+2*n+q)::F := by
    simpa only [hVword,aligned_cons,hqlo,hmlo,hmhi,hadd,n,q,F] using hLdef
  have hF : bounded F := by
    intro x hx
    apply hL x
    rw [hLword]
    exact List.mem_cons_of_mem _ hx
  have hf : exitCarry F.reverse 1≤1 := exit_bound F.reverse 1 (by decide)
    (fun x hx => hF x (List.mem_reverse.mp hx))
  have hqL : (11+2*n+q+exitCarry F.reverse 1)/10=1 := by omega
  have hLr : exitCarry L.reverse 1=1 := by
    simp only [hLword,List.reverse_cons,exit_append,exitCarry,hqL]
  have hThead : (T++[10]).headD 0=7 := by
    have he := congrArg (fun X : List Nat => X.headD 0) hTscan
    simpa only [List.headD_cons,hg9,hLr,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using he
  obtain ⟨T1,hTword⟩ := head_before_terminal T 7 10 hThead (by decide)
  have hT1 : bounded T1 := by
    intro x hx
    apply hT x
    rw [hTword]
    exact List.mem_cons_of_mem _ hx
  have ht1 : exitCarry T1.reverse 1≤1 := exit_bound T1.reverse 1 (by decide)
    (fun x hx => hT1 x (List.mem_reverse.mp hx))
  have hqT : (7+exitCarry T1.reverse 1)/10=0 := Nat.div_eq_of_lt (by omega)
  have htZero : t=0 := by
    simpa only [hTword,List.reverse_cons,exit_append,exitCarry,hqT] using htdef
  have hUr : U=aligned (7::T1) 1 1 := by simpa only [hTword] using hUdef
  have hT1cut : T1++[10]=paddedScan L 1 1 0 4 := by
    have he := hTscan
    rw [hTword,hg9,hLr] at he
    exact (List.cons.inj (by simpa only [List.cons_append,Nat.reduceAdd,
      Nat.reduceDiv,Nat.reduceMod,Nat.zero_add] using he)).2
  let u := 2+2*n+q
  have hu0 : 2≤u := by dsimp [u]; omega
  have hu1 : u≤5 := by dsimp [u]; omega
  have hmodu : (11+2*n+q+1)%10=u := by dsimp [u]; omega
  have hT1head : (T1++[10]).headD 0=u := by
    have he := congrArg (fun X : List Nat => X.headD 0) hT1cut
    rw [hLword] at he
    simpa only [padded_scan_cons,List.headD_cons,Nat.add_zero,hmodu] using he
  obtain ⟨B,hT1shape⟩ := head_before_terminal T1 u 10 hT1head (by omega)
  have hB : bounded B := by
    intro x hx
    apply hT1 x
    rw [hT1shape]
    exact List.mem_cons_of_mem _ hx
  have hUword : U=aligned (7::u::B) 1 1 := by
    simpa only [hT1shape] using hUr
  have hEpad : E++[4]=paddedScan U 1 0 (3+exitCarry U.reverse 0) 2 := by
    simpa only [htZero,Nat.add_zero] using hEscan
  obtain ⟨M1,C,hM1def,hM1,hEshape,hC,hCne,hCnine,hCmap⟩ :=
    phase36_seven_small_tail_complete B U E u hB hU hE hu0 hu1 hUword hEpad
  have h35new : Q 35=7::5::2::11::16::7::u::B := by
    simpa only [hTword,hT1shape] using h35
  have h37new : Q 37=8::6::6::8::7::10::C := by
    simpa only [htZero,Nat.add_zero,hEshape] using h37
  exact ⟨hSaved,hHead,u,B,M1,C,hB,hu0,hu1,h35new,hM1def,hM1,hC,hCne,
    hCnine,h37new,hCmap⟩

theorem returning_ten_six_positive_seven_ten_complete
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) (R : List Nat)
    (h29 : Q 29=10::6::5::4::5::6::6::12::R) :
    TenSixPositiveCarryTrace Q R ∧
    ∃ u B M C c D P,
      bounded B ∧ 2≤u ∧ u≤5 ∧ Q 35=7::5::2::11::16::7::u::B ∧
      M=aligned (u::B) 0 1 ∧ bounded M ∧ bounded C ∧
      C≠[] ∧ C.headD 0≠9 ∧ Q 37=8::6::6::8::7::10::C ∧
      C++[4]=paddedScan M 1 0 (5+exitCarry M.reverse 0) 2 ∧
      c=exitCarry C.reverse 0 ∧ c≤1 ∧ D=aligned C 1 0 ∧ bounded D ∧
      P=paddedScan D 0 0 (c+exitCarry D.reverse 0) 8 ∧ bounded P ∧
      Q 38=(12::12::16::15::c::D)++[8] ∧
      Q 39=11::6::10::13::(6+c)::P ∧
      exitCarry ((6+c)::P).reverse 1=0 ∧
      Q 40=2::14::1::7::aligned ((6+c)::P) 1 1 := by
  have hParent : TenSixPositiveCarryTrace Q R :=
    returning_ten_six_positive_phase32_carry Q h R h29
  have hSaved := hParent
  have hSmall := ten_six_positive_small_tail Q R hParent.1.1.2.2.2 hParent.2.1
  have hHead := hSmall.2.1
  rcases hSmall.2.2 with
    ⟨u,B,M,C,hB,hu0,hu1,h35,hMdef,hM,hC,hCne,hCnine,h37,hCmap⟩
  rcases hParent.2.2.2 with
    ⟨M0,Z0,T0,U0,E,H,hM0def,hZ0def,hZ0r,h31,h35old,hU0def,hU0,hE,hH,
      hT0r,hEr,hHdef,h37old,hEpad,h38,h39⟩
  have he0 := (List.cons.inj (h37old.symm.trans h37)).2
  have he1 := (List.cons.inj he0).2
  have he2 := (List.cons.inj he1).2
  have he3 := (List.cons.inj he2).2
  have hEsame : E=10::C := (List.cons.inj he3).2
  have hHword : H=aligned (10::C) 0 0 := by simpa only [hEsame] using hHdef
  let S := paddedScan H 1 0 (5+exitCarry H.reverse 0) 8
  have h39S : Q 39=11::6::10::13::S := h39
  have hTerminal := hHead.2.2.1
  obtain ⟨T2,S2,A2,h37two,hT2,_,_,_,hS2word,hS2,h38two,hA2word,hA2,
    h39two,hA2f,hA2r,h40old,h40bound,_⟩ := hTerminal
  have hA2shape : A2=11::6::10::13::S := h39two.symm.trans h39S
  have hS : bounded S := by
    intro x hx
    apply hA2 x
    rw [hA2shape]
    simp [hx]
  obtain ⟨c,D,P,hcdef,hc,hDdef,hD,hHshape,hHr,hPdef,hP,hSshape,hSr⟩ :=
    phase38_ten_suffix_complete C H S hC hH hS hHword rfl
  have h38new : Q 38=(12::12::16::15::c::D)++[8] := by
    simpa only [hHshape] using h38
  have h39new : Q 39=11::6::10::13::(6+c)::P := by
    simpa only [hSshape] using h39S
  have hSrNew : exitCarry ((6+c)::P).reverse 1=0 := by
    simpa only [hSshape] using hSr
  have h40new : Q 40=2::14::1::7::aligned ((6+c)::P) 1 1 := by
    simpa only [hA2shape,phase40_thirteen_aligned_prefix S hSr,hSshape] using h40old
  exact ⟨hSaved,u,B,M,C,c,D,P,hB,hu0,hu1,h35,hMdef,hM,hC,hCne,hCnine,h37,
    hCmap,hcdef,hc,hDdef,hD,hPdef,hP,h38new,h39new,hSrNew,h40new⟩

#print axioms ten_six_positive_small_tail
#print axioms returning_ten_six_positive_seven_ten_complete
end PhaseThirtyThirtyNineTenSixSevenTenActual
end UniformCapLeftTailDynamics
