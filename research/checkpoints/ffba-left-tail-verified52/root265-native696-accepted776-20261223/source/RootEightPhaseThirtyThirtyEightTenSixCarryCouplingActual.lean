import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyThirtySixTenSixWordPropagationActual
import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyThirtyEightTenSixCarryCoupling

/-! The Q39 split is determined by the SAME phase32 carry d.
All full Q29--37 words and physical parents remain in the return.
No Next1/Next6 premise or branch exclusion is assumed.
SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseEightSixteenPrefix PhaseThirtyNinePrefixFilters
open PhaseFourteenThirtySmallOnePrefixInverse PhaseThirtyThreeTwelveCoupledTrace
open PhaseThirtyThirtySixTenSixWordPropagationActual
open PhaseThirtyThirtyEightTenSixCarryCoupling
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseThirtyThirtyEightTenSixCarryCouplingActual

abbrev TenSixThirteenFourteenWords (Q : Nat → List Nat) (R : List Nat) : Prop :=
  ∃ r M Z d T U E H,
    r=exitCarry R.reverse 1 ∧ r≤1 ∧ M=aligned R 1 1 ∧
    Z=paddedScan M 0 0 (4+r+exitCarry M.reverse 0) 2 ∧
    d=(8+r+exitCarry Z.reverse 0)/10 ∧ d≤1 ∧
    (d=1 ↔ r=1 ∧ exitCarry Z.reverse 0=1) ∧
    Q 31=4::5::9::9::4::7::(8+r)::Z ∧
    Q 35=7::5::2::11::16::T ∧ U=aligned T 1 1 ∧
    bounded U ∧ bounded E ∧ bounded H ∧
    exitCarry T.reverse 1+d=1 ∧ exitCarry E.reverse 0=d ∧
    H=aligned E 0 0 ∧
    Q 37=8::6::6::8::(8-d)::E ∧
    E++[4]=paddedScan U 1 0 (4-d+exitCarry U.reverse 0) 2 ∧
    Q 38=(12::12::16::(16-d)::H)++[8] ∧
    Q 39=11::6::10::(14-d)::paddedScan H 1 0 (6-d+exitCarry H.reverse 0) 8

private theorem carry_zero_scalar_facts
    (r z a n : Nat) (hr : r≤1) (hz : z≤1) (hn : n≤1)
    (hdiv : (8+r+z)/10=0)
    (hadef : a=(8+r)+(8+r+z)%10) (ha : a≤18) :
    16≤a ∧ (a+n)/10=1 ∧ (a+1)%10=a-9 ∧
    (a-9)+5=a-4 ∧ a-4≠16 ∧
    (∀ q : Nat, q≤1 → (a-4+q)/10=1) := by
  have hs : 8+r+z<10 := by omega
  have hmod : (8+r+z)%10=8+r+z := Nat.mod_eq_of_lt hs
  have ha16 : 16≤a := by
    rw [hmod] at hadef
    omega
  refine ⟨ha16,?_,?_,?_,?_,?_⟩
  · omega
  · omega
  · omega
  · omega
  · intro q hq
    omega

private theorem carry_one_scalar_facts
    (r z d a n : Nat) (hr : r≤1) (hz : z≤1) (hd : d≤1) (hn : n≤1)
    (hddef : d=(8+r+z)/10) (hadef : a=(8+r)+(8+r+z)%10) (hd0 : d≠0) :
    d=1 ∧ r=1 ∧ z=1 ∧ a=9 ∧ (9+n)/10=n ∧ 5+n≠16 := by
  have hd1 : d=1 := by omega
  have hr1 : r=1 := by omega
  have hz1 : z=1 := by omega
  have ha9 : a=9 := by
    simpa only [hr1,hz1,Nat.reduceAdd,Nat.reduceMod] using hadef
  refine ⟨hd1,hr1,hz1,ha9,?_,?_⟩ <;> omega

private theorem carry_low_scalar_facts
    (n q : Nat) (hn : n≤1) (hq : q≤1) :
    (5+n+q)/10=0 ∧ (5+n+1)/10=0 ∧
    (5+n+1)%10=6+n ∧ (5+n+q)%10=5+n+q ∧
    (6+n)+(5+n+q)=11+2*n+q ∧
    (∀ f : Nat, f≤1 → (11+2*n+q+f)/10=1) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro f hf
    omega

private theorem carry_small_quotients
    (x : Nat) (hx : x≤1) :
    (8+x)/10=0 ∧ (15+x)/10=1 ∧ (7+x)/10=0 := by
  exact ⟨by omega,by omega,by omega⟩

private theorem carry_choice_scalar
    (r z d : Nat) (hr : r≤1) (hz : z≤1) (hddef : d=(8+r+z)/10) :
    d=1 ↔ r=1 ∧ z=1 := by
  constructor
  · intro hd1
    constructor <;> omega
  · rintro ⟨hr1,hz1⟩
    simpa only [hr1,hz1,Nat.reduceAdd,Nat.reduceDiv] using hddef

private theorem carry_cell_pad_scalar
    (t d : Nat) (h : t+d=1) : 7+t=8-d ∧ 3+t=4-d := by
  constructor <;> omega

theorem ten_six_forward_carry_coupling
    (Q : Nat → List Nat) (R : List Nat)
    (hWords : TenSixForwardWords Q R) :
    TenSixForwardWords Q R ∧ TenSixThirteenFourteenWords Q R := by
  have hSaved := hWords
  rcases hWords with
    ⟨r,M,Z,d,a,N,V,g,L,T,t,U,E,hrdef,hr,hR,hMdef,hM,h30,
      hZdef,hZ,h31,hddef,hd,hadef,ha,hNdef,hN,h32,hV,h33,hVscan,
      hgdef,hg,hLdef,hL,h34,hT,h35,hTscan,htdef,ht,hUdef,hU,h36,
      hE,h37,hEscan,hHead,hFour⟩
  have hz : exitCarry Z.reverse 0≤1 := exit_bound Z.reverse 0 (by decide)
    (fun x hx => hZ x (List.mem_reverse.mp hx))
  have hn : exitCarry N.reverse 0≤1 := exit_bound N.reverse 0 (by decide)
    (fun x hx => hN x (List.mem_reverse.mp hx))
  have hBits : t+d=1 ∧ exitCarry E.reverse 0=d := by
    by_cases hd0 : d=0
    · obtain ⟨ha16,hqa,hma,hout,hVne,hqAfter⟩ :=
        carry_zero_scalar_facts r (exitCarry Z.reverse 0) a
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
        (carry_small_quotients (exitCarry L.reverse 1) hl).1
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
        (carry_small_quotients (exitCarry T1.reverse 1) ht1).2.1
      have htOne : t=1 := by
        simpa only [hTword,List.reverse_cons,exit_append,exitCarry,hqT] using htdef
      have hUr : U=aligned (15::T1) 1 1 := by simpa only [hTword] using hUdef
      have hEr : exitCarry E.reverse 0=0 :=
        phase36_fifteen_suffix_reverse_zero T1 U E hT1 hU hE hUr
          (by simpa only [htOne,Nat.reduceAdd] using hEscan)
      exact ⟨by simp only [htOne,hd0,Nat.add_zero],by simpa only [hd0] using hEr⟩
    · let n := exitCarry N.reverse 0
      have hnn : n≤1 := hn
      obtain ⟨hd1,hr1,hz1,ha9,hqa9,hVne⟩ :=
        carry_one_scalar_facts r (exitCarry Z.reverse 0) d a n
          hr hz hd hnn hddef hadef hd0
      have hvhead : (V++[16]).headD 0=5+n := by
        have he := congrArg (fun X : List Nat => X.headD 0) hVscan
        simpa only [List.headD_cons,ha9,hd1,hqa9,Nat.reduceAdd,Nat.reduceMod,
          Nat.zero_add,n] using he
      have hVsplit : ∃ V1 : List Nat, V=(5+n)::V1 :=
        head_before_terminal V (5+n) 16 hvhead hVne
      obtain ⟨V1,hVword⟩ := hVsplit
      have hV1 : bounded V1 := by
        intro x hx
        apply hV x
        rw [hVword]
        exact List.mem_cons_of_mem _ hx
      let q := exitCarry V1.reverse 1
      have hq : q≤1 := exit_bound V1.reverse 1 (by decide)
        (fun x hx => hV1 x (List.mem_reverse.mp hx))
      obtain ⟨hqV,hqlo,hmlo,hmhi,hadd,hqAfter⟩ := carry_low_scalar_facts n q hnn hq
      have hVr : exitCarry V.reverse 1=0 := by
        simp only [hVword,List.reverse_cons,exit_append,exitCarry,hqV,q]
      have hg9 : g=9 := by
        simpa only [hd1,hVr,Nat.reduceMul,Nat.reduceAdd] using hgdef
      let F := aligned V1 0 1
      have hLword : L=(11+2*n+q)::F := by
        simpa only [hVword,aligned_cons,hqlo,hmlo,hmhi,hadd,n,q,F] using hLdef
      have hF : bounded F := by
        intro x hx
        apply hL x
        rw [hLword]
        exact List.mem_cons_of_mem _ hx
      have hf : exitCarry F.reverse 1≤1 := exit_bound F.reverse 1 (by decide)
        (fun x hx => hF x (List.mem_reverse.mp hx))
      have hqL : (11+2*n+q+exitCarry F.reverse 1)/10=1 :=
        hqAfter (exitCarry F.reverse 1) hf
      have hLr : exitCarry L.reverse 1=1 := by
        simp only [hLword,List.reverse_cons,exit_append,exitCarry,hqL]
      have hThead : (T++[10]).headD 0=7 := by
        have he := congrArg (fun X : List Nat => X.headD 0) hTscan
        simpa only [List.headD_cons,hg9,hLr,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using he
      have hTsplit : ∃ T1 : List Nat, T=7::T1 :=
        head_before_terminal T 7 10 hThead (by decide)
      obtain ⟨T1,hTword⟩ := hTsplit
      have hT1 : bounded T1 := by
        intro x hx
        apply hT x
        rw [hTword]
        exact List.mem_cons_of_mem _ hx
      have ht1 : exitCarry T1.reverse 1≤1 := exit_bound T1.reverse 1 (by decide)
        (fun x hx => hT1 x (List.mem_reverse.mp hx))
      have hqT : (7+exitCarry T1.reverse 1)/10=0 :=
        (carry_small_quotients (exitCarry T1.reverse 1) ht1).2.2
      have htZero : t=0 := by
        simpa only [hTword,List.reverse_cons,exit_append,exitCarry,hqT] using htdef
      have hUr : U=aligned (7::T1) 1 1 := by simpa only [hTword] using hUdef
      have hEr : exitCarry E.reverse 0=1 :=
        phase36_seven_suffix_reverse_one T1 U E hT1 hU hE hUr
          (by simpa only [htZero,Nat.add_zero,Nat.reduceAdd] using hEscan)
      exact ⟨by simp only [htZero,hd1,Nat.zero_add],by simpa only [hd1] using hEr⟩
  have hChoice : d=1 ↔ r=1 ∧ exitCarry Z.reverse 0=1 :=
    carry_choice_scalar r (exitCarry Z.reverse 0) d hr hz hddef
  have hTd : exitCarry T.reverse 1+d=1 := by
    simpa only [htdef] using hBits.1
  obtain ⟨hCell,hPad⟩ := carry_cell_pad_scalar t d hBits.1
  have h37new : Q 37=8::6::6::8::(8-d)::E := by
    simpa only [hCell] using h37
  have hEnew : E++[4]=paddedScan U 1 0 (4-d+exitCarry U.reverse 0) 2 := by
    simpa only [hPad] using hEscan
  have hTerminal := hHead.2.2.1
  obtain ⟨T0,S0,A0,h37old,hT0,_,_,_,hSword,hS,h38old,hAword,hA,h39old,_⟩ := hTerminal
  have hT0word : T0=6::6::8::(8-d)::E :=
    (List.cons.inj (h37old.symm.trans h37new)).2
  let H := aligned E 0 0
  have hSword : S0=12::12::16::(16-d)::H := by
    simpa only [hT0word,phase38_coupled_aligned_prefix E d hd hBits.2,H] using hSword
  have hH : bounded H := by
    intro x hx
    apply hS x
    rw [hSword]
    simp [hx]
  have h38new : Q 38=(12::12::16::(16-d)::H)++[8] := by
    simpa only [hSword] using h38old
  have h39new : Q 39=11::6::10::(14-d)::
      paddedScan H 1 0 (6-d+exitCarry H.reverse 0) 8 := by
    have hm : phase8Prefix S0 8=Q 39 := hAword.symm.trans h39old.symm
    change paddedScan S0 1 0 (7+exitCarry S0.reverse 0) 8=Q 39 at hm
    rw [hSword,phase38_coupled_scan_prefix H d hH hd] at hm
    exact hm.symm
  exact ⟨hSaved,r,M,Z,d,T,U,E,H,hrdef,hr,hMdef,hZdef,hddef,hd,hChoice,
    h31,h35,hUdef,hU,hE,hH,hTd,hBits.2,rfl,h37new,hEnew,h38new,h39new⟩

theorem returning_ten_six_complete_carry_coupling
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) (R : List Nat)
    (h29 : Q 29=10::6::5::4::5::6::6::12::R) :
    ((Q 29=10::6::5::4::5::6::6::12::R) ∧
      PhaseTwentySevenThirtyOneTrace Q (Q 27) ∧
      PhaseThirtyOneThirtyEightTrace Q ∧ TenSixForwardWords Q R) ∧
      TenSixThirteenFourteenWords Q R := by
  have hWhole := returning_ten_six_complete_word_propagation Q h R h29
  exact ⟨hWhole,(ten_six_forward_carry_coupling Q R hWhole.2.2.2).2⟩

#print axioms carry_zero_scalar_facts
#print axioms carry_one_scalar_facts
#print axioms carry_low_scalar_facts
#print axioms carry_small_quotients
#print axioms carry_choice_scalar
#print axioms carry_cell_pad_scalar
#print axioms ten_six_forward_carry_coupling
#print axioms returning_ten_six_complete_carry_coupling
end PhaseThirtyThirtyEightTenSixCarryCouplingActual
end UniformCapLeftTailDynamics
