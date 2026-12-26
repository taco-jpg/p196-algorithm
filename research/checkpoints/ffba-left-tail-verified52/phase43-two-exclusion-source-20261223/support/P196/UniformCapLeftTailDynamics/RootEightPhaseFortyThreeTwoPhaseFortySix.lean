import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeTwoPhaseFortyEightPullback

/-! Pull the actual K2 phase47 third-cell alternatives through the SAME
complete phase46 and phase44 words. The actual Q46 word retains terminal14.
All inherited phase48 and zero-carry predicates remain in the physical result. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFortyThreeTwoSources PhaseFortyThreeSixLaterHeads
open PhaseFortyThreeTwoLaterHeads PhaseFortyThreeTwoSevenOpening
open PhaseFortyThreeTwoUniformFiltered PhaseFortyThreeTwoLateZero
open PhaseFortyThreeTwoSameJ PhaseFortyThreeTwoTrailingSources
open PhaseFortyThreeTwoFiftyFive PhaseFortyThreeTwoSixty
open PhaseFortyThreeTwoZeroCarryHeads PhaseFortyThreeTwoPhaseFortyEightPullback
open PhaseTwelveTwoSecondNineContinuation
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseFortyThreeTwoPhaseFortySix

def phase46TenResidual (O : List Nat) : List Nat :=
  List.zipWith (·+·) (digits O 1++[4+exitCarry O 1])
    (exitCarry O.reverse 1::(digits O.reverse 1).reverse)

def phase44OneResidual (A : List Nat) : List Nat :=
  List.zipWith (·+·) (digits A 0++[8+exitCarry A 0])
    ((1+exitCarry A.reverse 0)::(digits A.reverse 0).reverse)

/-- Every argument in the physical use is an actual first cell or outlet. -/
abbrev Phase46FirstRows (p c n u t r : Nat) : Prop :=
  (p=4 ∧ c=1 ∧ n=9 ∧ u=0 ∧ t=0 ∧ r=0) ∨
  (p=1 ∧ c=1 ∧ n=3 ∧ t=4 ∧ r=0) ∨
  (p=6 ∧ c=0 ∧ n=12 ∧ t=4 ∧ r=1)

abbrev Phase44EarlierRows (h rho a r p : Nat) : Prop :=
  (h=10 ∧ rho=0 ∧ a=0 ∧ r=0 ∧ p=1) ∨
  (h=11 ∧ rho=1 ∧ a=3 ∧ r=0 ∧ p=4) ∨
  (h=16 ∧ rho=0 ∧ a=12 ∧ r=1 ∧ p=4) ∨
  (h=12 ∧ rho=1 ∧ a=5 ∧ r=0 ∧ p=6) ∨
  (h=17 ∧ rho=0 ∧ a=14 ∧ r=1 ∧ p=6)

private theorem phase46_ten_factor
    (O : List Nat) (hOr : exitCarry O.reverse 1≤1) :
    sixPhase46Residual (10::O) 1 0=6::phase46TenResidual O := by
  have hbits : exitCarry O.reverse 1=0 ∨ exitCarry O.reverse 1=1 := by omega
  have hhi := ffba_twelve_nine_nine_reverse_digits_cons 10 O 1
  rcases hbits with hh|hh
  all_goals
    unfold sixPhase46Residual phase46TenResidual
    rw [hhi]
    simp only [digits,List.reverse_cons,exit_append,exitCarry,hh,
      List.cons_append,List.zipWith_cons_cons,Nat.zero_add,Nat.add_zero,
      Nat.reduceMul,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]

private theorem phase46_first_scalar
    (p c n u t r : Nat) (hc : c≤1) (hu : u≤1)
    (hzero : (p+c)/10=0)
    (hn : n=p%10+(p+c)%10)
    (hr : r=(n+u)/10)
    (ht : t=(n+1)%10+r) (htwo : t=0 ∨ t=4) :
    Phase46FirstRows p c n u t r := by
  have hsum : p+c<10 := by omega
  have hpm : p%10=p := Nat.mod_eq_of_lt (by omega)
  have hpcm : (p+c)%10=p+c := Nat.mod_eq_of_lt hsum
  rw [hpm,hpcm] at hn
  have hn18 : n≤18 := by omega
  by_cases hn9 : n=9
  · have hru : r=u := by rw [hn9] at hr; omega
    have htr : t=r := by
      simpa only [hn9,Nat.reduceAdd,Nat.reduceMod,Nat.zero_add] using ht
    have ht0 : t=0 := by rcases htwo with hh|hh <;> omega
    exact Or.inl ⟨by omega,by omega,hn9,by omega,ht0,by omega⟩
  · by_cases hnsmall : n<10
    · have hnm : (n+1)%10=n+1 := Nat.mod_eq_of_lt (by omega)
      have hr0 : r=0 := hr.trans (Nat.div_eq_of_lt (by omega))
      have htn : t=n+1 := by rw [hnm,hr0] at ht; omega
      have ht4 : t=4 := by rcases htwo with hh|hh <;> omega
      exact Or.inr (Or.inl ⟨by omega,by omega,by omega,ht4,hr0⟩)
    · have hnm : (n+1)%10=n-9 := by omega
      have hr1 : r=1 := by omega
      have htn : t+8=n := by rw [hnm,hr1] at ht; omega
      have ht4 : t=4 := by rcases htwo with hh|hh <;> omega
      exact Or.inr (Or.inr ⟨by omega,by omega,by omega,ht4,hr1⟩)

private theorem phase44_one_factor
    (A : List Nat) (hAr : exitCarry A.reverse 0≤1) :
    twoFollowingResidual (1::A)=5::phase44OneResidual A := by
  have hbits : exitCarry A.reverse 0=0 ∨ exitCarry A.reverse 0=1 := by omega
  have hhi := ffba_twelve_nine_nine_reverse_digits_cons 1 A 0
  rcases hbits with hh|hh
  all_goals
    unfold twoFollowingResidual phase44OneResidual
    rw [hhi]
    simp only [digits,List.reverse_cons,exit_append,exitCarry,hh,
      List.cons_append,List.zipWith_cons_cons,Nat.zero_add,Nat.add_zero,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]

private theorem phase44_earlier_scalar
    (h rho a q r p : Nat) (hh : h≤18) (hrho : rho≤1) (hq : q≤1)
    (hout : (h+rho)/10=1)
    (ha : a=h%10+(h+rho)%10)
    (hr : r=(a+q)/10)
    (hp : p=a%10+1+r) (hpset : p=1 ∨ p=4 ∨ p=6) :
    Phase44EarlierRows h rho a r p := by
  have hp6 : p≤6 := by rcases hpset with hh|hh|hh <;> omega
  have hh9 : 9≤h := by omega
  have hhnot9 : h≠9 := by
    intro hh9eq
    have hrho1 : rho=1 := by omega
    have ha9 : a=9 := by
      simpa only [hh9eq,hrho1,Nat.reduceAdd,Nat.reduceMod] using ha
    have hplarge : p=10+r := by
      simpa only [ha9,Nat.reduceMod,Nat.reduceAdd] using hp
    omega
  have hh10 : 10≤h := by omega
  have hhm : h%10=h-10 := by omega
  have hhrhom : (h+rho)%10=h+rho-10 := by omega
  have halin : a+20=2*h+rho := by rw [hhm,hhrhom] at ha; omega
  have ha17 : a≤17 := by omega
  have hanot9 : a≠9 := by
    intro ha9
    have hplarge : p=10+r := by
      simpa only [ha9,Nat.reduceMod,Nat.reduceAdd] using hp
    omega
  by_cases hasmall : a<10
  · have ham : a%10=a := Nat.mod_eq_of_lt hasmall
    have hr0 : r=0 := hr.trans (Nat.div_eq_of_lt (by omega))
    have hplin : p=a+1 := by rw [ham,hr0] at hp; omega
    rcases hpset with hp1|hp4|hp6eq
    · exact Or.inl ⟨by omega,by omega,by omega,hr0,hp1⟩
    · exact Or.inr (Or.inl ⟨by omega,by omega,by omega,hr0,hp4⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inl
        ⟨by omega,by omega,by omega,hr0,hp6eq⟩)))
  · have ham : a%10=a-10 := by omega
    have hr1 : r=1 := by omega
    have hplin : p+8=a := by rw [ham,hr1] at hp; omega
    rcases hpset with hp1|hp4|hp6eq
    · exact False.elim (by omega)
    · exact Or.inr (Or.inr (Or.inl
        ⟨by omega,by omega,by omega,hr1,hp4⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr
        ⟨by omega,by omega,by omega,hr1,hp6eq⟩)))

abbrev Phase46FirstWords (W V A : List Nat) : Prop :=
  SixPhase46Sources W V A 1 0 ∧
  ∃ P O T : List Nat,
    W=5::P ∧ V=14::10::O ∧ A=12::6::T ∧
    bounded P ∧ P≠[] ∧ bounded O ∧ O≠[] ∧ bounded T ∧ T≠[] ∧
    exitCarry P 0=1 ∧ exitCarry P.reverse 1=0 ∧
    O=N152CarrySeparation.NeutralRunInverse.aligned P 0 1 ∧
    T=phase46TenResidual O ∧
    exitCarry T 0=1 ∧ exitCarry T.reverse 1=0 ∧
    O.length=P.length ∧ T.length=P.length+1 ∧
    Phase46FirstRows (P.headD 0) (exitCarry P.tail.reverse 1)
      (O.headD 0) (exitCarry O.tail.reverse 1) (T.headD 0)
      (exitCarry O.reverse 1)

/-- Peel the complete phase46 residual at the actual coefficient10.
The source and target suffixes are derived, and terminal14 remains the
responsibility of the original outer physical word. -/
theorem phase46_ten_complete
    (W V A : List Nat) (hW : bounded W) (hWne : W≠[])
    (hWf : exitCarry W 0=1) (hWhead : W.headD 0=5)
    (hWnext : exitCarry W.tail.reverse 1=0)
    (hAnext : exitCarry A.tail.tail.reverse 1=0)
    (hAheads : A.tail.tail.headD 0=0 ∨ A.tail.tail.headD 0=4)
    (h46 : SixPhase46Sources W V A 1 0) :
    Phase46FirstWords W V A := by
  have hkeep := h46
  obtain ⟨N,Z,hNword,hN,hNne,hVword,hAword,hZword,hZ,
    hZtwo,hZlen,hZf⟩ := h46
  obtain ⟨w,P,hWcons⟩ := List.exists_cons_of_ne_nil hWne
  have hw5 : w=5 := by simpa only [hWcons,List.headD_cons] using hWhead
  have hWshape : W=5::P := by simpa only [hw5] using hWcons
  have hP : bounded P := by
    intro x hx
    apply hW x
    rw [hWshape]
    exact List.mem_cons_of_mem 5 hx
  have hPf : exitCarry P 0=1 := by
    simpa only [hWshape,exitCarry,Nat.add_zero,Nat.reduceDiv] using hWf
  have hPr : exitCarry P.reverse 1=0 := by
    simpa only [hWshape,List.tail_cons] using hWnext
  have hPne : P≠[] := by
    intro hh
    have hbad : (0:Nat)=1 := by simpa only [hh,exitCarry] using hPf
    omega
  let O := N152CarrySeparation.NeutralRunInverse.aligned P 0 1
  have hNfull : N=N152CarrySeparation.NeutralRunInverse.aligned (5::P) 0 1 := by
    simpa only [hWshape] using hNword
  have hNshape : N=10::O := by
    simpa only [hPr,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,O]
      using hNfull.trans (aligned_cons 5 P 0 1)
  have hO : bounded O := by
    intro x hx
    apply hN x
    rw [hNshape]
    exact List.mem_cons_of_mem 10 hx
  have hOlen : O.length=P.length := by
    simp [O,N152CarrySeparation.NeutralRunInverse.aligned,digits_length]
  have hOne : O≠[] := by
    intro hh
    apply hPne
    apply List.length_eq_zero.mp
    simpa only [hh,List.length_nil] using hOlen.symm
  have hOr : exitCarry O.reverse 1≤1 := exit_bound O.reverse 1 (by decide)
    (fun x hx => hO x (List.mem_reverse.mp hx))
  let T := phase46TenResidual O
  have hZshape : Z=6::T :=
    hZword.trans ((congrArg (fun X : List Nat => sixPhase46Residual X 1 0)
      hNshape).trans (phase46_ten_factor O hOr))
  have hVshape : V=14::10::O := by
    simpa only [hNshape,Nat.reduceMul,Nat.reduceAdd,Nat.add_zero] using hVword
  have hAshape : A=12::6::T := by
    simpa only [hZshape,Nat.reduceMul,Nat.reduceAdd,Nat.add_zero] using hAword
  have hT : bounded T := by
    intro x hx
    apply hZ x
    rw [hZshape]
    exact List.mem_cons_of_mem 6 hx
  have hTf : exitCarry T 0=1 := by
    simpa only [hZshape,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hZf
  have hTr : exitCarry T.reverse 1=0 := by
    simpa only [hAshape,List.tail_cons] using hAnext
  have hTne : T≠[] := by
    intro hh
    have hbad : (0:Nat)=1 := by simpa only [hh,exitCarry] using hTf
    omega
  have hTlen : T.length=P.length+1 := by
    have hh := hZlen
    simp only [hZshape,hWshape,List.length_cons] at hh
    omega
  obtain ⟨p,B,hPcons⟩ := List.exists_cons_of_ne_nil hPne
  obtain ⟨n,C,hOcons⟩ := List.exists_cons_of_ne_nil hOne
  obtain ⟨t,D,hTcons⟩ := List.exists_cons_of_ne_nil hTne
  have hB : bounded B := by
    intro x hx
    apply hP x
    rw [hPcons]
    exact List.mem_cons_of_mem p hx
  have hC : bounded C := by
    intro x hx
    apply hO x
    rw [hOcons]
    exact List.mem_cons_of_mem n hx
  have hc : exitCarry B.reverse 1≤1 := exit_bound B.reverse 1 (by decide)
    (fun x hx => hB x (List.mem_reverse.mp hx))
  have hu : exitCarry C.reverse 1≤1 := exit_bound C.reverse 1 (by decide)
    (fun x hx => hC x (List.mem_reverse.mp hx))
  have hzero : (p+exitCarry B.reverse 1)/10=0 := by
    have hh := hPr
    rw [hPcons] at hh
    simpa only [List.reverse_cons,exit_append,exitCarry] using hh
  have hOword : O=N152CarrySeparation.NeutralRunInverse.aligned P 0 1 := rfl
  have hn : n=p%10+(p+exitCarry B.reverse 1)%10 := by
    have hcons : n::C=N152CarrySeparation.NeutralRunInverse.aligned (p::B) 0 1 :=
      hOcons.symm.trans (hOword.trans
        (congrArg (fun X : List Nat =>
          N152CarrySeparation.NeutralRunInverse.aligned X 0 1) hPcons))
    have hh := congrArg (fun X : List Nat => X.headD 0) hcons
    simpa only [aligned_cons,List.headD_cons,Nat.add_zero] using hh
  have hr : exitCarry O.reverse 1=(n+exitCarry C.reverse 1)/10 := by
    rw [hOcons]
    simp only [List.reverse_cons,exit_append,exitCarry]
  have hTword : T=phase46TenResidual O := rfl
  have ht : t=(n+1)%10+exitCarry O.reverse 1 := by
    rw [hr]
    have hcons : t::D=phase46TenResidual (n::C) :=
      hTcons.symm.trans (hTword.trans (congrArg phase46TenResidual hOcons))
    have hh := congrArg (fun X : List Nat => X.headD 0) hcons
    simpa only [phase46TenResidual,digits,List.cons_append,List.zipWith_cons_cons,
      List.headD_cons,List.reverse_cons,exit_append,exitCarry] using hh
  have htwo : t=0 ∨ t=4 := by
    simpa only [hAshape,hTcons,List.tail_cons,List.headD_cons] using hAheads
  have hrows := phase46_first_scalar p (exitCarry B.reverse 1)
    n (exitCarry C.reverse 1) t (exitCarry O.reverse 1)
    hc hu hzero hn hr ht htwo
  have hrowsActual : Phase46FirstRows (P.headD 0) (exitCarry P.tail.reverse 1)
      (O.headD 0) (exitCarry O.tail.reverse 1) (T.headD 0)
      (exitCarry O.reverse 1) := by
    simpa only [hPcons,hOcons,hTcons,List.headD_cons,List.tail_cons] using hrows
  exact ⟨hkeep,P,O,T,hWshape,hVshape,hAshape,hP,hPne,hO,hOne,hT,hTne,
    hPf,hPr,hOword,hTword,hTf,hTr,hOlen,hTlen,hrowsActual⟩

abbrev Phase44EarlierWords (L U W P : List Nat) : Prop :=
  TwoFollowingSources (2::L) U ∧
  ∃ H A : List Nat,
    L=0::H ∧ bounded H ∧ H≠[] ∧ exitCarry H.reverse 0=1 ∧
    A=N152CarrySeparation.NeutralRunInverse.aligned H 0 0 ∧
    bounded A ∧ A≠[] ∧
    N152CarrySeparation.NeutralRunInverse.aligned (2::L) 0 0=4::1::A ∧
    U=7::W ∧ W=5::P ∧ bounded P ∧ P≠[] ∧
    phase44OneResidual A=P++[16] ∧ A.length=P.length ∧
    Phase44EarlierRows (H.headD 0) (exitCarry H.tail.reverse 0)
      (A.headD 0) (exitCarry A.reverse 0) (P.headD 0)

/-- Pull the SAME P-head alternatives through the full phase44 terminal16
residual. The earlier source suffix is identified from the given K word. -/
theorem phase44_zero_complete
    (L U W P : List Nat)
    (hFollowing : TwoFollowingSources (2::L) U)
    (hUword : U=7::W) (hWword : W=5::P)
    (hLhead : L.headD 0=0) (hLnext : exitCarry L.tail.reverse 0=1)
    (hPheads : P.headD 0=1 ∨ P.headD 0=4 ∨ P.headD 0=6) :
    Phase44EarlierWords L U W P := by
  have hkeep := hFollowing
  obtain ⟨L0,M,W0,hKword,hL0,hL0ne,hL0f,hL0r,hMword,hM,hMne,
    hAligned,hUword0,hW0,hW0ne,hW0f,hW0r,hres44,hMW,hLW⟩ := hFollowing
  have hLsame : L=L0 := (List.cons.inj hKword).2
  have hWsame : W0=W := (List.cons.inj (hUword0.symm.trans hUword)).2
  have hL : bounded L := by simpa only [hLsame] using hL0
  have hLne : L≠[] := by simpa only [hLsame] using hL0ne
  have hMactual : M=N152CarrySeparation.NeutralRunInverse.aligned L 0 0 := by
    simpa only [hLsame] using hMword
  obtain ⟨l,H,hLcons⟩ := List.exists_cons_of_ne_nil hLne
  have hl0 : l=0 := by simpa only [hLcons,List.headD_cons] using hLhead
  have hLshape : L=0::H := by simpa only [hl0] using hLcons
  have hH : bounded H := by
    intro x hx
    apply hL x
    rw [hLshape]
    exact List.mem_cons_of_mem 0 hx
  have hHr : exitCarry H.reverse 0=1 := by
    simpa only [hLshape,List.tail_cons] using hLnext
  have hHne : H≠[] := by
    intro hh
    have hbad : (0:Nat)=1 := by
      simpa only [hh,List.reverse_nil,exitCarry] using hHr
    omega
  let A := N152CarrySeparation.NeutralRunInverse.aligned H 0 0
  have hMfull : M=N152CarrySeparation.NeutralRunInverse.aligned (0::H) 0 0 := by
    simpa only [hLshape] using hMactual
  have hMshape : M=1::A := by
    simpa only [hHr,Nat.add_zero,Nat.zero_add,Nat.reduceAdd,Nat.reduceMod,
      Nat.reduceDiv,A] using hMfull.trans (aligned_cons 0 H 0 0)
  have hA : bounded A := by
    intro x hx
    apply hM x
    rw [hMshape]
    exact List.mem_cons_of_mem 1 hx
  have hAlenH : A.length=H.length := by
    simp [A,N152CarrySeparation.NeutralRunInverse.aligned,digits_length]
  have hAne : A≠[] := by
    intro hh
    apply hHne
    apply List.length_eq_zero.mp
    simpa only [hh,List.length_nil] using hAlenH.symm
  have hAr : exitCarry A.reverse 0≤1 := exit_bound A.reverse 0 (by decide)
    (fun x hx => hA x (List.mem_reverse.mp hx))
  have hFullAligned :
      N152CarrySeparation.NeutralRunInverse.aligned (2::L) 0 0=4::1::A := by
    simpa only [hMshape] using hAligned
  have hP : bounded P := by
    intro x hx
    apply hW0 x
    rw [hWsame,hWword]
    exact List.mem_cons_of_mem 5 hx
  have hPne : P≠[] := by
    intro hh
    rw [hh] at hPheads
    change (0:Nat)=1 ∨ 0=4 ∨ 0=6 at hPheads
    rcases hPheads with hh|hh|hh <;> omega
  have hres0 : twoFollowingResidual (1::A)=(5::P)++[16] := by
    simpa only [hMshape,hWsame,hWword] using hres44
  have hres : phase44OneResidual A=P++[16] := by
    have hh := congrArg List.tail ((phase44_one_factor A hAr).symm.trans hres0)
    simpa only [List.cons_append,List.tail_cons] using hh
  have hAlen : A.length=P.length := by
    have hh := congrArg List.length hres
    simp [phase44OneResidual,digits_length] at hh
    omega
  obtain ⟨h,B,hHcons⟩ := List.exists_cons_of_ne_nil hHne
  obtain ⟨a,C,hAcons⟩ := List.exists_cons_of_ne_nil hAne
  obtain ⟨p,D,hPcons⟩ := List.exists_cons_of_ne_nil hPne
  have hB : bounded B := by
    intro x hx
    apply hH x
    rw [hHcons]
    exact List.mem_cons_of_mem h hx
  have hC : bounded C := by
    intro x hx
    apply hA x
    rw [hAcons]
    exact List.mem_cons_of_mem a hx
  have hhbound : h≤18 := hH h (by rw [hHcons]; simp)
  have hrho : exitCarry B.reverse 0≤1 := exit_bound B.reverse 0 (by decide)
    (fun x hx => hB x (List.mem_reverse.mp hx))
  have hq : exitCarry C.reverse 0≤1 := exit_bound C.reverse 0 (by decide)
    (fun x hx => hC x (List.mem_reverse.mp hx))
  have hout : (h+exitCarry B.reverse 0)/10=1 := by
    have hh := hHr
    rw [hHcons] at hh
    simpa only [List.reverse_cons,exit_append,exitCarry] using hh
  have hAword : A=N152CarrySeparation.NeutralRunInverse.aligned H 0 0 := rfl
  have ha : a=h%10+(h+exitCarry B.reverse 0)%10 := by
    have hcons : a::C=N152CarrySeparation.NeutralRunInverse.aligned (h::B) 0 0 :=
      hAcons.symm.trans (hAword.trans
        (congrArg (fun X : List Nat =>
          N152CarrySeparation.NeutralRunInverse.aligned X 0 0) hHcons))
    have hh := congrArg (fun X : List Nat => X.headD 0) hcons
    simpa only [aligned_cons,List.headD_cons,Nat.add_zero] using hh
  have hr : exitCarry A.reverse 0=(a+exitCarry C.reverse 0)/10 := by
    rw [hAcons]
    simp only [List.reverse_cons,exit_append,exitCarry]
  have hp : p=a%10+1+exitCarry A.reverse 0 := by
    rw [hr]
    have hh := congrArg (fun X : List Nat => X.headD 0) hres
    rw [hAcons,hPcons] at hh
    simpa only [phase44OneResidual,digits,List.cons_append,List.zipWith_cons_cons,
      List.headD_cons,List.reverse_cons,exit_append,exitCarry,Nat.add_zero,
      Nat.add_assoc] using hh.symm
  have hpset : p=1 ∨ p=4 ∨ p=6 := by
    simpa only [hPcons,List.headD_cons] using hPheads
  have hrows := phase44_earlier_scalar h (exitCarry B.reverse 0)
    a (exitCarry C.reverse 0) (exitCarry A.reverse 0) p
    hhbound hrho hq hout ha hr hp hpset
  have hrowsActual : Phase44EarlierRows (H.headD 0) (exitCarry H.tail.reverse 0)
      (A.headD 0) (exitCarry A.reverse 0) (P.headD 0) := by
    simpa only [hHcons,hAcons,hPcons,List.headD_cons,List.tail_cons] using hrows
  exact ⟨hkeep,H,A,hLshape,hH,hHne,hHr,hAword,hA,hAne,hFullAligned,
    hUword,hWword,hP,hPne,hres,hAlen,hrowsActual⟩

/-- The literal physical words, complete residuals and actual ports share
the same P. The outer Q46 terminal14 is retained explicitly. -/
abbrev TwoPhase46EarlierTrace (Q : Nat → List Nat) : Prop :=
  ∃ H A P O T : List Nat,
    Q 43=6::2::0::H ∧ Q 44=12::4::1::A ∧ Q 45=8::7::5::P ∧
    Q 46=(14::10::O)++[14] ∧ Q 47=12::6::T ∧
    bounded H ∧ H≠[] ∧ bounded A ∧ A≠[] ∧
    bounded P ∧ P≠[] ∧ bounded O ∧ O≠[] ∧ bounded T ∧ T≠[] ∧
    exitCarry H.reverse 0=1 ∧
    exitCarry P 0=1 ∧ exitCarry P.reverse 1=0 ∧
    exitCarry T 0=1 ∧ exitCarry T.reverse 1=0 ∧
    A=N152CarrySeparation.NeutralRunInverse.aligned H 0 0 ∧
    phase44OneResidual A=P++[16] ∧
    O=N152CarrySeparation.NeutralRunInverse.aligned P 0 1 ∧
    T=phase46TenResidual O ∧
    A.length=P.length ∧ O.length=P.length ∧ T.length=P.length+1 ∧
    Phase44EarlierRows (H.headD 0) (exitCarry H.tail.reverse 0)
      (A.headD 0) (exitCarry A.reverse 0) (P.headD 0) ∧
    Phase46FirstRows (P.headD 0) (exitCarry P.tail.reverse 1)
      (O.headD 0) (exitCarry O.tail.reverse 1) (T.headD 0)
      (exitCarry O.reverse 1) ∧
    ((T.headD 0=0 ∧ exitCarry T.tail.reverse 1=0) ∨
      (T.headD 0=4 ∧ exitCarry T.tail.reverse 1=1))

/-- Both complete input traces are retained. The earlier L and the two
phase44/46 suffix suppliers are identified through the SAME actual Q words. -/
theorem two_phase46_same_sources
    (Q : Nat → List Nat) (hlate : TwoLateZeroTrace Q)
    (h48 : TwoPhase48ThirdTrace Q) :
    TwoLateZeroTrace Q ∧ TwoPhase48ThirdTrace Q ∧ TwoPhase46EarlierTrace Q := by
  have hLateKeep := hlate
  have h48Keep := h48
  have hlater : TwoLaterCompleteTrace Q := hlate.1.1.2.1
  have hactual : TwoLaterActualTrace Q := hlater.2.2.2.2.2.2.1
  have hearly : TwoActualTrace Q := hlater.2.2.2.2.2.1
  obtain ⟨L,U,W,V,h43,hFollowing,hUword,h45,hW,hWne,hWf,hWr,
    hVword,hV,hQ46,hQ47,h46,h48old,hrowsLater⟩ := hactual
  obtain ⟨h43zero,h43following,h45third,h45following,h47second,h47following,
    h48second,h48following,h49second,h49following,h41third,h41following,
    h42third,h42following⟩ := hlate.2.2
  have hWhead : W.headD 0=5 := by
    simpa only [h45,hUword,List.tail_cons] using h45third
  have hWnext : exitCarry W.tail.reverse 1=0 := by
    simpa only [h45,hUword,List.tail_cons] using h45following
  have hAheads : (Q 47).tail.tail.headD 0=0 ∨
      (Q 47).tail.tail.headD 0=4 := by
    rcases h48.1.1.2 with hh|hh
    · exact Or.inl hh.1
    · exact Or.inr hh.1
  have h46new := phase46_ten_complete W V (Q 47)
    hW hWne hWf hWhead hWnext h47following hAheads h46
  obtain ⟨h46Saved,P,O,T,hWshape,hVshape,h47shape,hP,hPne,hO,hOne,hT,hTne,
    hPf,hPr,hOword,hTword,hTf,hTr,hOlen,hTlen,h46rows⟩ := h46new
  have hPheads : P.headD 0=1 ∨ P.headD 0=4 ∨ P.headD 0=6 := by
    rcases h46rows with hh|hh|hh
    · exact Or.inr (Or.inl hh.1)
    · exact Or.inl hh.1
    · exact Or.inr (Or.inr hh.1)
  have hLhead : L.headD 0=0 := by
    simpa only [h43,List.tail_cons] using h43zero
  have hLnext : exitCarry L.tail.reverse 0=1 := by
    simpa only [h43,List.tail_cons] using h43following
  have h44new := phase44_zero_complete L U W P
    hFollowing hUword hWshape hLhead hLnext hPheads
  obtain ⟨hFollowingSaved,H,A,hLshape,hH,hHne,hHr,hAword,hA,hAne,
    hFullAligned,hUwordSaved,hWwordSaved,hPold,hPoldne,hres44,hAlen,h44rows⟩ := h44new
  obtain ⟨A0,B0,C0,N0,L0,U0,h39old,h40old,h41old,h42old,h43old,
    hA0,hB0,hC0,hN0,hL0,hAr0,hCr0,hCf0,hBword0,hNword0,
    hmap40,hmap42,hEarly,h44old,h45old,h46old,h47old,hFollowingOld⟩ := hearly
  have hLsame : L0=L := by
    have hh := congrArg (fun X : List Nat => X.tail.tail) (h43old.symm.trans h43)
    simpa only [List.tail_cons] using hh
  have h44actual :
      Q 44=12::N152CarrySeparation.NeutralRunInverse.aligned (2::L) 0 0 := by
    simpa only [hLsame] using h44old
  have h44shape : Q 44=12::4::1::A :=
    h44actual.trans (congrArg (fun X : List Nat => 12::X) hFullAligned)
  have h43shape : Q 43=6::2::0::H := by
    simpa only [hLshape] using h43
  have h45shape : Q 45=8::7::5::P := by
    simpa only [hUword,hWshape] using h45
  have h46shape : Q 46=(14::10::O)++[14] := by
    simpa only [hVshape] using hQ46
  have hTports : (T.headD 0=0 ∧ exitCarry T.tail.reverse 1=0) ∨
      (T.headD 0=4 ∧ exitCarry T.tail.reverse 1=1) := by
    rcases h48.1.1.2 with hh|hh
    · left
      exact ⟨by simpa only [h47shape,List.tail_cons] using hh.1,
        by simpa only [h47shape,List.tail_cons] using hh.2.1⟩
    · right
      exact ⟨by simpa only [h47shape,List.tail_cons] using hh.1,
        by simpa only [h47shape,List.tail_cons] using hh.2.1⟩
  exact ⟨hLateKeep,h48Keep,H,A,P,O,T,
    h43shape,h44shape,h45shape,h46shape,h47shape,
    hH,hHne,hA,hAne,hP,hPne,hO,hOne,hT,hTne,hHr,hPf,hPr,hTf,hTr,
    hAword,hres44,hOword,hTword,hAlen,hOlen,hTlen,h44rows,h46rows,hTports⟩

/-- Retain all nine phase48-producer predicates and append the actual
phase46/44 pullback. No extra physical hypothesis is introduced. -/
theorem returning_phase43_two_phase46_pullback
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk2 : (Q 43).tail.headD 0=2) :
    TwoSameJTrace Q ∧ TwoTrailingTrace Q ∧
      FiftyFourFiftyFiveTrace Q ∧ TwoFiftyFiveWords Q ∧
      FiftySixSixtyTrace Q ∧ FiftySixSixtyHeadRows Q ∧ TwoSixtyWords Q ∧
      TwoZeroCarryHeadsTrace Q ∧ TwoPhase48ThirdTrace Q ∧ TwoPhase46EarlierTrace Q := by
  have hprior := returning_phase43_two_phase48_pullback Q h hsix hp hk2
  have hnew := two_phase46_same_sources Q hprior.1.1 hprior.2.2.2.2.2.2.2.2
  exact ⟨hprior.1,hprior.2.1,hprior.2.2.1,hprior.2.2.2.1,hprior.2.2.2.2.1,
    hprior.2.2.2.2.2.1,hprior.2.2.2.2.2.2.1,hprior.2.2.2.2.2.2.2.1,
    hprior.2.2.2.2.2.2.2.2,hnew.2.2⟩

/-- Preserve the complete original terminal2/second9 trace and all ten
previous predicates before the same earlier-cell restriction. -/
theorem returning_phase12_two_second9_two_phase46_pullback
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hk2 : (Q 43).tail.headD 0=2) :
    SecondNineContinuationTrace Q ∧ TwoSameJTrace Q ∧ TwoTrailingTrace Q ∧
      FiftyFourFiftyFiveTrace Q ∧ TwoFiftyFiveWords Q ∧
      FiftySixSixtyTrace Q ∧ FiftySixSixtyHeadRows Q ∧ TwoSixtyWords Q ∧
      TwoZeroCarryHeadsTrace Q ∧ TwoPhase48ThirdTrace Q ∧ TwoPhase46EarlierTrace Q := by
  have hprior := returning_phase12_two_second9_two_phase48_pullback Q h P hrow12 h9 hk2
  have hnew := two_phase46_same_sources Q hprior.2.1.1 hprior.2.2.2.2.2.2.2.2.2
  exact ⟨hprior.1,hprior.2.1,hprior.2.2.1,hprior.2.2.2.1,hprior.2.2.2.2.1,
    hprior.2.2.2.2.2.1,hprior.2.2.2.2.2.2.1,hprior.2.2.2.2.2.2.2.1,
    hprior.2.2.2.2.2.2.2.2.1,hprior.2.2.2.2.2.2.2.2.2,hnew.2.2⟩

#print axioms phase46_ten_complete
#print axioms phase44_zero_complete
#print axioms two_phase46_same_sources
#print axioms returning_phase43_two_phase46_pullback
#print axioms returning_phase12_two_second9_two_phase46_pullback
end PhaseFortyThreeTwoPhaseFortySix
end UniformCapLeftTailDynamics
