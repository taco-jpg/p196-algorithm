import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseThirtyNineFiveSixSources
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortySevenFollowingPorts

/-! The actual phase43 second2 row retains its same phase40/42 predecessors
and complete phase44/46 words. All suffix ports belong to these complete words. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFortyHeadExclusion PhaseFortyOneFortyFiveComplete
open PhaseThirtyThreeTwelveFortyFiveHeads PhaseThirtyThreeTwelveCoupledTrace
open PhaseFortyThreeSixSources PhaseThirtyNineSecondSources
open PhaseThirtyNineFiveSixSources PhaseFortySevenFollowingPorts
open PhaseFiftyHeadExclusion PhaseFortySixFiftyComplete
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseFortyThreeTwoSources

def phase40AfterEleven (B : List Nat) : List Nat :=
  List.zipWith (·+·) (digits B 1++[4+exitCarry B 1])
    ((1+exitCarry B.reverse 1)::(digits B.reverse 1).reverse)

def phase42AfterTen (N : List Nat) : List Nat :=
  List.zipWith (·+·) (digits N 1++[2+exitCarry N 1])
    (exitCarry N.reverse 0::(digits N.reverse 0).reverse)

def twoFollowingResidual (M : List Nat) : List Nat :=
  List.zipWith (·+·) (digits M 0++[8+exitCarry M 0])
    ((4+exitCarry M.reverse 0)::(digits M.reverse 0).reverse)

private theorem phase40_two_eleven_factor
    (B : List Nat) (hBr : exitCarry B.reverse 1≤1) :
    phase40Prefix (2::11::B)=10::4::phase40AfterEleven B := by
  have hc : exitCarry B.reverse 1=0 ∨ exitCarry B.reverse 1=1 := by omega
  rcases hc with hc | hc
  all_goals
    have htwo := ffba_twelve_nine_nine_reverse_digits_cons 2 (11::B) 1
    have heleven := ffba_twelve_nine_nine_reverse_digits_cons 11 B 1
    unfold phase40Prefix phase40AfterEleven
    rw [htwo,heleven]
    simp only [digits,List.reverse_cons,exit_append,exitCarry,hc,
      List.cons_append,List.zipWith_cons_cons,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]

private theorem phase42_one_ten_factor
    (N : List Nat) (hNr : exitCarry N.reverse 0≤1) :
    phase42Prefix (1::10::N)=6::2::phase42AfterTen N := by
  have hc : exitCarry N.reverse 0=0 ∨ exitCarry N.reverse 0=1 := by omega
  rcases hc with hc | hc
  all_goals
    have hone := ffba_twelve_nine_nine_reverse_digits_cons 1 (10::N) 0
    have hten := ffba_twelve_nine_nine_reverse_digits_cons 10 N 0
    unfold phase42Prefix phase42AfterTen
    rw [hone,hten]
    simp only [digits,List.reverse_cons,exit_append,exitCarry,hc,
      List.cons_append,List.zipWith_cons_cons,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.zero_add]

private theorem phase40_eleven_complete
    (B C : List Nat) (hB : bounded B)
    (hmap : phase40Prefix (2::11::B)=(10::4::C)++[10]) :
    phase40AfterEleven B=C++[10] ∧
      B≠[] ∧ C≠[] ∧ B.length=C.length ∧ C.headD 0≤11 := by
  have hBr : exitCarry B.reverse 1≤1 := exit_bound B.reverse 1 (by decide)
    (fun a ha => hB a (List.mem_reverse.mp ha))
  have hfactor := phase40_two_eleven_factor B hBr
  have hres := congrArg (fun A : List Nat => A.tail.tail) (hfactor.symm.trans hmap)
  change phase40AfterEleven B=C++[10] at hres
  have hlen : B.length=C.length := by
    have hh := congrArg List.length hres
    simp [phase40AfterEleven,digits_length] at hh
    omega
  have hBne : B≠[] := by
    intro hb
    have hc0 : C.length=0 := by
      simpa only [hb,List.length_nil] using hlen.symm
    have hc : C=[] := List.length_eq_zero_iff.mp hc0
    have hh := congrArg (fun A : List Nat => A.headD 0) hres
    have hbad : (7:Nat)=10 := by
      simpa [hb,hc,phase40AfterEleven,digits,exitCarry] using hh
    omega
  have hCne : C≠[] := by
    intro hc
    apply hBne
    apply List.length_eq_zero_iff.mp
    simpa only [hc,List.length_nil] using hlen
  have hupper : C.headD 0≤11 := by
    cases C with
    | nil => decide
    | cons c R =>
      have hh := congrArg (fun A : List Nat => A.headD 0) hres
      cases B with
      | nil => exact False.elim (hBne rfl)
      | cons b T =>
        have he : (b+1)%10+1+exitCarry (b::T).reverse 1=c := by
          simpa only [phase40AfterEleven,digits,List.cons_append,
            List.zipWith_cons_cons,List.headD_cons,Nat.add_assoc] using hh
        have hm : (b+1)%10≤9 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
        change c≤11
        omega
  exact ⟨hres,hBne,hCne,hlen,hupper⟩

abbrev EarlyTwoRows (a d n r l : Nat) : Prop :=
  (a=9 ∧ d=1 ∧ n=9 ∧ r=0 ∧ l=0) ∨
  (a=9 ∧ d=1 ∧ n=9 ∧ r=1 ∧ l=1) ∨
  (a=10 ∧ d=0 ∧ n=0 ∧ r=0 ∧ l=1) ∨
  (a=10 ∧ d=1 ∧ n=1 ∧ r=0 ∧ l=2) ∨
  (a=11 ∧ d=0 ∧ n=2 ∧ r=0 ∧ l=3) ∨
  (a=11 ∧ d=1 ∧ n=3 ∧ r=0 ∧ l=4)

private theorem early_two_scalar
    (a d n q r l : Nat)
    (ha : a≤11) (hd : d≤1) (hout : (a+d)/10=1)
    (hn : n=a%10+(a+d)%10) (hq : q≤1)
    (hr : r=(n+q)/10) (hl : l=(n+1)%10+r) :
    9≤a ∧ l≤4 ∧ EarlyTwoRows a d n r l := by
  have ha9 : 9≤a := by omega
  by_cases haeq : a=9
  · have hd1 : d=1 := by omega
    have hn9 : n=9 := by
      simpa only [haeq,hd1,Nat.reduceAdd,Nat.reduceMod] using hn
    have hrbit : r=0 ∨ r=1 := by omega
    have hlr : l=r := by
      simpa only [hn9,Nat.reduceAdd,Nat.reduceMod,Nat.zero_add] using hl
    rcases hrbit with hr0 | hr1
    · exact ⟨ha9,by omega,Or.inl ⟨haeq,hd1,hn9,hr0,by omega⟩⟩
    · exact ⟨ha9,by omega,Or.inr (Or.inl ⟨haeq,hd1,hn9,hr1,by omega⟩)⟩
  · have ha10 : 10≤a := by omega
    have ham : a%10=a-10 := by omega
    have hadm : (a+d)%10=a+d-10 := by omega
    have hn20 : n+20=2*a+d := by omega
    have hn3 : n≤3 := by omega
    have hr0 : r=0 := hr.trans (Nat.div_eq_of_lt (by omega))
    have hnmod : (n+1)%10=n+1 := Nat.mod_eq_of_lt (by omega)
    have hln : l=n+1 := by omega
    have haCases : a=10 ∨ a=11 := by omega
    have hdCases : d=0 ∨ d=1 := by omega
    rcases haCases with haTen | haEleven <;> rcases hdCases with hd0 | hd1
    · exact ⟨ha9,by omega,Or.inr (Or.inr (Or.inl
        ⟨haTen,hd0,by omega,hr0,by omega⟩))⟩
    · exact ⟨ha9,by omega,Or.inr (Or.inr (Or.inr (Or.inl
        ⟨haTen,hd1,by omega,hr0,by omega⟩)))⟩
    · exact ⟨ha9,by omega,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨haEleven,hd0,by omega,hr0,by omega⟩))))⟩
    · exact ⟨ha9,by omega,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨haEleven,hd1,by omega,hr0,by omega⟩))))⟩

abbrev EarlyTwoSources (B C N L : List Nat) : Prop :=
  phase40AfterEleven B=C++[10] ∧
    phase42AfterTen N=L++[4] ∧
    B≠[] ∧ C≠[] ∧ N≠[] ∧ L≠[] ∧
    B.length=C.length ∧ N.length=L.length ∧
    9≤C.headD 0 ∧ C.headD 0≤11 ∧ L.headD 0≤4 ∧
    exitCarry L.reverse 0=0 ∧
    ∃ a P n D,
      C=a::P ∧ N=n::D ∧ bounded P ∧ bounded D ∧
      (a+exitCarry P.reverse 1)/10=1 ∧
      n=a%10+(a+exitCarry P.reverse 1)%10 ∧
      D=N152CarrySeparation.NeutralRunInverse.aligned P (a/10) 1 ∧
      exitCarry N.reverse 0=(n+exitCarry D.reverse 0)/10 ∧
      EarlyTwoRows a (exitCarry P.reverse 1) n (exitCarry N.reverse 0)
        (L.headD 0)

/-- The two complete terminal equations use the SAME B/C/N/L.
The neutral source9 retains the literal remaining inlet a/10. -/
theorem phase40_phase42_two_tail_complete
    (B C N L : List Nat) (hB : bounded B) (hC : bounded C)
    (hN : bounded N) (hL : bounded L)
    (hCr : exitCarry C.reverse 1=1)
    (hNword : N=N152CarrySeparation.NeutralRunInverse.aligned C 0 1)
    (hmap40 : phase40Prefix (2::11::B)=(10::4::C)++[10])
    (hmap42 : phase42Prefix (1::10::N)=(6::2::L)++[4]) :
    EarlyTwoSources B C N L := by
  obtain ⟨hres40,hBne,hCne,hlenBC,hC11⟩ :=
    phase40_eleven_complete B C hB hmap40
  have hNr : exitCarry N.reverse 0≤1 := exit_bound N.reverse 0 (by decide)
    (fun a ha => hN a (List.mem_reverse.mp ha))
  have hfactor := phase42_one_ten_factor N hNr
  have hres42 := congrArg (fun A : List Nat => A.tail.tail) (hfactor.symm.trans hmap42)
  change phase42AfterTen N=L++[4] at hres42
  have hlenNL : N.length=L.length := by
    have hh := congrArg List.length hres42
    simp [phase42AfterTen,digits_length] at hh
    omega
  cases C with
  | nil => exact False.elim (hCne rfl)
  | cons a P =>
    have hP : bounded P := by
      intro x hx
      exact hC x (List.mem_cons_of_mem a hx)
    let d := exitCarry P.reverse 1
    have hd : d≤1 := exit_bound P.reverse 1 (by decide)
      (fun x hx => hP x (List.mem_reverse.mp hx))
    have hout : (a+d)/10=1 := by
      simpa only [d,List.reverse_cons,exit_append,exitCarry] using hCr
    let n := a%10+(a+d)%10
    let D := N152CarrySeparation.NeutralRunInverse.aligned P (a/10) 1
    have hNshape : N=n::D := hNword.trans (by
      simpa only [n,D,d,Nat.add_zero] using aligned_cons a P 0 1)
    have hD : bounded D := by
      intro x hx
      apply hN x
      rw [hNshape]
      exact List.mem_cons_of_mem n hx
    have hNne : N≠[] := by
      intro hn
      have hbad : n::D=[] := hNshape.symm.trans hn
      cases hbad
    have hLne : L≠[] := by
      intro hl
      have hh := hlenNL
      rw [hNshape,hl] at hh
      simp only [List.length_cons,List.length_nil] at hh
      omega
    let q := exitCarry D.reverse 0
    let r := exitCarry N.reverse 0
    have hq : q≤1 := exit_bound D.reverse 0 (by decide)
      (fun x hx => hD x (List.mem_reverse.mp hx))
    have hr : r=(n+q)/10 := by
      simp only [r,q,hNshape,List.reverse_cons,exit_append,exitCarry]
    have hhead : (L++[4]).headD 0=L.headD 0 := by
      cases L with
      | nil => exact False.elim (hLne rfl)
      | cons l T => rfl
    have hl : L.headD 0=(n+1)%10+r := by
      have hh := congrArg (fun A : List Nat => A.headD 0) hres42
      simpa only [phase42AfterTen,hNshape,digits,List.cons_append,
        List.zipWith_cons_cons,List.headD_cons,hhead,r] using hh.symm
    have hs := early_two_scalar a d n q r (L.headD 0)
      hC11 hd hout rfl hq hr hl
    have hport : exitCarry L.reverse 0=0 := by
      cases L with
      | nil => exact False.elim (hLne rfl)
      | cons l T =>
        have hT : bounded T := by
          intro x hx
          exact hL x (List.mem_cons_of_mem l hx)
        have ht : exitCarry T.reverse 0≤1 := exit_bound T.reverse 0 (by decide)
          (fun x hx => hT x (List.mem_reverse.mp hx))
        have hl4 : l≤4 := hs.2.1
        have hquot : (l+exitCarry T.reverse 0)/10=0 :=
          Nat.div_eq_of_lt (by omega)
        simpa only [List.reverse_cons,exit_append,exitCarry] using hquot
    exact ⟨hres40,hres42,hBne,hCne,hNne,hLne,hlenBC,hlenNL,
      hs.1,hC11,hs.2.1,hport,a,P,n,D,rfl,hNshape,hP,hD,
      hout,rfl,rfl,hr,hs.2.2⟩

private theorem phase44_two_factor
    (M : List Nat) (hMr : exitCarry M.reverse 0≤1) :
    phase44AfterTwelve (4::M)=7::twoFollowingResidual M := by
  have hrbit : exitCarry M.reverse 0=0 ∨ exitCarry M.reverse 0=1 := by omega
  have hhi := ffba_twelve_nine_nine_reverse_digits_cons 4 M 0
  rcases hrbit with hr | hr
  all_goals
    unfold phase44AfterTwelve twoFollowingResidual
    rw [hhi]
    simp only [digits,List.reverse_cons,exit_append,exitCarry,hr,
      List.cons_append,List.zipWith_cons_cons,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]

abbrev TwoFollowingSources (K U : List Nat) : Prop :=
  ∃ L M W,
    K=2::L ∧ bounded L ∧ L≠[] ∧
    exitCarry L 0=0 ∧ exitCarry L.reverse 0=0 ∧
    M=N152CarrySeparation.NeutralRunInverse.aligned L 0 0 ∧ bounded M ∧ M≠[] ∧
    N152CarrySeparation.NeutralRunInverse.aligned K 0 0=4::M ∧
    U=7::W ∧ bounded W ∧ W≠[] ∧
    exitCarry W 0=1 ∧ exitCarry W.reverse 1=0 ∧
    twoFollowingResidual M=W++[16] ∧ M.length=W.length ∧ L.length=W.length

/-- The phase44 residual starts at the actual low inlet0 after source4.
The same U7 word supplies the actual following reverse1 outlet0. -/
theorem phase44_two_tail_complete
    (K U : List Nat) (hk : K.headD 0=2)
    (hKf : exitCarry K 0=0) (hKtailr : exitCarry K.tail.reverse 0=0)
    (hU : bounded U) (hUne : U≠[])
    (hUf : exitCarry U 0=1)
    (hU7 : U.headD 0=7 → exitCarry U.tail.reverse 1=0)
    (hAligned : bounded (N152CarrySeparation.NeutralRunInverse.aligned K 0 0))
    (hsource : SixTailSources K U) :
    SixTailSources K U ∧ TwoFollowingSources K U := by
  have hkeep := hsource
  obtain ⟨k,L,hKword,hL,hk7,hc,hc3,hc4,halign,hfirst,hmap⟩ := hsource
  have hk2 : k=2 := by
    simpa only [hKword,List.headD_cons] using hk
  let M := N152CarrySeparation.NeutralRunInverse.aligned L 0 0
  have hK2 : K=2::L := by simpa only [hk2] using hKword
  have hLf : exitCarry L 0=0 := by
    simpa only [hK2,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hKf
  have hLr : exitCarry L.reverse 0=0 := by
    simpa only [hK2,List.tail_cons] using hKtailr
  have hMword : N152CarrySeparation.NeutralRunInverse.aligned K 0 0=4::M := by
    simpa only [hk2,hLr,Nat.reduceMul,Nat.add_zero,M] using halign
  have hM : bounded M := by
    intro x hx
    apply hAligned x
    rw [hMword]
    exact List.mem_cons_of_mem 4 hx
  have hMr : exitCarry M.reverse 0≤1 := exit_bound M.reverse 0 (by decide)
    (fun x hx => hM x (List.mem_reverse.mp hx))
  have hfull : phase44AfterTwelve (4::M)=U++[16] := by
    simpa only [hMword] using hmap
  have hfactor := phase44_two_factor M hMr
  have hcons := hfactor.symm.trans hfull
  cases U with
  | nil => exact False.elim (hUne rfl)
  | cons u W =>
    change 7::twoFollowingResidual M=u::(W++[16]) at hcons
    have hu : u=7 := (List.cons.inj hcons).1.symm
    have hres : twoFollowingResidual M=W++[16] := (List.cons.inj hcons).2
    have hW : bounded W := by
      intro x hx
      exact hU x (List.mem_cons_of_mem u hx)
    have hud : u/10=0 := Nat.div_eq_of_lt (by omega)
    have hWf : exitCarry W 0=1 := by
      simpa only [exitCarry,Nat.add_zero,hud] using hUf
    have hWne : W≠[] := by
      intro hw
      have hz : (0:Nat)=1 := by simpa only [hw,exitCarry] using hWf
      omega
    have hWr : exitCarry W.reverse 1=0 := by
      have hu7 : (u::W).headD 0=7 := hu
      simpa only [List.tail_cons] using hU7 hu7
    have hlenMW : M.length=W.length := by
      have hh := congrArg List.length hres
      simp [twoFollowingResidual,digits_length] at hh
      omega
    have hMne : M≠[] := by
      intro hm
      apply hWne
      apply List.length_eq_zero_iff.mp
      simpa only [hm,List.length_nil] using hlenMW.symm
    have hlenLM : L.length=M.length := by
      simp [M,N152CarrySeparation.NeutralRunInverse.aligned,digits_length]
    have hLne : L≠[] := by
      intro hl
      apply hMne
      apply List.length_eq_zero_iff.mp
      simpa only [hl,List.length_nil] using hlenLM.symm
    have hUshape : u::W=7::W := by rw [hu]
    exact ⟨hkeep,L,M,W,hK2,hL,hLne,hLf,hLr,rfl,hM,hMne,
      hMword,hUshape,hW,hWne,hWf,hWr,hres,hlenMW,hlenLM.trans hlenMW⟩

abbrev TwoActualTrace (Q : Nat → List Nat) : Prop :=
  ∃ A B C N L U,
    Q 39=11::5::A ∧ Q 40=2::11::B ∧
    Q 41=10::4::C ∧ Q 42=1::10::N ∧ Q 43=6::2::L ∧
    bounded A ∧ bounded B ∧ bounded C ∧ bounded N ∧ bounded L ∧
    exitCarry A.reverse 1=0 ∧ exitCarry C.reverse 1=1 ∧ exitCarry C 0=1 ∧
    B=N152CarrySeparation.NeutralRunInverse.aligned A 0 1 ∧
    N=N152CarrySeparation.NeutralRunInverse.aligned C 0 1 ∧
    phase40Prefix (2::11::B)=(10::4::C)++[10] ∧
    phase42Prefix (1::10::N)=(6::2::L)++[4] ∧
    EarlyTwoSources B C N L ∧
    Q 44=12::N152CarrySeparation.NeutralRunInverse.aligned (2::L) 0 0 ∧
    Q 45=8::U ∧
    Q 46=N152CarrySeparation.NeutralRunInverse.aligned U 0 1++[14] ∧
    Q 47=phase46Prefix (N152CarrySeparation.NeutralRunInverse.aligned U 0 1) ∧
    TwoFollowingSources (2::L) U


private theorem actual_two_row
    (p t y u k : Nat) (hrows : FiveSixSecondRows p t y u k) (hk : k=2) :
    p=5 ∧ t=0 ∧ y=4 ∧ u=1 := by
  rcases hrows with
    ⟨hp,ht,hy,hu,hkrow⟩|⟨hp,ht,hy,hu,hkrow⟩|⟨hp,ht,hy,hu,hkrow⟩|
    ⟨hp,ht,hy,hu,hkrow⟩|⟨hp,ht,hy,hu,hkrow⟩|⟨hp,ht,hy,hu,hkrow⟩
  all_goals omega

/-- The accepted five-six producer is retained literally. Every new word
is the actual same-Q suffix; the two U suppliers are identified through Q45. -/
theorem returning_phase43_two_sources
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk2 : (Q 43).tail.headD 0=2) :
    Head12CompleteTrace Q ∧ FortyThreeSixSourceTrace Q ∧
      FiveSixSecondRows ((Q 39).tail.headD 0)
        (exitCarry (Q 39).tail.tail.reverse 1)
        ((Q 41).tail.headD 0) (exitCarry (Q 41).tail.tail.reverse 1)
        ((Q 43).tail.headD 0) ∧
      FiftyHeadTrace Q ∧ FortySevenPortTrace Q ∧ TwoActualTrace Q := by
  have hprior := returning_phase39_five_six_second_sources Q h hsix hp
  have hkeep := hprior.1
  have h43Saved := hprior.2.1
  have hrowsSaved := hprior.2.2
  have hselected := actual_two_row ((Q 39).tail.headD 0)
    (exitCarry (Q 39).tail.tail.reverse 1)
    ((Q 41).tail.headD 0) (exitCarry (Q 41).tail.tail.reverse 1)
    ((Q 43).tail.headD 0) hrowsSaved hk2
  have hports := returning_phase47_following_ports Q h
  have h50Saved := hports.2.1
  have hPortSaved := hports.2.2
  have hlate : TwelveLateTrace Q := hkeep.2.2.2.2.2.2.2.2.2.1
  obtain ⟨_,hrowsLate,_,_,_,_,h43word,h44word,_⟩ := hlate
  have hrow := ffba_five_six_late_row ((Q 37).tail.headD 0) ((Q 39).headD 0)
    (exitCarry (Q 39).tail.reverse 1) ((Q 40).headD 0)
    (exitCarry (Q 40).reverse 1) ((Q 41).headD 0)
    (exitCarry (Q 41).tail.reverse 1) ((Q 42).headD 0)
    (exitCarry (Q 42).reverse 0) hrowsLate hsix
  let A := (Q 39).tail.tail
  let C := (Q 41).tail.tail
  let L := (Q 43).tail.tail
  let B := N152CarrySeparation.NeutralRunInverse.aligned A 0 1
  let N := N152CarrySeparation.NeutralRunInverse.aligned C 0 1
  have h39outer := ffba_five_six_word_of_head (Q 39) 11 hrow.1 (by decide)
  have h39inner := ffba_five_six_word_of_head (Q 39).tail 5 hselected.1 (by decide)
  have hQ39 : Q 39=11::5::A := by
    exact h39outer.trans (congrArg (fun X : List Nat => 11::X) h39inner)
  have h41outer := ffba_five_six_word_of_head (Q 41) 10 hrow.2.2.1 (by decide)
  have h41inner := ffba_five_six_word_of_head (Q 41).tail 4 hselected.2.2.1 (by decide)
  have hQ41 : Q 41=10::4::C := by
    exact h41outer.trans (congrArg (fun X : List Nat => 10::X) h41inner)
  have hK2 : (Q 43).tail=2::L :=
    ffba_five_six_word_of_head (Q 43).tail 2 hk2 (by decide)
  have hQ43 : Q 43=6::2::L :=
    h43word.trans (congrArg (fun X : List Nat => 6::X) hK2)
  have hAr : exitCarry A.reverse 1=0 := hselected.2.1
  have hCr : exitCarry C.reverse 1=1 := hselected.2.2.2
  have h3740 := hkeep.2.2.1
  obtain ⟨T,R,Lold,h37,hT,hTne,hTf,hTr,hRword,hR,h38,hLdef,hLold,
    h39,hLf,hLr,h40word,hrest⟩ := h3740
  have hb39 : bounded (Q 39) := by simpa only [h39] using hLold
  have hDword : Q 40=N152CarrySeparation.NeutralRunInverse.aligned
      (11::5::A) 0 1 := by
    exact h40word.trans
      (congrArg (fun X : List Nat =>
        N152CarrySeparation.NeutralRunInverse.aligned X 0 1)
        (h39.symm.trans hQ39))
  have hAaligned : N152CarrySeparation.NeutralRunInverse.aligned
      (5::A) 1 1=11::B := by
    simpa only [hAr,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,B] using
      aligned_cons 5 A 1 1
  have h5Ar : exitCarry (5::A).reverse 1=0 := by
    simpa only [hQ39,List.tail_cons] using hrow.2.1
  have hQ40 : Q 40=2::11::B := by
    simpa only [Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
      h5Ar,hAaligned] using
      hDword.trans (aligned_cons 11 (5::A) 0 1)
  have h40 := hkeep.2.2.2.1
  obtain ⟨hb40,hb41,hmap40,hrest40⟩ := h40
  have h4145 := hkeep.2.2.2.2.1
  obtain ⟨hEdges,U0,hb42,hb43,hb44,hb45,h41f,h42word,hmap42,
    h43f,h43r,h44aligned,h44map,h45map,h45word0,hU0,hU0ne,hU0r,
    h45r,h46word0⟩ := h4145
  have hFword : Q 42=N152CarrySeparation.NeutralRunInverse.aligned
      (10::4::C) 1 1 := by
    exact h42word.trans
      (congrArg (fun X : List Nat =>
        N152CarrySeparation.NeutralRunInverse.aligned X 1 1) hQ41)
  have hCaligned : N152CarrySeparation.NeutralRunInverse.aligned
      (4::C) 1 1=10::N := by
    simpa only [hCr,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,N] using
      aligned_cons 4 C 1 1
  have h4Cr : exitCarry (4::C).reverse 1=0 := by
    simpa only [hQ41,List.tail_cons] using hrow.2.2.2
  have hQ42 : Q 42=1::10::N := by
    simpa only [Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
      h4Cr,hCaligned] using
      hFword.trans (aligned_cons 10 (4::C) 1 1)
  have hCf : exitCarry C 0=1 := by
    simpa only [hQ41,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using h41f
  have hA : bounded A := by
    intro x hx
    apply hb39 x
    rw [hQ39]
    exact List.mem_cons_of_mem 11 (List.mem_cons_of_mem 5 hx)
  have hB : bounded B := by
    intro x hx
    apply hb40 x
    rw [hQ40]
    exact List.mem_cons_of_mem 2 (List.mem_cons_of_mem 11 hx)
  have hC : bounded C := by
    intro x hx
    apply hb41 x
    rw [hQ41]
    exact List.mem_cons_of_mem 10 (List.mem_cons_of_mem 4 hx)
  have hN : bounded N := by
    intro x hx
    apply hb42 x
    rw [hQ42]
    exact List.mem_cons_of_mem 1 (List.mem_cons_of_mem 10 hx)
  have hL : bounded L := by
    intro x hx
    apply hb43 x
    rw [hQ43]
    exact List.mem_cons_of_mem 6 (List.mem_cons_of_mem 2 hx)
  have hm40 : phase40Prefix (2::11::B)=(10::4::C)++[10] := by
    simpa only [hQ40,hQ41] using hmap40
  have hm42 : phase42Prefix (1::10::N)=(6::2::L)++[4] := by
    simpa only [hQ42,hQ43] using hmap42
  have hEarly := phase40_phase42_two_tail_complete B C N L hB hC hN hL
    hCr rfl hm40 hm42
  obtain ⟨hKf,U,h45,hU,hUne,hUr,hsource⟩ := h43Saved
  obtain ⟨h47a,h47b,h47c,U1,h45one,hU1,hU1ne,hU1r,hU1f,
    h46one,h47one,hU1zero,hU1three,hU1four,hU1five,hU1seven⟩ := hPortSaved
  have hUsame : U=U1 := (List.cons.inj (h45.symm.trans h45one)).2
  have hUf : exitCarry U 0=1 := by simpa only [hUsame] using hU1f
  have hU7 : U.headD 0=7 → exitCarry U.tail.reverse 1=0 := by
    simpa only [hUsame] using hU1seven
  have hAligned : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 43).tail 0 0) := by
    intro x hx
    apply hb44 x
    rw [h44word]
    exact List.mem_cons_of_mem 12 hx
  have hLr : exitCarry L.reverse 0=0 := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hport,_⟩ := hEarly
    exact hport
  have hKtailr : exitCarry (Q 43).tail.tail.reverse 0=0 := by
    simpa only [hK2,List.tail_cons] using hLr
  have hFollowing := phase44_two_tail_complete (Q 43).tail U hk2 hKf hKtailr
    hU hUne hUf hU7 hAligned hsource
  have hFollowingActual : TwoFollowingSources (2::L) U := by
    simpa only [hK2] using hFollowing.2
  have hQ44 : Q 44=12::
      N152CarrySeparation.NeutralRunInverse.aligned (2::L) 0 0 := by
    simpa only [hK2] using h44word
  have hQ46 : Q 46=
      N152CarrySeparation.NeutralRunInverse.aligned U 0 1++[14] := by
    simpa only [hUsame] using h46one
  have hQ47 : Q 47=phase46Prefix
      (N152CarrySeparation.NeutralRunInverse.aligned U 0 1) := by
    simpa only [hUsame] using h47one
  have hnew : TwoActualTrace Q :=
    ⟨A,B,C,N,L,U,hQ39,hQ40,hQ41,hQ42,hQ43,hA,hB,hC,hN,hL,
      hAr,hCr,hCf,rfl,rfl,hm40,hm42,hEarly,hQ44,h45,hQ46,hQ47,hFollowingActual⟩
  exact ⟨hkeep,hprior.2.1,hrowsSaved,h50Saved,hports.2.2,hnew⟩

#print axioms phase40_phase42_two_tail_complete
#print axioms phase44_two_tail_complete
#print axioms returning_phase43_two_sources
end PhaseFortyThreeTwoSources
end UniformCapLeftTailDynamics
