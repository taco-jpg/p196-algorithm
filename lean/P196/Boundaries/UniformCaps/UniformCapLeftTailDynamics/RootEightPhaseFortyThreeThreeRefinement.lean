import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeThreeSources
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseThirtyNineFiveSixSources
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeFourTailUpper
import Lean.PrivateName

/-! Refine the actual phase43 second3 arm through its SAME phase40/42
predecessors. Complete terminal10/4/16 equations and actual ports remain. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFortyHeadExclusion PhaseFortyOneFortyFiveComplete
open PhaseThirtyThreeTwelveFortyFiveHeads PhaseThirtyThreeTwelveCoupledTrace
open PhaseFortyThreeSixSources PhaseThirtyNineSecondSources
open PhaseThirtyNineFiveSixSources PhaseFortySevenFollowingPorts
open PhaseFiftyHeadExclusion PhaseFortySixFiftyComplete
open PhaseFortyThreeThreeSources PhaseFortyThreeFourTailUpper
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseFortyThreeThreeRefinement

macro "ffba_three_refinement_phase40_factor" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeFourTailUpper
    `UniformCapLeftTailDynamics.PhaseFortyThreeFourTailUpper.phase40_two_twelve_factor))

def phase40ThreeResidual (B : List Nat) : List Nat :=
  List.zipWith (·+·) (digits B 1++[4+exitCarry B 1])
    ((2+exitCarry B.reverse 1)::(digits B.reverse 1).reverse)

def phase42ThreeResidual (N : List Nat) : List Nat :=
  List.zipWith (·+·) (digits N 1++[2+exitCarry N 1])
    ((1+exitCarry N.reverse 0)::(digits N.reverse 0).reverse)

def EarlyThreeRows (a d n r l : Nat) : Prop :=
  (a=2 ∧ d=0 ∧ n=4 ∧ r=0 ∧ l=6) ∨
  (a=4 ∧ d=1 ∧ n=9 ∧ r=0 ∧ l=1) ∨
  (a=6 ∧ d=0 ∧ n=12 ∧ r=1 ∧ l=5) ∨
  (a=6 ∧ d=1 ∧ n=13 ∧ r=1 ∧ l=6)

def RefinedThreeSourceRows (l c m r w : Nat) : Prop :=
  (l=1 ∧ c=0 ∧ m=2 ∧ r=0 ∧ w=8) ∨
  (l=1 ∧ c=1 ∧ m=3 ∧ r=0 ∧ w=9) ∨
  (l=5 ∧ c=0 ∧ m=10 ∧ r=1 ∧ w=7) ∨
  (l=5 ∧ c=1 ∧ m=11 ∧ r=1 ∧ w=8) ∨
  (l=6 ∧ c=0 ∧ m=12 ∧ r=1 ∧ w=9)

private theorem phase42_one_eleven_factor
    (N : List Nat) (hNr : exitCarry N.reverse 0≤1) :
    phase42Prefix (1::11::N)=6::3::phase42ThreeResidual N := by
  have hc : exitCarry N.reverse 0=0 ∨ exitCarry N.reverse 0=1 := by omega
  rcases hc with hc | hc
  all_goals
    have hone := ffba_twelve_nine_nine_reverse_digits_cons 1 (11::N) 0
    have heleven := ffba_twelve_nine_nine_reverse_digits_cons 11 N 0
    unfold phase42Prefix phase42ThreeResidual
    rw [hone,heleven]
    simp only [digits,List.reverse_cons,exit_append,exitCarry,hc,
      List.cons_append,List.zipWith_cons_cons,Nat.zero_add,Nat.add_zero,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]

private theorem phase40_twelve_complete
    (B C : List Nat) (hB : bounded B)
    (hmap : phase40Prefix (2::12::B)=(10::5::C)++[10]) :
    phase40ThreeResidual B=C++[10] ∧
      B≠[] ∧ C≠[] ∧ B.length=C.length ∧
      2≤C.headD 0 ∧ C.headD 0≤12 := by
  have hBr : exitCarry B.reverse 1≤1 := exit_bound B.reverse 1 (by decide)
    (fun a ha => hB a (List.mem_reverse.mp ha))
  have hfactor := ffba_three_refinement_phase40_factor B hBr
  change phase40Prefix (2::12::B)=10::5::phase40ThreeResidual B at hfactor
  have hres := congrArg (fun A : List Nat => A.tail.tail) (hfactor.symm.trans hmap)
  change phase40ThreeResidual B=C++[10] at hres
  have hlen : B.length=C.length := by
    have hh := congrArg List.length hres
    simp [phase40ThreeResidual,digits_length] at hh
    omega
  have hBne : B≠[] := by
    intro hb
    have hc0 : C.length=0 := by
      simpa only [hb,List.length_nil] using hlen.symm
    have hc : C=[] := List.length_eq_zero_iff.mp hc0
    have hh := congrArg (fun A : List Nat => A.headD 0) hres
    have hbad : (8:Nat)=10 := by
      simpa [hb,hc,phase40ThreeResidual,digits,exitCarry] using hh
    omega
  have hCne : C≠[] := by
    intro hc
    apply hBne
    apply List.length_eq_zero_iff.mp
    simpa only [hc,List.length_nil] using hlen
  have hlower : 2≤C.headD 0 := by
    cases C with
    | nil => exact False.elim (hCne rfl)
    | cons a P =>
      cases B with
      | nil => exact False.elim (hBne rfl)
      | cons b T =>
        have hh := congrArg (fun A : List Nat => A.headD 0) hres
        have ha : (b+1)%10+2+exitCarry (b::T).reverse 1=a := by
          simpa only [phase40ThreeResidual,digits,List.cons_append,
            List.zipWith_cons_cons,List.headD_cons,Nat.add_assoc] using hh
        change 2≤a
        omega
  exact ⟨hres,hBne,hCne,hlen,hlower,
    phase40_twelve_source_head_upper B C hB hmap⟩

private theorem three_head_choices
    (l c m r w : Nat) (hrows : ThreeSourceRows l c m r w) :
    l=0 ∨ l=1 ∨ l=5 ∨ l=6 := by
  rcases hrows with
    ⟨hl,hrest⟩|⟨hl,hrest⟩|⟨hl,hrest⟩|⟨hl,hrest⟩|
    ⟨hl,hrest⟩|⟨hl,hrest⟩|⟨hl,hrest⟩
  all_goals omega

private theorem retain_positive_three_rows
    (l c m r w : Nat) (hl : 1≤l)
    (hrows : ThreeSourceRows l c m r w) :
    RefinedThreeSourceRows l c m r w := by
  rcases hrows with h | h | h | h | h | h | h
  · have hz := h.1
    omega
  · have hz := h.1
    omega
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

private theorem early_three_scalar
    (a d n q r l : Nat)
    (ha2 : 2≤a) (ha9 : a≤9) (hd : d≤1)
    (hn : n=2*a+d) (hn18 : n≤18) (hq : q≤1)
    (hr : r=(n+q)/10) (hl : l=(n+1)%10+1+r)
    (hchoices : l=0 ∨ l=1 ∨ l=5 ∨ l=6) :
    2≤a ∧ a≤6 ∧ 1≤l ∧ l≤6 ∧ EarlyThreeRows a d n r l := by
  have hpositive : 1≤l := by omega
  by_cases hnlow : n<10
  · by_cases hn9 : n=9
    · have had : a=4 ∧ d=1 := by omega
      have hlr : l=1+r := by
        simpa only [hn9,Nat.reduceAdd,Nat.reduceMod,Nat.zero_add] using hl
      have hr1 : r≤1 := by omega
      have hl1 : l=1 := by omega
      have hr0 : r=0 := by omega
      exact ⟨ha2,by omega,hpositive,by omega,
        Or.inr (Or.inl ⟨had.1,had.2,hn9,hr0,hl1⟩)⟩
    · have hn8 : n≤8 := by omega
      have hmod : (n+1)%10=n+1 := Nat.mod_eq_of_lt (by omega)
      have hr0 : r=0 := hr.trans (Nat.div_eq_of_lt (by omega))
      have hl6 : l=6 := by omega
      have hn4 : n=4 := by omega
      have had : a=2 ∧ d=0 := by omega
      exact ⟨ha2,by omega,hpositive,by omega,
        Or.inl ⟨had.1,had.2,hn4,hr0,hl6⟩⟩
  · have hn10 : 10≤n := by omega
    have hr1 : r=1 := by omega
    have hmod : (n+1)%10=n-9 := by omega
    have hlcases : l=5 ∨ l=6 := by omega
    rcases hlcases with hl5 | hl6
    · have hn12 : n=12 := by omega
      have had : a=6 ∧ d=0 := by omega
      exact ⟨ha2,by omega,hpositive,by omega,
        Or.inr (Or.inr (Or.inl ⟨had.1,had.2,hn12,hr1,hl5⟩))⟩
    · have hn13 : n=13 := by omega
      have had : a=6 ∧ d=1 := by omega
      exact ⟨ha2,by omega,hpositive,by omega,
        Or.inr (Or.inr (Or.inr ⟨had.1,had.2,hn13,hr1,hl6⟩))⟩

abbrev ThreeRefinement (B C N L U : List Nat) : Prop :=
  ThreeSources L U ∧
    phase40ThreeResidual B=C++[10] ∧
    phase42ThreeResidual N=L++[4] ∧
    B≠[] ∧ C≠[] ∧ N≠[] ∧ L≠[] ∧
    B.length=C.length ∧ N.length=L.length ∧
    2≤C.headD 0 ∧ C.headD 0≤6 ∧
    1≤L.headD 0 ∧ L.headD 0≤6 ∧
    RefinedThreeSourceRows (L.headD 0) (exitCarry L.tail.reverse 0)
      ((N152CarrySeparation.NeutralRunInverse.aligned L 0 0).headD 0)
      (exitCarry (N152CarrySeparation.NeutralRunInverse.aligned L 0 0).reverse 0)
      (U.tail.headD 0) ∧
    ∃ a P n D,
      C=a::P ∧ N=n::D ∧ bounded P ∧ bounded D ∧
      exitCarry P 0=1 ∧ P≠[] ∧ D≠[] ∧
      (a+exitCarry P.reverse 1)/10=0 ∧
      n=2*a+exitCarry P.reverse 1 ∧
      D=N152CarrySeparation.NeutralRunInverse.aligned P 0 1 ∧
      exitCarry N.reverse 0=(n+exitCarry D.reverse 0)/10 ∧
      EarlyThreeRows a (exitCarry P.reverse 1) n
        (exitCarry N.reverse 0) (L.headD 0)

/-- The actual phase40/42 producers refine the existing SAME L/U source.
Both zero-head rows are removed without weakening any terminal equation. -/
theorem phase40_phase42_three_refinement
    (B C N L U : List Nat) (hB : bounded B) (hC : bounded C)
    (hN : bounded N)
    (hCr : exitCarry C.reverse 1=0) (hCf : exitCarry C 0=1)
    (hNword : N=N152CarrySeparation.NeutralRunInverse.aligned C 0 1)
    (hmap40 : phase40Prefix (2::12::B)=(10::5::C)++[10])
    (hmap42 : phase42Prefix (1::11::N)=(6::3::L)++[4])
    (hthree : ThreeSources L U) :
    ThreeRefinement B C N L U := by
  have hthreeKeep := hthree
  obtain ⟨l0,R0,M,W,hLword,hL,hR0,hLf,hLr,hMword,hM,hMne,hMshape,
    hUword,hW,hWne,hWf,hWr,hrows,hW9,hres44⟩ := hthree
  have hLhead : L.headD 0=l0 := by rw [hLword]; rfl
  have hLtail : L.tail=R0 := by rw [hLword]; rfl
  have hUtail : U.tail=W := by rw [hUword]; rfl
  have hchoices : L.headD 0=0 ∨ L.headD 0=1 ∨ L.headD 0=5 ∨ L.headD 0=6 := by
    simpa only [hLhead] using three_head_choices l0 (exitCarry R0.reverse 0)
      (M.headD 0) (exitCarry M.reverse 0) (W.headD 0) hrows
  obtain ⟨hres40,hBne,hCne,hlenBC,hC2,hC12⟩ :=
    phase40_twelve_complete B C hB hmap40
  have hNr : exitCarry N.reverse 0≤1 := exit_bound N.reverse 0 (by decide)
    (fun a ha => hN a (List.mem_reverse.mp ha))
  have hfactor := phase42_one_eleven_factor N hNr
  have hres42 := congrArg (fun A : List Nat => A.tail.tail) (hfactor.symm.trans hmap42)
  change phase42ThreeResidual N=L++[4] at hres42
  have hlenNL : N.length=L.length := by
    have hh := congrArg List.length hres42
    simp [phase42ThreeResidual,digits_length] at hh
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
    have hout : (a+d)/10=0 := by
      simpa only [d,List.reverse_cons,exit_append,exitCarry] using hCr
    have hadlt : a+d<10 := by omega
    have ha9 : a≤9 := by omega
    have ha2 : 2≤a := by simpa only [List.headD_cons] using hC2
    have ham : a%10=a := Nat.mod_eq_of_lt (by omega)
    have hadm : (a+d)%10=a+d := Nat.mod_eq_of_lt hadlt
    have haq : a/10=0 := Nat.div_eq_of_lt (by omega)
    have hadd : a+(a+d)=2*a+d := by omega
    let n := 2*a+d
    let D := N152CarrySeparation.NeutralRunInverse.aligned P 0 1
    have hNshape : N=n::D := hNword.trans (by
      have hraw := aligned_cons a P 0 1
      change N152CarrySeparation.NeutralRunInverse.aligned (a::P) 0 1=
        (a%10+(a+d)%10)::
          N152CarrySeparation.NeutralRunInverse.aligned P (a/10) 1 at hraw
      simpa only [ham,hadm,haq,hadd,n,D] using hraw)
    have hD : bounded D := by
      intro x hx
      apply hN x
      rw [hNshape]
      exact List.mem_cons_of_mem n hx
    have hn18 : n≤18 := by
      apply hN
      rw [hNshape]
      exact List.mem_cons_self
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
    have hl : L.headD 0=(n+1)%10+1+r := by
      have hh := congrArg (fun A : List Nat => A.headD 0) hres42
      simpa only [phase42ThreeResidual,hNshape,digits,List.cons_append,
        List.zipWith_cons_cons,List.headD_cons,hhead,r,Nat.add_assoc] using hh.symm
    have hs := early_three_scalar a d n q r (L.headD 0)
      ha2 ha9 hd rfl hn18 hq hr hl hchoices
    have hpositive : 1≤l0 := by simpa only [hLhead] using hs.2.2.1
    have hret := retain_positive_three_rows l0 (exitCarry R0.reverse 0)
      (M.headD 0) (exitCarry M.reverse 0) (W.headD 0) hpositive hrows
    have hrefined : RefinedThreeSourceRows (L.headD 0)
        (exitCarry L.tail.reverse 0)
        ((N152CarrySeparation.NeutralRunInverse.aligned L 0 0).headD 0)
        (exitCarry (N152CarrySeparation.NeutralRunInverse.aligned L 0 0).reverse 0)
        (U.tail.headD 0) := by
      simpa only [hLhead,hLtail,← hMword,hUtail] using hret
    have hPf : exitCarry P 0=1 := by
      simpa only [exitCarry,Nat.add_zero,haq] using hCf
    have hPne : P≠[] := by
      intro hp
      have hz : (0:Nat)=1 := by simpa only [hp,exitCarry] using hPf
      omega
    have hDlen : D.length=P.length := by
      simp [D,N152CarrySeparation.NeutralRunInverse.aligned,digits_length]
    have hDne : D≠[] := by
      intro hdnil
      apply hPne
      apply List.length_eq_zero_iff.mp
      simpa only [hdnil,List.length_nil] using hDlen.symm
    exact ⟨hthreeKeep,hres40,hres42,hBne,hCne,hNne,hLne,hlenBC,hlenNL,
      hs.1,hs.2.1,hs.2.2.1,hs.2.2.2.1,hrefined,
      a,P,n,D,rfl,hNshape,hP,hD,hPf,hPne,hDne,hout,rfl,rfl,hr,hs.2.2.2.2⟩

abbrev ThreeActualTrace (Q : Nat → List Nat) : Prop :=
  ∃ A B C N L U,
    Q 39=11::5::A ∧ Q 40=2::12::B ∧
    Q 41=10::5::C ∧ Q 42=1::11::N ∧ Q 43=6::3::L ∧
    bounded A ∧ bounded B ∧ bounded C ∧ bounded N ∧ bounded L ∧
    exitCarry A.reverse 1=1 ∧ exitCarry A 0=1 ∧
    exitCarry C.reverse 1=0 ∧ exitCarry C 0=1 ∧
    B=N152CarrySeparation.NeutralRunInverse.aligned A 0 1 ∧
    N=N152CarrySeparation.NeutralRunInverse.aligned C 0 1 ∧
    phase40Prefix (2::12::B)=(10::5::C)++[10] ∧
    phase42Prefix (1::11::N)=(6::3::L)++[4] ∧
    ThreeRefinement B C N L U ∧
    Q 44=12::N152CarrySeparation.NeutralRunInverse.aligned (3::L) 0 0 ∧
    phase44Prefix (12::N152CarrySeparation.NeutralRunInverse.aligned (3::L) 0 0)=
      (8::U)++[16] ∧
    Q 45=8::U ∧ bounded U ∧ U≠[] ∧
    exitCarry U.reverse 1=0 ∧ exitCarry U 0=1 ∧
    Q 46=N152CarrySeparation.NeutralRunInverse.aligned U 0 1++[14] ∧
    Q 47=phase46Prefix (N152CarrySeparation.NeutralRunInverse.aligned U 0 1)

private theorem actual_three_row
    (p t y u k : Nat) (hrows : FiveSixSecondRows p t y u k) (hk : k=3) :
    p=5 ∧ t=1 ∧ y=5 ∧ u=0 := by
  rcases hrows with
    ⟨hp,ht,hy,hu,hkrow⟩|⟨hp,ht,hy,hu,hkrow⟩|⟨hp,ht,hy,hu,hkrow⟩|
    ⟨hp,ht,hy,hu,hkrow⟩|⟨hp,ht,hy,hu,hkrow⟩|⟨hp,ht,hy,hu,hkrow⟩
  all_goals omega

/-- All five predicates of the earlier K3 producer remain first.
The new rows use its SAME literal L/U and actual earlier Q39/Q41 tails. -/
theorem returning_phase43_three_refinement
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk3 : (Q 43).tail.headD 0=3) :
    Head12CompleteTrace Q ∧ FiftyHeadTrace Q ∧ FortySevenPortTrace Q ∧
      FortyThreeSixSourceTrace Q ∧ FortyThreeThreeTrace Q ∧
      FiveSixSecondRows ((Q 39).tail.headD 0)
        (exitCarry (Q 39).tail.tail.reverse 1)
        ((Q 41).tail.headD 0) (exitCarry (Q 41).tail.tail.reverse 1)
        ((Q 43).tail.headD 0) ∧ ThreeActualTrace Q := by
  have hbase := returning_phase43_three_sources Q h
  have hkeep := hbase.1
  have hPortSaved := hbase.2.2.1
  have hThreeSaved := hbase.2.2.2.2
  have hprior := returning_phase39_five_six_second_sources Q h hsix hp
  have hrowsSaved := hprior.2.2
  have hselected := actual_three_row ((Q 39).tail.headD 0)
    (exitCarry (Q 39).tail.tail.reverse 1)
    ((Q 41).tail.headD 0) (exitCarry (Q 41).tail.tail.reverse 1)
    ((Q 43).tail.headD 0) hrowsSaved hk3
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
  have h41inner := ffba_five_six_word_of_head (Q 41).tail 5 hselected.2.2.1 (by decide)
  have hQ41 : Q 41=10::5::C := by
    exact h41outer.trans (congrArg (fun X : List Nat => 10::X) h41inner)
  have hK3 : (Q 43).tail=3::L :=
    ffba_five_six_word_of_head (Q 43).tail 3 hk3 (by decide)
  have hQ43 : Q 43=6::3::L :=
    h43word.trans (congrArg (fun X : List Nat => 6::X) hK3)
  have hAr : exitCarry A.reverse 1=1 := hselected.2.1
  have hCr : exitCarry C.reverse 1=0 := hselected.2.2.2
  have h3740 := hkeep.2.2.1
  obtain ⟨T,R,Lold,h37,hT,hTne,hTf,hTr,hRword,hR,h38,hLdef,hLold,
    h39,hLf,hLr,h40word,hrest⟩ := h3740
  have hb39 : bounded (Q 39) := by simpa only [h39] using hLold
  have hAf : exitCarry A 0=1 := by
    have hf : exitCarry (Q 39) 0=1 := by simpa only [h39] using hLf
    simpa only [hQ39,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hf
  have hDword : Q 40=N152CarrySeparation.NeutralRunInverse.aligned
      (11::5::A) 0 1 := by
    exact h40word.trans
      (congrArg (fun X : List Nat =>
        N152CarrySeparation.NeutralRunInverse.aligned X 0 1)
        (h39.symm.trans hQ39))
  have hAaligned : N152CarrySeparation.NeutralRunInverse.aligned
      (5::A) 1 1=12::B := by
    simpa only [hAr,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,B] using
      aligned_cons 5 A 1 1
  have h5Ar : exitCarry (5::A).reverse 1=0 := by
    simpa only [hQ39,List.tail_cons] using hrow.2.1
  have hQ40 : Q 40=2::12::B := by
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
      (10::5::C) 1 1 := by
    exact h42word.trans
      (congrArg (fun X : List Nat =>
        N152CarrySeparation.NeutralRunInverse.aligned X 1 1) hQ41)
  have hCaligned : N152CarrySeparation.NeutralRunInverse.aligned
      (5::C) 1 1=11::N := by
    simpa only [hCr,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,N] using
      aligned_cons 5 C 1 1
  have h5Cr : exitCarry (5::C).reverse 1=0 := by
    simpa only [hQ41,List.tail_cons] using hrow.2.2.2
  have hQ42 : Q 42=1::11::N := by
    simpa only [Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
      h5Cr,hCaligned] using
      hFword.trans (aligned_cons 10 (5::C) 1 1)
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
    exact List.mem_cons_of_mem 2 (List.mem_cons_of_mem 12 hx)
  have hC : bounded C := by
    intro x hx
    apply hb41 x
    rw [hQ41]
    exact List.mem_cons_of_mem 10 (List.mem_cons_of_mem 5 hx)
  have hN : bounded N := by
    intro x hx
    apply hb42 x
    rw [hQ42]
    exact List.mem_cons_of_mem 1 (List.mem_cons_of_mem 11 hx)
  have hL : bounded L := by
    intro x hx
    apply hb43 x
    rw [hQ43]
    exact List.mem_cons_of_mem 6 (List.mem_cons_of_mem 3 hx)
  have hm40 : phase40Prefix (2::12::B)=(10::5::C)++[10] := by
    simpa only [hQ40,hQ41] using hmap40
  have hm42 : phase42Prefix (1::11::N)=(6::3::L)++[4] := by
    simpa only [hQ42,hQ43] using hmap42
  obtain ⟨U,h45,hU,hUne,hUr,hUf,hThree⟩ := hThreeSaved hk3
  have hThreeActual : ThreeSources L U := hThree
  have hnewRaw := phase40_phase42_three_refinement B C N L U hB hC hN
    hCr hCf rfl hm40 hm42 hThreeActual
  obtain ⟨h47a,h47b,h47c,U1,h45one,hU1,hU1ne,hU1r,hU1f,
    h46one,h47one,hU1zero,hU1three,hU1four,hU1five,hU1seven⟩ := hPortSaved
  have hUsame : U=U1 := (List.cons.inj (h45.symm.trans h45one)).2
  have hQ44 : Q 44=12::
      N152CarrySeparation.NeutralRunInverse.aligned (3::L) 0 0 := by
    simpa only [hK3] using h44word
  have hm44 : phase44Prefix
      (12::N152CarrySeparation.NeutralRunInverse.aligned (3::L) 0 0)=
        (8::U)++[16] := by
    simpa only [hQ44,h45] using h44map
  have hQ46 : Q 46=
      N152CarrySeparation.NeutralRunInverse.aligned U 0 1++[14] := by
    simpa only [hUsame] using h46one
  have hQ47 : Q 47=phase46Prefix
      (N152CarrySeparation.NeutralRunInverse.aligned U 0 1) := by
    simpa only [hUsame] using h47one
  have hnew : ThreeActualTrace Q :=
    ⟨A,B,C,N,L,U,hQ39,hQ40,hQ41,hQ42,hQ43,hA,hB,hC,hN,hL,
      hAr,hAf,hCr,hCf,rfl,rfl,hm40,hm42,hnewRaw,hQ44,hm44,
      h45,hU,hUne,hUr,hUf,hQ46,hQ47⟩
  exact ⟨hbase.1,hbase.2.1,hbase.2.2.1,hbase.2.2.2.1,hbase.2.2.2.2,
    hrowsSaved,hnew⟩

#print axioms phase40_phase42_three_refinement
#print axioms returning_phase43_three_refinement
end PhaseFortyThreeThreeRefinement
end UniformCapLeftTailDynamics
