import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyNineFiveSixSources
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeFiveOneSources

/-! The complete phase42 terminal4 producer bounds the actual phase43
head5 tail. Joining the same tail to its complete phase44 source leaves
the literal Q45 tail prefix5,9 with its genuine following reverse carry. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFortyOneFortyFiveComplete
open PhaseThirtyThreeTwelveFortyFiveHeads PhaseThirtyThreeTwelveCoupledTrace
open PhaseFortyThreeSixSources PhaseThirtyNineFiveSixSources
open PhaseFiftyHeadExclusion PhaseFortySevenFollowingPorts
open PhaseFortyThreeFiveOneSources
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseFortyThreeFiveOnePrefix

private def phase42AfterThirteen (N : List Nat) : List Nat :=
  List.zipWith (·+·) (digits N 1++[2+exitCarry N 1])
    ((3+exitCarry N.reverse 0)::(digits N.reverse 0).reverse)

private theorem phase42_one_thirteen_factor
    (N : List Nat) (hNr : exitCarry N.reverse 0≤1) :
    phase42Prefix (1::13::N)=6::5::phase42AfterThirteen N := by
  have hc : exitCarry N.reverse 0=0 ∨ exitCarry N.reverse 0=1 := by omega
  have hrev : exitCarry (1::13::N).reverse 0=0 := by
    rcases hc with hc | hc
    all_goals
      simp only [List.reverse_cons,exit_append,exitCarry,hc,
        Nat.reduceAdd,Nat.reduceDiv]
  have hhi : (digits (1::13::N).reverse 0).reverse=
      2::(3+exitCarry N.reverse 0)::(digits N.reverse 0).reverse := by
    rcases hc with hc | hc
    all_goals
      simp only [List.reverse_cons,digits_append,digits,exit_append,exitCarry,
        List.reverse_append,List.reverse_cons,List.reverse_nil,
        List.nil_append,List.singleton_append,hc,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
  simp only [phase42Prefix,phase42AfterThirteen,hrev,hhi,digits,exitCarry,
    List.cons_append,List.zipWith_cons_cons,
    Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]

/-- The actual complete producer is retained. Empty N or L is handled
without adding a nonempty-source premise. -/
theorem phase42_five_tail_head_upper
    (N L : List Nat) (hN : bounded N)
    (hmap42 : phase42Prefix (1::13::N)=(6::5::L)++[4]) :
    L.headD 0≤13 := by
  have hNr : exitCarry N.reverse 0≤1 := exit_bound N.reverse 0 (by decide)
    (fun a ha => hN a (List.mem_reverse.mp ha))
  have hfactor := phase42_one_thirteen_factor N hNr
  have hres := congrArg (fun A : List Nat => A.tail.tail) (hfactor.symm.trans hmap42)
  change phase42AfterThirteen N=L++[4] at hres
  cases L with
  | nil => decide
  | cons l T =>
    have hh := congrArg (fun A : List Nat => A.headD 0) hres
    cases N with
    | nil =>
      have hl : (6:Nat)=l := by
        simpa [phase42AfterThirteen,digits,exitCarry] using hh
      change l≤13
      rw [← hl]
      decide
    | cons n D =>
      have hl : (n+1)%10+3+exitCarry (n::D).reverse 0=l := by
        simpa only [phase42AfterThirteen,digits,List.cons_append,
          List.zipWith_cons_cons,List.headD_cons,Nat.add_assoc] using hh
      have hm : (n+1)%10≤9 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
      have hu : (n+1)%10+3+exitCarry (n::D).reverse 0≤13 := by
        calc
          (n+1)%10+3+exitCarry (n::D).reverse 0≤9+3+1 :=
            Nat.add_le_add (Nat.add_le_add_right hm 3) hNr
          _=13 := by decide
      change l≤13
      exact hl ▸ hu

private theorem five_one_row_under_upper
    (l c n r w : Nat) (hrows : FiveOneRows l c n r w) (hl : l≤13) :
    l=13 ∧ c=1 ∧ n=7 ∧ r=0 ∧ w=9 := by
  rcases hrows with h13 | h14 | h180 | h181
  · exact h13
  · exact False.elim (by omega)
  · exact False.elim (by omega)
  · exact False.elim (by omega)

abbrev FiveOnePrefix (L U : List Nat) : Prop :=
  L.headD 0=13 ∧ U.headD 0=5 ∧ U.tail.headD 0=9 ∧
    exitCarry U.tail.tail.reverse 1=1

/-- The complete same-L source is consumed directly. Its true following
carry is retained with the forced U prefix. -/
theorem five_one_sources_head_upper_prefix
    (L U : List Nat) (hsource : FiveOneSources L U)
    (hupper : L.headD 0≤13) :
    FiveOnePrefix L U := by
  obtain ⟨l,P,N,W,hLword,hL,hP,hLf,hLr,hPf,hNword,hN,hNne,
    hNshape,hUword,hW,hWne,hWf,hWr,hrows,hfollowing,hfull⟩ := hsource
  have hl : l≤13 := by
    simpa only [hLword,List.headD_cons] using hupper
  have hselected := five_one_row_under_upper l (exitCarry P.reverse 0)
    (N.headD 0) (exitCarry N.reverse 0) (W.headD 0) hrows hl
  have hw9 : W.headD 0=9 := hselected.2.2.2.2
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [hLword,List.headD_cons] using hselected.1
  · simp only [hUword,List.headD_cons]
  · simpa only [hUword,List.tail_cons] using hw9
  · simpa only [hUword,List.tail_cons] using hfollowing hw9

private theorem five_row
    (p t y u k : Nat) (hrows : FiveSixSecondRows p t y u k) (hk : k=5) :
    p=6 ∧ t=0 ∧ y=6 ∧ u=0 := by
  rcases hrows with hr | hr | hr | hr | hr | hr <;> omega

abbrev FortyThreeFiveOnePrefixTrace (Q : Nat → List Nat) : Prop :=
  (Q 43).tail.headD 0=5 →
    exitCarry (Q 43).tail.tail.reverse 0=1 →
    ∃ U : List Nat,
      Q 45=8::U ∧ bounded U ∧ U≠[] ∧
      exitCarry U.reverse 1=0 ∧ exitCarry U 0=1 ∧
      FiveOneSources (Q 43).tail.tail U ∧
      FiveOnePrefix (Q 43).tail.tail U

/-- All existing complete predicates remain. The six-row supplier fixes
the actual Q41 shape and its actual double-tail reverse port. The full
terminal4 map and terminal16 source refer to the same literal Q43 tail. -/
theorem returning_phase39_five_six_phase43_five_one_prefix
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6) :
    Head12CompleteTrace Q ∧ FiftyHeadTrace Q ∧ FortySevenPortTrace Q ∧
      FortyThreeSixSourceTrace Q ∧ FortyThreeFiveOneTrace Q ∧
      FiveSixSecondRows ((Q 39).tail.headD 0)
        (exitCarry (Q 39).tail.tail.reverse 1)
        ((Q 41).tail.headD 0) (exitCarry (Q 41).tail.tail.reverse 1)
        ((Q 43).tail.headD 0) ∧
      FortyThreeFiveOnePrefixTrace Q := by
  have hprior := returning_phase39_five_six_second_sources Q h hsix hp
  have hcap := returning_phase43_five_one_sources Q h
  have hkeep := hprior.1
  have hrows := hprior.2.2
  refine ⟨hcap.1,hcap.2.1,hcap.2.2.1,hcap.2.2.2.1,
    hcap.2.2.2.2,hrows,?_⟩
  intro hk5 hfollowing
  have hfive := five_row _ _ _ _ _ hrows hk5
  have hlate : TwelveLateTrace Q := hkeep.2.2.2.2.2.2.2.2.2.1
  obtain ⟨_,hlateRows,_,_,_,_,h43word,_⟩ := hlate
  have hrow := ffba_five_six_late_row ((Q 37).tail.headD 0) ((Q 39).headD 0)
    (exitCarry (Q 39).tail.reverse 1) ((Q 40).headD 0)
    (exitCarry (Q 40).reverse 1) ((Q 41).headD 0)
    (exitCarry (Q 41).tail.reverse 1) ((Q 42).headD 0)
    (exitCarry (Q 42).reverse 0) hlateRows hsix
  let C := (Q 41).tail.tail
  let L := (Q 43).tail.tail
  let N := N152CarrySeparation.NeutralRunInverse.aligned C 0 1
  have hCr : exitCarry C.reverse 1=0 := hfive.2.2.2
  have h41head := ffba_five_six_word_of_head (Q 41) 10 hrow.2.2.1 (by decide)
  have h41tail := ffba_five_six_word_of_head (Q 41).tail 6 hfive.2.2.1 (by decide)
  have h41whole : Q 41=10::6::C :=
    h41head.trans (congrArg (List.cons 10) h41tail)
  have h43tail := ffba_five_six_word_of_head (Q 43).tail 5 hk5 (by decide)
  have h43whole : Q 43=6::5::L :=
    h43word.trans (congrArg (List.cons 6) h43tail)
  obtain ⟨hEdges,U0,hb42,hb43,hb44,hb45,h41f,h42word,hmap42,hrest42⟩ :=
    hkeep.2.2.2.2.1
  have h42base : Q 42=aligned (10::6::C) 1 1 :=
    h42word.trans (congrArg (fun W : List Nat => aligned W 1 1) h41whole)
  have h42shape : Q 42=1::13::N := by
    apply h42base.trans
    simp only [aligned_cons,N,List.reverse_cons,exit_append,exitCarry,hCr,
      Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
  have hN : bounded N := by
    intro a ha
    apply hb42 a
    rw [h42shape]
    exact List.mem_cons_of_mem 1 (List.mem_cons_of_mem 13 ha)
  have hm42 : phase42Prefix (1::13::N)=(6::5::L)++[4] :=
    (congrArg phase42Prefix h42shape).symm.trans
      (hmap42.trans (congrArg (fun W : List Nat => W++[4]) h43whole))
  have hupper := phase42_five_tail_head_upper N L hN hm42
  obtain ⟨U,h45,hU,hUne,hUr,hUf,hsource⟩ := hcap.2.2.2.2 hk5 hfollowing
  have hprefix := five_one_sources_head_upper_prefix
    (Q 43).tail.tail U hsource hupper
  exact ⟨U,h45,hU,hUne,hUr,hUf,hsource,hprefix⟩

#print axioms phase42_five_tail_head_upper
#print axioms five_one_sources_head_upper_prefix
#print axioms returning_phase39_five_six_phase43_five_one_prefix
end PhaseFortyThreeFiveOnePrefix
end UniformCapLeftTailDynamics
