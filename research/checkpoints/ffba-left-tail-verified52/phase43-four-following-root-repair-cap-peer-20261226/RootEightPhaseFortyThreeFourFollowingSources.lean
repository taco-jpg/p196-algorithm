import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSixSources
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortySevenFollowingPorts
import P196.UniformCapLeftTailDynamics.ShiftedNinePrefix

/-! The actual phase43 head4 arm retains the same phase44 terminal16
word. The phase47 following port excludes its aligned reverse outlet1;
the remaining complete residual has the accepted shifted-nine form. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFortyOneFortyFiveComplete PhaseFortySixFiftyComplete
open PhaseThirtyThreeTwelveCoupledTrace PhaseFortyThreeSixSources
open PhaseFiftyHeadExclusion PhaseFortySevenFollowingPorts
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseFortyThreeFourFollowingSources

def fourResidual (N : List Nat) : List Nat :=
  List.zipWith (·+·) (digits N 1++[8+exitCarry N 1])
    (9::(digits N.reverse 0).reverse)

private theorem reverse_one_aligned_scalar
    (l c n : Nat) (hl : l≤18) (hc : c≤1)
    (hrev : (l+c)/10=1) (hn : n=l%10+(l+c)%10) :
    n≤17 ∧ (n≤9 → 9≤l ∧ l≤14) := by
  by_cases hsmall : l<10
  · have hl9 : l=9 := by omega
    have hc1 : c=1 := by omega
    subst l
    subst c
    simp only [Nat.reduceAdd,Nat.reduceMod] at hn
    constructor
    · omega
    · intro
      omega
  · have hl10 : 10≤l := by omega
    have hm1 : l%10=l-10 := by omega
    have hm2 : (l+c)%10=l+c-10 := by omega
    rw [hm1,hm2] at hn
    constructor
    · omega
    · intro hn9
      omega

private theorem reverse_one_aligned_head
    (L : List Nat) (hL : bounded L) (hLr : exitCarry L.reverse 0=1) :
    (N152CarrySeparation.NeutralRunInverse.aligned L 0 0).headD 0≤17 := by
  cases L with
  | nil =>
    change (0:Nat)=1 at hLr
    omega
  | cons l R =>
    have hl : l≤18 := hL l (List.mem_cons_self)
    have hR : bounded R := by
      intro x hx
      exact hL x (List.mem_cons_of_mem l hx)
    let c := exitCarry R.reverse 0
    have hc : c≤1 := exit_bound R.reverse 0 (by decide)
      (by simpa [bounded] using hR)
    have hrev : (l+c)/10=1 := by
      simpa only [c,List.reverse_cons,exit_append,exitCarry] using hLr
    have he :
        (N152CarrySeparation.NeutralRunInverse.aligned (l::R) 0 0).headD 0=
          l%10+(l+c)%10 := by
      simp only [aligned_cons,List.headD_cons,Nat.add_zero,c]
    exact (reverse_one_aligned_scalar l c _ hl hc hrev he).1

private theorem aligned_reverse_zero_source_interval
    (L : List Nat) (hL : bounded L) (hLr : exitCarry L.reverse 0=1)
    (hN : bounded (N152CarrySeparation.NeutralRunInverse.aligned L 0 0))
    (hNr : exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned L 0 0).reverse 0=0) :
    9≤L.headD 0 ∧ L.headD 0≤14 := by
  cases L with
  | nil =>
    change (0:Nat)=1 at hLr
    omega
  | cons l R =>
    have hl : l≤18 := hL l (List.mem_cons_self)
    have hR : bounded R := by
      intro x hx
      exact hL x (List.mem_cons_of_mem l hx)
    let c := exitCarry R.reverse 0
    let n := l%10+(l+c)%10
    let P := N152CarrySeparation.NeutralRunInverse.aligned R (l/10) 0
    have hc : c≤1 := exit_bound R.reverse 0 (by decide)
      (by simpa [bounded] using hR)
    have hrev : (l+c)/10=1 := by
      simpa only [c,List.reverse_cons,exit_append,exitCarry] using hLr
    have hword :
        N152CarrySeparation.NeutralRunInverse.aligned (l::R) 0 0=n::P := by
      simpa only [n,P,c,Nat.add_zero] using aligned_cons l R 0 0
    have hq : (n+exitCarry P.reverse 0)/10=0 := by
      simpa only [hword,List.reverse_cons,exit_append,exitCarry] using hNr
    have hn9 : n≤9 := by omega
    have hs := (reverse_one_aligned_scalar l c n hl hc hrev rfl).2 hn9
    simpa only [List.headD_cons] using hs

private theorem terminal_sixteen_head_lower
    (W : List Nat) (hW : bounded W) (hWr : exitCarry W.reverse 1=1) :
    9≤(W++[16]).headD 0 := by
  cases W with
  | nil => decide
  | cons w R =>
    have hR : bounded R := by
      intro x hx
      exact hW x (List.mem_cons_of_mem w hx)
    have hr : exitCarry R.reverse 1≤1 := exit_bound R.reverse 1 (by decide)
      (by simpa [bounded] using hR)
    have hq : (w+exitCarry R.reverse 1)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hWr
    change 9≤w
    omega

private theorem phase44_nine_factor
    (N : List Nat) (hN : bounded N) :
    phase44AfterTwelve (9::N)=
      (2+exitCarry N.reverse 0)::
        List.zipWith (·+·) (digits N 1++[8+exitCarry N 1])
          ((9+exitCarry N.reverse 0)%10::(digits N.reverse 0).reverse) := by
  have hr : exitCarry N.reverse 0≤1 := exit_bound N.reverse 0 (by decide)
    (by simpa [bounded] using hN)
  have hq : (9+exitCarry N.reverse 0)/10=exitCarry N.reverse 0 := by omega
  have hrev : exitCarry (9::N).reverse 0=exitCarry N.reverse 0 := by
    simpa only [List.reverse_cons,exit_append,exitCarry] using hq
  have hhi : (digits (9::N).reverse 0).reverse=
      (9+exitCarry N.reverse 0)%10::(digits N.reverse 0).reverse := by
    simp only [List.reverse_cons,digits_append,digits,List.reverse_append,
      List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append]
  simp only [phase44AfterTwelve,hrev,hhi,digits,exitCarry,
    List.cons_append,List.zipWith_cons_cons,
    Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,Nat.zero_add]

private theorem nine_outlet_one_impossible
    (N W : List Nat) (hN : bounded N) (hW : bounded W)
    (hhead : N.headD 0≤17) (hNr : exitCarry N.reverse 0=1)
    (hWr : exitCarry W.reverse 1=1)
    (hmap : List.zipWith (·+·) (digits N 1++[8+exitCarry N 1])
      (0::(digits N.reverse 0).reverse)=W++[16]) :
    False := by
  have hlow := terminal_sixteen_head_lower W hW hWr
  cases N with
  | nil =>
    change (0:Nat)=1 at hNr
    omega
  | cons n P =>
    have hP : bounded P := by
      intro x hx
      exact hN x (List.mem_cons_of_mem n hx)
    have hr : exitCarry P.reverse 0≤1 := exit_bound P.reverse 0 (by decide)
      (by simpa [bounded] using hP)
    have hq : (n+exitCarry P.reverse 0)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hNr
    change n≤17 at hhead
    have hn9 : 9≤n := by omega
    have hm : (n+1)%10=n-9 := by omega
    have hh := congrArg (fun X : List Nat => X.headD 0) hmap
    have he : (n+1)%10=(W++[16]).headD 0 := by
      simpa only [digits,List.cons_append,List.zipWith_cons_cons,
        List.headD_cons,Nat.add_zero] using hh
    rw [hm] at he
    omega

private theorem reverse_four_residual (N : List Nat) :
    (fourResidual N).reverse=
      ShiftedNinePrefix.word N.reverse (8+exitCarry N 1) := by
  have hlen : (digits N 1++[8+exitCarry N 1]).length=
      (9::(digits N.reverse 0).reverse).length := by
    simp [digits_length]
  unfold fourResidual ShiftedNinePrefix.word
  rw [List.reverse_zipWith hlen]
  simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
    List.reverse_reverse,List.nil_append,List.singleton_append]
  rw [List.zipWith_comm]
  congr 1
  funext a b
  exact Nat.add_comm _ _

private theorem four_residual_following_one
    (N W : List Nat) (hN : bounded N) (hW : bounded W)
    (hNr : exitCarry N.reverse 0=0)
    (hmap : fourResidual N=W++[16]) :
    ShiftedNinePrefix.word N.reverse (8+exitCarry N 1)=(W++[16]).reverse ∧
      exitCarry W.reverse 1=1 := by
  have hreverse := reverse_four_residual N
  have hbound : bounded (W++[16]) := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hW x hx
    · have hx16 : x=16 := by
        simpa only [List.mem_cons,List.not_mem_nil,or_false] using hx
      subst x
      decide
  have hword : bounded
      (ShiftedNinePrefix.word N.reverse (8+exitCarry N 1)) := by
    intro x hx
    rw [← hreverse,hmap] at hx
    exact hbound x (List.mem_reverse.mp hx)
  have hone := ShiftedNinePrefix.source_zero_target_one N.reverse
    (8+exitCarry N 1)
    (by intro x hx; exact hN x (List.mem_reverse.mp hx)) hNr hword
  rw [← hreverse,hmap,List.reverse_append] at hone
  change exitCarry W.reverse 1=1 at hone
  exact ⟨by simpa only [hmap] using hreverse.symm,hone⟩

abbrev FourFollowingSources (L U : List Nat) : Prop :=
  ∃ N W : List Nat,
    N=N152CarrySeparation.NeutralRunInverse.aligned L 0 0 ∧
    bounded N ∧ N≠[] ∧ exitCarry N.reverse 0=0 ∧ N.headD 0≤9 ∧
    L≠[] ∧ 9≤L.headD 0 ∧ L.headD 0≤14 ∧
    exitCarry L 0=0 ∧ exitCarry L.reverse 0=1 ∧
    U=2::W ∧ bounded W ∧ W≠[] ∧
    exitCarry W 0=1 ∧ exitCarry W.reverse 1=1 ∧
    fourResidual N=W++[16] ∧
    ShiftedNinePrefix.word N.reverse (8+exitCarry N 1)=(W++[16]).reverse

private theorem reverse_zero_head_upper
    (N : List Nat) (hNr : exitCarry N.reverse 0=0) :
    N.headD 0≤9 := by
  cases N with
  | nil => decide
  | cons n P =>
    have hq : (n+exitCarry P.reverse 0)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hNr
    change n≤9
    omega

/-- The source outlet1 and its exact aligned word exclude the U-head3
arm using the established actual following-port necessity. The other arm
retains the whole terminal16 and supplies a shifted-nine outlet1. -/
theorem phase44_four_following_sources
    (L U : List Nat) (hL : bounded L)
    (hN : bounded (N152CarrySeparation.NeutralRunInverse.aligned L 0 0))
    (hLr : exitCarry L.reverse 0=1) (hLf : exitCarry L 0=0)
    (hU : bounded U) (hUne : U≠[]) (hUf : exitCarry U 0=1)
    (hport : U.headD 0=3 → exitCarry U.tail.reverse 1=1)
    (hmap : phase44AfterTwelve
      (N152CarrySeparation.NeutralRunInverse.aligned (4::L) 0 0)=U++[16]) :
    FourFollowingSources L U := by
  let N := N152CarrySeparation.NeutralRunInverse.aligned L 0 0
  have hLne : L≠[] := by
    intro hnil
    rw [hnil] at hLr
    change (0:Nat)=1 at hLr
    omega
  have hNne : N≠[] := by
    intro hnil
    have hlen := congrArg List.length hnil
    have hLlen : L.length=0 := by
      simpa [N,N152CarrySeparation.NeutralRunInverse.aligned,digits_length] using hlen
    exact hLne (List.length_eq_zero.mp hLlen)
  have hN17 : N.headD 0≤17 := reverse_one_aligned_head L hL hLr
  have h4word :
      N152CarrySeparation.NeutralRunInverse.aligned (4::L) 0 0=9::N := by
    simpa only [N,hLr,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using
      aligned_cons 4 L 0 0
  have hmap9 : phase44AfterTwelve (9::N)=U++[16] := by
    simpa only [h4word] using hmap
  let r := exitCarry N.reverse 0
  have hr : r≤1 := exit_bound N.reverse 0 (by decide)
    (by simpa [bounded] using hN)
  cases U with
  | nil => exact False.elim (hUne rfl)
  | cons u W =>
    have hW : bounded W := by
      intro x hx
      exact hU x (List.mem_cons_of_mem u hx)
    have hcat :
        (2+r)::List.zipWith (·+·) (digits N 1++[8+exitCarry N 1])
          ((9+r)%10::(digits N.reverse 0).reverse)=u::(W++[16]) := by
      simpa only [r,List.cons_append] using
        (phase44_nine_factor N hN).symm.trans hmap9
    have hu : u=2+r := (List.cons.inj hcat).1.symm
    have hres :
        List.zipWith (·+·) (digits N 1++[8+exitCarry N 1])
          ((9+r)%10::(digits N.reverse 0).reverse)=W++[16] :=
      (List.cons.inj hcat).2
    have hr0 : r=0 := by
      by_cases hzero : r=0
      · exact hzero
      · have hr1 : r=1 := by omega
        have hWr : exitCarry W.reverse 1=1 := by
          have hu3 : (u::W).headD 0=3 := by
            change u=3
            omega
          simpa only [List.tail_cons] using hport hu3
        have hbad :
            List.zipWith (·+·) (digits N 1++[8+exitCarry N 1])
              (0::(digits N.reverse 0).reverse)=W++[16] := by
          simpa only [hr1,Nat.reduceAdd,Nat.reduceMod] using hres
        exact False.elim
          (nine_outlet_one_impossible N W hN hW hN17 hr1 hWr hbad)
    have hu2 : u=2 := by omega
    subst u
    have hfour : fourResidual N=W++[16] := by
      simpa only [fourResidual,hr0,Nat.reduceAdd,Nat.reduceMod] using hres
    have hWf : exitCarry W 0=1 := by
      simpa only [exitCarry,hr0,Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv] using hUf
    have hWne : W≠[] := by
      intro hnil
      rw [hnil] at hWf
      change (0:Nat)=1 at hWf
      omega
    have hN9 : N.headD 0≤9 := reverse_zero_head_upper N hr0
    have hLrange := aligned_reverse_zero_source_interval L hL hLr hN hr0
    have hfollow := four_residual_following_one N W hN hW hr0 hfour
    exact ⟨N,W,rfl,hN,hNne,hr0,hN9,hLne,hLrange.1,hLrange.2,
      hLf,hLr,(by simp only [hr0,Nat.add_zero]),hW,hWne,hWf,hfollow.2,hfour,hfollow.1⟩

abbrev FortyThreeFourFollowingTrace (Q : Nat → List Nat) : Prop :=
  (Q 43).tail.headD 0=4 →
    ∃ U : List Nat,
      Q 45=8::U ∧ bounded U ∧ U≠[] ∧
      exitCarry U.reverse 1=0 ∧ exitCarry U 0=1 ∧
      FourFollowingSources (Q 43).tail.tail U

/-- The entire phase47 and phase43 source traces remain unchanged.
Both suppliers identify U by the same literal Q45=8::U equation. The
conditional result excludes only the aligned-outlet1/U-head3 sub-arm,
and keeps the full shifted-nine residual of the surviving head4 arm. -/
theorem returning_phase43_four_following_sources
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) :
    Head12CompleteTrace Q ∧ FiftyHeadTrace Q ∧ FortySevenPortTrace Q ∧
      FortyThreeSixSourceTrace Q ∧ FortyThreeFourFollowingTrace Q := by
  have hprior := returning_phase47_following_ports Q h
  have hkeep := hprior.1
  have hsrc := returning_phase33_twelve_phase43_sources Q h hkeep.1
  have hsources := hsrc.2.2.2.2.2.2
  have hsourcesKeep := hsources
  obtain ⟨hKf,U,h45,hU,hUne,hUr,hS⟩ := hsources
  obtain ⟨h47a,h47b,h47c,U1,h45p,hU1,hUne1,hUr1,hUf,
    h46p,h47p,hU0,hU3,hU4,hU5,hU7⟩ := hprior.2.2
  have hsame : U1=U := (List.cons.inj (h45p.symm.trans h45)).2
  subst U1
  obtain ⟨h33,h31,h37,h40,h4145,h4650,hinner,hpre,hterm,hlate,hcouple⟩ := hkeep
  obtain ⟨h37tail,hrows,h43head,hKr,h44head,h44r,h43word,h44word,
    hc1,hc2,hc3,hc4⟩ := hlate
  obtain ⟨hEdges,U0,hb42,hb43,hb44,hb45,h41f,h42word,h42map,
    h43f,h43r,h44aligned,h44map,h45map,h45word0,
    hU0b,hU0ne,hU0r,h45r,h46word⟩ := h4145
  have hnew : FortyThreeFourFollowingTrace Q := by
    intro hK4
    obtain ⟨k,L,hK,hL,hk7,hc,hc3,hc4,hNal,hUfirst,hmap⟩ := hS
    have hk4 : k=4 := by
      simpa only [hK,List.headD_cons] using hK4
    subst k
    have hLr : exitCarry L.reverse 0=1 := hc4 rfl
    have hLf : exitCarry L 0=0 := by
      simpa only [hK,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hKf
    have hN : bounded (N152CarrySeparation.NeutralRunInverse.aligned L 0 0) := by
      intro x hx
      apply hb44 x
      rw [h44word]
      apply List.mem_cons_of_mem 12
      rw [hNal]
      exact List.mem_cons_of_mem _ hx
    have hfull : phase44AfterTwelve
        (N152CarrySeparation.NeutralRunInverse.aligned (4::L) 0 0)=U++[16] := by
      simpa only [hK] using hmap
    have hfour := phase44_four_following_sources L U
      hL hN hLr hLf hU hUne hUf hU3 hfull
    refine ⟨U,h45,hU,hUne,hUr,hUf,?_⟩
    simpa only [hK,List.tail_cons] using hfour
  exact ⟨hprior.1,hprior.2.1,hprior.2.2,hsourcesKeep,hnew⟩

#print axioms phase44_four_following_sources
#print axioms returning_phase43_four_following_sources
end PhaseFortyThreeFourFollowingSources
end UniformCapLeftTailDynamics
