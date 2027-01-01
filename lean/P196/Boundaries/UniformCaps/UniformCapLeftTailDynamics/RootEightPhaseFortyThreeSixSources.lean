import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseThirtyThreeTwelveFortyFiveHeads

/-! A same-word source restriction after the established phase43 head6.
The complete phase44 terminal16 remains in the new source relation. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseThirtyThreeTwelvePreimage
open PhaseFortyHeadExclusion PhaseFortyOneFortyFiveComplete
open PhaseThirtyThreeTwelveFortyFiveHeads
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseFortyThreeSixSources

def phase44AfterTwelve (N : List Nat) : List Nat :=
  List.zipWith (·+·) (digits N 1++[8+exitCarry N 1])
    ((2+exitCarry N.reverse 0)::(digits N.reverse 0).reverse)

private theorem phase44_twelve_factor (N : List Nat) (hN : bounded N) :
    phase44Prefix (12::N)=8::phase44AfterTwelve N := by
  have hr : exitCarry N.reverse 0≤1 :=
    exit_bound N.reverse 0 (by decide) (by simpa [bounded] using hN)
  have hq : (12+exitCarry N.reverse 0)/10=1 := by omega
  have hm : (12+exitCarry N.reverse 0)%10=2+exitCarry N.reverse 0 := by omega
  have hlo : digits (12::N) 1=3::digits N 1 := by simp [digits]
  have hex : exitCarry (12::N) 1=exitCarry N 1 := by simp [exitCarry]
  have hhi : (digits (12::N).reverse 0).reverse=
      (2+exitCarry N.reverse 0)::(digits N.reverse 0).reverse := by
    simp [List.reverse_cons,digits_append,digits,hm]
  have hxr : exitCarry (12::N).reverse 0=1 := by
    simpa only [List.reverse_cons,exit_append,exitCarry] using hq
  simpa only [phase44Prefix,phase44AfterTwelve,hlo,hex,hhi,hxr,
    List.cons_append,List.zipWith_cons_cons,Nat.reduceAdd]

private theorem source_head_upper (k c q u : Nat)
    (hc : c≤1) (hkc : k+c<10)
    (hh : u=(2*k+c+1)%10+2+(2*k+c+q)/10) (hu : u≤9) :
    k≤7 ∧ (k=3 → c=0) ∧ (k=4 → c=1) := by
  have hn18 : 2*k+c≤18 := by omega
  have hk7 : k≤7 := by
    by_cases hklt : k<8
    · omega
    · have hk8 : 8≤k := by omega
      have hm : (2*k+c+1)%10=2*k+c-9 := by omega
      have hq : 1≤(2*k+c+q)/10 := by omega
      rw [hm] at hh
      omega
  refine ⟨hk7,?_,?_⟩
  · intro hk3
    have hlt : 2*k+c+1<10 := by omega
    have hm : (2*k+c+1)%10=7+c := by
      rw [Nat.mod_eq_of_lt hlt]
      omega
    rw [hm] at hh
    omega
  · intro hk4
    by_cases hc0 : c=0
    · have hlt : 2*k+c+1<10 := by omega
      have hm : (2*k+c+1)%10=9 := by
        rw [Nat.mod_eq_of_lt hlt]
        omega
      rw [hm] at hh
      omega
    · omega

abbrev SixTailSources (K U : List Nat) : Prop :=
  ∃ k : Nat, ∃ L : List Nat,
    K=k::L ∧ bounded L ∧ k≤7 ∧ exitCarry L.reverse 0≤1 ∧
    (k=3 → exitCarry L.reverse 0=0) ∧
    (k=4 → exitCarry L.reverse 0=1) ∧
    N152CarrySeparation.NeutralRunInverse.aligned K 0 0=
      (2*k+exitCarry L.reverse 0)::
        N152CarrySeparation.NeutralRunInverse.aligned L 0 0 ∧
    U.headD 0=(2*k+exitCarry L.reverse 0+1)%10+2+
      (2*k+exitCarry L.reverse 0+
        exitCarry (N152CarrySeparation.NeutralRunInverse.aligned L 0 0).reverse 0)/10 ∧
    phase44AfterTwelve
      (N152CarrySeparation.NeutralRunInverse.aligned K 0 0)=U++[16]

theorem phase44_twelve_source_upper
    (K U : List Nat) (hK : bounded K)
    (hN : bounded (N152CarrySeparation.NeutralRunInverse.aligned K 0 0))
    (hKr : exitCarry K.reverse 0=0) (hUne : U≠[])
    (hUr : exitCarry U.reverse 1=0)
    (hmap : phase44Prefix
      (12::N152CarrySeparation.NeutralRunInverse.aligned K 0 0)=(8::U)++[16]) :
    SixTailSources K U := by
  cases K with
  | nil =>
    have hh := congrArg (fun X : List Nat => X.getLastD 0) hmap
    simp only [List.getLastD_concat] at hh
    simp [N152CarrySeparation.NeutralRunInverse.aligned,phase44Prefix,digits,exitCarry] at hh
  | cons k L =>
    have hL : bounded L := by
      intro x hx
      exact hK x (List.mem_cons_of_mem k hx)
    let c := exitCarry L.reverse 0
    have hc : c≤1 :=
      exit_bound L.reverse 0 (by decide) (by simpa [bounded] using hL)
    have hkcq : (k+c)/10=0 := by
      simpa only [c,List.reverse_cons,exit_append,exitCarry] using hKr
    have hkc : k+c<10 := by omega
    have hkm : k%10=k := Nat.mod_eq_of_lt (by omega)
    have hkd : k/10=0 := Nat.div_eq_of_lt (by omega)
    have hkcm : (k+c)%10=k+c := Nat.mod_eq_of_lt hkc
    have hnword :
        N152CarrySeparation.NeutralRunInverse.aligned (k::L) 0 0=
          (2*k+c)::N152CarrySeparation.NeutralRunInverse.aligned L 0 0 := by
      have he := aligned_cons k L 0 0
      change N152CarrySeparation.NeutralRunInverse.aligned (k::L) 0 0=
        ((k+0)%10+(k+c)%10)::
          N152CarrySeparation.NeutralRunInverse.aligned L ((k+0)/10) 0 at he
      have hs : k+(k+c)=2*k+c := by omega
      simpa only [Nat.add_zero,hkm,hkd,hkcm,hs] using he
    have hcons : 8::phase44AfterTwelve
        (N152CarrySeparation.NeutralRunInverse.aligned (k::L) 0 0)=8::(U++[16]) := by
      simpa only [List.cons_append] using
        (phase44_twelve_factor
          (N152CarrySeparation.NeutralRunInverse.aligned (k::L) 0 0) hN).symm.trans hmap
    have hres := (List.cons.inj hcons).2
    cases U with
    | nil => exact False.elim (hUne rfl)
    | cons u W =>
      have huq : (u+exitCarry W.reverse 1)/10=0 := by
        simpa only [List.reverse_cons,exit_append,exitCarry] using hUr
      have hu : u≤9 := by omega
      have hh := congrArg (fun X : List Nat => X.headD 0) hres
      rw [hnword] at hh
      have he : (2*k+c+1)%10+
          (2+(2*k+c+
            exitCarry (N152CarrySeparation.NeutralRunInverse.aligned L 0 0).reverse 0)/10)=u := by
        simpa only [phase44AfterTwelve,digits,List.cons_append,
          List.zipWith_cons_cons,List.headD_cons,List.reverse_cons,exit_append,exitCarry] using hh
      have hfirst : u=(2*k+c+1)%10+2+
          (2*k+c+
            exitCarry (N152CarrySeparation.NeutralRunInverse.aligned L 0 0).reverse 0)/10 := by omega
      have hs := source_head_upper k c
        (exitCarry (N152CarrySeparation.NeutralRunInverse.aligned L 0 0).reverse 0)
        u hc hkc hfirst hu
      exact ⟨k,L,rfl,hL,hs.1,hc,hs.2.1,hs.2.2,hnword,hfirst,hres⟩

abbrev FortyThreeSixSourceTrace (Q : Nat → List Nat) : Prop :=
  exitCarry (Q 43).tail 0=0 ∧
  ∃ U : List Nat,
    Q 45=8::U ∧ bounded U ∧ U≠[] ∧ exitCarry U.reverse 1=0 ∧
    SixTailSources (Q 43).tail U

theorem returning_phase33_twelve_phase43_sources
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (h12 : (Q 33).headD 0=12) :
    PhaseThirtyOneThirtyEightTrace Q ∧
      PhaseThirtySevenFortyTerminalTrace Q ∧ FortyHeadTrace Q ∧
      FortyOneFortyFiveTrace Q ∧ Phase33TwelvePreimageTrace Q ∧
      TwelveLateTrace Q ∧ FortyThreeSixSourceTrace Q := by
  have hprior := returning_phase33_twelve_heads_through_fortyfive Q h h12
  have hlate := hprior.2.2.2.2.2
  obtain ⟨h37tail,hrows,h43head,hKr,h44head,h44r,h43word,h44word,
    hcouple1,hcouple2,hcouple3,hcouple4⟩ := hlate
  have hports := hprior.2.2.2.1
  obtain ⟨hEdges,U,hb42,hb43,hb44,hb45,h41f,h42word,h42map,h43f,h43r,
    h44aligned,h44map,h45map,h45word,hU,hUne,hUr,h45r,h46word⟩ := hports
  have hK : bounded (Q 43).tail := by
    intro x hx
    apply hb43 x
    rw [h43word]
    exact List.mem_cons_of_mem 6 hx
  have hN : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 43).tail 0 0) := by
    intro x hx
    apply hb44 x
    rw [h44word]
    exact List.mem_cons_of_mem 12 hx
  have hKf : exitCarry (Q 43).tail 0=0 := by
    rw [h43word] at h43f
    simpa only [exitCarry] using h43f
  have hmap : phase44Prefix
      (12::N152CarrySeparation.NeutralRunInverse.aligned (Q 43).tail 0 0)=
      (8::U)++[16] := by
    simpa only [h44word,h45word] using h44map
  have hs := phase44_twelve_source_upper (Q 43).tail U hK hN hKr hUne hUr hmap
  have hnew : FortyThreeSixSourceTrace Q := ⟨hKf,U,h45word,hU,hUne,hUr,hs⟩
  exact ⟨hprior.1,hprior.2.1,hprior.2.2.1,hprior.2.2.2.1,
    hprior.2.2.2.2.1,hprior.2.2.2.2.2,hnew⟩

#print axioms phase44_twelve_source_upper
#print axioms returning_phase33_twelve_phase43_sources
end PhaseFortyThreeSixSources
end UniformCapLeftTailDynamics
