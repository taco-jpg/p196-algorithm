import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSixSources
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortySevenFollowingPorts

/-! The actual phase43 head5/following-one arm retains its complete
phase44 terminal16. The following aligned tail has the true inlet1;
the next source rows keep both real reverse carries. -/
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

namespace PhaseFortyThreeFiveOneSources

def fiveOneResidual (N : List Nat) : List Nat :=
  List.zipWith (·+·) (digits N 1++[8+exitCarry N 1])
    ((1+exitCarry N.reverse 0)::(digits N.reverse 0).reverse)

def FiveOneRows (l c n r w : Nat) : Prop :=
  (l=13 ∧ c=1 ∧ n=7 ∧ r=0 ∧ w=9) ∨
  (l=14 ∧ c=0 ∧ n=8 ∧ r=0 ∧ w=10) ∨
  (l=18 ∧ c=0 ∧ n=16 ∧ r=1 ∧ w=9) ∨
  (l=18 ∧ c=1 ∧ n=17 ∧ r=1 ∧ w=10)

private theorem phase44_eleven_factor
    (N : List Nat) (hN : bounded N) :
    phase44AfterTwelve (11::N)=5::fiveOneResidual N := by
  have hr : exitCarry N.reverse 0≤1 := exit_bound N.reverse 0 (by decide)
    (by simpa [bounded] using hN)
  have hq : (11+exitCarry N.reverse 0)/10=1 := by omega
  have hm : (11+exitCarry N.reverse 0)%10=1+exitCarry N.reverse 0 := by omega
  have hrev : exitCarry (11::N).reverse 0=1 := by
    simpa only [List.reverse_cons,exit_append,exitCarry] using hq
  have hhi : (digits (11::N).reverse 0).reverse=
      (1+exitCarry N.reverse 0)::(digits N.reverse 0).reverse := by
    simp only [List.reverse_cons,digits_append,digits,List.reverse_append,
      List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append,hm]
  simp only [phase44AfterTwelve,fiveOneResidual,hrev,hhi,digits,exitCarry,
    List.cons_append,List.zipWith_cons_cons,
    Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]

private theorem reverse_one_one_head_lower
    (W : List Nat) (hW : bounded W) (hWne : W≠[])
    (hWr : exitCarry W.reverse 1=1) :
    9≤W.headD 0 := by
  cases W with
  | nil => exact False.elim (hWne rfl)
  | cons w R =>
    have hR : bounded R := by
      intro x hx
      exact hW x (List.mem_cons_of_mem w hx)
    have hc : exitCarry R.reverse 1≤1 := exit_bound R.reverse 1 (by decide)
      (by simpa [bounded] using hR)
    have hq : (w+exitCarry R.reverse 1)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hWr
    change 9≤w
    omega

private theorem five_one_residual_head
    (N W : List Nat) (hNne : N≠[]) (hWne : W≠[])
    (hmap : fiveOneResidual N=W++[16]) :
    W.headD 0=(N.headD 0+1)%10+1+exitCarry N.reverse 0 := by
  cases N with
  | nil => exact False.elim (hNne rfl)
  | cons n D =>
    cases W with
    | nil => exact False.elim (hWne rfl)
    | cons w R =>
      have hh := congrArg (fun X : List Nat => X.headD 0) hmap
      simpa only [fiveOneResidual,digits,List.cons_append,
        List.zipWith_cons_cons,List.headD_cons,Nat.add_assoc] using hh.symm

private theorem five_one_source_rows
    (l c n r w d : Nat)
    (hl : l≤18) (hc : c≤1) (hlq : (l+c)/10=1)
    (hn : n=l%10+(l+c)%10) (hn18 : n≤18)
    (hd : d≤1) (hr : r=(n+d)/10)
    (hw : w=(n+1)%10+1+r) (hw9 : 9≤w) :
    FiveOneRows l c n r w := by
  have hlc10 : 10≤l+c := by omega
  have hlc20 : l+c<20 := by omega
  have hrle : r≤1 := by omega
  have hl10 : 10≤l := by
    by_cases h : 10≤l
    · exact h
    · have hl9 : l=9 := by omega
      have hc1 : c=1 := by omega
      have hn9 : n=9 := by
        simpa only [hl9,hc1,Nat.reduceAdd,Nat.reduceMod] using hn
      simp only [hn9,Nat.reduceAdd,Nat.reduceMod] at hw
      omega
  have hlm : l%10=l-10 := by omega
  have hlcm : (l+c)%10=l+c-10 := by omega
  have hnlin : n+20=2*l+c := by
    rw [hlm,hlcm] at hn
    omega
  unfold FiveOneRows
  by_cases hnlt : n<9
  · have hnm : (n+1)%10=n+1 := Nat.mod_eq_of_lt (by omega)
    have hq : (n+d)/10=0 := Nat.div_eq_of_lt (by omega)
    have hr0 : r=0 := hr.trans hq
    have hwlin : w=n+2 := by rw [hnm,hr0] at hw; omega
    have hcases : (l=13 ∧ c=1 ∧ n=7) ∨ (l=14 ∧ c=0 ∧ n=8) := by omega
    rcases hcases with h13 | h14
    · exact Or.inl ⟨h13.1,h13.2.1,h13.2.2,hr0,by omega⟩
    · exact Or.inr (Or.inl ⟨h14.1,h14.2.1,h14.2.2,hr0,by omega⟩)
  · have hn10 : 10≤n := by
      by_cases h : n=9
      · simp only [h,Nat.reduceAdd,Nat.reduceMod] at hw
        omega
      · omega
    have hq : (n+d)/10=1 := by omega
    have hr1 : r=1 := hr.trans hq
    have hnm : (n+1)%10=n-9 := by omega
    have hwlin : w=n-7 := by rw [hnm,hr1] at hw; omega
    have hl18 : l=18 := by omega
    have hcCases : c=0 ∨ c=1 := by omega
    rcases hcCases with hc0 | hc1
    · exact Or.inr (Or.inr (Or.inl ⟨hl18,hc0,by omega,hr1,by omega⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hl18,hc1,by omega,hr1,by omega⟩))

private theorem nine_following_reverse_one
    (W : List Nat) (hW : bounded W)
    (hWr : exitCarry W.reverse 1=1) (hw9 : W.headD 0=9) :
    exitCarry W.tail.reverse 1=1 := by
  cases W with
  | nil =>
    have hz : (0:Nat)=9 := by simpa only [List.headD_nil] using hw9
    omega
  | cons w R =>
    have hR : bounded R := by
      intro x hx
      exact hW x (List.mem_cons_of_mem w hx)
    have hc : exitCarry R.reverse 1≤1 := exit_bound R.reverse 1 (by decide)
      (by simpa [bounded] using hR)
    have hw : w=9 := by simpa only [List.headD_cons] using hw9
    have hq : (w+exitCarry R.reverse 1)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hWr
    change exitCarry R.reverse 1=1
    omega

abbrev FiveOneSources (L U : List Nat) : Prop :=
  ∃ (l : Nat) (P N W : List Nat),
    L=l::P ∧ bounded L ∧ bounded P ∧
    exitCarry L 0=0 ∧ exitCarry L.reverse 0=1 ∧
    exitCarry P 1=0 ∧
    N=N152CarrySeparation.NeutralRunInverse.aligned L 0 0 ∧
    bounded N ∧ N≠[] ∧
    N=(l%10+(l+exitCarry P.reverse 0)%10)::
      N152CarrySeparation.NeutralRunInverse.aligned P 1 0 ∧
    U=5::W ∧ bounded W ∧ W≠[] ∧
    exitCarry W 0=1 ∧ exitCarry W.reverse 1=1 ∧
    FiveOneRows l (exitCarry P.reverse 0)
      (N.headD 0) (exitCarry N.reverse 0) (W.headD 0) ∧
    (W.headD 0=9 → exitCarry W.tail.reverse 1=1) ∧
    fiveOneResidual N=W++[16]

theorem phase44_five_one_sources
    (L U : List Nat) (hL : bounded L)
    (hN : bounded (N152CarrySeparation.NeutralRunInverse.aligned L 0 0))
    (hLr : exitCarry L.reverse 0=1) (hLf : exitCarry L 0=0)
    (hU : bounded U) (hUne : U≠[]) (hUf : exitCarry U 0=1)
    (hport : U.headD 0=5 → exitCarry U.tail.reverse 1=1)
    (hmap : phase44AfterTwelve
      (N152CarrySeparation.NeutralRunInverse.aligned (5::L) 0 0)=U++[16]) :
    FiveOneSources L U := by
  let N := N152CarrySeparation.NeutralRunInverse.aligned L 0 0
  have h5word :
      N152CarrySeparation.NeutralRunInverse.aligned (5::L) 0 0=11::N := by
    simpa only [N,hLr,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using
      aligned_cons 5 L 0 0
  have hmap11 : phase44AfterTwelve (11::N)=U++[16] := by
    simpa only [h5word] using hmap
  cases U with
  | nil => exact False.elim (hUne rfl)
  | cons u W =>
    have hcat : 5::fiveOneResidual N=u::(W++[16]) := by
      simpa only [List.cons_append] using
        (phase44_eleven_factor N hN).symm.trans hmap11
    have hu5 : u=5 := (List.cons.inj hcat).1.symm
    have hfull : fiveOneResidual N=W++[16] := (List.cons.inj hcat).2
    have hWr : exitCarry W.reverse 1=1 := by
      have hu : (u::W).headD 0=5 := by simpa only [List.headD_cons] using hu5
      simpa only [List.tail_cons] using hport hu
    have hW : bounded W := by
      intro x hx
      exact hU x (List.mem_cons_of_mem u hx)
    have hWf : exitCarry W 0=1 := by
      simpa only [exitCarry,hu5,Nat.reduceAdd,Nat.reduceDiv] using hUf
    have hWne : W≠[] := by
      intro hnil
      rw [hnil] at hWf
      change (0:Nat)=1 at hWf
      omega
    have hlength : N.length+1=W.length+1 := by
      simpa [fiveOneResidual,digits_length] using congrArg List.length hfull
    have hNne : N≠[] := by
      intro hnil
      rw [hnil] at hlength
      have hWlen : W.length=0 := by
        simp only [List.length_nil] at hlength
        omega
      exact hWne (List.length_eq_zero.mp hWlen)
    have hW9 := reverse_one_one_head_lower W hW hWne hWr
    have hfirst := five_one_residual_head N W hNne hWne hfull
    cases L with
    | nil =>
      have hnil : N=[] := by rfl
      exact False.elim (hNne hnil)
    | cons l P =>
      have hl18 : l≤18 := hL l List.mem_cons_self
      have hP : bounded P := by
        intro x hx
        exact hL x (List.mem_cons_of_mem l hx)
      let c := exitCarry P.reverse 0
      have hc : c≤1 := exit_bound P.reverse 0 (by decide)
        (by simpa [bounded] using hP)
      have hlq : (l+c)/10=1 := by
        simpa only [c,List.reverse_cons,exit_append,exitCarry] using hLr
      let n := l%10+(l+c)%10
      let D := N152CarrySeparation.NeutralRunInverse.aligned P (l/10) 0
      have hNshape : N=n::D := by
        simpa only [N,n,D,c,Nat.add_zero] using aligned_cons l P 0 0
      have hNhead : N.headD 0=n := by
        rw [hNshape]
        rfl
      have hn18 : n≤18 := by
        apply hN
        change n∈N
        rw [hNshape]
        exact List.mem_cons_self
      have hD : bounded D := by
        intro x hx
        apply hN x
        change x∈N
        rw [hNshape]
        exact List.mem_cons_of_mem _ hx
      have hd : exitCarry D.reverse 0≤1 := exit_bound D.reverse 0 (by decide)
        (by simpa [bounded] using hD)
      have hNrq : exitCarry N.reverse 0=(n+exitCarry D.reverse 0)/10 := by
        simp only [hNshape,List.reverse_cons,exit_append,exitCarry]
      have hw : W.headD 0=(n+1)%10+1+exitCarry N.reverse 0 := by
        simpa only [hNhead] using hfirst
      have hrows := five_one_source_rows l c n (exitCarry N.reverse 0)
        (W.headD 0) (exitCarry D.reverse 0)
        hl18 hc hlq rfl hn18 hd hNrq hw hW9
      have hl10 : 10≤l := by
        rcases hrows with h13 | h14 | h180 | h181
        · omega
        · omega
        · omega
        · omega
      have hld : l/10=1 := by omega
      have hPf : exitCarry P 1=0 := by
        simpa only [exitCarry,Nat.add_zero,hld] using hLf
      have hNshape1 : N=(l%10+(l+exitCarry P.reverse 0)%10)::
          N152CarrySeparation.NeutralRunInverse.aligned P 1 0 := by
        simpa only [n,D,c,hld] using hNshape
      have hrowsN : FiveOneRows l (exitCarry P.reverse 0)
          (N.headD 0) (exitCarry N.reverse 0) (W.headD 0) := by
        simpa only [hNhead,c] using hrows
      exact ⟨l,P,N,W,rfl,hL,hP,hLf,hLr,hPf,rfl,hN,hNne,hNshape1,
        (by simp only [hu5]),hW,hWne,hWf,hWr,hrowsN,
        nine_following_reverse_one W hW hWr,hfull⟩

abbrev FortyThreeFiveOneTrace (Q : Nat → List Nat) : Prop :=
  (Q 43).tail.headD 0=5 →
    exitCarry (Q 43).tail.tail.reverse 0=1 →
    ∃ U : List Nat,
      Q 45=8::U ∧ bounded U ∧ U≠[] ∧
      exitCarry U.reverse 1=0 ∧ exitCarry U 0=1 ∧
      FiveOneSources (Q 43).tail.tail U

/-- Both suppliers identify the same actual Q45 tail once. The real
following reverse inlet0 outlet1 is the explicit conditional premise;
the preceding complete predicates remain in the conclusion. -/
theorem returning_phase43_five_one_sources
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) :
    Head12CompleteTrace Q ∧ FiftyHeadTrace Q ∧ FortySevenPortTrace Q ∧
      FortyThreeSixSourceTrace Q ∧ FortyThreeFiveOneTrace Q := by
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
  have hnew : FortyThreeFiveOneTrace Q := by
    intro hK5 hnext1
    obtain ⟨k,L,hK,hL,hk7,hc,hc3,hc4,hNal,hUfirst,hmap⟩ := hS
    have hk5 : k=5 := by
      simpa only [hK,List.headD_cons] using hK5
    subst k
    have hLr : exitCarry L.reverse 0=1 := by
      simpa only [hK,List.tail_cons] using hnext1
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
        (N152CarrySeparation.NeutralRunInverse.aligned (5::L) 0 0)=U++[16] := by
      simpa only [hK] using hmap
    have hone := phase44_five_one_sources L U
      hL hN hLr hLf hU hUne hUf hU5 hfull
    refine ⟨U,h45,hU,hUne,hUr,hUf,?_⟩
    simpa only [hK,List.tail_cons] using hone
  exact ⟨hprior.1,hprior.2.1,hprior.2.2,hsourcesKeep,hnew⟩

#print axioms phase44_five_one_sources
#print axioms returning_phase43_five_one_sources
end PhaseFortyThreeFiveOneSources
end UniformCapLeftTailDynamics
