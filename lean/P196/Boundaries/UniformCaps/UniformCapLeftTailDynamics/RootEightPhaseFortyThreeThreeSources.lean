import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSixSources
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortySevenFollowingPorts

/-! The actual phase43 head3 arm keeps the complete phase44 terminal16.
Its same U begins9, so the genuine reverse inlet1 outlet0 restricts
the next source coefficient and both actual reverse carries. -/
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

namespace PhaseFortyThreeThreeSources

def threeResidual (N : List Nat) : List Nat :=
  List.zipWith (·+·) (digits N 0++[8+exitCarry N 0])
    ((6+exitCarry N.reverse 0)::(digits N.reverse 0).reverse)

def ThreeSourceRows (l c n r w : Nat) : Prop :=
  (l=0 ∧ c=0 ∧ n=0 ∧ r=0 ∧ w=6) ∨
  (l=0 ∧ c=1 ∧ n=1 ∧ r=0 ∧ w=7) ∨
  (l=1 ∧ c=0 ∧ n=2 ∧ r=0 ∧ w=8) ∨
  (l=1 ∧ c=1 ∧ n=3 ∧ r=0 ∧ w=9) ∨
  (l=5 ∧ c=0 ∧ n=10 ∧ r=1 ∧ w=7) ∨
  (l=5 ∧ c=1 ∧ n=11 ∧ r=1 ∧ w=8) ∨
  (l=6 ∧ c=0 ∧ n=12 ∧ r=1 ∧ w=9)

private theorem phase44_six_factor
    (N : List Nat) (hN : bounded N) :
    phase44AfterTwelve (6::N)=9::threeResidual N := by
  have hr : exitCarry N.reverse 0≤1 := exit_bound N.reverse 0 (by decide)
    (by simpa [bounded] using hN)
  have hq : (6+exitCarry N.reverse 0)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (6+exitCarry N.reverse 0)%10=6+exitCarry N.reverse 0 :=
    Nat.mod_eq_of_lt (by omega)
  have hrev : exitCarry (6::N).reverse 0=0 := by
    simpa only [List.reverse_cons,exit_append,exitCarry] using hq
  have hhi : (digits (6::N).reverse 0).reverse=
      (6+exitCarry N.reverse 0)::(digits N.reverse 0).reverse := by
    simp only [List.reverse_cons,digits_append,digits,List.reverse_append,
      List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append,hm]
  simp only [phase44AfterTwelve,threeResidual,hrev,hhi,digits,exitCarry,
    List.cons_append,List.zipWith_cons_cons,
    Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]

private theorem reverse_one_zero_head_upper
    (W : List Nat) (hWr : exitCarry W.reverse 1=0) :
    W.headD 0≤9 := by
  cases W with
  | nil => decide
  | cons w R =>
    have hq : (w+exitCarry R.reverse 1)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hWr
    change w≤9
    omega

private theorem three_residual_head
    (N W : List Nat) (hNne : N≠[]) (hWne : W≠[])
    (hmap : threeResidual N=W++[16]) :
    W.headD 0=N.headD 0%10+6+exitCarry N.reverse 0 := by
  cases N with
  | nil => exact False.elim (hNne rfl)
  | cons n D =>
    cases W with
    | nil => exact False.elim (hWne rfl)
    | cons w R =>
      have hh := congrArg (fun X : List Nat => X.headD 0) hmap
      simpa only [threeResidual,digits,List.cons_append,
        List.zipWith_cons_cons,List.headD_cons,Nat.add_zero,Nat.add_assoc] using hh.symm

private theorem three_source_rows
    (l c n r w d : Nat)
    (hl : l≤9) (hc : c≤1) (hn : n=2*l+c) (hn18 : n≤18)
    (hd : d≤1) (hr : r=(n+d)/10)
    (hw : w=n%10+6+r) (hw9 : w≤9) :
    ThreeSourceRows l c n r w := by
  have hcCases : c=0 ∨ c=1 := by omega
  unfold ThreeSourceRows
  by_cases hnlt : n<10
  · have hnm : n%10=n := Nat.mod_eq_of_lt hnlt
    have hn3 : n≤3 := by rw [hnm] at hw; omega
    have hq : (n+d)/10=0 := Nat.div_eq_of_lt (by omega)
    have hr0 : r=0 := hr.trans hq
    have hlCases : l=0 ∨ l=1 := by omega
    rcases hlCases with hl0 | hl1
    · rcases hcCases with hc0 | hc1
      · exact Or.inl ⟨hl0,hc0,by omega,hr0,by omega⟩
      · exact Or.inr (Or.inl ⟨hl0,hc1,by omega,hr0,by omega⟩)
    · rcases hcCases with hc0 | hc1
      · exact Or.inr (Or.inr (Or.inl ⟨hl1,hc0,by omega,hr0,by omega⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl
          ⟨hl1,hc1,by omega,hr0,by omega⟩)))
  · have hn10 : 10≤n := by omega
    have hq : (n+d)/10=1 := by omega
    have hr1 : r=1 := hr.trans hq
    have hnm : n%10=n-10 := by omega
    have hwlin : w=n-3 := by rw [hnm,hr1] at hw; omega
    have hn12 : n≤12 := by omega
    have hlCases : l=5 ∨ l=6 := by omega
    rcases hlCases with hl5 | hl6
    · rcases hcCases with hc0 | hc1
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨hl5,hc0,by omega,hr1,by omega⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨hl5,hc1,by omega,hr1,by omega⟩)))))
    · have hc0 : c=0 := by omega
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨hl6,hc0,by omega,hr1,by omega⟩)))))

private theorem nine_following_reverse_zero
    (W : List Nat) (hWr : exitCarry W.reverse 1=0)
    (hw9 : W.headD 0=9) :
    exitCarry W.tail.reverse 1=0 := by
  cases W with
  | nil =>
    have hz : (0:Nat)=9 := by simpa only [List.headD_nil] using hw9
    omega
  | cons w R =>
    have hw : w=9 := by simpa only [List.headD_cons] using hw9
    have hq : (w+exitCarry R.reverse 1)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hWr
    change exitCarry R.reverse 1=0
    omega

abbrev ThreeSources (L U : List Nat) : Prop :=
  ∃ (l : Nat) (P N W : List Nat),
    L=l::P ∧ bounded L ∧ bounded P ∧
    exitCarry L 0=0 ∧ exitCarry L.reverse 0=0 ∧
    N=N152CarrySeparation.NeutralRunInverse.aligned L 0 0 ∧
    bounded N ∧ N≠[] ∧
    N=(2*l+exitCarry P.reverse 0)::
      N152CarrySeparation.NeutralRunInverse.aligned P 0 0 ∧
    U=9::W ∧ bounded W ∧ W≠[] ∧
    exitCarry W 0=1 ∧ exitCarry W.reverse 1=0 ∧
    ThreeSourceRows l (exitCarry P.reverse 0)
      (N.headD 0) (exitCarry N.reverse 0) (W.headD 0) ∧
    (W.headD 0=9 → exitCarry W.tail.reverse 1=0) ∧
    threeResidual N=W++[16]

theorem phase44_three_sources
    (L U : List Nat) (hL : bounded L)
    (hN : bounded (N152CarrySeparation.NeutralRunInverse.aligned L 0 0))
    (hLr : exitCarry L.reverse 0=0) (hLf : exitCarry L 0=0)
    (hU : bounded U) (hUne : U≠[])
    (hUr : exitCarry U.reverse 1=0) (hUf : exitCarry U 0=1)
    (hmap : phase44AfterTwelve
      (N152CarrySeparation.NeutralRunInverse.aligned (3::L) 0 0)=U++[16]) :
    ThreeSources L U := by
  let N := N152CarrySeparation.NeutralRunInverse.aligned L 0 0
  have h3word :
      N152CarrySeparation.NeutralRunInverse.aligned (3::L) 0 0=6::N := by
    simpa only [N,hLr,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using
      aligned_cons 3 L 0 0
  have hmap6 : phase44AfterTwelve (6::N)=U++[16] := by
    simpa only [h3word] using hmap
  cases U with
  | nil => exact False.elim (hUne rfl)
  | cons u W =>
    have hcat : 9::threeResidual N=u::(W++[16]) := by
      simpa only [List.cons_append] using
        (phase44_six_factor N hN).symm.trans hmap6
    have hu9 : u=9 := (List.cons.inj hcat).1.symm
    have hfull : threeResidual N=W++[16] := (List.cons.inj hcat).2
    have hWr : exitCarry W.reverse 1=0 := by
      have hq : (9+exitCarry W.reverse 1)/10=0 := by
        simpa only [hu9,List.reverse_cons,exit_append,exitCarry] using hUr
      omega
    have hW : bounded W := by
      intro x hx
      exact hU x (List.mem_cons_of_mem u hx)
    have hWf : exitCarry W 0=1 := by
      simpa only [exitCarry,hu9,Nat.reduceAdd,Nat.reduceDiv] using hUf
    have hWne : W≠[] := by
      intro hnil
      rw [hnil] at hWr
      change (1:Nat)=0 at hWr
      omega
    have hlength : N.length+1=W.length+1 := by
      simpa [threeResidual,digits_length] using congrArg List.length hfull
    have hNne : N≠[] := by
      intro hnil
      rw [hnil] at hlength
      have hWlen : W.length=0 := by
        simp only [List.length_nil] at hlength
        omega
      exact hWne (List.length_eq_zero_iff.mp hWlen)
    have hW9 := reverse_one_zero_head_upper W hWr
    have hfirst := three_residual_head N W hNne hWne hfull
    cases L with
    | nil =>
      have hnil : N=[] := by rfl
      exact False.elim (hNne hnil)
    | cons l P =>
      have hP : bounded P := by
        intro x hx
        exact hL x (List.mem_cons_of_mem l hx)
      let c := exitCarry P.reverse 0
      have hc : c≤1 := exit_bound P.reverse 0 (by decide)
        (by simpa [bounded] using hP)
      have hlq : (l+c)/10=0 := by
        simpa only [c,List.reverse_cons,exit_append,exitCarry] using hLr
      have hl9 : l≤9 := by omega
      have hlc : l+c<10 := by omega
      have hlm : l%10=l := Nat.mod_eq_of_lt (by omega)
      have hlcm : (l+c)%10=l+c := Nat.mod_eq_of_lt hlc
      have hld : l/10=0 := Nat.div_eq_of_lt (by omega)
      have hadd : l+(l+c)=2*l+c := by omega
      have hNshape : N=(2*l+c)::
          N152CarrySeparation.NeutralRunInverse.aligned P 0 0 := by
        have hraw := aligned_cons l P 0 0
        change N=(l%10+(l+c)%10)::
          N152CarrySeparation.NeutralRunInverse.aligned P (l/10) 0 at hraw
        simpa only [hlm,hlcm,hld,hadd] using hraw
      have hNhead : N.headD 0=2*l+c := by
        rw [hNshape]
        rfl
      have hn18 : 2*l+c≤18 := by
        apply hN
        change (2*l+c)∈N
        rw [hNshape]
        exact List.mem_cons_self
      let D := N152CarrySeparation.NeutralRunInverse.aligned P 0 0
      have hD : bounded D := by
        intro x hx
        apply hN x
        change x∈N
        rw [hNshape]
        exact List.mem_cons_of_mem _ hx
      have hd : exitCarry D.reverse 0≤1 := exit_bound D.reverse 0 (by decide)
        (by simpa [bounded] using hD)
      have hNrq : exitCarry N.reverse 0=
          (2*l+c+exitCarry D.reverse 0)/10 := by
        simp only [hNshape,D,List.reverse_cons,exit_append,exitCarry]
      have hw : W.headD 0=(2*l+c)%10+6+exitCarry N.reverse 0 := by
        simpa only [hNhead] using hfirst
      have hrows := three_source_rows l c (2*l+c) (exitCarry N.reverse 0)
        (W.headD 0) (exitCarry D.reverse 0)
        hl9 hc rfl hn18 hd hNrq hw hW9
      have hrowsN : ThreeSourceRows l (exitCarry P.reverse 0)
          (N.headD 0) (exitCarry N.reverse 0) (W.headD 0) := by
        simpa only [hNhead,c] using hrows
      exact ⟨l,P,N,W,rfl,hL,hP,hLf,hLr,rfl,hN,hNne,hNshape,
        (by simp only [hu9]),hW,hWne,hWf,hWr,hrowsN,
        nine_following_reverse_zero W hWr,hfull⟩

abbrev FortyThreeThreeTrace (Q : Nat → List Nat) : Prop :=
  (Q 43).tail.headD 0=3 →
    ∃ U : List Nat,
      Q 45=8::U ∧ bounded U ∧ U≠[] ∧
      exitCarry U.reverse 1=0 ∧ exitCarry U 0=1 ∧
      ThreeSources (Q 43).tail.tail U

/-- The original complete predicates remain intact. Both suppliers
identify the same U through the literal Q45 word before the new
head3 consequence uses its actual reverse inlet1 outlet0. -/
theorem returning_phase43_three_sources
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) :
    Head12CompleteTrace Q ∧ FiftyHeadTrace Q ∧ FortySevenPortTrace Q ∧
      FortyThreeSixSourceTrace Q ∧ FortyThreeThreeTrace Q := by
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
  have hnew : FortyThreeThreeTrace Q := by
    intro hK3
    obtain ⟨k,L,hK,hL,hk7,hc,hc3,hc4,hNal,hUfirst,hmap⟩ := hS
    have hk3 : k=3 := by
      simpa only [hK,List.headD_cons] using hK3
    subst k
    have hLr : exitCarry L.reverse 0=0 := hc3 rfl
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
        (N152CarrySeparation.NeutralRunInverse.aligned (3::L) 0 0)=U++[16] := by
      simpa only [hK] using hmap
    have hthree := phase44_three_sources L U
      hL hN hLr hLf hU hUne hUr hUf hfull
    refine ⟨U,h45,hU,hUne,hUr,hUf,?_⟩
    simpa only [hK,List.tail_cons] using hthree
  exact ⟨hprior.1,hprior.2.1,hprior.2.2,hsourcesKeep,hnew⟩

#print axioms phase44_three_sources
#print axioms returning_phase43_three_sources
end PhaseFortyThreeThreeSources
end UniformCapLeftTailDynamics
