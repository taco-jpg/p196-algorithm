import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseThirtyThreeTwelveEarlierLowSecond
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseThirtyThreeTwelveCoupledTrace

/-! The same phase12-terminal2/head4 preimage sharpens the second9 source.
The complete phase32 terminal16 and phase34 terminal10 equations force the
actual phase35 third cell below3, hence the first complete late row. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseThirtyThreeTwelveSources PhaseThirtyThreeTwelvePreimage
open PhaseThirtyThreeTwelveEarlierSources PhaseThirtyThreeTwelveEarlierLowSecond
open PhaseThirtyThreeTwelveCoupledTrace PhaseThirtyThreeTwelveFortyFiveHeads
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseThirtyThreeSecondNineLowSources

private theorem phase32_ten_head_upper
    (M K : List Nat) (hM : bounded M) (hMne : M≠[]) (hKne : K≠[])
    (hmap : phase32AfterSecond M 10 1=K++[16]) : K.headD 0≤10 := by
  cases M with
  | nil => exact False.elim (hMne rfl)
  | cons m N =>
    cases K with
    | nil => exact False.elim (hKne rfl)
    | cons k A =>
      let q := exitCarry (m::N).reverse 0
      have hq : q≤1 := exit_bound (m::N).reverse 0 (by decide)
        (fun x hx => hM x (List.mem_reverse.mp hx))
      have hcell : (m+1)%10+(10+q)%10=k := by
        have hh := congrArg (fun X : List Nat => X.headD 0) hmap
        simpa only [phase32AfterSecond,digits,List.cons_append,
          List.zipWith_cons_cons,List.headD_cons,q] using hh
      have hpad : (10+q)%10=q := by omega
      have hm : (m+1)%10<10 := Nat.mod_lt _ (by decide)
      rw [hpad] at hcell
      simp only [List.headD_cons]
      omega

/-- Both terminal equations are kept. The source K is shared by the
phase32 output and the phase34 aligned input, so its head cannot be
replaced by an independently selected local carry. -/
theorem phase32_ten_source_head_bound
    (M K L J : List Nat)
    (hM : bounded M) (hMne : M≠[]) (hK : bounded K) (hKne : K≠[])
    (hL : bounded L) (hKr : exitCarry K.reverse 1=1)
    (hLword : L=N152CarrySeparation.NeutralRunInverse.aligned K 1 1)
    (hmap32 : phase32AfterSecond M 10 1=K++[16])
    (hmap34 : phase34AfterFive (0::L)=(5::J)++[10]) :
    J.headD 0≤2 := by
  have hupper := phase32_ten_head_upper M K hM hMne hKne hmap32
  cases K with
  | nil => exact False.elim (hKne rfl)
  | cons k A =>
    have hk10 : k≤10 := by simpa only [List.headD_cons] using hupper
    have hA : bounded A := by
      intro x hx
      exact hK x (List.mem_cons_of_mem k hx)
    let q := exitCarry A.reverse 1
    have hq : q≤1 := exit_bound A.reverse 1 (by decide)
      (fun x hx => hA x (List.mem_reverse.mp hx))
    have hkq : (k+q)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,q] using hKr
    have hkcases : k=9 ∨ k=10 := by omega
    let l := (k+1)%10+(k+q)%10
    let N := N152CarrySeparation.NeutralRunInverse.aligned A ((k+1)/10) 1
    have hl : l≤2 := by
      dsimp only [l]
      rcases hkcases with hk9|hk10
      · have hq1 : q=1 := by omega
        simp only [hk9,hq1,Nat.reduceAdd,Nat.reduceMod]
        decide
      · rw [hk10]
        omega
    have hLform : L=l::N := by
      simpa only [aligned_cons,l,N,q] using hLword
    have hN : bounded N := by
      intro x hx
      apply hL x
      rw [hLform]
      exact List.mem_cons_of_mem l hx
    have hNq : exitCarry N.reverse 1≤1 := exit_bound N.reverse 1 (by decide)
      (fun x hx => hN x (List.mem_reverse.mp hx))
    have hLr : exitCarry L.reverse 1=0 := by
      rw [hLform]
      simp only [List.reverse_cons,exit_append,exitCarry]
      exact Nat.div_eq_of_lt (by omega)
    have hwhole : exitCarry (0::L).reverse 1=0 := by
      simp only [List.reverse_cons,exit_append,exitCarry,hLr,
        Nat.zero_add,Nat.zero_div]
    have hhi := ffba_twelve_nine_nine_reverse_digits_cons 0 L 1
    have hraw := hmap34
    unfold phase34AfterFive at hraw
    rw [hwhole,hhi,hLr] at hraw
    have hh := congrArg (fun X : List Nat => X.tail.headD 0) hraw
    cases J with
    | nil => simp only [List.headD_nil]; omega
    | cons j W =>
      have hlmod : l%10=l := Nat.mod_eq_of_lt (by omega)
      have hj : l=j := by
        simpa only [hLform,digits,Nat.zero_add,Nat.add_zero,
          Nat.zero_div,Nat.zero_mod,Nat.reduceAdd,Nat.reduceDiv,
          Nat.reduceMod,List.cons_append,List.zipWith_cons_cons,
          List.tail_cons,List.headD_cons,hlmod] using hh
      simp only [List.headD_cons]
      omega

abbrev SecondNineLowConsequences (Q : Nat → List Nat) : Prop :=
  (Q 35).tail.tail.headD 0≤2 ∧ exitCarry (Q 35).tail.tail.reverse 1=0 ∧
    (Q 37).tail.headD 0=6 ∧ (Q 39).headD 0=11 ∧
    (Q 40).headD 0=2 ∧ (Q 41).headD 0=10 ∧ (Q 42).headD 0=1

/-- The original phase12 terminal2 premise and every complete trace are
retained. This selects the first late row only on the actual head4/second9
branch; it is not a classification of freely chosen local words. -/
theorem returning_phase12_two_head4_second9_low_sources
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h4 : (Q 31).headD 0=4) (h9 : (Q 33).tail.headD 0=9) :
    PhaseTwentySevenThirtyOneTrace Q (Q 27) ∧ Head12CompleteTrace Q ∧
      HeadFourJoinedWords Q ∧ SecondNineLowConsequences Q := by
  have hcomplete := returning_phase33_head12_complete_coupling Q h
  obtain ⟨h27,_,hpre,s,hs,hhead,_,_,hlo⟩ :=
    returning_phase12_two_head12_earlier_low_second Q h P hrow12 hcomplete.1
  have hs0 : s=0 := by omega
  have hjoined := hlo hs0
  have hkeep := hjoined
  obtain ⟨v,Y,u,L,b,K,x,S,w,M,h29,hY,h30,hL,hLword,h31,hearlier,hlen,
    hmap30,h33joined,hK,hKne,hS,hSne,hxdiv,hMword,hM,hMne,h32,hSf,
    hfour,hq1,hwdiv,hmap32,hlenS,hlenM⟩ := hjoined
  have hb9 : b=9 := by
    simpa only [h33joined,List.tail_cons,List.headD_cons] using h9
  subst b
  have hw10 : w=10 := by
    rcases hfour with ⟨_,_,hw,_,_⟩|⟨_,_,_,_,hb⟩|⟨_,_,_,_,hb⟩
    · exact hw
    · omega
    · omega
  have hmap32ten : phase32AfterSecond M 10 1=K++[16] := by
    simpa only [hw10] using hmap32
  obtain ⟨T,h33,_,_,_,hterms,_⟩ := hpre
  obtain ⟨b',K',u',L',s',J,V,hTb,hK',hKne',hLword',hL',h34,h35,
    hJ,hJne,hrows,hKf,hJf,h36,h37,hV,hVne,hVtailne,hVhead,hVlo,
    hVhi,hVr,hVnine,hcut34,hcut36,hJK,hVJ⟩ := hterms
  have hsame : b'::K'=9::K := by
    have hh := List.cons.inj (h33.symm.trans h33joined)
    simpa only [hTb] using hh.2
  have hbeq : b'=9 := (List.cons.inj hsame).1
  have hKeq : K'=K := (List.cons.inj hsame).2
  subst b'
  subst K'
  have hsource : exitCarry K.reverse 1=1 ∧ u'=0 ∧ s'=5 := by
    rcases hrows with ⟨_,hc,hu,hs,_⟩|⟨hb,_,_,_,_⟩|⟨hb,_,_,_,_⟩
    · exact ⟨hc,hu,hs⟩
    · omega
    · omega
  have hL34 : L'=N152CarrySeparation.NeutralRunInverse.aligned K 1 1 := by
    simpa only [Nat.reduceAdd,Nat.reduceDiv] using hLword'
  have hmap34 : phase34AfterFive (0::L')=(5::J)++[10] := by
    simpa only [hsource.2.1,hsource.2.2] using hcut34
  have hjlow := phase32_ten_source_head_bound M K L' J
    hM hMne hK hKne hL' hsource.1 hL34 hmap32ten hmap34
  have he0 : exitCarry J.reverse 1=0 := by
    cases J with
    | nil => exact False.elim (hJne rfl)
    | cons j A =>
      have hj : j≤2 := by simpa only [List.headD_cons] using hjlow
      have hA : bounded A := by
        intro z hz
        exact hJ z (List.mem_cons_of_mem j hz)
      have hq : exitCarry A.reverse 1≤1 := exit_bound A.reverse 1 (by decide)
        (fun z hz => hA z (List.mem_reverse.mp hz))
      simp only [List.reverse_cons,exit_append,exitCarry]
      exact Nat.div_eq_of_lt (by omega)
  have hv6 : V.headD 0=6 := by
    simpa only [hsource.2.2,he0,Nat.reduceMul,Nat.add_zero,Nat.reduceSub] using hVhead
  have hw6 : (Q 37).tail.headD 0=6 := by
    simpa only [h37,List.tail_cons] using hv6
  have hcompleteKeep := hcomplete
  obtain ⟨_,_,_,_,_,_,_,_,_,hlate,_⟩ := hcomplete
  obtain ⟨_,hlaterows,_⟩ := hlate
  have hlateheads : (Q 39).headD 0=11 ∧ (Q 40).headD 0=2 ∧
      (Q 41).headD 0=10 ∧ (Q 42).headD 0=1 := by
    rcases hlaterows with
      ⟨hw,ha,_,hd,_,hx,_,hy,_⟩|⟨hw,ha,_,hd,_,hx,_,hy,_⟩|
      ⟨hw,ha,_,hd,_,hx,_,hy,_⟩|⟨hw,ha,_,hd,_,hx,_,hy,_⟩
    · exact ⟨ha,hd,hx,hy⟩
    · exact False.elim ((by decide : (6:Nat)≠7) (hw6.symm.trans hw))
    · exact False.elim ((by decide : (6:Nat)≠8) (hw6.symm.trans hw))
    · exact False.elim ((by decide : (6:Nat)≠9) (hw6.symm.trans hw))
  refine ⟨h27,hcompleteKeep,hkeep,?_,?_,hw6,hlateheads⟩
  · simpa only [h35,List.tail_cons] using hjlow
  · simpa only [h35,List.tail_cons] using he0

#print axioms phase32_ten_source_head_bound
#print axioms returning_phase12_two_head4_second9_low_sources
end PhaseThirtyThreeSecondNineLowSources
end UniformCapLeftTailDynamics
