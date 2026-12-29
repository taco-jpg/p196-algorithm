import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyOneThreeHeadSources

/-! The actual phase21 head-three arm has second entry five.
The complete phase22 map first gives second zero or five; the existing
same-word phase20 obstruction removes zero. The whole head-state parent
and all terminal-bearing physical records are retained.
SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseTwentyPrefix PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyOneThreeSixExclusion PhaseTwentyOneThreeHeadSources
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseTwentyOneThreeSecondSources

private theorem phase22_three_seven_cell (a r z : Nat)
    (hr : r≤1) (hz : z≤1) (har : a+r<10)
    (he : (a+(a+r))%10+(6+(a+(a+r)+z)/10)=7) :
    (a=0 ∧ r=1) ∨ (a=5 ∧ r=0) := by
  let g : Nat := a+(a+r)
  change g%10+(6+(g+z)/10)=7 at he
  have hg : g≤18 := by dsimp [g]; omega
  have hq : (g+z)/10≤1 := by omega
  have hqCases : (g+z)/10=0 ∨ (g+z)/10=1 := by omega
  rcases hqCases with hq0 | hq1
  · rw [hq0] at he
    have hg10 : g<10 := by omega
    rw [Nat.mod_eq_of_lt hg10] at he
    have hg1 : a+(a+r)=1 := by change g=1; omega
    exact Or.inl ⟨by omega,by omega⟩
  · rw [hq1] at he
    have hm : g%10=0 := by omega
    have hgCases : g=0 ∨ g=10 := by omega
    rcases hgCases with hg0 | hg10
    · have hz10 : 10≤z := by omega
      omega
    · have hg10' : a+(a+r)=10 := hg10
      exact Or.inr ⟨by omega,by omega⟩

theorem phase22_three_seven_sources
    (D Z : List Nat) (hD : bounded D)
    (hU : bounded (N152CarrySeparation.NeutralRunInverse.aligned D 0 1))
    (hhead : D.headD 0=3) (hr : exitCarry D.tail.reverse 1=0)
    (hmap : phase22Prefix
      (N152CarrySeparation.NeutralRunInverse.aligned D 0 1)=10::7::Z) :
    phase22Prefix
      (N152CarrySeparation.NeutralRunInverse.aligned D 0 1)=10::7::Z ∧
      ∃ T, bounded T ∧
        ((D=3::0::T ∧ exitCarry T.reverse 1=1) ∨
         (D=3::5::T ∧ exitCarry T.reverse 1=0)) := by
  refine ⟨hmap,?_⟩
  cases D with
  | nil =>
    have hz : (0 : Nat)=3 := by simpa only [List.headD_nil] using hhead
    exact False.elim ((by decide : (0 : Nat)≠3) hz)
  | cons a R =>
    have ha : a=3 := by simpa only [List.headD_cons] using hhead
    subst a
    have hR : bounded R := by
      intro x hx
      exact hD x (List.mem_cons_of_mem 3 hx)
    have hr0 : exitCarry R.reverse 1=0 := by
      simpa only [List.tail_cons] using hr
    have halign : N152CarrySeparation.NeutralRunInverse.aligned (3::R) 0 1=
        6::N152CarrySeparation.NeutralRunInverse.aligned R 0 1 := by
      rw [N152CarrySeparation.NeutralRunInverse.aligned_cons]
      simp only [hr0,Nat.add_zero,Nat.reduceMod,Nat.reduceDiv,Nat.reduceAdd]
    have hA : bounded (N152CarrySeparation.NeutralRunInverse.aligned R 0 1) := by
      intro x hx
      apply hU x
      rw [halign]
      exact List.mem_cons_of_mem 6 hx
    have hAr : exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned R 0 1).reverse 1≤1 :=
      exit_bound _ 1 (by decide)
        (fun x hx => hA x (List.mem_reverse.mp hx))
    have hm : (6+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned R 0 1).reverse 1)%10=
        6+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned R 0 1).reverse 1 :=
      Nat.mod_eq_of_lt (by omega)
    rw [halign] at hmap
    have hscan : paddedScan
        (6::N152CarrySeparation.NeutralRunInverse.aligned R 0 1) 0 1
        (4+exitCarry
          (6::N152CarrySeparation.NeutralRunInverse.aligned R 0 1).reverse 1) 4=
        10::7::Z := hmap
    rw [padded_scan_cons] at hscan
    have hcut : paddedScan
        (N152CarrySeparation.NeutralRunInverse.aligned R 0 1) 0 1
        (6+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned R 0 1).reverse 1) 4=
        7::Z := by
      simpa only [Nat.add_zero,Nat.reduceDiv,hm] using
        (List.cons.inj hscan).2
    cases R with
    | nil =>
      have hz := congrArg (fun L : List Nat => L.headD 0) hcut
      change (11 : Nat)=7 at hz
      exact False.elim ((by decide : (11 : Nat)≠7) hz)
    | cons a T =>
      have hT : bounded T := by
        intro x hx
        exact hR x (List.mem_cons_of_mem a hx)
      have ht : exitCarry T.reverse 1≤1 :=
        exit_bound T.reverse 1 (by decide)
          (fun x hx => hT x (List.mem_reverse.mp hx))
      have hab : (a+exitCarry T.reverse 1)/10=0 := by
        simpa only [List.reverse_cons,exit_append,exitCarry] using hr0
      have hab10 : a+exitCarry T.reverse 1<10 := by omega
      have ha10 : a<10 := by omega
      have haq : a/10=0 := Nat.div_eq_of_lt ha10
      have halign2 :
          N152CarrySeparation.NeutralRunInverse.aligned (a::T) 0 1=
          (a+(a+exitCarry T.reverse 1))::
            N152CarrySeparation.NeutralRunInverse.aligned T 0 1 := by
        rw [N152CarrySeparation.NeutralRunInverse.aligned_cons]
        simp only [Nat.add_zero,Nat.mod_eq_of_lt ha10,
          Nat.mod_eq_of_lt hab10,haq]
      have hE : bounded (N152CarrySeparation.NeutralRunInverse.aligned T 0 1) := by
        intro x hx
        apply hA x
        rw [halign2]
        exact List.mem_cons_of_mem (a+(a+exitCarry T.reverse 1)) hx
      have hEr : exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned T 0 1).reverse 1≤1 :=
        exit_bound _ 1 (by decide)
          (fun x hx => hE x (List.mem_reverse.mp hx))
      rw [halign2,padded_scan_cons] at hcut
      have he : (a+(a+exitCarry T.reverse 1))%10+
          (6+(a+(a+exitCarry T.reverse 1)+exitCarry
            (N152CarrySeparation.NeutralRunInverse.aligned T 0 1).reverse 1)/10)=7 := by
        simpa only [Nat.add_zero,List.reverse_cons,exit_append,exitCarry] using
          (List.cons.inj hcut).1
      have hrows := phase22_three_seven_cell a (exitCarry T.reverse 1)
        (exitCarry (N152CarrySeparation.NeutralRunInverse.aligned T 0 1).reverse 1)
        ht hEr hab10 he
      refine ⟨T,hT,?_⟩
      rcases hrows with ⟨ha0,ht1⟩|⟨ha5,ht0⟩
      · exact Or.inl ⟨by simp only [ha0],ht1⟩
      · exact Or.inr ⟨by simp only [ha5],ht0⟩

theorem phase19_head_three_second_five
    (Q : Nat → List Nat) (U : List Nat)
    (h19 : PhaseNineteenHeadTrace Q U)
    (h21 : (Q 21).headD 0=3) (h23 : (Q 23).headD 0=7) :
    PhaseNineteenHeadTrace Q U ∧
      ∃ T, bounded T ∧ Q 21=3::5::T ∧ exitCarry T.reverse 1=0 ∧
        Q 22=6::10::N152CarrySeparation.NeutralRunInverse.aligned T 0 1 := by
  refine ⟨h19,?_⟩
  have h20 := h19.2.1
  rcases h19.2.2 with ⟨ha11,hr19,_⟩|⟨_,_,h7⟩
  · rcases h20 with ⟨hW,_,hA,hm20,h22,_,_,hD,hm22,_,hheads⟩
    have hc : exitCarry (Q 21).tail.reverse 1=0 := by
      rcases hheads with ⟨_,h0⟩|⟨h7,_⟩
      · exact h0
      · exact False.elim ((by decide : (3 : Nat)≠7) (h21.symm.trans h7))
    have hWhead :
        (N152CarrySeparation.NeutralRunInverse.aligned (Q 19) 1 0).headD 0=3 := by
      cases he : Q 19 with
      | nil =>
        have hz : (0 : Nat)=11 := by
          simpa only [he,List.headD_nil] using ha11
        exact False.elim ((by decide : (0 : Nat)≠11) hz)
      | cons a R =>
        have ha : a=11 := by simpa only [he,List.headD_cons] using ha11
        have hr : exitCarry R.reverse 0=0 := by
          simpa only [he,List.tail_cons] using hr19
        rw [he,N152CarrySeparation.NeutralRunInverse.aligned_cons]
        simp only [List.headD_cons,ha,hr,Nat.add_zero,
          Nat.reduceAdd,Nat.reduceMod]
    cases he23 : Q 23 with
    | nil =>
      have hz : (0 : Nat)=7 := by simpa only [he23,List.headD_nil] using h23
      exact False.elim ((by decide : (0 : Nat)≠7) hz)
    | cons p Z =>
      have hp : p=7 := by simpa only [he23,List.headD_cons] using h23
      have hmap22 : phase22Prefix
          (N152CarrySeparation.NeutralRunInverse.aligned (Q 21) 0 1)=10::7::Z := by
        simpa only [h22,he23,hp] using hm22
      have hDb : bounded
          (N152CarrySeparation.NeutralRunInverse.aligned (Q 21) 0 1) := by
        simpa only [h22] using hD
      obtain ⟨_,T,hT,hrows⟩ :=
        phase22_three_seven_sources (Q 21) Z hA hDb h21 hc hmap22
      rcases hrows with ⟨hshape,ht1⟩|⟨hshape,ht0⟩
      · have hmap20 : phase20Prefix
            (N152CarrySeparation.NeutralRunInverse.aligned (Q 19) 1 0)=
            3::0::(T++[16]) := by
          simpa only [hshape,List.cons_append] using hm20
        exact False.elim (phase20_three_zero_impossible
          (N152CarrySeparation.NeutralRunInverse.aligned (Q 19) 1 0)
          (T++[16]) hW hWhead hmap20)
      · have h5r : exitCarry (5::T).reverse 1=0 := by
          simp only [List.reverse_cons,exit_append,exitCarry,ht0,
            Nat.reduceAdd,Nat.reduceDiv]
        have hAlign :
            N152CarrySeparation.NeutralRunInverse.aligned (Q 21) 0 1=
            6::10::N152CarrySeparation.NeutralRunInverse.aligned T 0 1 := by
          rw [hshape,N152CarrySeparation.NeutralRunInverse.aligned_cons,
            N152CarrySeparation.NeutralRunInverse.aligned_cons]
          simp only [h5r,ht0,Nat.add_zero,Nat.reduceAdd,
            Nat.reduceDiv,Nat.reduceMod]
        exact ⟨T,hT,hshape,ht0,h22.trans hAlign⟩
  · exact False.elim ((by decide : (3 : Nat)≠7) (h21.symm.trans h7))

theorem returning_head_three_second_five
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (h21 : (Q 21).headD 0=3) (h29 : (Q 29).headD 0≠9) :
    (PhaseNineteenHeadTrace Q (Q 18) ∧
      PhaseTwentyThreeTwentySevenTrace Q (Q 23) ∧
      PhaseTwentySevenThirtyOneTrace Q (Q 27) ∧
      (Q 19).headD 0=11 ∧ exitCarry (Q 19).tail.reverse 0=0 ∧
      (Q 21).headD 0=3 ∧ (Q 23).headD 0=7 ∧
      ((Q 27).headD 0=5 ∨ (Q 27).headD 0=7) ∧
      PhaseTwentyOneThreeLateRows Q) ∧
      ∃ T, bounded T ∧ Q 21=3::5::T ∧ exitCarry T.reverse 1=0 ∧
        Q 22=6::10::N152CarrySeparation.NeutralRunInverse.aligned T 0 1 := by
  have hParent := returning_head_three_correlated_sources Q h h21 h29
  refine ⟨hParent,?_⟩
  have hData := hParent
  rcases hData with ⟨h19,_,_,_,_,_,h23,_,_⟩
  exact (phase19_head_three_second_five Q (Q 18) h19 h21 h23).2

#print axioms phase22_three_seven_cell
#print axioms phase22_three_seven_sources
#print axioms phase19_head_three_second_five
#print axioms returning_head_three_second_five
end PhaseTwentyOneThreeSecondSources
end UniformCapLeftTailDynamics
