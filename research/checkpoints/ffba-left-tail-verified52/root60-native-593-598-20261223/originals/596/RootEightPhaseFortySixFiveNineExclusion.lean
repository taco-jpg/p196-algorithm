import P196.UniformCapLeftTailDynamics.RootEightPhaseFortySevenFollowingPorts

/-! An actual Q45-tail prefix5,9 is incompatible with the complete
phase46 inner word and the real phase47 reverse inlet1 outlet1.
Every suffix remains literal; no preceding K43 classification is used. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFortySixFiftyComplete PhaseFortySixInnerWord
open PhaseThirtyThreeTwelveCoupledTrace PhaseFiftyHeadExclusion
open PhaseFortySevenFollowingPorts
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseFortySixFiveNineExclusion

def elevenNineResidual (N : List Nat) : List Nat :=
  List.zipWith (·+·) (digits N 1++[4+exitCarry N 1])
    (((9+exitCarry N.reverse 1)%10)::(digits N.reverse 1).reverse)

private theorem phase46_eleven_nine_factor
    (N : List Nat) (hN : bounded N) :
    phase46Prefix (11::9::N)=
      9::(1+exitCarry (9::N).reverse 1)::elevenNineResidual N := by
  have h9N : bounded (9::N) := by
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · decide
    · exact hN x hx
  have hc : exitCarry (9::N).reverse 1≤1 :=
    exit_bound (9::N).reverse 1 (by decide) (fun x hx => h9N x (List.mem_reverse.mp hx))
  have hq : (11+exitCarry (9::N).reverse 1)/10=1 := by omega
  have hm : (11+exitCarry (9::N).reverse 1)%10=
      1+exitCarry (9::N).reverse 1 := by omega
  have hrev : exitCarry (11::9::N).reverse 1=1 := by
    simpa only [List.reverse_cons,exit_append,exitCarry] using hq
  have hd11 : digits (11::9::N).reverse 1=
      digits (9::N).reverse 1++[1+exitCarry (9::N).reverse 1] := by
    rw [List.reverse_cons,digits_append]
    change digits (9::N).reverse 1++[(11+exitCarry (9::N).reverse 1)%10]=
      digits (9::N).reverse 1++[1+exitCarry (9::N).reverse 1]
    rw [hm]
  have hhi11 : (digits (11::9::N).reverse 1).reverse=
      (1+exitCarry (9::N).reverse 1)::(digits (9::N).reverse 1).reverse := by
    rw [hd11]
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.singleton_append]
  have hhi9 : (digits (9::N).reverse 1).reverse=
      ((9+exitCarry N.reverse 1)%10)::(digits N.reverse 1).reverse := by
    simp only [List.reverse_cons,digits_append,digits,List.reverse_append,
      List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append]
  simp only [phase46Prefix,elevenNineResidual,hrev,hhi11,hhi9,digits,exitCarry,
    List.cons_append,List.zipWith_cons_cons,
    Nat.zero_add,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]

/-- The complete residual includes the terminal4 plus the actual
forward outlet. N=[] is permitted; no output suffix nonemptiness
or chosen reverse carry is assumed. -/
theorem phase46_eleven_nine_reverse_zero
    (N A : List Nat) (hN : bounded N) (hA : bounded A)
    (hmap : A=phase46Prefix (11::9::N)) :
    A=9::(1+exitCarry (9::N).reverse 1)::elevenNineResidual N ∧
      exitCarry A.reverse 1=0 := by
  have hword := hmap.trans (phase46_eleven_nine_factor N hN)
  let c := exitCarry (9::N).reverse 1
  let R := elevenNineResidual N
  have h9N : bounded (9::N) := by
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · decide
    · exact hN x hx
  have hc : c≤1 := exit_bound (9::N).reverse 1 (by decide)
    (fun x hx => h9N x (List.mem_reverse.mp hx))
  have hR : bounded R := by
    intro x hx
    apply hA x
    rw [hword]
    exact List.mem_cons_of_mem 9 (List.mem_cons_of_mem _ hx)
  have hr : exitCarry R.reverse 1≤1 := exit_bound R.reverse 1 (by decide)
    (by simpa [bounded] using hR)
  have hq : (1+c+exitCarry R.reverse 1)/10=0 :=
    Nat.div_eq_of_lt (by omega)
  have htail : exitCarry ((1+c)::R).reverse 1=0 := by
    simpa only [List.reverse_cons,exit_append,exitCarry] using hq
  have hq9 : (9+exitCarry ((1+c)::R).reverse 1)/10=0 := by rw [htail]
  have hzero : exitCarry A.reverse 1=0 := by
    rw [hword]
    simpa only [c,R,List.reverse_cons,exit_append,exitCarry] using hq9
  exact ⟨hword,hzero⟩

abbrev FortyFiveFiveNineTrace (Q : Nat → List Nat) : Prop :=
  ∀ U : List Nat, Q 45=8::U →
    U.headD 0=5 → U.tail.headD 0≠9

/-- The original complete coupled and phase46--50 traces remain.
The selected U is identified with every proposed witness by its
literal Q45 equality before either following carry is used. -/
theorem returning_phase45_five_nine_exclusion
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) :
    Head12CompleteTrace Q ∧ FiftyHeadTrace Q ∧ FortySevenPortTrace Q ∧
      FortyFiveFiveNineTrace Q := by
  have hprior := returning_phase47_following_ports Q h
  have hkeep := hprior.1
  have h4650 := hkeep.2.2.2.2.2.1
  obtain ⟨hEdges,U0,h45old,hU0,hU0ne,hU0r,h45r,h46old,
    h46,h47,h48,h49,h50,h46map,h47f,h47r,h48word,h48map,
    h49f,h49r,h50word,h50map⟩ := h4650
  obtain ⟨h47a,h47b,h47c,U,h45,hU,hUne,hUr,hUf,
    h46p,h47p,hU0head,hU3,hU4,hU5,hU7⟩ := hprior.2.2
  have hnew : FortyFiveFiveNineTrace Q := by
    intro V h45V hV5 hV9
    have hsame : V=U := (List.cons.inj (h45V.symm.trans h45)).2
    subst V
    cases U with
    | nil =>
      have hz : (0:Nat)=5 := by simpa only [List.headD_nil] using hV5
      omega
    | cons u W =>
      have hu5 : u=5 := by simpa only [List.headD_cons] using hV5
      subst u
      cases W with
      | nil =>
        have hz : (0:Nat)=9 := by
          simpa only [List.tail_cons,List.headD_nil] using hV9
        omega
      | cons w T =>
        have hw9 : w=9 := by
          simpa only [List.tail_cons,List.headD_cons] using hV9
        subst w
        have hWrev : exitCarry (9::T).reverse 1=1 := by
          simpa only [List.tail_cons] using hU5 (by rfl)
        have hT : bounded T := by
          intro x hx
          exact hU x (List.mem_cons_of_mem 5 (List.mem_cons_of_mem 9 hx))
        have hTrle : exitCarry T.reverse 1≤1 := exit_bound T.reverse 1 (by decide)
          (by simpa [bounded] using hT)
        have h9q : (9+exitCarry T.reverse 1)/10=1 := by
          simpa only [List.reverse_cons,exit_append,exitCarry] using hWrev
        have hTr : exitCarry T.reverse 1=1 := by omega
        let N := N152CarrySeparation.NeutralRunInverse.aligned T 0 1
        have hVword :
            N152CarrySeparation.NeutralRunInverse.aligned (5::9::T) 0 1=
              11::9::N := by
          simp only [aligned_cons,hWrev,hTr,N,
            Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
        have hN : bounded N := by
          intro x hx
          apply h46 x
          rw [h46p,hVword]
          exact List.mem_append_left _ (List.mem_cons_of_mem 11
            (List.mem_cons_of_mem 9 hx))
        have hactual : Q 47=phase46Prefix (11::9::N) := by
          simpa only [hVword] using h47p
        have hzero := (phase46_eleven_nine_reverse_zero N (Q 47)
          hN h47 hactual).2
        omega
  exact ⟨hprior.1,hprior.2.1,hprior.2.2,hnew⟩

#print axioms phase46_eleven_nine_reverse_zero
#print axioms returning_phase45_five_nine_exclusion
end PhaseFortySixFiveNineExclusion
end UniformCapLeftTailDynamics
