import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortyOneFortyFiveComplete
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFifteenTwelveNineNineLater

/-! The complete phase40 and phase42 words bound the actual tail after
the phase43 second cell4. Both original terminal cells remain premises. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFortyHeadExclusion PhaseFortyOneFortyFiveComplete
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseFortyThreeFourTailUpper

private def phase40AfterTwelve (B : List Nat) : List Nat :=
  List.zipWith (·+·) (digits B 1++[4+exitCarry B 1])
    ((2+exitCarry B.reverse 1)::(digits B.reverse 1).reverse)

private def phase42AfterTwelve (N : List Nat) : List Nat :=
  List.zipWith (·+·) (digits N 1++[2+exitCarry N 1])
    ((2+exitCarry N.reverse 0)::(digits N.reverse 0).reverse)

private theorem phase40_two_twelve_factor
    (B : List Nat) (hBr : exitCarry B.reverse 1≤1) :
    phase40Prefix (2::12::B)=10::5::phase40AfterTwelve B := by
  have hc : exitCarry B.reverse 1=0 ∨ exitCarry B.reverse 1=1 := by omega
  rcases hc with hc | hc
  all_goals
    have htwo := ffba_twelve_nine_nine_reverse_digits_cons 2 (12::B) 1
    have htwelve := ffba_twelve_nine_nine_reverse_digits_cons 12 B 1
    unfold phase40Prefix phase40AfterTwelve
    rw [htwo,htwelve]
    simp only [digits,List.reverse_cons,exit_append,exitCarry,hc,
      List.cons_append,List.zipWith_cons_cons,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]

private theorem phase42_one_twelve_factor
    (N : List Nat) (hNr : exitCarry N.reverse 0≤1) :
    phase42Prefix (1::12::N)=6::4::phase42AfterTwelve N := by
  have hc : exitCarry N.reverse 0=0 ∨ exitCarry N.reverse 0=1 := by omega
  rcases hc with hc | hc
  all_goals
    have hone := ffba_twelve_nine_nine_reverse_digits_cons 1 (12::N) 0
    have htwelve := ffba_twelve_nine_nine_reverse_digits_cons 12 N 0
    unfold phase42Prefix phase42AfterTwelve
    rw [hone,htwelve]
    simp only [digits,List.reverse_cons,exit_append,exitCarry,hc,
      List.cons_append,List.zipWith_cons_cons,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]

private theorem aligned_reverse_one_head_cases
    (c g : Nat) (hc : c≤12) (hg : g≤1) (hout : (c+g)/10=1) :
    c%10+(c+g)%10≤5 ∨ c%10+(c+g)%10=9 := by
  have hlo : 9≤c := by omega
  have hccases : c=9 ∨ c=10 ∨ c=11 ∨ c=12 := by omega
  have hgc : g=0 ∨ g=1 := by omega
  rcases hccases with rfl | rfl | rfl | rfl
  · rcases hgc with rfl | rfl
    · exact False.elim ((by decide : ((9:Nat)+0)/10≠1) hout)
    · decide
  · rcases hgc with rfl | rfl <;> decide
  · rcases hgc with rfl | rfl <;> decide
  · rcases hgc with rfl | rfl <;> decide

private theorem phase42_residual_head_upper
    (n r q : Nat) (hn : n≤5 ∨ n=9) (hr : r≤1) (hq : q≤1)
    (hrq : r=(n+q)/10) :
    (n+1)%10+2+r≤8 := by
  rcases hn with hn | rfl
  · have hnq : n+q<10 := Nat.lt_of_le_of_lt
      (Nat.add_le_add hn hq) (by decide : 5+1<10)
    have hr0 : r=0 := hrq.trans (Nat.div_eq_of_lt hnq)
    have hn1 : n+1<10 := Nat.lt_of_le_of_lt
      (Nat.add_le_add_right hn 1) (by decide : 5+1<10)
    rw [hr0,Nat.mod_eq_of_lt hn1]
    simpa only [Nat.add_zero,Nat.reduceAdd] using
      Nat.add_le_add_right (Nat.add_le_add_right hn 1) 2
  · simp only [Nat.reduceAdd,Nat.reduceMod,Nat.zero_add]
    exact Nat.le_trans (Nat.add_le_add_left hr 2) (by decide : 2+1≤8)

/-- The complete terminal10 equation bounds the same residual C.
The empty B case has residual [8]; no nonempty suffix is assumed. -/
theorem phase40_twelve_source_head_upper
    (B C : List Nat) (hB : bounded B)
    (hmap40 : phase40Prefix (2::12::B)=(10::5::C)++[10]) :
    C.headD 0≤12 := by
  have hBr : exitCarry B.reverse 1≤1 := exit_bound B.reverse 1 (by decide)
    (fun a ha => hB a (List.mem_reverse.mp ha))
  have hfactor := phase40_two_twelve_factor B hBr
  have hres := congrArg (fun A : List Nat => A.tail.tail) (hfactor.symm.trans hmap40)
  change phase40AfterTwelve B=C++[10] at hres
  cases C with
  | nil => decide
  | cons c R =>
    have hh := congrArg (fun A : List Nat => A.headD 0) hres
    cases B with
    | nil =>
      have hc : (8:Nat)=c := by
        simpa [phase40AfterTwelve,digits,exitCarry] using hh
      change c≤12
      rw [← hc]
      decide
    | cons b T =>
      have hc : (b+1)%10+2+exitCarry (b::T).reverse 1=c := by
        simpa only [phase40AfterTwelve,digits,List.cons_append,
          List.zipWith_cons_cons,List.headD_cons,Nat.add_assoc] using hh
      have hm : (b+1)%10≤9 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
      have hu : (b+1)%10+2+exitCarry (b::T).reverse 1≤12 := by
        calc
          (b+1)%10+2+exitCarry (b::T).reverse 1≤9+2+1 :=
            Nat.add_le_add (Nat.add_le_add_right hm 2) hBr
          _=12 := by decide
      change c≤12
      exact hc ▸ hu

/-- Actual reverse inlet1 on C and the full terminal4 equation bound
the same L. In the empty C case the residual [5] contradicts terminal4. -/
theorem phase42_four_tail_head_upper
    (C N L : List Nat) (hC : bounded C) (hN : bounded N)
    (hCr : exitCarry C.reverse 1=1) (hChead : C.headD 0≤12)
    (hNword : N=N152CarrySeparation.NeutralRunInverse.aligned C 0 1)
    (hmap42 : phase42Prefix (1::12::N)=(6::4::L)++[4]) :
    L.headD 0≤8 := by
  have hNr : exitCarry N.reverse 0≤1 := exit_bound N.reverse 0 (by decide)
    (fun a ha => hN a (List.mem_reverse.mp ha))
  have hfactor := phase42_one_twelve_factor N hNr
  have hres := congrArg (fun A : List Nat => A.tail.tail) (hfactor.symm.trans hmap42)
  change phase42AfterTwelve N=L++[4] at hres
  cases C with
  | nil =>
    change N=[] at hNword
    rw [hNword] at hres
    have hz : (5:Nat)=4 := by
      simpa [phase42AfterTwelve,digits,exitCarry,List.getLastD_concat] using
        congrArg (fun A : List Nat => A.getLastD 0) hres
    exact False.elim ((by decide : (5:Nat)≠4) hz)
  | cons c R =>
    change c≤12 at hChead
    have hR : bounded R := by
      intro a ha
      exact hC a (List.mem_cons_of_mem c ha)
    let g := exitCarry R.reverse 1
    have hg : g≤1 := exit_bound R.reverse 1 (by decide)
      (fun a ha => hR a (List.mem_reverse.mp ha))
    have hout : (c+g)/10=1 := by
      simpa only [g,List.reverse_cons,exit_append,exitCarry] using hCr
    let n := c%10+(c+g)%10
    let D := N152CarrySeparation.NeutralRunInverse.aligned R (c/10) 1
    have hn : n≤5 ∨ n=9 := aligned_reverse_one_head_cases c g hChead hg hout
    have hNshape : N=n::D := hNword.trans (by
      simpa only [n,D,g,Nat.add_zero] using aligned_cons c R 0 1)
    have hD : bounded D := by
      intro a ha
      apply hN a
      rw [hNshape]
      exact List.mem_cons_of_mem n ha
    let q := exitCarry D.reverse 0
    let r := exitCarry N.reverse 0
    have hq : q≤1 := exit_bound D.reverse 0 (by decide)
      (fun a ha => hD a (List.mem_reverse.mp ha))
    have hrq : r=(n+q)/10 := by
      simp only [r,q,hNshape,List.reverse_cons,exit_append,exitCarry]
    have hu : (n+1)%10+2+r≤8 :=
      phase42_residual_head_upper n r q hn hNr hq hrq
    cases L with
    | nil => decide
    | cons l T =>
      have hh := congrArg (fun A : List Nat => A.headD 0) hres
      have hl : (n+1)%10+2+r=l := by
        simpa only [phase42AfterTwelve,hNshape,digits,List.cons_append,
          List.zipWith_cons_cons,List.headD_cons,r,Nat.add_assoc] using hh
      change l≤8
      exact hl ▸ hu

end PhaseFortyThreeFourTailUpper
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeFourTailUpper.phase40_twelve_source_head_upper
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeFourTailUpper.phase42_four_tail_head_upper
