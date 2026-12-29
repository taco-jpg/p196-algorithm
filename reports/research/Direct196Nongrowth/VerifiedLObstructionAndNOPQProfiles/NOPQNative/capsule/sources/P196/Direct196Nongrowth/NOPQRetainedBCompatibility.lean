import P196.Direct196Nongrowth.NOPQMixedSixthProfiles
import P196.Direct196Nongrowth.FirstJSixColumnImmediatePCuts
import P196.Direct196Nongrowth.FirstJSixColumnImmediateOCuts
import P196.Direct196Nongrowth.FirstJSixColumnImmediateNCuts

/-! Reuses the retained finite pair data to supply the compiled physical B-row
profile. No inverse, rank computation, Q phase, or following carry is assumed. -/
namespace P196.Direct196Nongrowth.NOPQRetainedBCompatibility
open DecimalDigits FoldedDecimal SevenColumnProjection
open P196.Direct196Nongrowth.NOPQMixedSixthProfiles
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem checked_B_OP :
    Direct196Nongrowth.FirstJSixColumnImmediatePCuts.survivingOPPairs.all
      (fun z => decide (z.2 = [8,14,13,9,4,2] →
        z.1 = [17,9,7,9,9,5])) = true := by
  decide +kernel

private theorem checked_B_NO :
    Direct196Nongrowth.FirstJSixColumnImmediateOCuts.survivingNOPairs.all
      (fun z => decide (z.2 = [17,9,7,9,9,5] →
        z.1 = [8,7,17,16,18,14])) = true := by
  decide +kernel

private theorem checked_B_MN :
    Direct196Nongrowth.FirstJSixColumnImmediateNCuts.survivingMNPairs.all
      (fun z => decide (z.2 = [8,7,17,16,18,14] →
        z.1 = [16,15,15,14,18,9])) = true := by
  decide +kernel

private theorem retained_B_prefixes
    (m n o p : List Nat)
    (hOP : (o,p) ∈ Direct196Nongrowth.FirstJSixColumnImmediatePCuts.survivingOPPairs)
    (hNO : (n,o) ∈ Direct196Nongrowth.FirstJSixColumnImmediateOCuts.survivingNOPairs)
    (hMN : (m,n) ∈ Direct196Nongrowth.FirstJSixColumnImmediateNCuts.survivingMNPairs)
    (hB : p = [8,14,13,9,4,2]) :
    o = [17,9,7,9,9,5] ∧ n = [8,7,17,16,18,14] ∧
      m = [16,15,15,14,18,9] := by
  have hO : o = [17,9,7,9,9,5] :=
    (of_decide_eq_true ((List.all_eq_true.mp checked_B_OP) (o,p) hOP)) hB
  have hN : n = [8,7,17,16,18,14] :=
    (of_decide_eq_true ((List.all_eq_true.mp checked_B_NO) (n,o) hNO)) hO
  have hM : m = [16,15,15,14,18,9] :=
    (of_decide_eq_true ((List.all_eq_true.mp checked_B_MN) (m,n) hMN)) hN
  exact ⟨hO, hN, hM⟩

/-- The retained pair data and SAME maps provide every inlet of the physical
full16 theorem. The Q predecessor may have either retained growth phase. -/
theorem retained_B_sixth_profiles
    (p o n m : Nat → Nat) (W : Nat)
    (hp : Admissible W p) (ho : Admissible W o)
    (hn : Admissible (W + 1) n) (hW : 6 < W)
    (hPZero : carry p W = 0) (hOGrow : carry o W = 1)
    (hNZero : carry n (W + 1) = 0)
    (hPO : ∀ i, i < W → nextColumns p W i = o i)
    (hON : ∀ i, i < W + 1 → nextColumns o W i = n i)
    (hNM : ∀ i, i < W + 1 → nextColumns n (W + 1) i = m i)
    (hOP : (wordPrefix o 6, wordPrefix p 6) ∈
      Direct196Nongrowth.FirstJSixColumnImmediatePCuts.survivingOPPairs)
    (hNO : (wordPrefix n 6, wordPrefix o 6) ∈
      Direct196Nongrowth.FirstJSixColumnImmediateOCuts.survivingNOPairs)
    (hMN : (wordPrefix m 6, wordPrefix n 6) ∈
      Direct196Nongrowth.FirstJSixColumnImmediateNCuts.survivingMNPairs)
    (hB : wordPrefix p 6 = [8,14,13,9,4,2]) :
    carry p 7 = 1 ∧ carry o (W - 6) = carry o 7 ∧
    NineProfiles (p 6) (o 6) (n 6) (carry p (W - 7)) (carry o 7) := by
  obtain ⟨hO, hN, hM⟩ := retained_B_prefixes
    (wordPrefix m 6) (wordPrefix n 6) (wordPrefix o 6) (wordPrefix p 6)
    hOP hNO hMN hB
  have hp4 : p 4 = 4 :=
    congrArg (fun w : List Nat => w.getD 4 0) hB
  have hp5 : p 5 = 2 :=
    congrArg (fun w : List Nat => w.getD 5 0) hB
  have ho5 : o 5 = 5 :=
    congrArg (fun w : List Nat => w.getD 5 0) hO
  have hn4 : n 4 = 18 :=
    congrArg (fun w : List Nat => w.getD 4 0) hN
  have hn5 : n 5 = 14 :=
    congrArg (fun w : List Nat => w.getD 5 0) hN
  have hm5 : m 5 = 9 :=
    congrArg (fun w : List Nat => w.getD 5 0) hM
  exact sixth_profiles_from_retained_B p o n W hp ho hn hW
    hPZero hOGrow hNZero
    (hPO 5 (by omega)) (hPO 6 hW) (hON 6 (by omega))
    (by simpa only [hm5] using hNM 5 (by omega))
    ⟨hp4, hp5, ho5, hn4, hn5⟩

end P196.Direct196Nongrowth.NOPQRetainedBCompatibility
