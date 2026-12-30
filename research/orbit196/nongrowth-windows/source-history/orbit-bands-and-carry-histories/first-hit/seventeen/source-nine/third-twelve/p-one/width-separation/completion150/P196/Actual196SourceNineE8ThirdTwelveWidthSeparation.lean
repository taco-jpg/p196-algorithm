import P196.Actual196SourceNineE8ThirdTwelvePZeroObstruction

/-!
The six surviving p=1 prefixes need thirteen separated columns.
Widths seven through twelve contradict reflected columns. At width thirteen
the seventh column is central and even, so its retained bit w is one.
The original SAME B -> A -> P hypotheses are copied without alteration.
The original seven-column coupling and p=0 exclusion are reused as proved;
no inverse search or original first-hit entrance is repeated or asserted.
-/
namespace Actual196SourceNineE8ThirdTwelveWidthSeparation

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection Direct196Overflow SevenColumn Agent124.FastPred

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem reflected_pone_width
    (L a b w : Nat) (q : Nat → Nat)
    (hL : 7≤L) (hq : Admissible L q) (hw : w<2)
    (hp : wordPrefix q 7=[18,11,12,8+9*a,8+9*b,0,9+9*w]) :
    13≤L ∧ (L=13 → w=1) := by
  have h1 : q 1=11 := congrArg (fun s : List Nat => s.getD 1 0) hp
  have h2 : q 2=12 := congrArg (fun s : List Nat => s.getD 2 0) hp
  have h3 : q 3=8+9*a := congrArg (fun s : List Nat => s.getD 3 0) hp
  have h4 : q 4=8+9*b := congrArg (fun s : List Nat => s.getD 4 0) hp
  have h5 : q 5=0 := congrArg (fun s : List Nat => s.getD 5 0) hp
  have h6 : q 6=9+9*w := congrArg (fun s : List Nat => s.getD 6 0) hp
  have hwide : 13≤L := by
    by_cases h : 13≤L
    · exact h
    · have casesL : L=7 ∨ L=8 ∨ L=9 ∨ L=10 ∨ L=11 ∨ L=12 := by omega
      rcases casesL with rfl | rfl | rfl | rfl | rfl | rfl
      · have hm := hq.2.2.2.1 1 (by decide)
        change q 1=q 5 at hm
        rw [h1,h5] at hm
        omega
      · have hm := hq.2.2.2.1 1 (by decide)
        change q 1=q 6 at hm
        rw [h1,h6] at hm
        omega
      · have hm := hq.2.2.2.1 2 (by decide)
        change q 2=q 6 at hm
        rw [h2,h6] at hm
        omega
      · have hm := hq.2.2.2.1 3 (by decide)
        change q 3=q 6 at hm
        rw [h3,h6] at hm
        omega
      · have hm := hq.2.2.2.1 4 (by decide)
        change q 4=q 6 at hm
        rw [h4,h6] at hm
        omega
      · have hm := hq.2.2.2.1 5 (by decide)
        change q 5=q 6 at hm
        rw [h5,h6] at hm
        omega
  refine ⟨hwide,?_⟩
  intro heq
  subst L
  have hcenter : q 6 % 2=0 := hq.2.2.2.2 6 (by decide) (by decide)
  rw [h6] at hcenter
  omega

theorem actual_pone_prefix_width
    (t L a b w : Nat) (d : Nat → Nat)
    (hL : 7≤L) (hw : w<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 7=[18,11,12,8+9*a,8+9*b,0,9+9*w]) :
    13≤L ∧ (L=13 → w=1) := by
  exact reflected_pone_width L a b w (columnSum d L) hL
    (canonical_admissible _ _ _ hd) hw hp

theorem source_nine_eight_third_twelve_same_width_separation
    (t L : Nat) (P A B : Nat → Nat) (K J : Nat)
    (hL : 8 ≤ L)
    (hA : Canonical (orbit 196 (t-1)) A K) (hKL : K+1 = L)
    (hmapA : ∀ i, i < L →
      nextColumns (columnSum A K) K i = columnSum P L i)
    (hoA : DecimalDigits.carry (columnSum A K) K = 1)
    (hpA : wordPrefix (columnSum A K) 6 = [9,11,5,11,16,8])
    (hP6 : columnSum P L 6 = 18)
    (hB : Canonical (orbit 196 (t-2)) B J) (hJK : J+1 = K)
    (hmapB : ∀ i, i < K →
      nextColumns (columnSum B J) J i = columnSum A K i)
    (hoB : DecimalDigits.carry (columnSum B J) J = 1)
    (hBzero : columnSum B J 0 = 18) (hB2 : columnSum B J 2 = 12) :
    13≤J ∧ (J=13 → columnSum B J 6=18) := by
  obtain ⟨_hA6,hJ8,p,a,b,w,hp,ha,hb,hw,_hap,_hpab,_hwpb,hprefix,_ports⟩ :=
    Actual196SourceNineE8ThirdTwelveCoupling.source_nine_eight_third_twelve_same_seven
      t L P A B K J hL hA hKL hmapA hoA hpA hP6 hB hJK hmapB hoB hBzero hB2
  have hpOne : p=1 := by
    apply Actual196SourceNineE8ThirdTwelvePZeroObstruction.actual_eighteen_third_twelve_first_one
      (t-2) J p a b 0 w B (by omega) hp ha hb (by decide) hw
      (Nat.zero_le b) (Nat.zero_le w) hB
    simpa only [Nat.mul_zero] using hprefix
  have hprefixOne : wordPrefix (columnSum B J) 7=
      [18,11,12,8+9*a,8+9*b,0,9+9*w] := by
    simpa only [hpOne,Nat.mul_one,Nat.reduceAdd] using hprefix
  obtain ⟨hwide,hcenter⟩ := actual_pone_prefix_width
    (t-2) J a b w B (by omega) hw hB hprefixOne
  refine ⟨hwide,?_⟩
  intro hJ
  have hwOne := hcenter hJ
  have h6 : columnSum B J 6=9+9*w :=
    congrArg (fun s : List Nat => s.getD 6 0) hprefixOne
  omega

#print axioms actual_pone_prefix_width
#print axioms source_nine_eight_third_twelve_same_width_separation

end Actual196SourceNineE8ThirdTwelveWidthSeparation
