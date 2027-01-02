import P196.Actual196NongrowthAdjacency.NonfullBLowFifthSeventhNine
import Lean.PrivateName

/-!
SOURCE_ONLY_UNCOMPILED.
The exact original grammar word is retained as an aligned s10 suffix.
The already supplied low-fifth history forces an additional intrinsic gap
and gives the true eighth-letter alternatives and their following letters.
-/
namespace P196.Actual196NongrowthAdjacency.NonfullBLowFifthNineTail

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection Direct196Overflow
open P196.Actual196NongrowthAdjacency.NonfullBSixthCoupling
open P196.Actual196NongrowthAdjacency.NonfullBSeventhCoupling
open P196.Actual196NongrowthAdjacency.NonfullBLowFifthSeventhNine

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

macro "nineTailOriginal[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.NonfullBLowFifthSeventhNine
  let owner := `P196.Actual196NongrowthAdjacency.NonfullBLowFifthSeventhNine
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

private theorem grammar_nine_tail
    (n : Nat) (z : List Nat)
    (member : z ∈ ZeroGapBSecond.language n ZeroGapBSecond.State.s10)
    (nine : z.getD 0 0=9) :
    ∃ k tail, n=k+1 ∧
      tail ∈ ZeroGapBSecond.language k ZeroGapBSecond.State.s10 ∧ z=9::tail := by
  cases n with
  | zero =>
    change z ∈ [[7,2]] at member
    have word := List.mem_singleton.mp member
    have seven : z.getD 0 0=7 := by rw [word]
    omega
  | succ k =>
    simp only [ZeroGapBSecond.language,ZeroGapBSecond.edges,
      List.flatMap_cons,List.flatMap_nil,List.append_nil] at member
    rcases List.mem_append.mp member with four | nineBranch
    · obtain ⟨tail,_memberTail,wordTail⟩ := List.mem_map.mp four
      have firstFour : z.getD 0 0=4 := by rw [←wordTail]
      omega
    · obtain ⟨tail,memberTail,wordTail⟩ := List.mem_map.mp nineBranch
      exact ⟨k,tail,rfl,memberTail,wordTail.symm⟩

theorem supplied_nonfull_B_low_fifth_nine_tail
    (t L m : Nat) (d e f g u v : Nat → Nat)
    (sixth : NonfullBSixthHistory t L m d e f g u v)
    (lowFifth : columnSum v (L-2) 4=
      1+9*DecimalDigits.carry (columnSum v (L-2)) (L-2-4)) :
    NonfullBSixthHistory t L m d e f g u v ∧
    columnSum v (L-2) 4=
      1+9*DecimalDigits.carry (columnSum v (L-2)) (L-2-4) ∧
    5≤m ∧ 19≤L ∧
    ∃ n z, m=n+5 ∧
      z ∈ ZeroGapBSecond.language n ZeroGapBSecond.State.s10 ∧
      wordPrefix (columnSum f L) (m+4)=2::17::14::9::9::9::9::z ∧
      ((columnSum f L 7=4 ∧ (columnSum f L 8=4 ∨ columnSum f L 8=7)) ∨
        (columnSum f L 7=7 ∧ columnSum f L 8=2) ∨ columnSum f L 7=9) := by
  have fifth := sixth.previous.previous
  have fourth := fifth.previous.previous
  have original := fourth.previous.1
  let qf := columnSum f L
  have fFiveNine := supplied_nonfull_B_second_sixth_nine t L m d e f g u v sixth
  have fSixNine := (supplied_nonfull_B_low_fifth_seventh_nine
    t L m d e f g u v sixth lowFifth).2.2
  obtain ⟨word,member,wordF⟩ := original.second_language
  have wordOne : word.getD 1 0=9 := by
    have value := ZeroGapBWhole.prefix_value qf (m+4) (2::17::word)
      wordF 3 (by have := original.gap; omega)
    change qf 3=word.getD 1 0 at value
    exact value.symm.trans fifth.second_fourth
  have wordTwo : word.getD 2 0=9 := by
    have value := ZeroGapBWhole.prefix_value qf (m+4) (2::17::word)
      wordF 4 (by have := original.gap; omega)
    change qf 4=word.getD 2 0 at value
    exact value.symm.trans sixth.second_fifth
  have wordThree : word.getD 3 0=9 := by
    have value := ZeroGapBWhole.prefix_value qf (m+4) (2::17::word)
      wordF 5 (by have := original.gap; omega)
    change qf 5=word.getD 3 0 at value
    exact value.symm.trans fFiveNine
  obtain ⟨n,z,length,memberZ,wordZ⟩ := nineTailOriginal[grammar_after_three_nines_tail]
    m word original.gap member wordOne wordTwo wordThree
  have value6 := ZeroGapBWhole.prefix_value qf (m+4) (2::17::word)
    wordF 6 (by have := original.gap; omega)
  change qf 6=word.getD 4 0 at value6
  rw [wordZ] at value6
  have head6 : qf 6=z.getD 0 0 := value6
  have headNine : z.getD 0 0=9 := head6.symm.trans fSixNine
  obtain ⟨k,tail,step,memberTail,wordTail⟩ := grammar_nine_tail n z memberZ headNine
  have newLength : m=k+5 := by omega
  have gap : 5≤m := by omega
  have wide : 19≤L := by
    have := original.width_bound
    omega
  have newWord : wordPrefix qf (m+4)=2::17::14::9::9::9::9::tail := by
    rw [wordF,wordZ,wordTail]
  have value7 := ZeroGapBWhole.prefix_value qf (m+4)
    (2::17::14::9::9::9::9::tail) newWord 7 (by omega)
  have value8 := ZeroGapBWhole.prefix_value qf (m+4)
    (2::17::14::9::9::9::9::tail) newWord 8 (by omega)
  change qf 7=tail.getD 0 0 at value7
  change qf 8=tail.getD 1 0 at value8
  have following :
      (qf 7=4 ∧ (qf 8=4 ∨ qf 8=7)) ∨
      (qf 7=7 ∧ qf 8=2) ∨ qf 7=9 := by
    rw [value7,value8]
    exact nineTailOriginal[grammar_ten_state_following] k tail memberTail
  exact ⟨sixth,lowFifth,gap,wide,k,tail,newLength,memberTail,newWord,following⟩

#print axioms P196.Actual196NongrowthAdjacency.NonfullBLowFifthNineTail.supplied_nonfull_B_low_fifth_nine_tail

end P196.Actual196NongrowthAdjacency.NonfullBLowFifthNineTail
