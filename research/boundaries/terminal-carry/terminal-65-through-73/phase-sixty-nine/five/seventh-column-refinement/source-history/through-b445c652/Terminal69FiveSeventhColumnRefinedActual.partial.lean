import P196.W20ScalarT240.Terminal69FiveSeventhColumnRefinedAlgebra
import P196.W20ScalarT240.Terminal69FiveSixSeventhRemainingActual

namespace W20ScalarT240.Terminal69FiveSeventhColumnRefined
open ExceptionalPrefix ColumnNormalization Terminal76Boundary PrefixNextBaseTransport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

abbrev Q (rows : List (List Nat)) (base s : Nat) : List Nat := rows.getD (base+s) []
abbrev H (rows : List (List Nat)) (base s i : Nat) : Nat :=
  highCarryAt (Q rows base s) (scalarCarry (base+s)) i

private abbrev take_value := p196SeventySixOneNextTakeValue
private abbrev actual_extend := p196SeventySixOneNextExtend
private abbrev actual_link := p196SeventySixOneNextLink

private theorem image_value (q model : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=model.take n) : q.getD i 0=model.getD i 0 := by
  have left := take_value q (model.take n) n i hi hp
  have right := take_value model (model.take n) n i hi rfl
  exact left.trans right.symm

structure SourceProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (K68 : Fin 2) (s67 e68 : Nat) (J67 J68 : Fin 2) : Prop where
  width_eight : 8≤width
  width_nine : 9≤width
  svalue : s67=(Q rows base 67).getD 7 0
  evalue : e68=(Q rows base 68).getD 7 0
  bounds : s67≤18 ∧ e68≤18
  old67zero : H rows base 67 7=0
  old68cut : K68.val=H rows base 68 7
  J67cut : J67.val=H rows base 67 8
  J68cut : J68.val=H rows base 68 8
  low67seven : lowCarryAt (Q rows base 67) (leftLow (base+67) (cut (base+67))) 7=1
  low68seven : lowCarryAt (Q rows base 68) (leftLow (base+68) (cut (base+68))) 7=0
  q67 : (Q rows base 67).take 8=[11,8,10,9,15,8,10,s67]
  q68 : (Q rows base 68).take 8=[3,18,1,0,11,18,0,e68]
  forward67 : (Q rows base 68).take 8=
    (step 67 ((Q rows base 67).take 8) J67.val).take 8
  forward68 : (Q rows base 69).take 7=
    (step 68 ((Q rows base 68).take 8) J68.val).take 7
  link67 : (s67+J67.val)/10=0
  link68 : K68.val=(e68+J68.val)/10
  image67 : e68=eighth68 s67 J67.val
  image68 : 5=seventh69 e68 J68.val
  selected : (s67=2 ∧ J67.val=0 ∧ e68=5 ∧ K68.val=0) ∨
    (s67=6 ∧ J67.val=1 ∧ e68=14 ∧ K68.val=1)

theorem profile_source_columns
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw8 : 8≤width)
    (K68 : Fin 2) (old68 : K68.val=H rows base 68 7)
    (old67 : H rows base 67 7=0)
    (q67seven : (Q rows base 67).take 7=[11,8,10,9,15,8,10])
    (q68seven : (Q rows base 68).take 7=[3,18,1,0,11,18,0])
    (five : (Q rows base 69).getD 6 0=5) :
    ∃ s67 e68 : Nat, ∃ J67 J68 : Fin 2,
      SourceProfile width rows base K68 s67 e68 J67 J68 := by
  let s67 := (Q rows base 67).getD 7 0
  let e68 := (Q rows base 68).getD 7 0
  have ext67 := actual_extend width rows hc base hb 67 7 (by decide) hw8
    [11,8,10,9,15,8,10] q67seven
  have ext68 := actual_extend width rows hc base hb 68 7 (by decide) hw8
    [3,18,1,0,11,18,0] q68seven
  have q67 : (Q rows base 67).take 8=[11,8,10,9,15,8,10,s67] := ext67.1
  have q68 : (Q rows base 68).take 8=[3,18,1,0,11,18,0,e68] := ext68.1
  obtain ⟨J67,J67cut,out67⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 67 (by decide) (by decide) 8 (by decide) hw8 8 (by decide)
  obtain ⟨J68,J68cut,out68⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 68 (by decide) (by decide) 8 (by decide) hw8 7 (by decide)
  change J67.val=H rows base 67 8 at J67cut
  change J68.val=H rows base 68 8 at J68cut
  change (Q rows base 68).take 8=
    (step 67 ((Q rows base 67).take 8) J67.val).take 8 at out67
  change (Q rows base 69).take 7=
    (step 68 ((Q rows base 68).take 8) J68.val).take 7 at out68
  have image67next : e68=eighth68 s67 J67.val := by
    have out := out67
    rw [q67] at out
    exact (image_value _ _ 8 7 (by decide) out).trans (Terminal69EightSeventhHighCut.image67 s67 J67.val)
  have image68next : 5=seventh69 e68 J68.val := by
    have out := out68
    rw [q68] at out
    exact five.symm.trans ((image_value _ _ 7 6 (by decide) out).trans
      (Terminal69EightSeventhHighCut.image68 e68 J68.val ext68.2 (Nat.le_of_lt_succ J68.isLt)))
  have link67 := actual_link width rows hc base hb 67 7 (by decide) hw8
  change H rows base 67 7=(s67+H rows base 67 8)/10 at link67
  rw [←J67cut] at link67
  have gate67 : (s67+J67.val)/10=0 := link67.symm.trans old67
  have link68 := actual_link width rows hc base hb 68 7 (by decide) hw8
  change H rows base 68 7=(e68+H rows base 68 8)/10 at link68
  rw [←old68,←J68cut] at link68
  have selected := source_fibres s67 e68 J67.val J68.val K68.val
    ext67.2 ext68.2 (Nat.le_of_lt_succ J67.isLt) (Nat.le_of_lt_succ J68.isLt)
    gate67 image67next image68next link68
  have svalues : s67=2 ∨ s67=6 := selected.elim
    (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  have hw9 : 9≤width := by
    by_cases enough : 9≤width
    · exact enough
    · have w8 : width=8 := by omega
      have tail := caps_scalar_tail width rows hc (base+67) (by omega)
      change (Q rows base 67).getD (width-1) 0=scalar (base+67) at tail
      rw [w8] at tail
      change s67=scalar (base+67) at tail
      exact False.elim ((scalar67_disjoint base s67 hb svalues) tail)
  have low67 : lowCarryAt (Q rows base 67)
      (leftLow (base+67) (cut (base+67))) 7=1 := by
    change (norm ((Q rows base 67).take 7) (leftLow (base+67) (cut (base+67)))).2=1
    rw [q67seven]
    exact Terminal69EightSeventhHighCut.low67_seven _ (leftLow_le_one _ _)
  have low68 : lowCarryAt (Q rows base 68)
      (leftLow (base+68) (cut (base+68))) 7=0 := by
    change (norm ((Q rows base 68).take 7) (leftLow (base+68) (cut (base+68)))).2=0
    rw [q68seven]
    exact Terminal69EightSeventhHighCut.low68_seven _ (leftLow_le_one _ _)
  exact ⟨s67,e68,J67,J68,{
    width_eight := hw8
    width_nine := hw9
    svalue := rfl
    evalue := rfl
    bounds := ⟨ext67.2,ext68.2⟩
    old67zero := old67
    old68cut := old68
    J67cut := J67cut
    J68cut := J68cut
    low67seven := low67
    low68seven := low68
    q67 := q67
    q68 := q68
    forward67 := out67
    forward68 := out68
    link67 := gate67
    link68 := link68
    image67 := image67next
    image68 := image68next
    selected := selected }⟩

#print axioms image_value
#print axioms profile_source_columns
end W20ScalarT240.Terminal69FiveSeventhColumnRefined
