import CompactCheck

/-! A conditional first-step alias for the original zero-cut computation.
The middle list is arbitrary apart from its coefficient bound and first-cell
reset condition. This is not a return certificate or a positive seed. -/
namespace Rec0Rotation.CompactThreeTwelveAlias
open Agent120.Neutral LatticeBand P8UniversalPump

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

private theorem first_port :
    donorPort 0 0 = ({ lo := 1, hi := 1, delay := 8 } : W20Spatial.Port) := by
  decide +kernel

private theorem normalized_endcaps (h : Nat) (hh : h ≤ 1) :
    norm 10 [3,17] h = ([3+h,7],1) ∧
    norm 10 [12,17] h = ([2+h,8],1) := by
  rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl <;>
    constructor <;> rfl

private theorem normalized_nonempty_alias
    (b : Nat) (T : List Nat) (hb : b ≤ 18) (hne : b ≠ 9)
    (hT : ∀ v ∈ T, v ≤ 18) :
    ∃ (d : Nat) (D : List Nat) (h : Nat),
      norm 10 ([17,3] ++ (b::T) ++ [3,17]) 1 =
        (8 :: 4 :: d :: (D ++ [3+h,7]),1) ∧
      norm 10 ([17,12] ++ (b::T) ++ [12,17]) 1 =
        (8 :: 3 :: (d+1) :: (D ++ [2+h,8]),1) := by
  let R := norm 10 T (b/10)
  have hc : R.2 ≤ 1 := by
    exact norm_carry_le_one 10 (by decide) T (b/10) hT (by omega)
  have hend := normalized_endcaps R.2 hc
  have hdiv : (b+1)/10 = b/10 := by omega
  have hmod : (b+1)%10 = b%10+1 := by omega
  have htail3 : norm 10 (T ++ [3,17]) (b/10) =
      (R.1 ++ [3+R.2,7],1) := by
    rw [norm_append]
    change (R.1 ++ (norm 10 [3,17] R.2).1,
      (norm 10 [3,17] R.2).2) = _
    rw [hend.1]
  have htail12 : norm 10 (T ++ [12,17]) (b/10) =
      (R.1 ++ [2+R.2,8],1) := by
    rw [norm_append]
    change (R.1 ++ (norm 10 [12,17] R.2).1,
      (norm 10 [12,17] R.2).2) = _
    rw [hend.2]
  refine ⟨b%10, R.1, R.2, ?_, ?_⟩
  · change (8 :: 4 :: b%10 ::
        (norm 10 (T ++ [3,17]) (b/10)).1,
        (norm 10 (T ++ [3,17]) (b/10)).2) = _
    rw [htail3]
  · change (8 :: 3 :: (b+1)%10 ::
        (norm 10 (T ++ [12,17]) ((b+1)/10)).1,
        (norm 10 (T ++ [12,17]) ((b+1)/10)).2) = _
    rw [hdiv, hmod, htail12]

private theorem pairs_four_margin
    (a b c d : Nat) (D : List Nat) :
    pairs ([a,b] ++ D ++ [c,d]) =
      [a+d,b+c] ++ pairs D ++ [c+b,d+a] := by
  simp only [pairs, List.reverse_append, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.append_assoc, List.zipWith_cons_cons]
  rw [List.zipWith_append
    (show D.length = D.reverse.length from List.length_reverse.symm)] <;> rfl

private theorem paired_alias (d h : Nat) (D : List Nat) :
    pairs ([4,d] ++ D ++ [3+h,7]) =
      pairs ([3,d+1] ++ D ++ [2+h,8]) := by
  simp only [pairs_four_margin]
  have hleft : d+(3+h) = (d+1)+(2+h) := by omega
  have hright : (3+h)+d = (2+h)+(d+1) := by omega
  simpa only [hleft, hright]

/-- The two original zero-cut first steps have the same image and both
original compatibility flags succeed. The head-nine exception is explicit;
no symmetry or later return is assumed. -/
theorem compact_zero_three_twelve_alias
    (B : List Nat) (hB : ∀ b ∈ B, b ≤ 18)
    (hreset : B = [] ∨ B.head? ≠ some 9) :
    compactOK 0 (donorPort 0 0) ([17,3] ++ B ++ [3,17]) = true ∧
    compactOK 0 (donorPort 0 0) ([17,12] ++ B ++ [12,17]) = true ∧
    compactStep 0 (donorPort 0 0) ([17,3] ++ B ++ [3,17]) =
      compactStep 0 (donorPort 0 0) ([17,12] ++ B ++ [12,17]) := by
  simp only [first_port]
  cases B with
  | nil =>
    constructor
    · rfl
    constructor
    · rfl
    · rfl
  | cons b T =>
    have hb : b ≤ 18 := hB b List.mem_cons_self
    have hT : ∀ v ∈ T, v ≤ 18 := by
      intro v hv
      exact hB v (List.mem_cons_of_mem b hv)
    have hne : b ≠ 9 := by
      rcases hreset with hnil | hhead
      · cases hnil
      · intro he
        apply hhead
        exact congrArg some he
    obtain ⟨d,D,h,h3,h12⟩ := normalized_nonempty_alias b T hb hne hT
    constructor
    · change (decide ((norm 10 ([17,3] ++ (b::T) ++ [3,17]) 1).2 = 1) &&
        decide ((norm 10 ([17,3] ++ (b::T) ++ [3,17]) 1).1.head? =
          some 8)) = true
      rw [h3] <;> rfl
    constructor
    · change (decide ((norm 10 ([17,12] ++ (b::T) ++ [12,17]) 1).2 = 1) &&
        decide ((norm 10 ([17,12] ++ (b::T) ++ [12,17]) 1).1.head? =
          some 8)) = true
      rw [h12] <;> rfl
    · change pairs (norm 10 ([17,3] ++ (b::T) ++ [3,17]) 1).1.tail =
        pairs (norm 10 ([17,12] ++ (b::T) ++ [12,17]) 1).1.tail
      rw [h3, h12]
      change pairs ([4,d] ++ D ++ [3+h,7]) =
        pairs ([3,d+1] ++ D ++ [2+h,8])
      exact paired_alias d h D

/-- Once the first flagged states agree, every subsequent original
zero-cut flagged state agrees at the same time. No fixed return is claimed. -/
theorem compact_zero_three_twelve_runs
    (B : List Nat) (hB : ∀ b ∈ B, b ≤ 18)
    (hreset : B = [] ∨ B.head? ≠ some 9) (t : Nat) :
    compactRun 0 ([17,3] ++ B ++ [3,17]) (t+1) =
      compactRun 0 ([17,12] ++ B ++ [12,17]) (t+1) := by
  have h := compact_zero_three_twelve_alias B hB hreset
  let C3 := [17,3] ++ B ++ [3,17]
  let C12 := [17,12] ++ B ++ [12,17]
  change compactRun 0 C3 (t+1) = compactRun 0 C12 (t+1)
  induction t with
  | zero =>
    change (compactStep 0 (donorPort 0 0) C3,
      compactOK 0 (donorPort 0 0) C3) =
      (compactStep 0 (donorPort 0 0) C12,
        compactOK 0 (donorPort 0 0) C12)
    exact Prod.ext h.2.2 (h.1.trans h.2.1.symm)
  | succ t ih =>
    change
      (compactStep (t+1) (donorPort 0 (t+1)) (compactRun 0 C3 (t+1)).1,
        (compactRun 0 C3 (t+1)).2 &&
          compactOK (t+1) (donorPort 0 (t+1)) (compactRun 0 C3 (t+1)).1) =
      (compactStep (t+1) (donorPort 0 (t+1)) (compactRun 0 C12 (t+1)).1,
        (compactRun 0 C12 (t+1)).2 &&
          compactOK (t+1) (donorPort 0 (t+1)) (compactRun 0 C12 (t+1)).1)
    rw [ih]

#print axioms compact_zero_three_twelve_alias
#print axioms compact_zero_three_twelve_runs
end Rec0Rotation.CompactThreeTwelveAlias
