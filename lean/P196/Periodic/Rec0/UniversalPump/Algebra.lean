import P196.Bands.MovingWall.Step

/-! Exact list identities used by the decimal period-eight insertion proof.
The carry factorization retains the arbitrary central word and its computed
outgoing carry. The pairing identities reuse the existing moving-wall lemmas. -/

namespace P8UniversalPump

open Agent120.Neutral LatticeBand

/-- A marker that conjugates two blocks also conjugates their repeated words. -/
theorem rp_marker_transport (Y S V : List Nat) (h : Y ++ S = S ++ V) (r : Nat) :
    rp Y r ++ S = S ++ rp V r := by
  induction r with
  | zero => simp
  | succ r ih =>
      rw [rp_succ, List.append_assoc, ih, ← List.append_assoc, h,
        List.append_assoc, ← rp_succ]

/-- Normalize the two repeated outer bands without restricting the centre's
content or length. Only its actual outgoing carry selects the entry copy on
the upper side; all subsequent copies use the proved steady carry. -/
theorem norm_outer_repetitions (b : Nat) (hb : 0 < b)
    (B W C A U Y Z : List Nat) (c h g r : Nat)
    (hc : c ≤ 1) (hC : ∀ v ∈ C, v ≤ 2 * (b - 1))
    (hB : norm b B 0 = (A,c)) (hW : norm b W c = (U,c))
    (hR0 : (norm b W.reverse 0).2 = h)
    (hR1 : (norm b W.reverse 1).2 = h)
    (hRh : norm b W.reverse h = (Y,h))
    (hBh : norm b B.reverse h = (Z,g)) :
    norm b (B ++ rp W (r+1) ++ C ++ rp W.reverse (r+1) ++ B.reverse) 0 =
      (A ++ rp U (r+1) ++ (norm b C c).1 ++
        (norm b W.reverse (norm b C c).2).1 ++ rp Y r ++ Z, g) := by
  have hu : (norm b C c).2 ≤ 1 := norm_carry_le_one b hb C c hC hc
  have hlow : norm b (rp W (r+1)) c = (rp U (r+1),c) := by
    have hf : (norm b W c).2 = c := by rw [hW]
    simpa only [hW] using norm_rp_fix hf (r+1)
  have hentry : (norm b W.reverse (norm b C c).2).2 = h := by
    rcases (by omega : (norm b C c).2 = 0 ∨ (norm b C c).2 = 1) with he | he
    · rw [he]; exact hR0
    · rw [he]; exact hR1
  have hhigh : norm b (rp W.reverse (r+1)) (norm b C c).2 =
      ((norm b W.reverse (norm b C c).2).1 ++ rp Y r,h) := by
    have hf : (norm b W.reverse h).2 = h := by rw [hRh]
    simpa only [hRh] using norm_rp_absorb hentry hf r
  simp only [List.append_assoc, norm_append, hB, hlow, hhigh, hBh]

/-- Pair two arbitrary repeated digit blocks around an unrestricted middle.
The result has the same repeat count, with reflected outer pieces. -/
theorem pairs_outer_repetitions (A U E V H : List Nat) (r : Nat)
    (hAH : A.length = H.length) (hUV : U.length = V.length) :
    pairs (A ++ rp U r ++ E ++ rp V r ++ H) =
      List.zipWith (· + ·) A H.reverse ++
        rp (List.zipWith (· + ·) U V.reverse) r ++ pairs E ++
        (rp (List.zipWith (· + ·) U V.reverse) r).reverse ++
        (List.zipWith (· + ·) A H.reverse).reverse := by
  have hz : List.zipWith (· + ·) (rp U r) (rp V r).reverse =
      rp (List.zipWith (· + ·) U V.reverse) r := by
    rw [reverse_rp]
    exact MovingWall.zipWith_rp (· + ·) U V.reverse (by simpa using hUV) r
  have hp := MovingWall.pairs_nine A (rp U r) [] [] E [] [] (rp V r) H hAH
    (by simp only [length_rp, hUV]) rfl rfl
  simpa only [List.nil_append, List.append_nil, List.zipWith,
    List.reverse_nil, hz, List.append_assoc] using hp

end P8UniversalPump
