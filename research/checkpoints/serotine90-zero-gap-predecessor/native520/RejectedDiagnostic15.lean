import P196.Direct196Nongrowth.Earlier000OlderTwelveEighteenRaw
import P196.Direct196Nongrowth.Earlier000OlderSixNineActual

/-! Source-only SAME actual E/F history extension.
The first predecessor is flat; its own predecessor is growing by the
accepted [3,4] actual profile consumed through OlderSixNineActual. -/
namespace P196.Direct196Nongrowth.Earlier000OlderTwelveEighteenActual
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open OverflowCarryNormalization
open Actual196FourteenSourceNineReturnSlice
open P196.Direct196Nongrowth.Earlier000OlderTwelveEighteenRaw
open P196.Direct196Nongrowth.Earlier000OlderSixNineActual
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

run_cmd do liftIO (IO.eprintln "MAIN15_IMPORTS_READY")

private theorem active_five (L i : Nat) (hL : 5 ≤ L) (hi : i ≤ 3) :
    i < L := by omega
private theorem short_width (L : Nat) (hL : 5 ≤ L) (hn : ¬ 7 ≤ L) :
    L = 5 ∨ L = 6 := by omega
private theorem eighteen_ne_small (theta : Nat) (ht : theta ≤ 1) :
    18 ≠ 3+9*theta := by omega
private theorem middle_ne_small (epsilon theta : Nat)
    (he : epsilon ≤ 1) (ht : theta ≤ 1) :
    6+9*epsilon ≠ 3+9*theta := by omega
private theorem before_seven (K L : Nat) (hL : 7 ≤ L) (hw : L ≤ K+1) :
    6 ≤ K := by omega
private theorem two_ages (t : Nat) (ht : 0 < t-1) : 2 ≤ t := by omega
private theorem two_steps (t : Nat) (ht : 2 ≤ t) : (t-2)+2 = t := by omega

private theorem older_prefix_width (q : Nat → Nat) (L epsilon theta : Nat)
    (ha : Admissible L q) (hL : 5 ≤ L)
    (he : epsilon ≤ 1) (ht : theta ≤ 1)
    (h1 : q 1 = 18) (h2 : q 2 = 6+9*epsilon) (h3 : q 3 = 3+9*theta) :
    7 ≤ L := by
  by_cases h7 : 7 ≤ L
  · exact h7
  · rcases short_width L hL h7 with h5 | h6
    · have hs := ha.2.2.2.1 1 (active_five L 1 hL (by decide))
      have h13 : q 1 = q 3 := by simpa only [h5,Nat.reduceSub] using hs
      exact False.elim (eighteen_ne_small theta ht (h1.symm.trans (h13.trans h3)))
    · have hs := ha.2.2.2.1 2 (active_five L 2 hL (by decide))
      have h23 : q 2 = q 3 := by simpa only [h6,Nat.reduceSub] using hs
      exact False.elim (middle_ne_small epsilon theta he ht (h2.symm.trans (h23.trans h3)))

theorem actual196_twelve_eighteen_six_two_predecessors
    (t L epsilon theta : Nat) (d : Nat → Nat)
    (hL : 5 ≤ L) (hepsilon : epsilon ≤ 1) (htheta : theta ≤ 1)
    (hd : Canonical (orbit 196 t) d L)
    (h0 : columnSum d L 0 = 12)
    (h1 : columnSum d L 1 = 18)
    (h2 : columnSum d L 2 = 6+9*epsilon)
    (h3 : columnSum d L 3 = 3+9*theta) :
    2 ≤ t ∧ 7 ≤ L ∧
      ∃ f K p J,
        Canonical (orbit 196 (t-1)) f K ∧
        Admissible K (columnSum f K) ∧ K = L ∧
        nextWidth (columnSum f K) K = L ∧
        (∀ i, i < L → nextColumns (columnSum f K) K i = columnSum d L i) ∧
        (carry (columnSum f K) K = 0 ∧ nextWidth (columnSum f K) K = K ∧
      (columnSum f K) 0 = 6 ∧ (columnSum f K) 1 = 9 ∧ (columnSum f K) 2 = 3+4*epsilon ∧
      (columnSum f K) 3 = 1+5*theta+10*epsilon ∧
      carry (columnSum f K) 1 = 0 ∧ carry (columnSum f K) 2 = 0 ∧ carry (columnSum f K) 3 = 0 ∧
      carry (columnSum f K) 4 = epsilon ∧
      carry (columnSum f K) (K-1) = 0 ∧ carry (columnSum f K) (K-2) = 0 ∧
      carry (columnSum f K) (K-3) = epsilon ∧ carry (columnSum f K) (K-4) = 1-theta) ∧
        Canonical (orbit 196 (t-2)) p J ∧
        Admissible J (columnSum p J) ∧ J+1 = K ∧ 5 ≤ J ∧
        nextWidth (columnSum p J) J = K ∧
        (∀ i, i < K → nextColumns (columnSum p J) J i = columnSum f K i) ∧
        carry (columnSum p J) J = 1 ∧ 6 ≤ J ∧
        (iterPairs (columnSum p J) J 2).1 = L ∧
        (∀ i, i < L → (iterPairs (columnSum p J) J 2).2 i = columnSum d L i) := by
  run_tac do liftIO (IO.eprintln "MAIN15_POINT_01")
  have haD := canonical_admissible _ _ _ hd
  run_tac do liftIO (IO.eprintln "MAIN15_POINT_02")
  have hL7 := older_prefix_width (columnSum d L) L epsilon theta
    haD hL hepsilon htheta h1 h2 h3
  have hL4 := Nat.le_trans (by decide : 4 ≤ 5) hL
  run_tac do liftIO (IO.eprintln "MAIN15_POINT_03")
  have ht := actual_width_four_positive t L d hL4 hd
  run_tac do liftIO (IO.eprintln "MAIN15_POINT_04")
  obtain ⟨f,K,hf,hWidthF,hMapF⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns t L d ht hd
  have haF := canonical_admissible _ _ _ hf
  run_tac do liftIO (IO.eprintln "MAIN15_POINT_05")
  have hK6 := before_seven K L hL7
    (by simpa only [hWidthF] using Agent124.PrefixK.nextWidth_le_succ (columnSum f K) K)
  have hK4 := Nat.le_trans (by decide : 4 ≤ 6) hK6
  have he0 := (hMapF 0 (active_five L 0 hL (by decide))).trans h0
  have he1 := (hMapF 1 (active_five L 1 hL (by decide))).trans h1
  have he2 := (hMapF 2 (active_five L 2 hL (by decide))).trans h2
  have he3 := (hMapF 3 (active_five L 3 hL (by decide))).trans h3
  run_tac do liftIO (IO.eprintln "MAIN15_POINT_06")
  have hRaw := twelve_eighteen_six_fourth_inverse
    (columnSum f K) K epsilon theta haF hK4 hepsilon htheta he0 he1 he2 he3
  have hRawRetained := hRaw
  run_tac do liftIO (IO.eprintln "MAIN15_POINT_07")
  obtain ⟨_hcF,hFlatWidth,hF0,hF1,hF2,_hF3,_hlF1,_hlF2,_hlF3,
    _hlF4,_hbF1,_hbF2,_hbF3,_hbF4⟩ := hRaw
  have hKL : K = L := hFlatWidth.symm.trans hWidthF
  have hK7 : 7 ≤ K := hKL.symm ▸ hL7
  run_tac do liftIO (IO.eprintln "MAIN15_POINT_08")
  obtain ⟨p,J,hpBefore,haP,hJK,hJ5,hWidthP,hMapP,hCarryP⟩ :=
    actual196_six_nine_odd_third_incoming_grows
      (t-1) K epsilon f hK6 hepsilon hf hF0 hF1 hF2
  run_tac do liftIO (IO.eprintln "MAIN15_POINT_09")
  have hp : Canonical (orbit 196 (t-2)) p J := by
    simpa only [Nat.sub_sub,Nat.reduceAdd] using hpBefore
  have hJ6 := before_seven J K hK7 (Nat.le_of_eq hJK.symm)
  have hPreviousAge := actual_width_four_positive (t-1) K f hK4 hf
  have ht2 := two_ages t hPreviousAge
  run_tac do liftIO (IO.eprintln "MAIN15_POINT_10")
  have hTime := LychrelCertificates.orbit_add 196 (t-2) 2
  rw [two_steps t ht2] at hTime
  run_tac do liftIO (IO.eprintln "MAIN15_POINT_11")
  obtain ⟨e,he,hRep⟩ := iterPairs_representation
    (orbit 196 (t-2)) p (columnSum p J) J 2 hp (fun _ _ => rfl)
  rw [← hTime] at he
  run_tac do liftIO (IO.eprintln "MAIN15_POINT_12")
  obtain ⟨hIterWidth,hCols⟩ := DecimalPrefixObstruction.canonical_columns_agree
    (orbit 196 t) e d (iterPairs (columnSum p J) J 2).1 L he hd
  run_tac do liftIO (IO.eprintln "MAIN15_POINT_13")
  have hWhole : ∀ i, i < L →
      (iterPairs (columnSum p J) J 2).2 i = columnSum d L i := by
    intro i hi
    have hi' : i < (iterPairs (columnSum p J) J 2).1 := hIterWidth.symm ▸ hi
    exact (hRep i hi').symm.trans (hCols i hi')
  run_tac do liftIO (IO.eprintln "MAIN15_POINT_14")
  exact ⟨ht2,hL7,f,K,p,J,hf,haF,hKL,hWidthF,hMapF,hRawRetained,
    hp,haP,hJK,hJ5,hWidthP,hMapP,hCarryP,hJ6,hIterWidth,hWhole⟩

run_cmd do liftIO (IO.eprintln "MAIN15_PROOF_READY")
#print axioms actual196_twelve_eighteen_six_two_predecessors
end P196.Direct196Nongrowth.Earlier000OlderTwelveEighteenActual
