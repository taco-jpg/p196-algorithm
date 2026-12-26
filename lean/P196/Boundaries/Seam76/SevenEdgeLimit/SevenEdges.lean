import P196.Boundaries.Seam76.AdjustableEntry.EntryPorts
import P196.Boundaries.Seam76.SevenEdgeLimit.TailSevenToEleven

/-! Compose the attained phase5/6 entry with the terminal7 continuation.
The full words, including the final rejected phase12 source, are fixed. -/
namespace N76FlexibleCaps.SevenEdgeChain
open Agent120.Neutral MovingWall N76CycleLift N76Construction
open N76FlexibleCaps.PhaseFiveEntry N76FlexibleCaps.AdjustableEntry
set_option Elab.async false
set_option maxHeartbeats 2000000

def chainWord (U : List Nat) (t : Nat) : List Nat :=
  let K := entryMiddle U ++ [3]
  let Q9 := tailTenOut (tailOutCore 16 7 K)
  let Q10 := oddNineOut Q9
  let Q11 := nextSeam 10 Q10
  match t with
  | 5 => predecessor 1 (resetMiddle (10 :: U))
  | 6 => word 7 1 8 3 4 (entryPrefix U ++ [0])
  | 7 => incomingTail 16 7 K
  | 8 => tailOut 16 7 K
  | 9 => Q9
  | 10 => Q10
  | 11 => Q11
  | 12 => oddNineOut Q11
  | _ => []

/-- Seven connected original edges with the same word at every junction. -/
theorem seven_original_edges (U : List Nat) (hU : ∀ x ∈ U, x≤18) :
    ∀ t, 5≤t → t≤11 →
      mwedgeOK 10 (localEdge t (chainWord U t) (chainWord U (t+1)))=true := by
  obtain ⟨h5,h6⟩ := two_original_entries U hU
  obtain ⟨_,hA,hlo,hhi⟩ := reset_bridge_ports U hU
  obtain ⟨h7,h8,h9,h10,h11⟩ := tail7_five_original_edges (entryMiddle U) hA hlo hhi
  intro t ht0 ht1
  have ht : t=5 ∨ t=6 ∨ t=7 ∨ t=8 ∨ t=9 ∨ t=10 ∨ t=11 := by omega
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa [chainWord] using h5
  · simpa [chainWord] using h6
  · simpa [chainWord] using h7
  · simpa [chainWord] using h8
  · simpa [chainWord] using h9
  · simpa [chainWord] using h10
  · simpa [chainWord] using h11

/-- Every word in the attained seven-edge chain has width18. -/
theorem eight_words_width18 (U : List Nat) (hU : ∀ x ∈ U, x≤18)
    (hlen : U.length=10) : ∀ t, 5≤t → t≤12 → (chainWord U t).length=18 := by
  obtain ⟨w5,w6,w7⟩ := two_entries_width18 U hU hlen
  obtain ⟨hAlen,hA,hlo,hhi⟩ := reset_bridge_ports U hU
  have ha14 : (entryMiddle U).length=14 := by omega
  obtain ⟨_,w8,w9,w10,w11,w12⟩ := tail7_five_width18 (entryMiddle U) hA ha14 hlo hhi
  intro t ht0 ht1
  have ht : t=5 ∨ t=6 ∨ t=7 ∨ t=8 ∨ t=9 ∨ t=10 ∨ t=11 ∨ t=12 := by omega
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa [chainWord] using w5
  · simpa [chainWord] using w6
  · simpa [chainWord] using w7
  · simpa [chainWord] using w8
  · simpa [chainWord] using w9
  · simpa [chainWord] using w10
  · simpa [chainWord] using w11
  · simpa [chainWord] using w12

/-- The exact final word of this attained chain has no accepted original
phase12 successor. No exclusion of other starting families is asserted. -/
theorem next_phase12_impossible (U Z : List Nat) (hU : ∀ x ∈ U, x≤18) :
    mwedgeOK 10 (localEdge 12 (chainWord U 12) Z)≠true := by
  obtain ⟨_,hA,hlo,hhi⟩ := reset_bridge_ports U hU
  simpa [chainWord] using tail7_phase12_impossible (entryMiddle U) Z hA hlo hhi

#print axioms seven_original_edges
#print axioms eight_words_width18
#print axioms next_phase12_impossible
end N76FlexibleCaps.SevenEdgeChain
