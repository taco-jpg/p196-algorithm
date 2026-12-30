import P196.SeamPeriod76.TerminalFiveTenEdgeChain.HighPorts
import P196.SeamPeriod76.TerminalFiveTenEdgeChain.TailFivePhaseFourteen
namespace N76FlexibleCaps.TenEdgeChain
open Agent120.Neutral MovingWall N76CycleLift N76Construction
open N76FlexibleCaps.TerminalFiveEntry
set_option Elab.async false
set_option maxHeartbeats 2000000

def chainWord (V : List Nat) (t : Nat) : List Nat :=
  let K := tail5RepairMiddle (highEntryWord V)
  let Q9 := tailTenOut (tailOutCore 16 5 K)
  let Q10 := oddNineOut Q9
  let Q11 := nextSeam 10 Q10
  let Q12 := oddNineOut Q11
  let Q13 := nextSeam 12 Q12
  let Q14 := oddThirteenOut Q13
  match t with
  | 5 => highPredecessor (highResetCore V)
  | 6 => highSource (mixed (highResetCore V))
  | 7 => incomingTail 16 5 K
  | 8 => tailOut 16 5 K
  | 9 => Q9
  | 10 => Q10
  | 11 => Q11
  | 12 => Q12
  | 13 => Q13
  | 14 => Q14
  | 15 => nextSeam 14 Q14
  | _ => []

theorem ten_original_edges (V : List Nat) (hV : ∀ x ∈ V,x≤18) :
    ∀ t, 5≤t → t≤14 →
      mwedgeOK 10 (localEdge t (chainWord V t) (chainWord V (t+1)))=true := by
  obtain ⟨h5,h6⟩ := two_high_original_entries V hV
  obtain ⟨_,_,_,B,hB,hform⟩ := high_entry_ports V hV
  obtain ⟨h7,h8,h9,h10,h11,h12,h13,h14⟩ := tail5nine_eight_original_edges B hB
  intro t ht0 ht1
  have ht : t=5 ∨ t=6 ∨ t=7 ∨ t=8 ∨ t=9 ∨ t=10 ∨ t=11 ∨ t=12 ∨ t=13 ∨ t=14 := by omega
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa [chainWord] using h5
  · simpa [chainWord,tail5RepairMiddle] using h6
  · simpa [chainWord,hform] using h7
  · simpa [chainWord,hform] using h8
  · simpa [chainWord,hform] using h9
  · simpa [chainWord,hform] using h10
  · simpa [chainWord,hform] using h11
  · simpa [chainWord,hform] using h12
  · simpa [chainWord,hform] using h13
  · simpa [chainWord,hform] using h14

theorem eleven_words_width18 (V : List Nat) (hV : ∀ x ∈ V,x≤18)
    (hlen : V.length=7) : ∀ t, 5≤t → t≤15 → (chainWord V t).length=18 := by
  obtain ⟨w5,w6,w7⟩ := high_entry_width18 V hV hlen
  obtain ⟨hUlen,_,_,B,hB,hform⟩ := high_entry_ports V hV
  have hBlen : B.length=10 := by
    rw [hform] at hUlen
    simp only [List.length_append,List.length_cons,List.length_nil] at hUlen
    omega
  obtain ⟨_,w8,w9,w10,w11,w12,w13,w14,w15⟩ := tail5nine_eight_width18 B hB hBlen
  intro t ht0 ht1
  have ht : t=5 ∨ t=6 ∨ t=7 ∨ t=8 ∨ t=9 ∨ t=10 ∨ t=11 ∨ t=12 ∨ t=13 ∨ t=14 ∨ t=15 := by omega
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa [chainWord] using w5
  · simpa [chainWord] using w6
  · simpa [chainWord,tail5RepairMiddle] using w7
  · simpa [chainWord,hform] using w8
  · simpa [chainWord,hform] using w9
  · simpa [chainWord,hform] using w10
  · simpa [chainWord,hform] using w11
  · simpa [chainWord,hform] using w12
  · simpa [chainWord,hform] using w13
  · simpa [chainWord,hform] using w14
  · simpa [chainWord,hform] using w15

#print axioms ten_original_edges
#print axioms eleven_words_width18
end N76FlexibleCaps.TenEdgeChain
