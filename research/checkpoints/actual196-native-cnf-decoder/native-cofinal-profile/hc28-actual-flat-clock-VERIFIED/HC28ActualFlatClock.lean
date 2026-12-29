import HC28FlatInverse
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph FoldedDecimal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2500
set_option maxHeartbeats 5000000

/-- Backward chain of exact literal *four*-coefficient prefix
    candidates, specialized to the old gc28 family. -/
def gc28Clock2 : List (List Nat) := gc28InvPrefix (initial 1) [3,7,7,5]
def gc28Clock3 : List (List Nat) :=
  gc28Clock2.flatMap (fun p => gc28InvPrefix (initial 0) p)
def gc28Clock4 : List (List Nat) :=
  gc28Clock3.flatMap (fun p => gc28InvPrefix (initial 0) p)

/-- A flat parent of [3,7,7,5] has exactly the forbidden four-head
    [1,13,13,2], no matter the unexamined rest of the word. -/
theorem gc28Clock_flat2_check :
    (gc28InvPrefix (initial 0) [3,7,7,5]).all
      (fun p => decide (p=[1,13,13,2]))=true := by decide +kernel

/-- Combined GC28-specific previous-prefix exclusion in both genuine
    original modes. This does not need a relaxed header projection. -/
theorem gc28Clock_bad_parent_check : ∀ k : Fin 2,
    gc28InvPrefix (initial k.val) [1,13,13,2]=[] := by decide +kernel

theorem gc28Clock2_growth_dead :
    gc28Clock2.all (fun p => decide (gc28InvPrefix (initial 1) p=[]))=true := by decide +kernel

theorem gc28Clock3_growth_dead :
    gc28Clock3.all (fun p => decide (gc28InvPrefix (initial 1) p=[]))=true := by decide +kernel

/-- Every literal prefix of length 4 actually produced from a
    source of width at least 4 is enumerated by the exact inverse
    table. -/
theorem gc28Inv_take4 {s : State} {u v : Word} (hw : Walk s u v)
    (hu : 4≤u.pairs.length) (hv : 4≤v.pairs.length) :
    u.pairs.take 4∈gc28InvPrefix s (v.pairs.take 4) := by
  have hm := gc28InvPrefix_complete hw (v.pairs.take 4) (v.pairs.drop 4)
    (List.take_append_drop _ _).symm (by rw [List.length_take_of_le hv]; exact hu)
  rw [List.length_take_of_le hv] at hm
  exact hm

/-- If a physically wide original actual step outputs any member
    of the exact block family, then the last FOUR overflow bits
    must be 0010 in forward chronological order. The first extra
    earlier actual edge is needed to exclude the alternative
    flat→flat suffix via the impossible [1,13,13,2] predecessor.
    No actual occurrence or recurrence is asserted. -/
theorem gc28_actual_last_four_clock (t : Nat) (hB : 6≤(actualWord t).pairs.length)
    (b : Fin 4) (r : List Nat)
    (hp : (actualWord (t+5)).pairs=[6,14,14,10,14+b.val,10]++r) :
    Walk (initial 0) (actualWord (t+1)) (actualWord (t+2)) ∧
    Walk (initial 0) (actualWord (t+2)) (actualWord (t+3)) ∧
    Walk (initial 1) (actualWord (t+3)) (actualWord (t+4)) ∧
    Walk (initial 0) (actualWord (t+4)) (actualWord (t+5)) ∧
    (actualWord (t+1)).pairs.take 4∈gc28Clock4 := by
  have hwidth : ∀ k : Nat, 6≤(actualWord (t+k)).pairs.length :=
    fun k => Nat.le_trans hB (actual_pairs_width_mono t (t+k) (by omega))
  obtain ⟨hw4,he4⟩ := gc28_link_inverse_six (actual_link (t+4)) (hwidth 4) b r hp
  have h4 : (actualWord (t+4)).pairs.take 4=[3,7,7,5] := by
    have hh := congrArg (List.take 4) he4
    rw [List.take_take] at hh
    exact hh
  obtain ⟨k3,hk3,hw3⟩ := (link_iff _ _).mp (actual_link (t+3))
  have h3 := gc28Inv_take4 hw3 (Nat.le_trans (by decide : 4≤6) (hwidth 3)) (Nat.le_trans (by decide : 4≤6) (hwidth 4))
  rw [h4] at h3
  have hk3' : k3=1 := by
    by_cases h0 : k3=0
    · rw [h0] at h3
      have he3 := of_decide_eq_true (List.all_eq_true.mp gc28Clock_flat2_check _ h3)
      obtain ⟨k,hk,hw⟩ := (link_iff _ _).mp (actual_link (t+2))
      have hm := gc28Inv_take4 hw (Nat.le_trans (by decide : 4≤6) (hwidth 2)) (Nat.le_trans (by decide : 4≤6) (hwidth 3))
      rw [he3,gc28Clock_bad_parent_check ⟨k,by omega⟩] at hm
      simp at hm
    · omega
  rw [hk3'] at hw3 h3
  change (actualWord (t+3)).pairs.take 4∈gc28Clock2 at h3
  obtain ⟨k2,hk2,hw2⟩ := (link_iff _ _).mp (actual_link (t+2))
  have h2 := gc28Inv_take4 hw2 (Nat.le_trans (by decide : 4≤6) (hwidth 2)) (Nat.le_trans (by decide : 4≤6) (hwidth 3))
  have hk2' : k2=0 := by
    by_cases h1 : k2=1
    · rw [h1,of_decide_eq_true (List.all_eq_true.mp gc28Clock2_growth_dead _ h3)] at h2
      simp at h2
    · omega
  rw [hk2'] at hw2 h2
  have h2' : (actualWord (t+2)).pairs.take 4∈gc28Clock3 :=
    List.mem_flatMap.mpr ⟨_,h3,h2⟩
  obtain ⟨k1,hk1,hw1⟩ := (link_iff _ _).mp (actual_link (t+1))
  have h1 := gc28Inv_take4 hw1 (Nat.le_trans (by decide : 4≤6) (hwidth 1)) (Nat.le_trans (by decide : 4≤6) (hwidth 2))
  have hk1' : k1=0 := by
    by_cases h1' : k1=1
    · rw [h1',of_decide_eq_true (List.all_eq_true.mp gc28Clock3_growth_dead _ h2')] at h1
      simp at h1
    · omega
  rw [hk1'] at hw1 h1
  exact ⟨hw1,hw2,hw3,hw4,List.mem_flatMap.mpr ⟨_,h2',h1⟩⟩

/-- Exact finite literal candidate check for the four-step ancestor:
    not a claim that any candidate is actually reached. -/
theorem gc28Clock4_head_check :
    gc28Clock4.all (fun p => decide (p.take 2=[3,1] ∨ p.take 2=[3,3]))=true := by decide +kernel

theorem gc28_actual_four_clock_ancestor_head (t : Nat) (hB : 6≤(actualWord t).pairs.length)
    (b : Fin 4) (r : List Nat)
    (hp : (actualWord (t+5)).pairs=[6,14,14,10,14+b.val,10]++r) :
    (actualWord (t+1)).pairs.take 2=[3,1] ∨ (actualWord (t+1)).pairs.take 2=[3,3] := by
  have h := (gc28_actual_last_four_clock t hB b r hp).2.2.2.2
  have hh := of_decide_eq_true (List.all_eq_true.mp gc28Clock4_head_check _ h)
  rw [List.take_take] at hh
  exact hh

#print axioms gc28Clock2
#print axioms gc28Clock3
#print axioms gc28Clock4
#print axioms gc28Clock_flat2_check
#print axioms gc28Clock_bad_parent_check
#print axioms gc28Clock2_growth_dead
#print axioms gc28Clock3_growth_dead
#print axioms gc28Inv_take4
#print axioms gc28_actual_last_four_clock
#print axioms gc28Clock4_head_check
#print axioms gc28_actual_four_clock_ancestor_head
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
