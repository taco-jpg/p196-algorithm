import P196.W20ScalarT240.ActualPrefixForward

namespace W20ScalarT240.LatePrefixTransport
open ExceptionalPrefix ActualPrefixForward
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

private theorem shifted_checker (b s : Nat) (Q Z : List Nat) (c : Nat)
    (hb : b=0 ∨ b=80 ∨ b=160) (hs : s<80) :
    partialEdgeB (b+s) Q Z c = partialEdgeB s Q Z c := by
  rcases hb with rfl | rfl | rfl
  · simp only [Nat.zero_add]
  · simpa only [Nat.add_comm] using partialEdgeB_add80 s Q Z c (by omega)
  · simpa only [Nat.add_comm] using partialEdgeB_add160 s Q Z c hs

/-- The late projection uses the SAME original source, omitted suffix and
scalar inlet. The upper bound excludes the unproved 239-to-0 rewrite. -/
theorem caps_late_partial_edge
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (s : Nat) (hs0 : 53≤s) (hs1 : s≤78)
    (k : Nat) (hk0 : 0<k) (hkw : k≤width) :
    partialEdgeB s ((rows.getD (b+s) []).take k)
      ((rows.getD (b+(s+1)) []).take (k-advance s))
      (norm ((rows.getD (b+s) []).drop k).reverse
        (scalarCarry (b+s))).2=true := by
  have ht : b+s<240 := by omega
  have hh := hc
  simp only [capsB, Bool.and_eq_true, decide_eq_true_eq] at hh
  have he := List.all_eq_true.mp hh.2 (b+s) (List.mem_range.mpr ht)
  have hp := edge_partial_prefix width (b+s) (rows.getD (b+s) [])
    (rows.getD ((b+s+1)%240) []) k he ht hk0 hkw
  have hn : (b+s+1)%240=b+(s+1) := by omega
  have hmod : (b+s)%4=s%4 := by omega
  have ha : advance (b+s)=advance s := by simp only [advance,hmod]
  rw [hn,ha] at hp
  rw [shifted_checker b s _ _ _ hb (by omega)] at hp
  exact hp

/-- A finite full-edge/guard certificate transports the SAME actual row.
The actual omitted carry selects a Fin2 branch; no old chosen bit is fixed. -/
theorem caps_late_guarded_forward_mem
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (s : Nat) (hs0 : 53≤s) (hs1 : s≤78)
    (k : Nat) (hk0 : 0<k) (hkw : k≤width)
    (srcs dsts : List (List Nat)) (guard : List Nat → Bool)
    (hsrc : (rows.getD (b+s) []).take k∈srcs)
    (hguard : guard ((rows.getD (b+(s+1)) []).take (k-advance s))=true)
    (hstep : ∀ c : Fin 2,
      srcs.all (fun q => decide (
        partialEdgeB s q ((partialRaw s q c.val).drop (advance s)) c.val=true →
        guard ((partialRaw s q c.val).drop (advance s))=true →
        (partialRaw s q c.val).drop (advance s)∈dsts))=true) :
    (rows.getD (b+(s+1)) []).take (k-advance s)∈dsts := by
  let inward :=
    (norm ((rows.getD (b+s) []).drop k).reverse (scalarCarry (b+s))).2
  have he := caps_late_partial_edge width rows hc b hb s hs0 hs1 k hk0 hkw
  have hf := partial_edge_forward s _ _ inward he
  let c : Fin 2 := ⟨inward,Nat.lt_succ_of_le hf.1⟩
  have certificate := of_decide_eq_true
    (List.all_eq_true.mp (hstep c) _ hsrc)
  rw [hf.2] at he hguard ⊢
  exact certificate he hguard

def headGuard (s : Nat) (q : List Nat) : Bool :=
  decide (headDigit q∈headDomain s)

private theorem head_domain_offset (b s : Nat)
    (hb : b=0 ∨ b=80 ∨ b=160) :
    headDomain (b+s)=headDomain s := by
  have h80 : (b+s)%80=s%80 := by omega
  have h8 : (b+s)%8=s%8 := by omega
  have hcut : cut (b+s)%20=cut s%20 := by
    unfold cut
    omega
  simp only [headDomain,h80,leftRow,h8,hcut]

/-- Only the established actual head domain is used after53.
No terminalDomain or oneGuard assertion is extended beyond its range. -/
theorem caps_late_head_guard
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (s : Nat) (hs0 : 54≤s) (hs1 : s≤79)
    (k : Nat) (hk0 : 0<k) :
    headGuard s ((rows.getD (b+s) []).take k)=true := by
  have hd := caps_head_domain width rows hc (b+s) (by omega)
  rw [head_domain_offset b s hb] at hd
  have he : headDigit ((rows.getD (b+s) []).take k)=
      headDigit (rows.getD (b+s) []) := by
    cases k with
    | zero => omega
    | succ n =>
        cases (rows.getD (b+s) []) <;> rfl
  simp only [headGuard,decide_eq_true_eq,he]
  exact hd

#print axioms caps_late_partial_edge
#print axioms caps_late_guarded_forward_mem
#print axioms caps_late_head_guard
end W20ScalarT240.LatePrefixTransport
