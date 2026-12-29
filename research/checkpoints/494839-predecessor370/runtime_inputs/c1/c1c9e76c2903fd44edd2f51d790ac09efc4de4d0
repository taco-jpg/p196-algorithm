import P196.W20ScalarT240.PrefixWindowCaps

/-! Continue from the actual next base after phase79. Only row-index arithmetic
and known exterior ports are normalized. Every omitted suffix and scalar inlet
remains attached to its own actual row. -/
namespace W20ScalarT240.PrefixNextBaseTransport
open ExceptionalPrefix PrefixWindow45
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

def nextBase (b : Nat) : Nat := (b+80)%240

theorem nextBase_allowed (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) :
    nextBase b=0 ∨ nextBase b=80 ∨ nextBase b=160 := by
  unfold nextBase
  rcases hb with rfl | rfl | rfl <;> omega

theorem nextBase_index (b s : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (hs : s<80) :
    (b+80+s)%240 = nextBase b+s := by
  unfold nextBase
  rcases hb with rfl | rfl | rfl <;> omega

/-- The accepted early-prefix theorem applies at the actual next base.
This supplies normalized sources0,1,2 for the physical phases80,81,82. -/
theorem caps_next_base_partial_edge
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (s : Nat) (hs : s≤2) (k : Nat) (hk0 : 0<k) (hkw : k≤width) :
    partialEdgeB s ((rows.getD ((b+80+s)%240) []).take k)
      ((rows.getD ((b+80+(s+1))%240) []).take (k-advance s))
      (norm ((rows.getD ((b+80+s)%240) []).drop k).reverse
        (scalarCarry ((b+80+s)%240))).2=true := by
  have he := caps_window_partial_edge width rows hc
    (nextBase b) (nextBase_allowed b hb) s (by omega) k hk0 hkw
  have hsrc := nextBase_index b s hb (by omega)
  have hdst := nextBase_index b (s+1) hb (by omega)
  simpa only [hsrc, hdst] using he

/-- The Fin2 branch is the same source row's actual omitted-suffix carry. -/
theorem caps_next_base_inlet
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (s : Nat) (hs : s≤2) (k : Nat) (hk0 : 0<k) (hkw : k≤width) :
    ∃ c : Fin 2,
      c.val=(norm ((rows.getD ((b+80+s)%240) []).drop k).reverse
        (scalarCarry ((b+80+s)%240))).2 ∧
      partialEdgeB s ((rows.getD ((b+80+s)%240) []).take k)
        ((rows.getD ((b+80+(s+1))%240) []).take (k-advance s))
        c.val=true := by
  have he := caps_next_base_partial_edge width rows hc b hb s hs k hk0 hkw
  have hh := he
  simp only [partialEdgeB, Bool.and_eq_true, decide_eq_true_eq] at hh
  exact ⟨⟨_, Nat.lt_succ_of_le hh.1.1.2⟩, rfl, he⟩

/-- Actual next-base heads satisfy the accepted normalized early head domain.
Only headDomain's known ports are shifted; unknown rows are not equated. -/
theorem caps_next_base_head_domain
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (s : Nat) (hs : s≤3) (k : Nat) (hk0 : 0<k) :
    headDigit ((rows.getD ((b+80+s)%240) []).take k) ∈ headDomain s := by
  have hb' := nextBase_allowed b hb
  have hd := caps_head_domain width rows hc (nextBase b+s) (by omega)
  have h80 : (nextBase b+s)%80=s%80 := by omega
  have h8 : (nextBase b+s)%8=s%8 := by omega
  have hcut : cut (nextBase b+s)%20=cut s%20 := by
    unfold cut
    omega
  have hdomain : headDomain (nextBase b+s)=headDomain s := by
    simp only [headDomain, h80, leftRow, h8, hcut]
  rw [hdomain] at hd
  rw [nextBase_index b s hb (by omega)]
  have hhead :
      headDigit ((rows.getD (nextBase b+s) []).take k) =
        headDigit (rows.getD (nextBase b+s) []) := by
    cases k with
    | zero => omega
    | succ n =>
        cases (rows.getD (nextBase b+s) []) <;> rfl
  simpa only [hhead] using hd

#print axioms nextBase_allowed
#print axioms nextBase_index
#print axioms caps_next_base_partial_edge
#print axioms caps_next_base_inlet
#print axioms caps_next_base_head_domain
end W20ScalarT240.PrefixNextBaseTransport
