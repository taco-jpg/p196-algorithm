import P196.W20ScalarT240.Terminal17BackwardAlgebra
import P196.W20ScalarT240.Terminal21TripleFutureActual
import P196.W20ScalarT240.ActualPrefixForward
import P196.W20ScalarT240.ColumnNormalization

/-! Backward selection from the accepted global H23cut2=0. Every theorem
uses the same caps, rows and base; width three is derived internally.
The two new prefix edges retain their distinct actual omitted carries. -/
namespace W20ScalarT240.Terminal17Backward
open Terminal17ThreeFuture ColumnNormalization ActualPrefixForward
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem take_three (q : List Nat) (hq : 3≤q.length) :
    q.take 3=[headDigit q,q.getD 1 0,q.getD 2 0] := by
  cases q with
  | nil => simp at hq
  | cons x xs =>
    cases xs with
    | nil => simp at hq
    | cons y ys =>
      cases ys with
      | nil => simp at hq
      | cons z zs => rfl

def CommonFuture (rows : List (List Nat)) (base : Nat) : Prop :=
  highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 3=1 ∧
  highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 3=0 ∧
  ((rows.getD (base+19) []).take 3=[6,7,9] ∨
    (rows.getD (base+19) []).take 3=[6,7,14]) ∧
  (rows.getD (base+20) []).take 3=[12,15,9]

theorem caps_phase17_zero_five_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (k r : Nat) (hk : k=0 ∨ k=5)
    (hentry : (rows.getD (base+17) []).take 3=[10,k,r]) : False := by
  have p := Terminal17ZeroFiveFuture.caps_phase17_zero_five_future
    width rows hc base hb (caps_width_three width rows hc) k r hk hentry
  have one : highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 2=1 :=
    p.2.1
  have zero := Terminal21TripleFuture.caps_phase23_cut2_zero width rows hc base hb
  exact Nat.zero_ne_one (zero.symm.trans one)

theorem caps_phase17_remaining_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (r : Nat) (hentry : (rows.getD (base+17) []).take 3=[10,7,r])
    (hcases :
      (r=2 ∧ highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 3=0) ∨
      (r=6 ∧ highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 3=1) ∨
      (r=9 ∧ highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 3=0)) :
    False := by
  have p := Terminal17RemainingFuture.caps_phase17_remaining_future
    width rows hc base hb (caps_width_three width rows hc) r hentry hcases
  have one : highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 2=1 :=
    p.2.2.1
  have zero := Terminal21TripleFuture.caps_phase23_cut2_zero width rows hc base hb
  exact Nat.zero_ne_one (zero.symm.trans one)

theorem caps_phase17_seven_refined
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (r : Nat) (hentry : (rows.getD (base+17) []).take 3=[10,7,r]) :
    SevenThirdProfile r
      (highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 3) := by
  have prior := caps_phase17_seven_third_profile width rows hc base hb
    (caps_width_three width rows hc) r hentry
  rcases prior with ⟨hr,h0⟩ | ⟨hr,h1⟩
  · rcases hr with h2 | h4 | h6 | h9
    · exact False.elim (caps_phase17_remaining_excluded width rows hc base hb r
        hentry (Or.inl ⟨h2,h0⟩))
    · exact Or.inl ⟨Or.inl h4,h0⟩
    · exact Or.inl ⟨Or.inr h6,h0⟩
    · exact False.elim (caps_phase17_remaining_excluded width rows hc base hb r
        hentry (Or.inr (Or.inr ⟨h9,h0⟩)))
  · rcases hr with h1r | h6 | h8
    · exact Or.inr ⟨Or.inl h1r,h1⟩
    · exact False.elim (caps_phase17_remaining_excluded width rows hc base hb r
        hentry (Or.inr (Or.inl ⟨h6,h1⟩)))
    · exact Or.inr ⟨Or.inr h8,h1⟩

private theorem one_four_common (rows : List (List Nat)) (base r : Nat)
    (p : Terminal17OneFourFuture.ActualOneFourProfile rows base r) :
    CommonFuture rows base := by
  have q19 := p.2.2.2.2.2.1
  have q20 := p.2.2.2.2.2.2.1
  refine ⟨p.1,p.2.1,?_,q20⟩
  by_cases h : r=1
  · exact Or.inl (by simpa only [if_pos h] using q19)
  · exact Or.inr (by simpa only [if_neg h] using q19)

private theorem coalesced_common (rows : List (List Nat)) (base r : Nat)
    (p : Terminal17SixZeroFuture.ActualCoalescedProfile rows base r) :
    CommonFuture rows base := by
  have q19 := p.2.2.2.2.2.1
  have q20 := p.2.2.2.2.2.2.1
  refine ⟨p.1,p.2.1,?_,q20⟩
  by_cases h : r=6
  · exact Or.inl (by simpa only [if_pos h] using q19)
  · exact Or.inr (by simpa only [if_neg h] using q19)

theorem caps_phase17_seven_common
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (r : Nat) (hentry : (rows.getD (base+17) []).take 3=[10,7,r]) :
    CommonFuture rows base := by
  have hw := caps_width_three width rows hc
  have p := caps_phase17_seven_refined width rows hc base hb r hentry
  rcases p with ⟨hr,h0⟩ | ⟨hr,h1⟩
  · rcases hr with h4 | h6
    · exact one_four_common rows base r
        (Terminal17OneFourFuture.caps_phase17_one_four_future
          width rows hc base hb hw r hentry (Or.inr h4))
    · exact coalesced_common rows base r
        (Terminal17SixZeroFuture.caps_phase17_coalesced_future
          width rows hc base hb hw r hentry (Or.inl ⟨h6,h0⟩))
  · rcases hr with h1r | h8
    · exact one_four_common rows base r
        (Terminal17OneFourFuture.caps_phase17_one_four_future
          width rows hc base hb hw r hentry (Or.inl h1r))
    · exact coalesced_common rows base r
        (Terminal17SixZeroFuture.caps_phase17_coalesced_future
          width rows hc base hb hw r hentry (Or.inr ⟨h8,h1⟩))

theorem caps_phase17_two_common
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (r : Nat) (hentry : (rows.getD (base+17) []).take 3=[10,2,r]) :
    CommonFuture rows base := by
  have p := Terminal17TwoFuture.caps_phase17_two_future width rows hc base hb
    (caps_width_three width rows hc) r hentry
  have zero := Terminal21TripleFuture.caps_phase23_cut2_zero width rows hc base hb
  rcases p.2 with good | bad | bad
  · exact ⟨good.2.1,good.2.2.1,good.1,good.2.2.2.2.1⟩
  · exact False.elim (Nat.zero_ne_one (zero.symm.trans bad.2.2.1))
  · exact False.elim (Nat.zero_ne_one (zero.symm.trans bad.2.2.1))

theorem caps_phase17_two_refined
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (r : Nat) (hentry : (rows.getD (base+17) []).take 3=[10,2,r]) :
    TwoThirdProfile r
      (highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 3) ∧
    CommonFuture rows base := by
  have hw := caps_width_three width rows hc
  have common := caps_phase17_two_common width rows hc base hb r hentry
  have ports := edge_ports width (base+17) _ _
    (actual_edge width rows hc (base+17) (by omega))
  have rb : r≤18 := ports.2.2.1 r (List.mem_of_mem_take (by rw [hentry]; simp))
  let R : Fin 19 := ⟨r,Nat.lt_succ_of_le rb⟩
  obtain ⟨a,aa,e17⟩ := caps_forward_prefix width rows hc base hb
    17 (by decide) 3 (by decide) hw 3 (by decide)
  have q18 : (rows.getD (base+18) []).take 3=row18 2 R a := by
    change (rows.getD (base+18) []).take 3=
      (step 17 ((rows.getD (base+17) []).take 3) a.val).take 3 at e17
    simpa only [hentry,row18] using e17
  obtain ⟨b,ba,e18⟩ := caps_forward_prefix width rows hc base hb
    18 (by decide) 3 (by decide) hw 3 (by decide)
  have q19 : (rows.getD (base+19) []).take 3=row19 2 R a b := by
    change (rows.getD (base+19) []).take 3=
      (step 18 ((rows.getD (base+18) []).take 3) b.val).take 3 at e18
    simpa only [q18,row19] using e18
  have acut : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 3=a.val :=
    aa.symm
  have prior := caps_phase17_triple_profile width rows hc base hb hw 2 r hentry
  rw [acut] at prior
  have selected : row19 2 R a b=[6,7,9] ∨ row19 2 R a b=[6,7,14] := by
    simpa only [q19] using common.2.2.1
  have result := two_selected R a b prior selected
  refine ⟨?_,common⟩
  simpa only [acut] using result

theorem caps_phase17_refined_triple
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    ∃ k r : Nat,
      (rows.getD (base+17) []).take 3=[10,k,r] ∧
      RefinedTriple k r
        (highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 3) ∧
      CommonFuture rows base := by
  have hw := caps_width_three width rows hc
  have ht : base+17<240 := by omega
  have not45 : (base+17)%80≠45 := by
    rcases hb with rfl | rfl | rfl <;> decide
  have bulk := caps_head_bulk_except45 width rows hc (base+17) ht not45
  have rooted : (leftRow (base+17)).getD (cut (base+17)%20) 0=10 := by
    rcases hb with rfl | rfl | rfl <;> rfl
  have head17 : headDigit (rows.getD (base+17) [])=10 := bulk.trans rooted
  have len17 := (caps_head_data width rows hc (base+17) ht).source_length
  have hw17 : 3≤(rows.getD (base+17) []).length := by rw [len17]; exact hw
  let k : Nat := (rows.getD (base+17) []).getD 1 0
  let r : Nat := (rows.getD (base+17) []).getD 2 0
  have entry : (rows.getD (base+17) []).take 3=[10,k,r] := by
    have triple := take_three (rows.getD (base+17) []) hw17
    simpa only [head17] using triple
  have prior := caps_phase17_triple_profile width rows hc base hb hw k r entry
  refine ⟨k,r,entry,?_⟩
  rcases prior with ⟨h0,_⟩ | ⟨h2,_⟩ | ⟨h5,_⟩ | ⟨h7,_⟩
  · exact False.elim (caps_phase17_zero_five_excluded width rows hc base hb k r
      (Or.inl h0) entry)
  · have entry2 : (rows.getD (base+17) []).take 3=[10,2,r] := by
      simpa only [h2] using entry
    have p := caps_phase17_two_refined width rows hc base hb r entry2
    exact ⟨Or.inl ⟨h2,p.1⟩,p.2⟩
  · exact False.elim (caps_phase17_zero_five_excluded width rows hc base hb k r
      (Or.inr h5) entry)
  · have entry7 : (rows.getD (base+17) []).take 3=[10,7,r] := by
      simpa only [h7] using entry
    exact ⟨Or.inr ⟨h7,caps_phase17_seven_refined width rows hc base hb r entry7⟩,
      caps_phase17_seven_common width rows hc base hb r entry7⟩

theorem caps_phase19_common_future
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    CommonFuture rows base := by
  obtain ⟨k,r,entry,profile,common⟩ := caps_phase17_refined_triple width rows hc base hb
  exact common

#print axioms caps_phase17_zero_five_excluded
#print axioms caps_phase17_remaining_excluded
#print axioms caps_phase17_seven_refined
#print axioms caps_phase17_seven_common
#print axioms caps_phase17_two_common
#print axioms caps_phase17_two_refined
#print axioms caps_phase17_refined_triple
#print axioms caps_phase19_common_future
end W20ScalarT240.Terminal17Backward
