import P196.Boundaries.Scalar240.PrefixWindows.PrefixPhysical
import P196.Boundaries.Scalar240.ThirdColumn.TripleWitness

/-! The particular saved triples at47..53 cannot occur in an original
full cap of width at least5. All missing coefficients and all inward
carries come from the same actual cap rows. No lap identification occurs. -/
namespace W20ScalarT240.ExceptionalPrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

private theorem caps_edge_at (width : Nat) (rows : List (List Nat))
    (h : capsB width rows = true) (t : Nat) (ht : t < 240) :
    edgeB width t (rows.getD t []) (rows.getD ((t + 1) % 240) []) = true := by
  have hc := h
  simp only [capsB, Bool.and_eq_true, decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem caps_row_length (width : Nat) (rows : List (List Nat))
    (h : capsB width rows = true) (t : Nat) (ht : t < 240) :
    (rows.getD t []).length = width := by
  have he := caps_edge_at width rows h t ht
  simp only [edgeB, Bool.and_eq_true, decide_eq_true_eq] at he
  rcases he with ⟨⟨⟨⟨⟨⟨⟨_, hs⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  exact hs

private theorem take_succ_getD (Q : List Nat) (n : Nat) (hn : n < Q.length) :
    Q.take (n + 1) = Q.take n ++ [Q.getD n 0] := by
  have hget : Q.getD n 0 = Q[n]'hn := by
    simp only [List.getD_eq_getElem?_getD, List.getD_getElem?, dif_pos hn]
  simpa only [hget] using List.take_succ_eq_append_getElem hn

private theorem take_four (Q : List Nat) (a b c : Nat)
    (hlen : 4 ≤ Q.length) (h3 : Q.take 3 = [a,b,c]) :
    Q.take 4 = [a,b,c,Q.getD 3 0] := by
  rw [take_succ_getD Q 3 (by omega), h3]
  rfl

private theorem take_five (Q : List Nat) (a b c : Nat)
    (hlen : 5 ≤ Q.length) (h3 : Q.take 3 = [a,b,c]) :
    Q.take 5 = [a,b,c,Q.getD 3 0,Q.getD 4 0] := by
  rw [take_succ_getD Q 4 (by omega),
    take_four Q a b c (by omega) h3]
  rfl


private theorem caps_prefix_at (width : Nat) (rows : List (List Nat))
    (h : capsB width rows = true) (t : Nat) (ht : t < 240)
    (k : Nat) (hk0 : 0 < k) (hkw : k ≤ width) :
    partialEdgeB t ((rows.getD t []).take k)
      ((rows.getD ((t + 1) % 240) []).take (k - advance t))
      ((norm ((rows.getD t []).drop k).reverse (scalarCarry t)).2) = true :=
  edge_partial_prefix width t (rows.getD t []) (rows.getD ((t + 1) % 240) []) k
    (caps_edge_at width rows h t ht) ht hk0 hkw

/-- These seven saved triples cannot simultaneously occur in an original cap.
Missing coefficients and suffix carries come from the same actual rows. -/
theorem caps_saved_triples_impossible (width : Nat) (rows : List (List Nat))
    (hw : 5 ≤ width) (h : capsB width rows = true)
    (h47 : (rows.getD 47 []).take 3 = [13,5,9])
    (h48 : (rows.getD 48 []).take 3 = [7,12,9])
    (h49 : (rows.getD 49 []).take 3 = [10,3,9])
    (h50 : (rows.getD 50 []).take 3 = [0,8,9])
    (h51 : (rows.getD 51 []).take 3 = [6,8,17])
    (h52 : (rows.getD 52 []).take 3 = [13,17,15])
    (h53 : (rows.getD 53 []).take 3 = [12,14,10]) : False := by
  have hlen (t : Nat) (ht : t < 240) : 5 ≤ (rows.getD t []).length := by
    rw [caps_row_length width rows h t ht]
    exact hw
  have p47 := take_four (rows.getD 47 []) 13 5 9
    (by have hl := hlen 47 (by decide); omega) h47
  have p48 := take_four (rows.getD 48 []) 7 12 9
    (by have hl := hlen 48 (by decide); omega) h48
  have p49 := take_four (rows.getD 49 []) 10 3 9
    (by have hl := hlen 49 (by decide); omega) h49
  have p50 := take_four (rows.getD 50 []) 0 8 9
    (by have hl := hlen 50 (by decide); omega) h50
  have p51 := take_four (rows.getD 51 []) 6 8 17
    (by have hl := hlen 51 (by decide); omega) h51
  have p52 := take_four (rows.getD 52 []) 13 17 15
    (by have hl := hlen 52 (by decide); omega) h52
  have p48five := take_five (rows.getD 48 []) 7 12 9 (hlen 48 (by decide)) h48
  let carry (t k : Nat) : Nat :=
    (norm ((rows.getD t []).drop k).reverse (scalarCarry t)).2
  apply no_shared_saved_prefix_chain
    ((rows.getD 47 []).getD 3 0)
    ((rows.getD 48 []).getD 3 0) ((rows.getD 48 []).getD 4 0)
    ((rows.getD 49 []).getD 3 0) ((rows.getD 50 []).getD 3 0)
    ((rows.getD 51 []).getD 3 0) ((rows.getD 52 []).getD 3 0)
    (carry 47 4) (carry 48 5) (carry 49 4)
    (carry 50 4) (carry 51 4) (carry 52 4)
  · have hp := caps_prefix_at width rows h 47 (by decide) 4 (by decide) (by omega)
    change partialEdgeB 47 ((rows.getD 47 []).take 4)
      ((rows.getD 48 []).take 4) (carry 47 4) = true at hp
    simpa only [p47, p48] using hp
  · have hp := caps_prefix_at width rows h 48 (by decide) 5 (by decide) hw
    change partialEdgeB 48 ((rows.getD 48 []).take 5)
      ((rows.getD 49 []).take 4) (carry 48 5) = true at hp
    simpa only [p48five, p49] using hp
  · have hp := caps_prefix_at width rows h 49 (by decide) 4 (by decide) (by omega)
    change partialEdgeB 49 ((rows.getD 49 []).take 4)
      ((rows.getD 50 []).take 4) (carry 49 4) = true at hp
    simpa only [p49, p50] using hp
  · have hp := caps_prefix_at width rows h 50 (by decide) 4 (by decide) (by omega)
    change partialEdgeB 50 ((rows.getD 50 []).take 4)
      ((rows.getD 51 []).take 4) (carry 50 4) = true at hp
    simpa only [p50, p51] using hp
  · have hp := caps_prefix_at width rows h 51 (by decide) 4 (by decide) (by omega)
    change partialEdgeB 51 ((rows.getD 51 []).take 4)
      ((rows.getD 52 []).take 4) (carry 51 4) = true at hp
    simpa only [p51, p52] using hp
  · have hp := caps_prefix_at width rows h 52 (by decide) 4 (by decide) (by omega)
    change partialEdgeB 52 ((rows.getD 52 []).take 4)
      ((rows.getD 53 []).take 3) (carry 52 4) = true at hp
    simpa only [p52, h53] using hp

/-- All eight saved representatives have these same seven original-position
triples. This finite check only reads the existing trace data. -/
theorem saved_trace_seven_prefixes (m : Fin 8) :
    OuterTriple.coeffPrefix ((OuterTriple.traceFor m.val).getD 47 default) = [13,5,9] ∧
    OuterTriple.coeffPrefix ((OuterTriple.traceFor m.val).getD 48 default) = [7,12,9] ∧
    OuterTriple.coeffPrefix ((OuterTriple.traceFor m.val).getD 49 default) = [10,3,9] ∧
    OuterTriple.coeffPrefix ((OuterTriple.traceFor m.val).getD 50 default) = [0,8,9] ∧
    OuterTriple.coeffPrefix ((OuterTriple.traceFor m.val).getD 51 default) = [6,8,17] ∧
    OuterTriple.coeffPrefix ((OuterTriple.traceFor m.val).getD 52 default) = [13,17,15] ∧
    OuterTriple.coeffPrefix ((OuterTriple.traceFor m.val).getD 53 default) = [12,14,10] := by
  revert m
  decide

/-- No original cap of width at least five realizes any of the eight saved
concrete triple sequences. This does not exclude their head masks or other
three-column paths with those masks. -/
theorem caps_saved_trace_impossible (width : Nat) (rows : List (List Nat))
    (m : Fin 8) (hw : 5 ≤ width) (h : capsB width rows = true)
    (htrace : ∀ t : Nat, t < 240 →
      (rows.getD t []).take 3 =
        OuterTriple.coeffPrefix ((OuterTriple.traceFor m.val).getD t default)) :
    False := by
  rcases saved_trace_seven_prefixes m with
    ⟨p47, p48, p49, p50, p51, p52, p53⟩
  exact caps_saved_triples_impossible width rows hw h
    ((htrace 47 (by decide)).trans p47)
    ((htrace 48 (by decide)).trans p48)
    ((htrace 49 (by decide)).trans p49)
    ((htrace 50 (by decide)).trans p50)
    ((htrace 51 (by decide)).trans p51)
    ((htrace 52 (by decide)).trans p52)
    ((htrace 53 (by decide)).trans p53)

#print axioms caps_saved_triples_impossible
#print axioms saved_trace_seven_prefixes
#print axioms caps_saved_trace_impossible

end W20ScalarT240.ExceptionalPrefix
