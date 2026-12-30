import P196.Boundaries.PeriodicCaps.PeriodicCapReturn.Caps
import P196.Boundaries.Seam228.SpatialThreeBulk.Caps
import P196.Boundaries.UniformCaps.NeutralNineCap.EightBulkRootOne

/-! The already checked arbitrary-prefix RIGHT suffix certificates applied
to the complete 684-edge spatial-three cap. The actual last-to-zero edge
supplies terminal4; the first three/five actual windows supply the old
penultimate/third alphabets. The source rows, inlets and prefix carries
remain independently indexed. No finite suffix certificate is repeated.
This adapter is UNCOMPILED pending the official source-bound gate. -/
namespace PeriodicCapReturn.RightExterior
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76RootSuffixObstruction N76RootSuffixCarry
open N228SpatialThreeBulk PeriodicCapGluing

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

private theorem low_bound (t s : Nat) : lowIn t s≤1 :=
  (actual_bulk_facts t s).2.2.1

private def evenFrame (li j hi base border : Nat) : CapFrame :=
  ⟨li,hi,0,[base],[j],[],true,true,[base+1],[j],[],true,true,[],[border]⟩

private def oddFrame (li base : Nat) : CapFrame :=
  ⟨li,0,0,[base],[],[base],true,true,[base+1],[],[base],true,true,[],[2*base]⟩

private def closingFrame (li v : Nat) : CapFrame :=
  ⟨li,0,1,[2],[],[2],true,true,[3],[],[2],true,true,[v],[]⟩

private theorem even_window_of_accept (li j hi base border : Nat)
    (X Z : List Nat) (hli : li≤1)
    (ha : Accept (evenFrame li j hi base border) X Z) :
    window X li hi [base+exitCarry X li] [j] []=Z++[border] := by
  have hb := exit_bound X li hli ha.1
  have he : exitCarry X li=0 ∨ exitCarry X li=1 := by omega
  rcases he with he|he
  all_goals simpa [frameWindow,evenFrame,he] using ha.2.2.1

private theorem odd_window_of_accept (li base : Nat) (X Z : List Nat)
    (hli : li≤1) (ha : Accept (oddFrame li base) X Z) :
    window X li 0 [base+exitCarry X li] [] [base]=Z++[2*base] := by
  have hb := exit_bound X li hli ha.1
  have he : exitCarry X li=0 ∨ exitCarry X li=1 := by omega
  rcases he with he|he
  all_goals simpa [frameWindow,oddFrame,he] using ha.2.2.1

private theorem opening_even_frame (t s : Nat)
    (ht : t=0 ∨ t=2 ∨ t=4) :
    rightFrameAt t s=evenFrame (lowIn t s) (highDigit t (s+2))
      (if t=4 then 0 else 1) (if t=4 then 4 else 0)
      (if t=2 then 2 else 5) := by
  rcases ht with rfl|rfl|rfl
  all_goals rw [right_frame_formula]
  all_goals rfl

private theorem opening_odd_frame (t s : Nat) (ht : t=1 ∨ t=3) :
    rightFrameAt t s=oddFrame (lowIn t s) (if t=1 then 5 else 2) := by
  rcases ht with rfl|rfl
  all_goals rw [right_frame_formula]
  all_goals rfl

private theorem opening_even_window (t s : Nat) (X Z : List Nat)
    (ht : t=0 ∨ t=2 ∨ t=4) (ha : Accept (rightFrameAt t s) X Z) :
    window X (lowIn t s) (if t=4 then 0 else 1)
      [(if t=4 then 4 else 0)+exitCarry X (lowIn t s)]
      [highDigit t (s+2)] []=Z++[if t=2 then 2 else 5] := by
  rw [opening_even_frame t s ht] at ha
  exact even_window_of_accept _ _ _ _ _ X Z (low_bound t s) ha

private theorem opening_odd_window (t s : Nat) (X Z : List Nat)
    (ht : t=1 ∨ t=3) (ha : Accept (rightFrameAt t s) X Z) :
    window X (lowIn t s) 0
      [(if t=1 then 5 else 2)+exitCarry X (lowIn t s)]
      [] [if t=1 then 5 else 2]=Z++[2*(if t=1 then 5 else 2)] := by
  rw [opening_odd_frame t s ht] at ha
  exact odd_window_of_accept _ _ X Z (low_bound t s) ha

private theorem opening_edge (s : Nat) (R : Nat → List Nat)
    (h : RightCaps 684 (fun t=>tile t s) R) (t : Nat) (ht : t<5) :
    Accept (rightFrameAt t s) (word t s++R t) (word (t+1) s++R (t+1)) := by
  have hs := h t (by omega)
  have hm : (t+1)%684=t+1 := Nat.mod_eq_of_lt (by omega)
  change Accept (rightFrameAt t s) (word t s++R t)
    (word (t+1) s++R ((t+1)%684)) at hs
  simpa only [hm] using hs

private theorem terminal_fields (s : Nat) :
    TerminalRightEnd.Fields (rightFrameAt 0 s)
      (highDigit 0 (s+2)) (highDigit 0 (s+2)) := by
  rw [right_frame_formula]
  exact ⟨low_bound 0 s,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- Full-source version. The preceding source is the actual row683, and
the successor is the actual root row0. Only the frame/bulk clocks reduce. -/
theorem returning_right_full_terminal684 (s : Nat) (R : Nat → List Nat)
    (h : RightCaps 684 (fun t=>tile t s) R) (P : List Nat) (a : Nat)
    (hroot : word 0 s++R 0=P++[a]) :
    a=4 ∧ exitCarry (word 683 s++R 683) (lowIn 683 s)=0 := by
  let X := word 683 s++R 683
  have hf : rightFrameAt 683 s=closingFrame (lowIn 683 s) (cell 0 (s+2)) := by
    rw [right_frame_formula]
    rfl
  have hs := h 683 (by decide)
  change Accept (rightFrameAt 683 s) X (word 0 s++R 0) at hs
  rw [hf] at hs
  have hb := exit_bound X (lowIn 683 s) (low_bound 683 s) hs.1
  have he : exitCarry X (lowIn 683 s)=0 ∨ exitCarry X (lowIn 683 s)=1 := by omega
  have hw : window X (lowIn 683 s) 0 [2+exitCarry X (lowIn 683 s)] [] [2] =
      ([cell 0 (s+2)]++P)++[a] := by
    have hw := hs.2.2.1
    rw [hroot] at hw
    rcases he with he|he
    all_goals simpa [frameWindow,closingFrame,he,List.append_assoc] using hw
  rw [odd_window] at hw
  simp only [List.zipWith_cons_cons,List.zipWith_nil_left] at hw
  have hlast := congrArg (fun L : List Nat => L.getLastD 0) hw
  simp only [List.getLastD_concat] at hlast
  have h0 := opening_edge s R h 0 (by decide)
  rw [hroot] at h0
  have ht := TerminalRightEnd.last_coefficient (rightFrameAt 0 s)
    (highDigit 0 (s+2)) (highDigit 0 (s+2)) (terminal_fields s)
    P (word 1 s++R 1) a h0
  constructor
  · rcases ht with ht|ht <;> omega
  · change exitCarry X (lowIn 683 s)=0
    rcases ht with ht|ht <;> omega

theorem returning_right_root_terminal684 (s : Nat) (R : Nat → List Nat)
    (h : RightCaps 684 (fun t=>tile t s) R) (P : List Nat) (a : Nat)
    (hroot : R 0=P++[a]) :
    a=4 ∧ exitCarry (word 683 s++R 683) (lowIn 683 s)=0 := by
  apply returning_right_full_terminal684 s R h (word 0 s++P) a
  rw [hroot,List.append_assoc]

/-- RootTwoGate's existing three certificates are used with the actual
binary inlets and actual independent source prefixes. -/
theorem returning_right_full_penultimate684 (s : Nat) (R : Nat → List Nat)
    (h : RightCaps 684 (fun t=>tile t s) R) (P : List Nat) (x a : Nat)
    (hroot : word 0 s++R 0=P++[x,a]) : x=1 ∨ x=10 := by
  by_cases hgood : x=1 ∨ x=10
  · exact hgood
  apply False.elim
  have h0 := opening_edge s R h 0 (by decide)
  have h1 := opening_edge s R h 1 (by decide)
  have h2 := opening_edge s R h 2 (by decide)
  have hxb : x≤18 := h0.1 x (by simp [hroot])
  let xf : Fin 19 := ⟨x,by omega⟩
  have ha4 := (returning_right_full_terminal684 s R h (P++[x]) a
    (by simpa only [List.append_assoc,List.singleton_append] using hroot)).1
  subst a
  have hw0 := opening_even_window 0 s (word 0 s++R 0) (word 1 s++R 1)
    (Or.inl rfl) h0
  rw [hroot] at hw0
  have hb0 : bounded (P++[x,4]) := by rw [←hroot]; exact h0.1
  have ht1 := even_step P [x,4] (word 1 s++R 1)
    (lowIn 0 s) 1 0 (highDigit 0 (s+2)) 5
    (low_bound 0 s) hb0 (by simp) (by simpa using hw0)
    RootTwoGate.bad1 (fun c => RootTwoGate.check0 xf c hgood)
  obtain ⟨S,hS,P1,hX1⟩ := ht1
  have hc1 := RootTwoGate.check1 S hS
  have hw1 := opening_odd_window 1 s (word 1 s++R 1) (word 2 s++R 2)
    (Or.inl rfl) h1
  rw [hX1] at hw1
  have hb1 : bounded (P1++S) := by rw [←hX1]; exact h1.1
  have ht2 := odd_step P1 S (word 2 s++R 2) (lowIn 1 s) 5
    (low_bound 1 s) hb1 (by simpa using hw1) RootTwoGate.bad2 hc1.2
  obtain ⟨S,hS,P2,hX2⟩ := ht2
  have hc2 := RootTwoGate.check2 S hS
  have hw2 := opening_even_window 2 s (word 2 s++R 2) (word 3 s++R 3)
    (Or.inr (Or.inl rfl)) h2
  rw [hX2] at hw2
  have hb2 : bounded (P2++S) := by rw [←hX2]; exact h2.1
  have ht3 := even_step P2 S (word 3 s++R 3)
    (lowIn 2 s) 1 0 (highDigit 2 (s+2)) 2
    (low_bound 2 s) hb2 hc2.1 (by simpa using hw2) RootTwoGate.bad3 hc2.2
  obtain ⟨S,hS,_,_⟩ := ht3
  exact List.not_mem_nil hS

theorem returning_right_root_penultimate684 (s : Nat) (R : Nat → List Nat)
    (h : RightCaps 684 (fun t=>tile t s) R) (P : List Nat) (x a : Nat)
    (hroot : R 0=P++[x,a]) : x=1 ∨ x=10 := by
  apply returning_right_full_penultimate684 s R h (word 0 s++P) x a
  rw [hroot,List.append_assoc]

/-- Reuse the already checked exceptional914 certificates, with arbitrary
actual prefix and the spatial-three inlets. -/
theorem returning_right_full_not914684 (s : Nat) (R : Nat → List Nat)
    (h : RightCaps 684 (fun t=>tile t s) R) (P : List Nat) :
    word 0 s++R 0≠P++[9,1,4] := by
  intro hroot
  have h0 := opening_edge s R h 0 (by decide)
  have h1 := opening_edge s R h 1 (by decide)
  have h2 := opening_edge s R h 2 (by decide)
  have hw0 := opening_even_window 0 s (word 0 s++R 0) (word 1 s++R 1)
    (Or.inl rfl) h0
  rw [hroot] at hw0
  have hb0 : bounded (P++[9,1,4]) := by rw [←hroot]; exact h0.1
  have ht1 := even_step P [9,1,4] (word 1 s++R 1)
    (lowIn 0 s) 1 0 (highDigit 0 (s+2)) 5
    (low_bound 0 s) hb0 (by simp) (by simpa using hw0)
    existingEight914First existingEight914Check0
  obtain ⟨S,hS,P1,hX1⟩ := ht1
  have hw1 := opening_odd_window 1 s (word 1 s++R 1) (word 2 s++R 2)
    (Or.inl rfl) h1
  rw [hX1] at hw1
  have hb1 : bounded (P1++S) := by rw [←hX1]; exact h1.1
  have ht2 := odd_step P1 S (word 2 s++R 2) (lowIn 1 s) 5
    (low_bound 1 s) hb1 (by simpa using hw1)
    existingEight914Second (existingEight914Check1 S hS)
  obtain ⟨S,hS,P2,hX2⟩ := ht2
  have hc2 := existingEight914Check2 S hS
  have hw2 := opening_even_window 2 s (word 2 s++R 2) (word 3 s++R 3)
    (Or.inr (Or.inl rfl)) h2
  rw [hX2] at hw2
  have hb2 : bounded (P2++S) := by rw [←hX2]; exact h2.1
  have ht3 := even_step P2 S (word 3 s++R 3)
    (lowIn 2 s) 1 0 (highDigit 2 (s+2)) 2
    (low_bound 2 s) hb2 hc2.1 (by simpa using hw2) [] hc2.2
  obtain ⟨S,hS,_,_⟩ := ht3
  exact List.not_mem_nil hS

/-- A single physical consumer shared by the already checked ten branch
and its checked one-to-ten suffix identity. -/
private theorem impossible_third_projection (s : Nat) (R : Nat → List Nat)
    (h : RightCaps 684 (fun t=>tile t s) R) (P : List Nat) (a x : Nat)
    (hroot : word 0 s++R 0=P++[a,x,4])
    (hc0 : ∀ c : Fin 2, Good RootTenGate.bad1 5 (evenTail [a,x,4] c.val 1 0)) :
    False := by
  have h0 := opening_edge s R h 0 (by decide)
  have h1 := opening_edge s R h 1 (by decide)
  have h2 := opening_edge s R h 2 (by decide)
  have h3 := opening_edge s R h 3 (by decide)
  have h4 := opening_edge s R h 4 (by decide)
  have hw0 := opening_even_window 0 s (word 0 s++R 0) (word 1 s++R 1)
    (Or.inl rfl) h0
  rw [hroot] at hw0
  have hb0 : bounded (P++[a,x,4]) := by rw [←hroot]; exact h0.1
  have ht1 := even_step P [a,x,4] (word 1 s++R 1)
    (lowIn 0 s) 1 0 (highDigit 0 (s+2)) 5
    (low_bound 0 s) hb0 (by simp) (by simpa using hw0) RootTenGate.bad1 hc0
  obtain ⟨S,hS,P1,hX1⟩ := ht1
  have hc1 := RootTenGate.check1 S hS
  have hw1 := opening_odd_window 1 s (word 1 s++R 1) (word 2 s++R 2)
    (Or.inl rfl) h1
  rw [hX1] at hw1
  have hb1 : bounded (P1++S) := by rw [←hX1]; exact h1.1
  have ht2 := odd_step P1 S (word 2 s++R 2) (lowIn 1 s) 5
    (low_bound 1 s) hb1 (by simpa using hw1) RootTenGate.bad2 hc1.2
  obtain ⟨S,hS,P2,hX2⟩ := ht2
  have hc2 := RootTenGate.check2 S hS
  have hw2 := opening_even_window 2 s (word 2 s++R 2) (word 3 s++R 3)
    (Or.inr (Or.inl rfl)) h2
  rw [hX2] at hw2
  have hb2 : bounded (P2++S) := by rw [←hX2]; exact h2.1
  have ht3 := even_step P2 S (word 3 s++R 3)
    (lowIn 2 s) 1 0 (highDigit 2 (s+2)) 2
    (low_bound 2 s) hb2 hc2.1 (by simpa using hw2) RootTenGate.bad3 hc2.2
  obtain ⟨S,hS,P3,hX3⟩ := ht3
  have hc3 := RootTenGate.check3 S hS
  have hw3 := opening_odd_window 3 s (word 3 s++R 3) (word 4 s++R 4)
    (Or.inr rfl) h3
  rw [hX3] at hw3
  have hb3 : bounded (P3++S) := by rw [←hX3]; exact h3.1
  have ht4 := odd_step P3 S (word 4 s++R 4) (lowIn 3 s) 2
    (low_bound 3 s) hb3 (by simpa using hw3) RootTenGate.bad4 hc3.2
  obtain ⟨S,hS,P4,hX4⟩ := ht4
  have hc4 := RootTenGate.check4 S hS
  have hw4 := opening_even_window 4 s (word 4 s++R 4) (word 5 s++R 5)
    (Or.inr (Or.inr rfl)) h4
  rw [hX4] at hw4
  have hb4 : bounded (P4++S) := by rw [←hX4]; exact h4.1
  have ht5 := even_step P4 S (word 5 s++R 5)
    (lowIn 4 s) 0 4 (highDigit 4 (s+2)) 5
    (low_bound 4 s) hb4 hc4.1 (by simpa using hw4) RootTenGate.bad5 hc4.2
  obtain ⟨S,hS,_,_⟩ := ht5
  exact List.not_mem_nil hS

/-- The complete original-cap implication. The alphabet belongs to the old
RootTen and symbolic RootOne proofs; only this684 spatial-three adapter is new. -/
theorem returning_right_full_third684 (s : Nat) (R : Nat → List Nat)
    (h : RightCaps 684 (fun t=>tile t s) R) (P : List Nat) (a x z : Nat)
    (hroot : word 0 s++R 0=P++[a,x,z]) :
    a∈[1,3,5,10,12,14] ∧ (x=1 ∨ x=10) ∧ z=4 := by
  have hz := (returning_right_full_terminal684 s R h (P++[a,x]) z
    (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using hroot)).1
  subst z
  have hx := returning_right_full_penultimate684 s R h (P++[a]) x 4
    (by simpa only [List.append_assoc,List.singleton_append] using hroot)
  refine ⟨?_,hx,rfl⟩
  by_cases hgood : a∈[1,3,5,10,12,14]
  · exact hgood
  apply False.elim
  have h0 := opening_edge s R h 0 (by decide)
  have hab : a≤18 := h0.1 a (by simp [hroot])
  let af : Fin 19 := ⟨a,by omega⟩
  rcases hx with rfl|rfl
  · by_cases h9 : a=9
    · subst a
      exact (returning_right_full_not914684 s R h P) hroot
    · apply impossible_third_projection s R h P a 1 hroot
      intro c
      rw [NeutralNineCap.EightBulkRootOne.opening_tail_one_eq_ten
        a c.val hab (by omega) h9]
      exact RootTenGate.check0 af c hgood
  · exact impossible_third_projection s R h P a 10 hroot
      (fun c => RootTenGate.check0 af c hgood)

theorem returning_right_root_tail684 (s : Nat) (R : Nat → List Nat)
    (h : RightCaps 684 (fun t=>tile t s) R) (P : List Nat) (a x z : Nat)
    (hroot : R 0=P++[a,x,z]) :
    a∈[1,3,5,10,12,14] ∧ (x=1 ∨ x=10) ∧ z=4 := by
  apply returning_right_full_third684 s R h (word 0 s++P) a x z
  rw [hroot,List.append_assoc]

#print axioms returning_right_full_terminal684
#print axioms returning_right_root_terminal684
#print axioms returning_right_full_penultimate684
#print axioms returning_right_root_penultimate684
#print axioms returning_right_full_not914684
#print axioms returning_right_full_third684
#print axioms returning_right_root_tail684
end PeriodicCapReturn.RightExterior
