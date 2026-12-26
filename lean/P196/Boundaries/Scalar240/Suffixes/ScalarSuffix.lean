import P196.Boundaries.Scalar240.Gauge.GaugePhysical
import P196.Boundaries.Scalar240.Suffixes.Tail
import P196.Boundaries.Scalar240.OuterColumns.ExceptionalHead

/-! Same-clock scalar suffix padding and conditional removal.
Both actual carry exits and both crops remain in the original edgeB.
Removal requires the actual preceding low exit to match scalarCarry.
The established gauge package supplies normalization and raw reconstruction. -/
namespace W20ScalarT240
open W20ScalarGauge
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
set_option Elab.async false

private theorem scalar_suffix_norm_low (A : List Nat) (t : Nat)
    (hL : (norm A (leftLow t (cut t))).2=scalarCarry t) :
    norm (A++[scalar t]) (leftLow t (cut t))=
      ((norm A (leftLow t (cut t))).1++[scalarDigit t],scalarCarry t) := by
  rw [norm_append_eq]
  simp only [hL,norm,(scalar_facts_all t).2.2.1,scalarDigit]

private theorem scalar_suffix_norm_high (A : List Nat) (t : Nat) :
    norm (A++[scalar t]).reverse (scalarCarry t)=
      (scalarDigit t::(norm A.reverse (scalarCarry t)).1,
        (norm A.reverse (scalarCarry t)).2) := by
  simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
    List.singleton_append,norm,(scalar_facts_all t).2.2.1,scalarDigit]

private theorem window_scalar_suffix (g y d : Nat) (U H : List Nat)
    (hLen : U.length=H.length) :
    window g y d (U++[d]) (H++[d])=window g y d U H++[2*d] := by
  by_cases hg : g=0
  · simp only [window,hg,↓reduceIte]
    have hp : (U++[d]).length=(H++[d]).length := by
      simp only [List.length_append,List.length_singleton,hLen]
    rw [List.zipWith_append hp]
    simp only [List.zipWith_cons_cons,List.zipWith_nil_left,Nat.two_mul]
  · simp only [window,hg,↓reduceIte,←List.cons_append]
    rw [List.zipWith_append (by simp only [List.length_append,List.length_singleton,
      List.length_cons,List.length_nil,Nat.zero_add,hLen])]
    simp only [List.zipWith_cons_cons,List.zipWith_nil_left,Nat.two_mul]

private theorem rawWindow_as_window (width t : Nat) (A : List Nat)
    (hw : 0<width) (hs : A.length=width) :
    rawWindow width t A=
      window (clock t) (leftHighDigit t (cut t+19)) (scalarDigit t)
        (norm A (leftLow t (cut t))).1
        (norm A.reverse (scalarCarry t)).1.reverse := by
  simpa only [rawR_zero,carryR,scalarR,digitR,Nat.add_zero,scalarCarry,scalarDigit]
    using rawR_window 0 width t A hw hs

theorem rawWindow_scalar_suffix (width t : Nat) (A : List Nat)
    (hw : 0<width) (hs : A.length=width)
    (hL : (norm A (leftLow t (cut t))).2=scalarCarry t) :
    rawWindow (width+1) t (A++[scalar t])=
      rawWindow width t A++[scalar ((t+1)%240)] := by
  rw [rawWindow_as_window (width+1) t _ (by omega)
    (by simp only [List.length_append,List.length_singleton,hs]),
    scalar_suffix_norm_low A t hL,scalar_suffix_norm_high A t]
  simp only [List.reverse_cons]
  rw [window_scalar_suffix _ _ _ _ _
    (by simp only [List.length_reverse,norm_length_eq]),
    ←rawWindow_as_window width t A hw hs,←(scalar_facts_all t).2.2.2]

theorem edge_scalar_padding (width t : Nat) (A B : List Nat)
    (he : edgeB width t A B=true) :
    edgeB (width+1) t (A++[scalar t]) (B++[scalar ((t+1)%240)])=true := by
  have heR : edgeR 0 width t A B=true := by simpa only [edgeR_zero] using he
  have hr := edge_raw_eq 0 width t A B heR
  simp only [rawR_zero,scalarR,Nat.add_zero] at hr
  have he' := he
  simp only [edgeB,Bool.and_eq_true,decide_eq_true_eq] at he'
  rcases he' with ⟨⟨⟨⟨⟨⟨⟨hw,hs⟩,hd⟩,hb⟩,hbd⟩,hL⟩,hH⟩,_⟩
  have hA : ∀x∈A,x≤18 := by
    simpa only [List.all_eq_true,decide_eq_true_eq] using hb
  have hB : ∀x∈B,x≤18 := by
    simpa only [List.all_eq_true,decide_eq_true_eq] using hbd
  have hAp : ∀x∈A++[scalar t],x≤18 := by
    simpa only [List.forall_mem_append,List.forall_mem_singleton] using
      And.intro hA (scalar_facts_all t).1
  have hBp : ∀x∈B++[scalar ((t+1)%240)],x≤18 := by
    simpa only [List.forall_mem_append,List.forall_mem_singleton] using
      And.intro hB (scalar_facts_all ((t+1)%240)).1
  rw [←edgeR_zero]
  apply edgeR_of_raw_eq 0 (width+1) t _ _ (by omega)
    (by simp only [List.length_append,List.length_singleton,hs])
    (by simp only [List.length_append,List.length_singleton,hd]) hAp hBp
  · simpa only [carryR,scalarR,Nat.add_zero,scalarCarry] using
      congrArg Prod.snd (scalar_suffix_norm_low A t hL)
  · change (norm (A++[scalar t]).reverse (scalarCarry t)).2=leftHigh t (cut t)
    rw [scalar_suffix_norm_high,hH]
  · simp only [rawR_zero,scalarR,Nat.add_zero,borderCell]
    rw [rawWindow_scalar_suffix width t A hw hs hL,hr]
    by_cases ha : advance t=1 <;> simp only [ha,↓reduceIte,List.cons_append]

/-- Exact conditional removal; the retained prefix's actual low exit is a premise. -/
theorem edge_scalar_remove (width t : Nat) (A B : List Nat)
    (hw : 0<width)
    (hL : (norm A (leftLow t (cut t))).2=scalarCarry t)
    (he : edgeB (width+1) t (A++[scalar t])
      (B++[scalar ((t+1)%240)])=true) :
    edgeB width t A B=true := by
  have heR : edgeR 0 (width+1) t (A++[scalar t])
      (B++[scalar ((t+1)%240)])=true := by
    simpa only [edgeR_zero] using he
  have hr := edge_raw_eq 0 (width+1) t _ _ heR
  simp only [rawR_zero,scalarR,Nat.add_zero] at hr
  have he' := he
  simp only [edgeB,Bool.and_eq_true,decide_eq_true_eq] at he'
  rcases he' with ⟨⟨⟨⟨⟨⟨⟨_,hs⟩,hd⟩,hb⟩,hbd⟩,_⟩,hH⟩,_⟩
  have hsa : A.length=width := by
    simp only [List.length_append,List.length_singleton] at hs
    omega
  have hdb : B.length=width := by
    simp only [List.length_append,List.length_singleton] at hd
    omega
  have hAp : ∀x∈A++[scalar t],x≤18 := by
    simpa only [List.all_eq_true,decide_eq_true_eq] using hb
  have hBp : ∀x∈B++[scalar ((t+1)%240)],x≤18 := by
    simpa only [List.all_eq_true,decide_eq_true_eq] using hbd
  have hA : ∀x∈A,x≤18 := fun x hx => hAp x (List.mem_append_left _ hx)
  have hB : ∀x∈B,x≤18 := fun x hx => hBp x (List.mem_append_left _ hx)
  have hhigh : (norm A.reverse (scalarCarry t)).2=leftHigh t (cut t) := by
    simpa only [scalar_suffix_norm_high] using hH
  rw [rawWindow_scalar_suffix width t A hw hsa hL] at hr
  have hraw : rawWindow width t A=
      if advance t=1 then (leftRow ((t+1)%240)).getD (cut t%20) 0::B
      else B++[scalar ((t+1)%240)] := by
    by_cases ha : advance t=1
    · simp only [ha,↓reduceIte] at hr ⊢
      apply List.append_cancel_right
      simpa only [List.cons_append] using hr
    · simp only [ha,↓reduceIte] at hr ⊢
      exact List.append_cancel_right hr
  rw [←edgeR_zero]
  apply edgeR_of_raw_eq 0 width t A B hw hsa hdb hA hB
  · simpa only [carryR,scalarR,Nat.add_zero,scalarCarry] using hL
  · simpa only [carryR,scalarR,Nat.add_zero,scalarCarry] using hhigh
  · simpa only [rawR_zero,scalarR,Nat.add_zero,borderCell] using hraw

def padScalarRows (rows : List (List Nat)) : List (List Nat) :=
  (List.range 240).map fun t => rows.getD t []++[scalar t]

def trimScalarRows (width : Nat) (rows : List (List Nat)) : List (List Nat) :=
  (List.range 240).map fun t => (rows.getD t []).take (width-1)

private theorem padScalarRows_getD (rows : List (List Nat)) (t : Nat) (ht : t<240) :
    (padScalarRows rows).getD t []=rows.getD t []++[scalar t] := by
  simp [padScalarRows,ht]

private theorem trimScalarRows_getD (width : Nat) (rows : List (List Nat))
    (t : Nat) (ht : t<240) :
    (trimScalarRows width rows).getD t []=(rows.getD t []).take (width-1) := by
  simp [trimScalarRows,ht]

private theorem caps_edge_at (width : Nat) (rows : List (List Nat))
    (h : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at h
  exact List.all_eq_true.mp h.2 t (List.mem_range.mpr ht)

/-- Padding retains all240 independent rows and the actual closing edge. -/
theorem caps_scalar_padding (width : Nat) (rows : List (List Nat))
    (h : capsB width rows=true) :
    capsB (width+1) (padScalarRows rows)=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨by simp [padScalarRows],?_⟩
  apply List.all_eq_true.mpr
  intro t ht
  have ht' : t<240 := List.mem_range.mp ht
  rw [padScalarRows_getD rows t ht',
    padScalarRows_getD rows ((t+1)%240) (by omega)]
  exact edge_scalar_padding width t _ _ (caps_edge_at width rows h t ht')

private theorem caps_row_take_tail (width : Nat) (rows : List (List Nat))
    (h : capsB width rows=true) (t : Nat) (ht : t<240) :
    rows.getD t []=(rows.getD t []).take (width-1)++[scalar t] := by
  have he := caps_edge_at width rows h t ht
  simp only [edgeB,Bool.and_eq_true,decide_eq_true_eq] at he
  rcases he with ⟨⟨⟨⟨⟨⟨⟨hw,hs⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩
  have hi : width-1<(rows.getD t []).length := by omega
  have htail := caps_scalar_tail width rows h t ht
  have hlast : (rows.getD t [])[width-1]=scalar t := by
    change (rows.getD t []).getD (width-1) 0=scalar t at htail
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some] at htail
    exact htail
  have hsuc : width-1+1=width := by omega
  have hh := List.take_succ_eq_append_getElem hi
  rw [hsuc,hlast,List.take_of_length_le (by omega)] at hh
  exact hh

/-- All-phase actual carry matching permits removal of the known scalar tail. -/
theorem caps_scalar_remove (width : Nat) (rows : List (List Nat))
    (hw : 2≤width) (h : capsB width rows=true)
    (hL : ∀t,t<240 → tailLow width t (rows.getD t [])=scalarCarry t) :
    capsB (width-1) (trimScalarRows width rows)=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨by simp [trimScalarRows],?_⟩
  apply List.all_eq_true.mpr
  intro t ht
  have ht' : t<240 := List.mem_range.mp ht
  have hn : (t+1)%240<240 := by omega
  rw [trimScalarRows_getD width rows t ht',
    trimScalarRows_getD width rows ((t+1)%240) hn]
  apply edge_scalar_remove (width-1) t _ _ (by omega)
  · exact hL t ht'
  · have he := caps_edge_at width rows h t ht'
    have hs := caps_row_take_tail width rows h t ht'
    have hd := caps_row_take_tail width rows h ((t+1)%240) hn
    rw [show width-1+1=width by omega,←hs,←hd]
    exact he

/-- A cap minimal over all accepted widths needs an actual even carry defect.
No existence of such a cap is asserted. -/
theorem minimal_caps_even_carry_defect (width : Nat) (rows : List (List Nat))
    (h : capsB width rows=true)
    (hmin : ∀v rs,capsB v rs=true → width≤v) :
    ∃t,t<240 ∧ t%2=0 ∧
      tailLow width t (rows.getD t [])≠scalarCarry t := by
  classical
  apply Classical.byContradiction
  intro hn
  have hL : ∀t,t<240 → tailLow width t (rows.getD t [])=scalarCarry t := by
    intro t ht
    by_cases ho : t%2=1
    · exact caps_odd_tail_carry width rows h t ht ho
    · have heven : t%2=0 := by omega
      apply Classical.byContradiction
      intro hc
      exact hn ⟨t,ht,heven,hc⟩
  have hw := caps_width_two width rows h
  have hr := caps_scalar_remove width rows hw h hL
  have hm := hmin (width-1) (trimScalarRows width rows) hr
  omega

#print axioms rawWindow_scalar_suffix
#print axioms edge_scalar_padding
#print axioms edge_scalar_remove
#print axioms caps_scalar_padding
#print axioms caps_scalar_remove
#print axioms minimal_caps_even_carry_defect
end W20ScalarT240
