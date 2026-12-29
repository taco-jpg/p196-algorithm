import P196.W20ScalarT240.Terminal15LowFourthAlgebra
import P196.W20ScalarT240.Terminal15LowClosed

namespace W20ScalarT240.Terminal15LowFourth
open ExceptionalPrefix Terminal76Boundary ActualPrefixForward ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem row_length (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    (rows.getD t []).length=width :=
  (edge_ports width t _ _ (actual_edge width rows hc t ht)).1

private theorem take_three_from_pair (q : List Nat) (hq : 3≤q.length) :
    q.take 3=q.take 2 ++ [q.getD 2 0] := by
  cases q with
  | nil => simp at hq
  | cons x xs =>
    cases xs with
    | nil => simp at hq
    | cons y ys =>
      cases ys with
      | nil => simp at hq
      | cons z zs => rfl

private theorem take_four_from_triple (q : List Nat) (hq : 4≤q.length) :
    q.take 4=q.take 3 ++ [q.getD 3 0] := by
  cases q with
  | nil => simp at hq
  | cons x xs =>
    cases xs with
    | nil => simp at hq
    | cons y ys =>
      cases ys with
      | nil => simp at hq
      | cons z zs =>
        cases zs with
        | nil => simp at hq
        | cons w ws => rfl

private theorem take_getD (q : List Nat) (n i : Nat) (hi : i<n) :
    (q.take n).getD i 0=q.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte]

theorem caps_phase15_low_fourth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 4≤width)
    (hp : (rows.getD (base+15) []).take 2=[8,11]) :
    ∃ w : Fin 19, ∃ e f g : Fin 2,
      w.val=(rows.getD (base+15) []).getD 3 0 ∧
      e.val=highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 4 ∧
      f.val=highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 4 ∧
      g.val=highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 3 ∧
      (rows.getD (base+15) []).take 4=[8,11,6,w.val] ∧
      Profile w.val e.val f.val g.val
        ((rows.getD (base+16) []).take 4) ((rows.getD (base+17) []).take 3) := by
  have prev := Terminal15LowClosed.caps_phase15_eleven_six width rows hc base hb hp
  have len15 := row_length width rows hc (base+15) (by omega)
  have len17 := row_length width rows hc (base+17) (by omega)
  have triple15 : (rows.getD (base+15) []).take 3=[8,11,6] := by
    rw [take_three_from_pair _ (by rw [len15]; omega),hp,prev.1]
    rfl
  let w := (rows.getD (base+15) []).getD 3 0
  have q15 : (rows.getD (base+15) []).take 4=[8,11,6,w] := by
    rw [take_four_from_triple _ (by rw [len15]; exact hw),triple15]
    rfl
  have ports15 := edge_ports width (base+15) _ _
    (actual_edge width rows hc (base+15) (by omega))
  have wb : w≤18 := ports15.2.2.1 w (List.mem_of_mem_take (by rw [q15]; simp))
  let W : Fin 19 := ⟨w,by omega⟩
  obtain ⟨e,ea,e15⟩ := caps_forward_prefix width rows hc base hb
    15 (by decide) 4 (by decide) hw 4 (by decide)
  have ecut : e.val=highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 4 := ea
  have q16 : (rows.getD (base+16) []).take 4=row16 W e := by
    change (rows.getD (base+16) []).take 4=
      (step 15 ((rows.getD (base+15) []).take 4) e.val).take 4 at e15
    simpa only [q15,row16] using e15
  obtain ⟨f,fa,e16⟩ := caps_forward_prefix width rows hc base hb
    16 (by decide) 4 (by decide) hw 3 (by decide)
  have fcut : f.val=highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 4 := fa
  have q17 : (rows.getD (base+17) []).take 3=row17 W e f := by
    change (rows.getD (base+17) []).take 3=
      (step 16 ((rows.getD (base+16) []).take 4) f.val).take 3 at e16
    simpa only [q16,row17] using e16
  have ports17 := edge_ports width (base+17) _ _
    (actual_edge width rows hc (base+17) (by omega))
  let g := highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 3
  have gb : g≤1 := ports17.2.2.2.2.1 3
  let G : Fin 2 := ⟨g,by omega⟩
  have q17fixed : (rows.getD (base+17) []).take 3=
      [10,7,(rows.getD (base+17) []).getD 2 0] := by
    rw [take_three_from_pair _ (by rw [len17]; omega),prev.2.2]
    rfl
  have selected := Terminal17Backward.caps_phase17_seven_refined width rows hc base hb
    ((rows.getD (base+17) []).getD 2 0) q17fixed
  have third_eq : (row17 W e f).getD 2 0=(rows.getD (base+17) []).getD 2 0 := by
    rw [←q17,take_getD _ 3 2 (by decide)]
  have gate17 : Terminal17Backward.SevenThirdProfile ((row17 W e f).getD 2 0) G.val := by
    simpa only [third_eq] using selected
  have rec15 := highCarryAt_eq (rows.getD (base+15) [])
    (scalarCarry (base+15)) 3 (by rw [len15]; omega)
  rw [←ecut] at rec15
  have gate15 : (W.val+e.val)/10=1 := rec15.symm.trans prev.2.1
  have result := certificate W e f G gate15 gate17
  refine ⟨W,e,f,G,rfl,ecut,fcut,rfl,q15,?_⟩
  simpa only [q16,q17] using result

theorem profile_bad_fourth (w e f g : Nat) (q16 q17 : List Nat)
    (p : Profile w e f g q16 q17) (bad : w=9 ∨ w=14) :
    q16=[17,2,14,9] ∧ f=0 ∧ g=0 := by
  rcases p with p | p | p | p | p | p
  · rcases p with ⟨_,_,hf,hg,hq,_⟩
    exact ⟨hq,hf,hg⟩
  · rcases p with ⟨_,_,hf,hg,hq,_⟩
    exact ⟨hq,hf,hg⟩
  all_goals omega

theorem caps_phase15_low_fourth_cover
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 4≤width)
    (hp : (rows.getD (base+15) []).take 2=[8,11]) :
    (rows.getD (base+15) []).getD 3 0=9 ∨
    (rows.getD (base+15) []).getD 3 0=10 ∨
    (rows.getD (base+15) []).getD 3 0=11 ∨
    (rows.getD (base+15) []).getD 3 0=14 ∨
    (rows.getD (base+15) []).getD 3 0=15 ∨
    (rows.getD (base+15) []).getD 3 0=16 := by
  obtain ⟨w,e,f,g,ww,_ea,_fa,_ga,_q15,p⟩ :=
    caps_phase15_low_fourth_profile width rows hc base hb hw hp
  rcases p with p | p | p | p | p | p <;> omega

#print axioms caps_phase15_low_fourth_profile
#print axioms profile_bad_fourth
#print axioms caps_phase15_low_fourth_cover
end W20ScalarT240.Terminal15LowFourth
