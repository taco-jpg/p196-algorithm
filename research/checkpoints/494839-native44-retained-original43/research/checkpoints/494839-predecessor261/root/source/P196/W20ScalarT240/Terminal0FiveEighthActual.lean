import P196.W20ScalarT240.Terminal0FiveEighthAlgebra
import P196.W20ScalarT240.Terminal0FiveSeventhActual

/-! Five actual suffix inlets are contracted by two reverse-normalization cells.
The same rows, caps proof, base, and scalar ports are retained throughout. -/
namespace W20ScalarT240.Terminal0FiveEighth
open ExceptionalPrefix ActualPrefixForward Terminal76Boundary ColumnNormalization
open Terminal0FiveTail Terminal0FiveSeventh Terminal5ThreeNineClosedProfile
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

private theorem take_getD (q : List Nat) (n i : Nat) (hi : i<n) :
    (q.take n).getD i 0=q.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte]

private theorem prefix_getD (q p : List Nat) (n i : Nat)
    (hp : q.take n=p) (hi : i<n) : q.getD i 0=p.getD i 0 := by
  have h : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun xs : List Nat => xs.getD i 0) hp
  rw [take_getD q n i hi] at h
  exact h

private theorem prefix_highTwo (q p : List Nat) (scalar n i c : Nat)
    (hp : q.take n=p) (hi : i+1<n) (hn : n≤q.length)
    (hc : highCarryAt q scalar (i+2)=c) :
    highCarryAt q scalar i=Terminal9FourNineSmall.highTwo p i c := by
  have hi0 : i<n := by omega
  have h0 := highCarryAt_eq q scalar i (Nat.lt_of_lt_of_le hi0 hn)
  have h1 := highCarryAt_eq q scalar (i+1) (Nat.lt_of_lt_of_le hi hn)
  rw [h1,hc] at h0
  rw [prefix_getD q p n i hp hi0,prefix_getD q p n (i+1) hp hi] at h0
  exact h0

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem phase_lt (base t : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (ht : t≤5) : base+t<240 := by omega

private theorem selected_y_lt (y : Nat) (hy : y=9 ∨ y=16 ∨ y=18) : y<19 := by omega

private theorem selected_y_four (y : Nat) (hy : y=9 ∨ y=16 ∨ y=18) :
    y=9 ∨ y=15 ∨ y=16 ∨ y=18 := by omega

private theorem extend_four_two (q : List Nat) (a b c d : Nat)
    (hp : q.take 4=[a,b,c,d]) (hl : 6≤q.length) :
    q.take 6=[a,b,c,d,q.getD 4 0,q.getD 5 0] := by
  rcases q with _ | ⟨x0,q⟩
  · simp at hl
  rcases q with _ | ⟨x1,q⟩
  · simp at hl
  rcases q with _ | ⟨x2,q⟩
  · simp at hl
  rcases q with _ | ⟨x3,q⟩
  · simp at hl
  rcases q with _ | ⟨x4,q⟩
  · simp at hl
  rcases q with _ | ⟨x5,q⟩
  · simp at hl
  simp_all

private theorem extend_seven (q : List Nat) (a b c d e f g : Nat)
    (hp : q.take 7=[a,b,c,d,e,f,g]) (hl : 8≤q.length) :
    q.take 8=[a,b,c,d,e,f,g,q.getD 7 0] := by
  rcases q with _ | ⟨x0,q⟩
  · simp at hl
  rcases q with _ | ⟨x1,q⟩
  · simp at hl
  rcases q with _ | ⟨x2,q⟩
  · simp at hl
  rcases q with _ | ⟨x3,q⟩
  · simp at hl
  rcases q with _ | ⟨x4,q⟩
  · simp at hl
  rcases q with _ | ⟨x5,q⟩
  · simp at hl
  rcases q with _ | ⟨x6,q⟩
  · simp at hl
  rcases q with _ | ⟨x7,q⟩
  · simp at hl
  simp_all

private theorem refined_seventh (z : Nat)
    (h : z=0 ∨ z=1 ∨ z=2 ∨ z=9 ∨ z=10 ∨ z=11)
    (ne2 : z≠2) (ne11 : z≠11) : z=0 ∨ z=1 ∨ z=9 ∨ z=10 := by omega

theorem caps_base_1736105_eighth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 8≤width)
    (y z w : Nat) (hy : y=9 ∨ y=16 ∨ y=18)
    (hentry : (rows.getD base []).take 8=[17,3,6,10,5,y,z,w]) :
    w ∈ eighthChoices y z := by
  have hw6 : 6≤width := Nat.le_trans (by decide : 6≤8) hw
  have hw7 : 7≤width := Nat.le_trans (by decide : 7≤8) hw
  have entry6 : (rows.getD base []).take 6=[17,3,6,10,5,y] := by
    have h := congrArg (fun q : List Nat => q.take 6) hentry
    simpa only [List.take_take] using h
  have entry7 : (rows.getD base []).take 7=[17,3,6,10,5,y,z] := by
    have h := congrArg (fun q : List Nat => q.take 7) hentry
    simpa only [List.take_take] using h
  have seventh := Terminal0FiveSeventh.caps_base_1736105_seventh_profile
    width rows hc base hb hw7 y z hy entry7
  obtain ⟨_selected,pref5,_cut5,cuts⟩ :=
    caps_base_1736105_selected_tail width rows hc base hb hw6 y
      (selected_y_four y hy) entry6
  have ports := edge_ports width base _ _
    (actual_edge width rows hc base (by simpa only [Nat.add_zero] using phase_lt base 0 hb (by decide)))
  have zb : z≤18 := ports.2.2.1 z (List.mem_of_mem_take (by rw [hentry]; simp))
  have wb : w≤18 := ports.2.2.1 w (List.mem_of_mem_take (by rw [hentry]; simp))
  let Y : Fin 19 := ⟨y,selected_y_lt y hy⟩
  let Z : Fin 19 := ⟨z,Nat.lt_succ_of_le zb⟩
  let W : Fin 19 := ⟨w,Nat.lt_succ_of_le wb⟩
  have q0 : (rows.getD base []).take 8=row0 Y Z W := hentry
  obtain ⟨a,aa,e0⟩ := caps_forward_prefix width rows hc base hb
    0 (by decide) 8 (by decide) hw 7 (by decide)
  change a.val=highCarryAt (rows.getD base []) (scalarCarry base) 8 at aa
  have q1 : (rows.getD (base+1) []).take 7=row1 Y Z W a := by
    change (rows.getD (base+1) []).take 7=
      (step 0 ((rows.getD (base+0) []).take 8) a.val).take 7 at e0
    simpa only [Nat.add_zero,q0,row1] using e0
  obtain ⟨b,ba,e1⟩ := caps_forward_prefix width rows hc base hb
    1 (by decide) 7 (by decide) hw7 7 (by decide)
  change b.val=highCarryAt (rows.getD (base+1) []) (scalarCarry (base+1)) 7 at ba
  have q2 : (rows.getD (base+2) []).take 7=row2 Y Z W a b := by
    change (rows.getD (base+2) []).take 7=
      (step 1 ((rows.getD (base+1) []).take 7) b.val).take 7 at e1
    simpa only [Nat.add_zero,q1,row2] using e1
  obtain ⟨c,ca,e2⟩ := caps_forward_prefix width rows hc base hb
    2 (by decide) 7 (by decide) hw7 7 (by decide)
  change c.val=highCarryAt (rows.getD (base+2) []) (scalarCarry (base+2)) 7 at ca
  have q3 : (rows.getD (base+3) []).take 7=row3 Y Z W a b c := by
    change (rows.getD (base+3) []).take 7=
      (step 2 ((rows.getD (base+2) []).take 7) c.val).take 7 at e2
    simpa only [Nat.add_zero,q2,row3] using e2
  obtain ⟨d,da,e3⟩ := caps_forward_prefix width rows hc base hb
    3 (by decide) 7 (by decide) hw7 7 (by decide)
  change d.val=highCarryAt (rows.getD (base+3) []) (scalarCarry (base+3)) 7 at da
  have q4 : (rows.getD (base+4) []).take 7=row4 Y Z W a b c d := by
    change (rows.getD (base+4) []).take 7=
      (step 3 ((rows.getD (base+3) []).take 7) d.val).take 7 at e3
    simpa only [Nat.add_zero,q3,row4] using e3
  obtain ⟨e,ea,e4⟩ := caps_forward_prefix width rows hc base hb
    4 (by decide) 7 (by decide) hw7 6 (by decide)
  change e.val=highCarryAt (rows.getD (base+4) []) (scalarCarry (base+4)) 7 at ea
  have q5 : (rows.getD (base+5) []).take 6=row5 Y Z W a b c d e := by
    change (rows.getD (base+5) []).take 6=
      (step 4 ((rows.getD (base+4) []).take 7) e.val).take 6 at e4
    simpa only [Nat.add_zero,q4,row5] using e4
  have len0 := (caps_head_data width rows hc base (by simpa only [Nat.add_zero] using phase_lt base 0 hb (by decide))).source_length
  have rec0 := prefix_highTwo (rows.getD base []) (row0 Y Z W)
    (scalarCarry base) 8 6 a.val q0 (by decide)
    (by rw [len0]; exact hw) aa.symm
  have len1 := (caps_head_data width rows hc (base+1) (phase_lt base 1 hb (by decide))).source_length
  have rec1 := prefix_highTwo (rows.getD (base+1) []) (row1 Y Z W a)
    (scalarCarry (base+1)) 7 5 b.val q1 (by decide)
    (by rw [len1]; exact hw7) ba.symm
  have len2 := (caps_head_data width rows hc (base+2) (phase_lt base 2 hb (by decide))).source_length
  have rec2 := prefix_highTwo (rows.getD (base+2) []) (row2 Y Z W a b)
    (scalarCarry (base+2)) 7 5 c.val q2 (by decide)
    (by rw [len2]; exact hw7) ca.symm
  have len3 := (caps_head_data width rows hc (base+3) (phase_lt base 3 hb (by decide))).source_length
  have rec3 := prefix_highTwo (rows.getD (base+3) []) (row3 Y Z W a b c)
    (scalarCarry (base+3)) 7 5 d.val q3 (by decide)
    (by rw [len3]; exact hw7) da.symm
  have len4 := (caps_head_data width rows hc (base+4) (phase_lt base 4 hb (by decide))).source_length
  have rec4 := prefix_highTwo (rows.getD (base+4) []) (row4 Y Z W a b c d)
    (scalarCarry (base+4)) 7 5 e.val q4 (by decide)
    (by rw [len4]; exact hw7) ea.symm
  rw [rec0,rec1,rec2,rec3,rec4] at cuts
  have shape : (row5 Y Z W a b c d e).take 4=[7,10,3,9] := by
    have h := congrArg (fun q : List Nat => q.take 4) q5
    have h' : (rows.getD (base+5) []).take 4=(row5 Y Z W a b c d e).take 4 := by
      simpa only [List.take_take] using h
    exact h'.symm.trans pref5
  have len5 := (caps_head_data width rows hc (base+5) (phase_lt base 5 hb (by decide))).source_length
  have entry5six := extend_four_two (rows.getD (base+5) []) 7 10 3 9 pref5
    (by rw [len5]; exact hw6)
  have closed := caps_phase5_71039_closed_sixth_profile width rows hc base hb hw6
    ((rows.getD (base+5) []).getD 4 0) ((rows.getD (base+5) []).getD 5 0) entry5six
  have value4 := prefix_getD (rows.getD (base+5) []) (row5 Y Z W a b c d e)
    6 4 q5 (by decide)
  have value5 := prefix_getD (rows.getD (base+5) []) (row5 Y Z W a b c d e)
    6 5 q5 (by decide)
  rw [value4,value5] at closed
  exact eighth_certificate Y Z W a b c d e hy seventh cuts shape closed

#print axioms caps_base_1736105_eighth_profile

theorem caps_base_173610516_seventh_refined
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 8≤width)
    (z : Nat) (hentry : (rows.getD base []).take 7=[17,3,6,10,5,16,z]) :
    z=0 ∨ z=1 ∨ z=9 ∨ z=10 := by
  have hw7 : 7≤width := Nat.le_trans (by decide : 7≤8) hw
  have len := (caps_head_data width rows hc base
    (by simpa only [Nat.add_zero] using phase_lt base 0 hb (by decide))).source_length
  have entry8 := extend_seven (rows.getD base []) 17 3 6 10 5 16 z hentry
    (by rw [len]; exact hw)
  have profile := caps_base_1736105_eighth_profile width rows hc base hb hw
    16 z ((rows.getD base []).getD 7 0) (Or.inr (Or.inl rfl)) entry8
  have old := Terminal0FiveSeventh.caps_base_1736105_seventh_profile
    width rows hc base hb hw7 16 z (Or.inr (Or.inl rfl)) hentry
  have ne2 : z≠2 := by
    intro h
    simp only [h,eighthChoices,List.not_mem_nil] at profile
  have ne11 : z≠11 := by
    intro h
    simp only [h,eighthChoices,List.not_mem_nil] at profile
  exact refined_seventh z (old.2.1 rfl) ne2 ne11

#print axioms caps_base_173610516_seventh_refined
end W20ScalarT240.Terminal0FiveEighth
