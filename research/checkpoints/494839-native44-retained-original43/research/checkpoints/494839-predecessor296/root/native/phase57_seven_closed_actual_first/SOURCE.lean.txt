import P196.W20ScalarT240.Terminal57SevenClosedAlgebra
import P196.W20ScalarT240.Terminal56FourMovingTrapActual
import P196.W20ScalarT240.Terminal56MovingTrapActual
import P196.W20ScalarT240.Terminal57SevenThirdActual
import P196.W20ScalarT240.Terminal57FourthActual
import P196.W20ScalarT240.OuterSecond53
import P196.W20ScalarT240.OuterSecond57
import P196.W20ScalarT240.ExceptionalHead

namespace W20ScalarT240.Terminal57SevenClosed
open ExceptionalPrefix Terminal76Boundary ActualPrefixForward ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem phase_lt (base s : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s≤57) : base+s<240 := by omega

private theorem next_index (base s : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s≤56) :
    (base+s+1)%240=base+(s+1) := by omega

private theorem advance_base (base s : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) :
    advance (base+s)=advance s := by
  have hm : (base+s)%4=s%4 := by omega
  simp only [advance,hm]

private theorem shifted_checker (base s : Nat) (q z : List Nat) (c : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s<80) :
    partialEdgeB (base+s) q z c=partialEdgeB s q z c := by
  rcases hb with rfl | rfl | rfl
  · simp only [Nat.zero_add]
  · simpa only [Nat.add_comm] using partialEdgeB_add80 s q z c (by omega)
  · simpa only [Nat.add_comm] using partialEdgeB_add160 s q z c hs

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem actual_forward
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (s : Nat) (hs : s≤56) (k : Nat) (hk : 0<k) (hkw : k≤width)
    (r : Nat) (hr : r≤k-advance s) :
    ∃ c : Fin 2,
      c.val=highCarryAt (rows.getD (base+s) []) (scalarCarry (base+s)) k ∧
      (rows.getD (base+(s+1)) []).take r=
        (step s ((rows.getD (base+s) []).take k) c.val).take r := by
  have ht := phase_lt base s hb (Nat.le_trans hs (by decide))
  have edge := actual_edge width rows hc (base+s) ht
  have prefixEdge := edge_partial_prefix width (base+s)
    (rows.getD (base+s) []) (rows.getD ((base+s+1)%240) []) k edge ht hk hkw
  rw [next_index base s hb hs,advance_base base s hb] at prefixEdge
  rw [shifted_checker base s _ _ _ hb (Nat.lt_of_le_of_lt hs (by decide))] at prefixEdge
  let inward := highCarryAt (rows.getD (base+s) []) (scalarCarry (base+s)) k
  have forward := partial_edge_forward s _ _ inward prefixEdge
  refine ⟨⟨inward,Nat.lt_succ_of_le forward.1⟩,rfl,?_⟩
  have cropped := congrArg (List.take r) forward.2
  simpa only [step,List.take_take,Nat.min_eq_left hr] using cropped

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte] using value

private theorem take_succ_getD (q : List Nat) (n : Nat) (hn : n<q.length) :
    q.take (n+1)=q.take n ++ [q.getD n 0] := by
  induction q generalizing n with
  | nil => simp at hn
  | cons z zs ih =>
    cases n with
    | zero => rfl
    | succ n =>
      exact congrArg (fun p : List Nat => z::p)
        (ih n (by simpa only [List.length_cons,Nat.succ_lt_succ_iff] using hn))

private theorem base_index (base : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) : ∃ k : Fin 3, base=80*k.val := by
  rcases hb with rfl | rfl | rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩

private theorem time_index (base : Nat) (k : Fin 3) (hk : base=80*k.val) (s : Nat) :
    s+80*k.val=base+s := by omega

def EarlierTrace (rows : List (List Nat)) (base : Nat) : Prop :=
  highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 2=0 ∧
  (((rows.getD (base+53) []).getD 1 0=10 ∧
    highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 2=0) ∨
   ((rows.getD (base+53) []).getD 1 0=14 ∧
    highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 2=1)) ∧
  (rows.getD (base+55) []).take 2=[7,6] ∧
  (rows.getD (base+56) []).take 2=[14,12]

structure ActualProfile (rows : List (List Nat)) (base : Nat)
    (x y : Fin 19) (d : Fin 2) : Prop where
  earlier : EarlierTrace rows base
  xval : x.val=(rows.getD (base+56) []).getD 2 0
  yval : y.val=(rows.getD (base+56) []).getD 3 0
  dcut : d.val=highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 4
  q56 : (rows.getD (base+56) []).take 4=[14,12,x.val,y.val]
  q57 : (rows.getD (base+57) []).take 3=row57 x y d
  selected : SourceProfile x.val y.val d.val
  fixed57 : (rows.getD (base+57) []).take 3=[8,7,4]

/-- The actual moving56 inverse retains the old53 trace and its own cut4.
The later cut5 used by either accepted trap is not identified with this cut. -/
theorem caps_phase57_seven_inverse_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+57) []).take 2=[8,7]) :
    ∃ x y : Fin 19, ∃ d : Fin 2, ActualProfile rows base x y d := by
  have hw : 5≤width := caps_width_five width rows hc
  have hw4 : 4≤width := Nat.le_trans (by decide) hw
  have hw2 : 2≤width := Nat.le_trans (by decide) hw
  obtain ⟨lap,hlap⟩ := base_index base hb
  have time53 := time_index base lap hlap 53
  have time55 := time_index base lap hlap 55
  have time56 := time_index base lap hlap 56
  have trace : EarlierTrace rows base := by
    have old := OuterSecond53.caps_second_trace width rows hw2 hc lap
    simpa only [EarlierTrace,time53,time55,time56,highCarryAt] using old
  have ports := edge_ports width (base+56) _ _
    (actual_edge width rows hc (base+56) (phase_lt base 56 hb (by decide)))
  let xv := (rows.getD (base+56) []).getD 2 0
  let yv := (rows.getD (base+56) []).getD 3 0
  have q56raw : (rows.getD (base+56) []).take 4=[14,12,xv,yv] := by
    calc
      _ = (rows.getD (base+56) []).take 3 ++ [yv] :=
        take_succ_getD _ 3 (by rw [ports.1]; exact Nat.lt_of_lt_of_le (by decide) hw)
      _ = ((rows.getD (base+56) []).take 2 ++ [xv]) ++ [yv] :=
        congrArg (fun q : List Nat => q ++ [yv])
          (take_succ_getD _ 2 (by rw [ports.1]; exact Nat.lt_of_lt_of_le (by decide) hw))
      _ = [14,12,xv,yv] :=
        congrArg (fun q : List Nat => (q ++ [xv]) ++ [yv]) trace.2.2.2
  have bx : xv≤18 := ports.2.2.1 xv
    (List.mem_of_mem_take (by rw [q56raw]; simp))
  have byv : yv≤18 := ports.2.2.1 yv
    (List.mem_of_mem_take (by rw [q56raw]; simp))
  let x : Fin 19 := ⟨xv,Nat.lt_succ_of_le bx⟩
  let y : Fin 19 := ⟨yv,Nat.lt_succ_of_le byv⟩
  have q56 : (rows.getD (base+56) []).take 4=[14,12,x.val,y.val] := q56raw
  obtain ⟨d,dcut,out⟩ := actual_forward width rows hc base hb
    56 (by decide) 4 (by decide) hw4 3 (by decide)
  have q57 : (rows.getD (base+57) []).take 3=row57 x y d := by
    change (rows.getD (base+57) []).take 3=
      (step 56 ((rows.getD (base+56) []).take 4) d.val).take 3 at out
    rw [q56] at out
    exact out
  have pair : (row57 x y d).take 2=[8,7] := by
    rw [←q57,List.take_take]
    exact hentry
  have actualThird : (rows.getD (base+57) []).getD 2 0=0 ∨
      (rows.getD (base+57) []).getD 2 0=4 := by
    have old := (Terminal57SevenThird.caps_phase57_seven_selected_values
      width rows hc base hb hentry).1
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using old
  have value57 := take_value _ _ 3 2 (by decide) q57
  have third : (row57 x y d).getD 2 0=0 ∨ (row57 x y d).getD 2 0=4 := by
    rw [←value57]
    exact actualThird
  obtain ⟨selected,fixed⟩ := certificate x y d pair third
  exact ⟨x,y,d,{
    earlier := trace,
    xval := rfl,
    yval := rfl,
    dcut := dcut,
    q56 := q56,
    q57 := q57,
    selected := selected,
    fixed57 := q57.trans fixed }⟩

/-- Both accepted moving56 obstructions use their own actual cut5 data. -/
theorem caps_phase57_seven_pair_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+57) []).take 2=[8,7]) : False := by
  obtain ⟨x,y,d,p⟩ := caps_phase57_seven_inverse_profile width rows hc base hb hentry
  have future := Terminal57Fourth.caps_phase57_seven_fourth_selected
    width rows hc base hb p.fixed57
  have third : (rows.getD (base+57) []).getD 2 0=4 :=
    take_value _ _ 3 2 (by decide) p.fixed57
  rcases p.selected with ⟨x4,y0⟩ | ⟨x13,y0⟩ | ⟨x13,y9,_⟩
  · have q56 : (rows.getD (base+56) []).take 4=[14,12,4,0] := by
      simpa only [x4,y0] using p.q56
    exact Terminal56FourMovingTrap.caps_phase56_four_zero_from_seven
      width rows hc base hb q56 p.fixed57
  · have q56 : (rows.getD (base+56) []).take 4=[14,12,13,0] := by
      simpa only [x13,y0] using p.q56
    exact Terminal56MovingTrap.caps_phase56_moving_fourth_excluded
      width rows hc base hb 0 q56 third future.1 future.2.1
  · have q56 : (rows.getD (base+56) []).take 4=[14,12,13,9] := by
      simpa only [x13,y9] using p.q56
    exact Terminal56MovingTrap.caps_phase56_moving_fourth_excluded
      width rows hc base hb 1 q56 third future.1 future.2.1

private theorem head57_facts (base : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) :
    base+57<240 ∧ (base+57)%80≠45 ∧
    (leftRow (base+57)).getD (cut (base+57)%20) 0=8 := by
  rcases hb with rfl | rfl | rfl <;> decide

private theorem pair_of_values (q : List Nat) (hl : 2≤q.length)
    (h0 : q.getD 0 0=8) (h1 : q.getD 1 0=7) : q.take 2=[8,7] := by
  cases q with
  | nil => simp at hl
  | cons x xs =>
    cases xs with
    | nil => simp at hl
    | cons y ys =>
      change x=8 at h0
      change y=7 at h1
      change [x,y]=[8,7]
      rw [h0,h1]

/-- No observed phase57 prefix is required by this global projection. -/
theorem caps_phase57_second_ne_seven
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    (rows.getD (base+57) []).getD 1 0≠7 := by
  intro seven
  have facts := head57_facts base hb
  have head := caps_head_bulk_except45 width rows hc (base+57) facts.1 facts.2.1
  have h0 : (rows.getD (base+57) []).getD 0 0=8 := head.trans facts.2.2
  have ports := edge_ports width (base+57) _ _
    (actual_edge width rows hc (base+57) facts.1)
  have hw := caps_width_five width rows hc
  have hl : 2≤(rows.getD (base+57) []).length := by
    rw [ports.1]
    exact Nat.le_trans (by decide) hw
  exact caps_phase57_seven_pair_excluded width rows hc base hb
    (pair_of_values _ hl h0 seven)

/-- The old global second57 domain is narrowed through the same original caps. -/
theorem caps_phase57_second_two_or_nine
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    (rows.getD (base+57) []).getD 1 0=2 ∨
    (rows.getD (base+57) []).getD 1 0=9 := by
  have hw := caps_width_five width rows hc
  have hw2 : 2≤width := Nat.le_trans (by decide) hw
  obtain ⟨lap,hlap⟩ := base_index base hb
  have time57 := time_index base lap hlap 57
  have old := OuterSecond57.caps_outer_second57 width rows hw2 hc lap
  dsimp only at old
  rw [time57] at old
  rcases old with two | seven | nine
  · exact Or.inl two
  · exact False.elim (caps_phase57_second_ne_seven width rows hc base hb seven)
  · exact Or.inr nine

#print axioms caps_phase57_seven_inverse_profile
#print axioms caps_phase57_seven_pair_excluded
#print axioms caps_phase57_second_ne_seven
#print axioms caps_phase57_second_two_or_nine
end W20ScalarT240.Terminal57SevenClosed
