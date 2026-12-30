import P196.W20ScalarT240.Terminal56SixProfileActual
import P196.W20ScalarT240.Terminal57TwoFullClosedActual
import P196.W20ScalarT240.Terminal57NineCompleteActual

namespace W20ScalarT240.Terminal56SixProfile
open ExceptionalPrefix ColumnNormalization Terminal76Boundary ActualPrefixForward
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem phase_lt (base s : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s≤65) : base+s<240 := by
  omega

private theorem phase_facts (base s : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s≤64) :
    base+s<240 ∧ (base+s+1)%240=base+(s+1) ∧ (base+s)%4=s%4 := by
  omega

private theorem shifted_checker (base s : Nat) (q z : List Nat) (inward : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s<80) :
    partialEdgeB (base+s) q z inward=partialEdgeB s q z inward := by
  rcases hb with rfl | rfl | rfl
  · simp only [Nat.zero_add]
  · simpa only [Nat.add_comm] using partialEdgeB_add80 s q z inward (by omega)
  · simpa only [Nat.add_comm] using partialEdgeB_add160 s q z inward hs

private theorem actual_forward
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (s : Nat) (hs : s≤64) (k : Nat) (hk : 0<k) (hkw : k≤width)
    (r : Nat) (hr : r≤k-advance s) :
    ∃ a : Fin 2,
      a.val=highCarryAt (rows.getD (base+s) []) (scalarCarry (base+s)) k ∧
      (rows.getD (base+(s+1)) []).take r=
        forwardPrefix s ((rows.getD (base+s) []).take k) a.val r := by
  have facts := phase_facts base s hb hs
  have he := actual_edge width rows hc (base+s) facts.1
  have hp := edge_partial_prefix width (base+s) (rows.getD (base+s) [])
    (rows.getD ((base+s+1)%240) []) k he facts.1 hk hkw
  have ha : advance (base+s)=advance s := by
    simp only [advance,facts.2.2]
  rw [facts.2.1,ha] at hp
  rw [shifted_checker base s _ _ _ hb (Nat.lt_of_le_of_lt hs (by decide))] at hp
  let inward := highCarryAt (rows.getD (base+s) []) (scalarCarry (base+s)) k
  have hf := partial_edge_forward s _ _ inward hp
  refine ⟨⟨inward,Nat.lt_succ_of_le hf.1⟩,rfl,?_⟩
  have cropped := congrArg (List.take r) hf.2
  simpa only [forwardPrefix,List.take_take,Nat.min_eq_left hr] using cropped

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

private theorem third_seven_of_cover (z : Nat)
    (hl : 6≤z) (hc : z∈[0,1,2,3,5,7]) : z=7 := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  omega

/-- The global pair and complete third-domain are applied only to the
identical actual57 row reached by moving56. -/
theorem caps_phase56_six_third57
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6]) :
    (rows.getD (base+57) []).take 3=[8,9,7] := by
  have hw5 := caps_width_five width rows hc
  have hw4 : 4≤width := Nat.le_trans (by decide : 4≤5) hw5
  have ports56 := edge_ports width (base+56) _ _
    (actual_edge width rows hc _ (phase_lt base 56 hb (by decide)))
  let value := (rows.getD (base+56) []).getD 3 0
  have q56raw : (rows.getD (base+56) []).take 4=[14,12,6,value] := by
    calc
      _ = (rows.getD (base+56) []).take 3 ++ [value] :=
        take_succ_getD _ 3 (by
          rw [ports56.1]
          exact Nat.lt_of_lt_of_le (by decide : 3<4) hw4)
      _ = [14,12,6,value] := congrArg (fun q : List Nat => q ++ [value]) h56
  have bound : value≤18 := ports56.2.2.1 value
    (List.mem_of_mem_take (by rw [q56raw]; simp))
  let w : Fin 19 := ⟨value,Nat.lt_succ_of_le bound⟩
  have q56 : (rows.getD (base+56) []).take 4=[14,12,6,w.val] := q56raw
  obtain ⟨d,dcut,out56⟩ := actual_forward width rows hc base hb
    56 (by decide) 4 (by decide) hw4 3 (by decide)
  have q57 : (rows.getD (base+57) []).take 3=
      (step 56 [14,12,6,w.val] d.val).take 3 := by
    change (rows.getD (base+57) []).take 3=
      (step 56 ((rows.getD (base+56) []).take 4) d.val).take 3 at out56
    rw [q56] at out56
    exact out56
  have lower := third_lower w d
  have value57 := take_value _ _ 3 2 (by decide) q57
  rw [←value57] at lower
  have pair57 := Terminal57TwoFullClosed.caps_phase57_nine_pair width rows hc base hb
  have cover := (Terminal57NineComplete.caps_phase57_nine_complete_values
    width rows hc base hb pair57).1
  have third57 := third_seven_of_cover _ lower cover
  have ports57 := edge_ports width (base+57) _ _
    (actual_edge width rows hc _ (phase_lt base 57 hb (by decide)))
  calc
    _ = (rows.getD (base+57) []).take 2 ++
        [(rows.getD (base+57) []).getD 2 0] :=
      take_succ_getD _ 2 (by
        rw [ports57.1]
        exact Nat.lt_of_lt_of_le (by decide : 2<4) hw4)
    _ = [8,9,7] := by
      rw [third57]
      exact congrArg (fun q : List Nat => q ++ [7]) pair57

theorem caps_phase56_six_complete_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6]) :
    ∃ w x : Fin 19, ∃ d e a : Fin 2, ActualProfile rows base w x d e a :=
  caps_phase56_six_profile width rows hc base hb h56
    (caps_phase56_six_third57 width rows hc base hb h56)

theorem caps_phase56_six_complete_fifth_cover
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6]) :
    (rows.getD (base+56) []).getD 4 0∈[2,3,6,7,11,12,15,16] ∧
    (rows.getD (base+57) []).getD 3 0∈[3,4,7,8] :=
  caps_phase56_six_fifth_cover width rows hc base hb h56
    (caps_phase56_six_third57 width rows hc base hb h56)

theorem caps_phase56_six_complete_later
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6]) :
    highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 3=0 ∧
    (rows.getD (base+61) []).getD 1 0=6 ∧
    (rows.getD (base+61) []).getD 2 0∈[4,8,9] :=
  caps_phase56_six_cut57_zero_and_later width rows hc base hb h56
    (caps_phase56_six_third57 width rows hc base hb h56)

#print axioms caps_phase56_six_third57
#print axioms caps_phase56_six_complete_profile
#print axioms caps_phase56_six_complete_fifth_cover
#print axioms caps_phase56_six_complete_later
end W20ScalarT240.Terminal56SixProfile
