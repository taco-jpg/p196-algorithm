import P196.W20ScalarT240.Terminal56SixNextAlgebra
import P196.W20ScalarT240.Terminal56SixCompleteActual
import P196.W20ScalarT240.Terminal65ThirteenNineExcluded

namespace W20ScalarT240.Terminal56SixNext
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

private theorem actual_cut
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (t : Nat) (ht : t<240) (n : Nat) (hw : n+1≤width)
    (p : List Nat) (hp : (rows.getD t []).take (n+1)=p)
    (a : Fin 2) (ha : a.val=highCarryAt (rows.getD t []) (scalarCarry t) (n+1)) :
    highCarryAt (rows.getD t []) (scalarCarry t) n=(p.getD n 0+a.val)/10 := by
  have ports := edge_ports width t _ _ (actual_edge width rows hc t ht)
  have hi : n<(rows.getD t []).length := by
    rw [ports.1]
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hw
  calc
    highCarryAt (rows.getD t []) (scalarCarry t) n =
        ((rows.getD t []).getD n 0+
          highCarryAt (rows.getD t []) (scalarCarry t) (n+1))/10 :=
      highCarryAt_eq _ _ n hi
    _ = (p.getD n 0+a.val)/10 := by
      rw [take_value _ _ (n+1) n (Nat.lt_succ_self n) hp,←ha]

/-- The four actual61..64 edges reach the now excluded actual65 triple.
The original caller supplies only this61 prefix and its actual cut4. -/
theorem caps_phase61_six_four_nine_zero_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+61) []).take 4=[7,6,4,9])
    (hcut : highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 4=0) :
    False := by
  have hw4 : 4≤width := Nat.le_trans (by decide : 4≤5) (caps_width_five width rows hc)
  obtain ⟨a,acut,out61⟩ := actual_forward width rows hc base hb
    61 (by decide) 4 (by decide) hw4 4 (by decide)
  have a0 : a=(0 : Fin 2) := Fin.ext (acut.trans hcut)
  have q62 : (rows.getD (base+62) []).take 4=later62 := by
    change (rows.getD (base+62) []).take 4=
      (step 61 ((rows.getD (base+61) []).take 4) a.val).take 4 at out61
    rw [hentry,a0] at out61
    exact out61
  obtain ⟨b,bcut,out62⟩ := actual_forward width rows hc base hb
    62 (by decide) 4 (by decide) hw4 4 (by decide)
  have q63 : (rows.getD (base+63) []).take 4=later63 b := by
    change (rows.getD (base+63) []).take 4=
      (step 62 ((rows.getD (base+62) []).take 4) b.val).take 4 at out62
    rw [q62] at out62
    exact out62
  obtain ⟨c,ccut,out63⟩ := actual_forward width rows hc base hb
    63 (by decide) 4 (by decide) hw4 4 (by decide)
  have q64 : (rows.getD (base+64) []).take 4=later64 b c := by
    change (rows.getD (base+64) []).take 4=
      (step 63 ((rows.getD (base+63) []).take 4) c.val).take 4 at out63
    rw [q63] at out63
    exact out63
  obtain ⟨d,dcut,out64⟩ := actual_forward width rows hc base hb
    64 (by decide) 4 (by decide) hw4 3 (by decide)
  have q65 : (rows.getD (base+65) []).take 3=later65 b c d := by
    change (rows.getD (base+65) []).take 3=
      (step 64 ((rows.getD (base+64) []).take 4) d.val).take 3 at out64
    rw [q64] at out64
    exact out64
  have image : (rows.getD (base+65) []).take 3=[5,13,9+c.val] :=
    q65.trans (later_certificate b c d).2.2.2
  have domain := Terminal65Third.caps_phase65_third_values width rows hc base hb
  have v1 : (rows.getD (base+65) []).getD 1 0=13 :=
    take_value _ _ 3 1 (by decide) image
  have v2 : (rows.getD (base+65) []).getD 2 0=9+c.val :=
    take_value _ _ 3 2 (by decide) image
  rw [v1,v2] at domain
  have c0 := later_third_zero c.val (Nat.le_of_lt_succ c.isLt) domain
  have excluded : (rows.getD (base+65) []).take 3=[5,13,9] := by
    simpa only [c0] using image
  exact Terminal65ThirteenNine.caps_phase65_thirteen_nine_excluded
    width rows hc base hb excluded

/-- A positive fifth coefficient behind the actual57 fourth3 forces the
excluded61 prefix. All five suffix inlets are read from these same rows. -/
theorem caps_phase57_nine_three_positive_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+57) []).take 4=[8,9,7,3])
    (hpositive : 0<(rows.getD (base+57) []).getD 4 0) : False := by
  have hw5 := caps_width_five width rows hc
  have hw4 : 4≤width := Nat.le_trans (by decide : 4≤5) hw5
  have h57three : (rows.getD (base+57) []).take 3=[8,9,7] := by
    have h := congrArg (List.take 3) hentry
    simpa only [List.take_take,Nat.min_eq_left (by decide : 3≤4)] using h
  have future := Terminal57SixtyFive.caps_phase57_refined_profile
    width rows hc base hb 9 (Or.inr rfl) h57three
  have value57 : (rows.getD (base+57) []).getD 3 0=3 :=
    take_value _ _ 4 3 (by decide) hentry
  have small57 : (rows.getD (base+57) []).getD 3 0<10 := by
    rw [value57]
    decide
  have port := Terminal56SixProfile.future_of_selection 9 _ _ _ _ _ _ _
    future.selection rfl small57
  obtain ⟨cut57,second61,third61,cut61,_second65,_cut65⟩ :=
    future_three _ _ _ _ _ _ _ port value57
  obtain ⟨Y,Z,A,B,C,D,old61⟩ := future.later61.earlier61
  have h61three : (rows.getD (base+61) []).take 3=[7,6,4] := by
    simpa only [old61.second61_eq,old61.third61_eq,second61,third61]
      using old61.prefix61
  have ports57 := edge_ports width (base+57) _ _
    (actual_edge width rows hc _ (phase_lt base 57 hb (by decide)))
  let z0 := (rows.getD (base+57) []).getD 4 0
  have raw57 : (rows.getD (base+57) []).take 5=[8,9,7,3,z0] := by
    calc
      _ = (rows.getD (base+57) []).take 4 ++ [z0] :=
        take_succ_getD _ 4 (by
          rw [ports57.1]
          exact Nat.lt_of_lt_of_le (by decide : 4<5) hw5)
      _ = [8,9,7,3,z0] := congrArg (fun q : List Nat => q ++ [z0]) hentry
  have zb : z0≤18 := ports57.2.2.1 z0
    (List.mem_of_mem_take (by rw [raw57]; simp))
  let z : Fin 19 := ⟨z0,Nat.lt_succ_of_le zb⟩
  have q57 : (rows.getD (base+57) []).take 5=[8,9,7,3,z.val] := raw57
  obtain ⟨a,acut,out57⟩ := actual_forward width rows hc base hb
    57 (by decide) 5 (by decide) hw5 5 (by decide)
  have q58 : (rows.getD (base+58) []).take 5=row58 z a := by
    change (rows.getD (base+58) []).take 5=
      (step 57 ((rows.getD (base+57) []).take 5) a.val).take 5 at out57
    rw [q57] at out57
    exact out57
  obtain ⟨b,bcut,out58⟩ := actual_forward width rows hc base hb
    58 (by decide) 5 (by decide) hw5 5 (by decide)
  have q59 : (rows.getD (base+59) []).take 5=row59 z a b := by
    change (rows.getD (base+59) []).take 5=
      (step 58 ((rows.getD (base+58) []).take 5) b.val).take 5 at out58
    rw [q58] at out58
    exact out58
  obtain ⟨c,ccut,out59⟩ := actual_forward width rows hc base hb
    59 (by decide) 5 (by decide) hw5 5 (by decide)
  have q60 : (rows.getD (base+60) []).take 5=row60 z a b c := by
    change (rows.getD (base+60) []).take 5=
      (step 59 ((rows.getD (base+59) []).take 5) c.val).take 5 at out59
    rw [q59] at out59
    exact out59
  obtain ⟨d,dcut,out60⟩ := actual_forward width rows hc base hb
    60 (by decide) 5 (by decide) hw5 4 (by decide)
  have q61 : (rows.getD (base+61) []).take 4=row61 z a b c d := by
    change (rows.getD (base+61) []).take 4=
      (step 60 ((rows.getD (base+60) []).take 5) d.val).take 4 at out60
    rw [q60] at out60
    exact out60
  have ports61 := edge_ports width (base+61) _ _
    (actual_edge width rows hc _ (phase_lt base 61 hb (by decide)))
  let e : Fin 2 := ⟨highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 4,
    Nat.lt_succ_of_le (ports61.2.2.2.2.1 4)⟩
  have ecut : e.val=highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 4 := rfl
  have link57 := actual_cut width rows hc (base+57)
    (phase_lt base 57 hb (by decide)) 4 hw5 _ q57 a acut
  have gate57 : (z.val+a.val)/10=0 := link57.symm.trans cut57
  have link61 := actual_cut width rows hc (base+61)
    (phase_lt base 61 hb (by decide)) 3 hw4 _ q61 e ecut
  have gate61 : ((row61 z a b c d).getD 3 0+e.val)/10=0 :=
    link61.symm.trans cut61
  have crop61 : (rows.getD (base+61) []).take 3=(row61 z a b c d).take 3 := by
    simpa only [List.take_take,Nat.min_eq_left (by decide : 3≤4)]
      using congrArg (List.take 3) q61
  have gate61three : (row61 z a b c d).take 3=[7,6,4] :=
    crop61.symm.trans h61three
  have selected := certificate z a b c d e gate57 gate61three gate61 hpositive
  have last : (rows.getD (base+61) []).take 4=[7,6,4,9] :=
    q61.trans selected.2.2.2.2
  have lastCut : highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 4=0 :=
    ecut.symm.trans selected.2.2.2.1
  exact caps_phase61_six_four_nine_zero_excluded width rows hc base hb last lastCut

private theorem sixth_width (width : Nat) (hw : 5≤width) (hne : width≠5) :
    6≤width := by omega

private theorem scalar57_positive (base : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) : 0<scalar (base+57) := by
  rcases hb with rfl | rfl | rfl <;> decide

/-- At width5 the physical scalar tail is positive. At larger widths the
new actual56 sixth coefficient gives the same positivity through moving56. -/
private theorem actual_incoming_positive
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (w x : Fin 19) (d e a : Fin 2)
    (p : Terminal56SixProfile.ActualProfile rows base w x d e a)
    (hx : x.val=2 ∨ x.val=11) :
    0<(rows.getD (base+57) []).getD 4 0 := by
  have hw5 := caps_width_five width rows hc
  by_cases hw : width=5
  · have tail := caps_scalar_tail width rows hc (base+57)
      (phase_lt base 57 hb (by decide))
    have value : (rows.getD (base+57) []).getD 4 0=scalar (base+57) := by
      simpa only [tailDigit,hw] using tail
    rw [value]
    exact scalar57_positive base hb
  · have hw6 := sixth_width width hw5 hw
    have ports56 := edge_ports width (base+56) _ _
      (actual_edge width rows hc _ (phase_lt base 56 hb (by decide)))
    let z0 := (rows.getD (base+56) []).getD 5 0
    have raw56 : (rows.getD (base+56) []).take 6=[14,12,6,w.val,x.val,z0] := by
      calc
        _ = (rows.getD (base+56) []).take 5 ++ [z0] :=
          take_succ_getD _ 5 (by
            rw [ports56.1]
            exact Nat.lt_of_lt_of_le (by decide : 5<6) hw6)
        _ = [14,12,6,w.val,x.val,z0] :=
          congrArg (fun q : List Nat => q ++ [z0]) p.q56five
    have zb : z0≤18 := ports56.2.2.1 z0
      (List.mem_of_mem_take (by rw [raw56]; simp))
    let z : Fin 19 := ⟨z0,Nat.lt_succ_of_le zb⟩
    have q56 : (rows.getD (base+56) []).take 6=[14,12,6,w.val,x.val,z.val] := raw56
    obtain ⟨g,gcut,out56⟩ := actual_forward width rows hc base hb
      56 (by decide) 6 (by decide) hw6 5 (by decide)
    have q57 : (rows.getD (base+57) []).take 5=
        (step 56 [14,12,6,w.val,x.val,z.val] g.val).take 5 := by
      change (rows.getD (base+57) []).take 5=
        (step 56 ((rows.getD (base+56) []).take 6) g.val).take 5 at out56
      rw [q56] at out56
      exact out56
    have value : (rows.getD (base+57) []).getD 4 0=
        ((step 56 [14,12,6,w.val,x.val,z.val] g.val).take 5).getD 4 0 :=
      take_value _ _ 5 4 (by decide) q57
    rw [value]
    exact incoming_positive w.val x.val z g p.inverse hx

theorem caps_phase56_six_bad_fifths_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+56) []).take 3=[14,12,6])
    (hbad : (rows.getD (base+56) []).getD 4 0=2 ∨
      (rows.getD (base+56) []).getD 4 0=11) : False := by
  obtain ⟨w,x,d,e,a,p⟩ := Terminal56SixProfile.caps_phase56_six_complete_profile
    width rows hc base hb hentry
  have hx : x.val=2 ∨ x.val=11 := by
    rw [p.xval]
    exact hbad
  have selected := bad_source _ _ _ _ _ p.selection hx
  have q57 : (rows.getD (base+57) []).take 4=[8,9,7,3] :=
    p.q57four.trans selected.2
  have positive := actual_incoming_positive width rows hc base hb w x d e a p hx
  exact caps_phase57_nine_three_positive_excluded width rows hc base hb q57 positive

/-- The complete accepted original56 witness is retained with the new
six-value fifth cover; no row or suffix variable is replaced. -/
theorem caps_phase56_six_next_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+56) []).take 3=[14,12,6]) :
    ∃ w x : Fin 19, ∃ d e a : Fin 2,
      Terminal56SixProfile.ActualProfile rows base w x d e a ∧
      x.val∈[3,6,7,12,15,16] := by
  obtain ⟨w,x,d,e,a,p⟩ := Terminal56SixProfile.caps_phase56_six_complete_profile
    width rows hc base hb hentry
  have hn : ¬(x.val=2 ∨ x.val=11) := by
    intro h
    rw [p.xval] at h
    exact caps_phase56_six_bad_fifths_excluded width rows hc base hb hentry h
  have hs := (Terminal56SixProfile.selected_values _ _ _ _ _ p.selection).1
  exact ⟨w,x,d,e,a,p,refined_values x.val hs hn⟩

theorem caps_phase56_six_fifth_refined
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+56) []).take 3=[14,12,6]) :
    (rows.getD (base+56) []).getD 4 0∈[3,6,7,12,15,16] := by
  obtain ⟨w,x,d,e,a,p,selected⟩ := caps_phase56_six_next_profile width rows hc base hb hentry
  simpa only [p.xval] using selected

#print axioms caps_phase61_six_four_nine_zero_excluded
#print axioms caps_phase57_nine_three_positive_excluded
#print axioms caps_phase56_six_bad_fifths_excluded
#print axioms caps_phase56_six_next_profile
#print axioms caps_phase56_six_fifth_refined
end W20ScalarT240.Terminal56SixNext
