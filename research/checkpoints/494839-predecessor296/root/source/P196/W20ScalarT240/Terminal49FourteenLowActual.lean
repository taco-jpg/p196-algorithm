import P196.W20ScalarT240.Terminal49FourteenLowAlgebra
import P196.W20ScalarT240.Terminal49ThreeNineActual
import P196.W20ScalarT240.OuterThird53Ports
import P196.W20ScalarT240.Terminal57FourthActual
import P196.W20ScalarT240.Terminal56MovingTrapActual

namespace W20ScalarT240.Terminal49FourteenLow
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

private theorem actual_cut3
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (t : Nat) (ht : t<240) (hw : 4≤width)
    (p : List Nat) (hp : (rows.getD t []).take 4=p)
    (a : Fin 2) (ha : a.val=highCarryAt (rows.getD t []) (scalarCarry t) 4) :
    highCarryAt (rows.getD t []) (scalarCarry t) 3=(p.getD 3 0+a.val)/10 := by
  have ports := edge_ports width t _ _ (actual_edge width rows hc t ht)
  have hi : 3<(rows.getD t []).length := by
    rw [ports.1]
    exact Nat.lt_of_lt_of_le (by decide : 3<4) hw
  calc
    highCarryAt (rows.getD t []) (scalarCarry t) 3 =
        ((rows.getD t []).getD 3 0+
          highCarryAt (rows.getD t []) (scalarCarry t) 4)/10 :=
      highCarryAt_eq _ _ 3 hi
    _ = (p.getD 3 0+a.val)/10 := by
      rw [take_value _ _ 4 3 (by decide) hp,←ha]

private theorem actual_cut4
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (t : Nat) (ht : t<240) (hw : 5≤width)
    (p : List Nat) (hp : (rows.getD t []).take 5=p)
    (a : Fin 2) (ha : a.val=highCarryAt (rows.getD t []) (scalarCarry t) 5) :
    highCarryAt (rows.getD t []) (scalarCarry t) 4=(p.getD 4 0+a.val)/10 := by
  have ports := edge_ports width t _ _ (actual_edge width rows hc t ht)
  have hi : 4<(rows.getD t []).length := by
    rw [ports.1]
    exact Nat.lt_of_lt_of_le (by decide : 4<5) hw
  calc
    highCarryAt (rows.getD t []) (scalarCarry t) 4 =
        ((rows.getD t []).getD 4 0+
          highCarryAt (rows.getD t []) (scalarCarry t) 5)/10 :=
      highCarryAt_eq _ _ 4 hi
    _ = (p.getD 4 0+a.val)/10 := by
      rw [take_value _ _ 5 4 (by decide) hp,←ha]

private theorem bit_one (v : Nat) (hv : v≤1) (hn : v≠0) : v=1 := by omega

/-- Only these two new incoming53 prefixes are propagated. The established
phase56 trap is applied with its original third13 public contract. -/
theorem caps_phase53_twelve_small_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (r : Fin 2)
    (hentry : (rows.getD (base+53) []).take 4=[12,14,12,5+r.val]) : False := by
  have hw : 4≤width := Nat.le_trans (by decide : 4≤5) (caps_width_five width rows hc)
  obtain ⟨a,acut,e53⟩ := actual_forward width rows hc base hb
    53 (by decide) 4 (by decide) hw 4 (by decide)
  have p54 : (rows.getD (base+54) []).take 4=row54 r a := by
    change (rows.getD (base+54) []).take 4=
      (step 53 ((rows.getD (base+53) []).take 4) a.val).take 4 at e53
    simpa only [hentry,row54] using e53
  obtain ⟨b,bcut,e54⟩ := actual_forward width rows hc base hb
    54 (by decide) 4 (by decide) hw 4 (by decide)
  have p55 : (rows.getD (base+55) []).take 4=row55 r a b := by
    change (rows.getD (base+55) []).take 4=
      (step 54 ((rows.getD (base+54) []).take 4) b.val).take 4 at e54
    simpa only [p54,row55] using e54
  obtain ⟨c,ccut,e55⟩ := actual_forward width rows hc base hb
    55 (by decide) 4 (by decide) hw 4 (by decide)
  have p56 : (rows.getD (base+56) []).take 4=row56 r a b c := by
    change (rows.getD (base+56) []).take 4=
      (step 55 ((rows.getD (base+55) []).take 4) c.val).take 4 at e55
    simpa only [p55,row56] using e55
  obtain ⟨d,dcut,e56⟩ := actual_forward width rows hc base hb
    56 (by decide) 4 (by decide) hw 3 (by decide)
  have p57 : (rows.getD (base+57) []).take 3=row57 r a b c d := by
    change (rows.getD (base+57) []).take 3=
      (step 56 ((rows.getD (base+56) []).take 4) d.val).take 3 at e56
    simpa only [p56,row57] using e56
  obtain ⟨k,hk⟩ : ∃ k : Fin 3, base=80*k.val := by
    rcases hb with rfl | rfl | rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
  have time53 : 53+80*k.val=base+53 := by
    simpa only [hk] using Nat.add_comm 53 (80*k.val)
  have time55 : 55+80*k.val=base+55 := by
    simpa only [hk] using Nat.add_comm 55 (80*k.val)
  have time56 : 56+80*k.val=base+56 := by
    simpa only [hk] using Nat.add_comm 56 (80*k.val)
  have history := OuterThird53Ports.caps_high_port_history width rows
    (Nat.le_trans (by decide : 3≤4) hw) hc k
  rw [time53,time55,time56] at history
  change OuterThird53Ports.CarryHistory ((rows.getD (base+53) []).getD 2 0)
    (highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 3)
    (highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 3)
    (highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 3) at history
  have third53 : (rows.getD (base+53) []).getD 2 0=12 :=
    take_value _ _ 4 2 (by decide) hentry
  have link53 : highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 3=
      (5+r.val+a.val)/10 :=
    actual_cut3 width rows hc _ (phase_lt base 53 hb (by decide)) hw _ hentry a acut
  have link55 := actual_cut3 width rows hc _
    (phase_lt base 55 hb (by decide)) hw _ p55 c ccut
  have link56 := actual_cut3 width rows hc _
    (phase_lt base 56 hb (by decide)) hw _ p56 d dcut
  rw [third53,link53,link55,link56] at history
  have future := future_certificate r a b c d history
  have small57 : (rows.getD (base+57) []).take 2=(row57 r a b c d).take 2 := by
    simpa only [List.take_take] using congrArg (List.take 2) p57
  have pair57 := small57.trans future.1
  have thirdDomain :=
    (Terminal57SevenThird.caps_phase57_seven_selected_values width rows hc base hb pair57).1
  rw [take_value _ _ 3 2 (by decide) p57] at thirdDomain
  obtain ⟨r1,source56,source57⟩ := future.2 thirdDomain
  have fixed57 : (rows.getD (base+57) []).take 3=[8,7,4] := p57.trans source57
  have third57 : (rows.getD (base+57) []).getD 2 0=4 :=
    take_value _ _ 3 2 (by decide) fixed57
  have later := Terminal57Fourth.caps_phase57_seven_fourth_selected
    width rows hc base hb fixed57
  rcases source56 with hzero | hnine
  · exact Terminal56MovingTrap.caps_phase56_moving_fourth_excluded
      width rows hc base hb 0 (p56.trans hzero) third57 later.1 later.2.1
  · exact Terminal56MovingTrap.caps_phase56_moving_fourth_excluded
      width rows hc base hb 1 (p56.trans hnine) third57 later.1 later.2.1

/-- The existing full high49 profile supplies cut51fourzero from its original
fourth14/cut49fourzero arm. Four separate actual cut5s then attach the new
incoming53 bridge; no new carry or width premise is required. -/
theorem caps_phase49_fourteen_low_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+49) []).take 4=[10,3,9,14])
    (hcut : highCarryAt (rows.getD (base+49) []) (scalarCarry (base+49)) 4=0) :
    False := by
  have hw : 5≤width := caps_width_five width rows hc
  have triple49 : (rows.getD (base+49) []).take 3=[10,3,9] := by
    simpa only [List.take_take] using congrArg (List.take 3) hentry
  obtain ⟨y,A,B,C,D,prior⟩ :=
    Terminal49ThreeNine.caps_phase49_three_nine_profile width rows hc base hb triple49
  have y14 : y.val=14 := prior.prior.prior.yval.trans
    (take_value _ _ 4 3 (by decide) hentry)
  have A0 : A.val=0 := prior.prior.prior.acut.trans hcut
  have old : Terminal49ThreeNine.Selection 14 0 B.val C.val
      ((rows.getD (base+53) []).getD 2 0)
      (highCarryAt (rows.getD (base+52) []) (scalarCarry (base+52)) 3) := by
    simpa only [y14,A0] using prior.selected
  have oldSelected := selection_low_fourteen _ _ _ _ old
  have cut51zero : highCarryAt (rows.getD (base+51) []) (scalarCarry (base+51)) 4=0 :=
    prior.prior.prior.ccut.symm.trans oldSelected.1
  have ports := edge_ports width (base+49) _ _
    (actual_edge width rows hc _ (phase_lt base 49 hb (by decide)))
  let x0 := (rows.getD (base+49) []).getD 4 0
  have raw49 : (rows.getD (base+49) []).take 5=[10,3,9,14,x0] := by
    calc
      _ = (rows.getD (base+49) []).take 4 ++ [x0] :=
        take_succ_getD _ 4 (by
          rw [ports.1]
          exact Nat.lt_of_lt_of_le (by decide : 4<5) hw)
      _ = [10,3,9,14,x0] := congrArg (fun q : List Nat => q ++ [x0]) hentry
  have xb : x0≤18 := ports.2.2.1 x0
    (List.mem_of_mem_take (by rw [raw49]; simp))
  let x : Fin 19 := ⟨x0,Nat.lt_succ_of_le xb⟩
  have p49 : (rows.getD (base+49) []).take 5=[10,3,9,14,x.val] := raw49
  obtain ⟨a,araw,e49⟩ := caps_forward_prefix width rows hc base hb
    49 (by decide) 5 (by decide) hw 5 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+49) []) (scalarCarry (base+49)) 5 := araw
  have p50 : (rows.getD (base+50) []).take 5=row50 x a := by
    change (rows.getD (base+50) []).take 5=
      (step 49 ((rows.getD (base+49) []).take 5) a.val).take 5 at e49
    simpa only [p49,row50] using e49
  obtain ⟨b,braw,e50⟩ := caps_forward_prefix width rows hc base hb
    50 (by decide) 5 (by decide) hw 5 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+50) []) (scalarCarry (base+50)) 5 := braw
  have p51 : (rows.getD (base+51) []).take 5=row51 x a b := by
    change (rows.getD (base+51) []).take 5=
      (step 50 ((rows.getD (base+50) []).take 5) b.val).take 5 at e50
    simpa only [p50,row51] using e50
  obtain ⟨c,craw,e51⟩ := caps_forward_prefix width rows hc base hb
    51 (by decide) 5 (by decide) hw 5 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+51) []) (scalarCarry (base+51)) 5 := craw
  have p52 : (rows.getD (base+52) []).take 5=row52 x a b c := by
    change (rows.getD (base+52) []).take 5=
      (step 51 ((rows.getD (base+51) []).take 5) c.val).take 5 at e51
    simpa only [p51,row52] using e51
  obtain ⟨d,draw,e52⟩ := caps_forward_prefix width rows hc base hb
    52 (by decide) 5 (by decide) hw 4 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+52) []) (scalarCarry (base+52)) 5 := draw
  have p53 : (rows.getD (base+53) []).take 4=row53 x a b c d := by
    change (rows.getD (base+53) []).take 4=
      (step 52 ((rows.getD (base+52) []).take 5) d.val).take 4 at e52
    simpa only [p52,row53] using e52
  have link49 : highCarryAt (rows.getD (base+49) []) (scalarCarry (base+49)) 4=
      (x.val+a.val)/10 :=
    actual_cut4 width rows hc _ (phase_lt base 49 hb (by decide)) hw _ p49 a acut
  have link51 := actual_cut4 width rows hc _
    (phase_lt base 51 hb (by decide)) hw _ p51 c ccut
  have incoming := incoming_certificate x a b c d
    (link49.symm.trans hcut) (link51.symm.trans cut51zero)
  exact caps_phase53_twelve_small_excluded width rows hc base hb d
    (p53.trans incoming.2.2.2)

theorem caps_phase49_fourteen_cut_one
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+49) []).take 4=[10,3,9,14]) :
    highCarryAt (rows.getD (base+49) []) (scalarCarry (base+49)) 4=1 := by
  have ports := edge_ports width (base+49) _ _
    (actual_edge width rows hc _ (phase_lt base 49 hb (by decide)))
  exact bit_one _ (ports.2.2.2.2.1 4)
    (fun hz => caps_phase49_fourteen_low_excluded width rows hc base hb hentry hz)

#print axioms caps_phase53_twelve_small_excluded
#print axioms caps_phase49_fourteen_low_excluded
#print axioms caps_phase49_fourteen_cut_one
end W20ScalarT240.Terminal49FourteenLow
