import P196.W20ScalarT240.Terminal56FifteenProfileAlgebra
import P196.W20ScalarT240.Terminal56SixOrFifteenActual
import P196.W20ScalarT240.Terminal56FifteenNineDualActual
import P196.W20ScalarT240.Terminal57SevenClosedActual
import P196.W20ScalarT240.OuterSecond53

namespace W20ScalarT240.Terminal56FifteenProfile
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

private theorem base_index (base : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) :
    ∃ k : Fin 3, base=80*k.val := by
  rcases hb with rfl | rfl | rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩

private theorem time_index (base : Nat) (k : Fin 3) (hk : base=80*k.val) (s : Nat) :
    s+80*k.val=base+s := by omega

private theorem upper_of_zero (z c : Nat) (h : (z+c)/10=0) : z≤9 := by
  omega

structure MovingProfile (rows : List (List Nat)) (base : Nat)
    (w : Fin 19) (d : Fin 2) : Prop where
  prior : ∃ z : Fin 19, Terminal56SixOrFifteen.ActualProfile rows base z w d
  wval : w.val=(rows.getD (base+56) []).getD 3 0
  dcut : d.val=highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 4
  q56 : (rows.getD (base+56) []).take 4=[14,12,15,w.val]
  q57 : (rows.getD (base+57) []).take 3=row57 w d
  selection : MovingSelection w.val d.val ((rows.getD (base+57) []).getD 2 0)
  nine_one : w.val=9 →
    highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 3=1

/-- The full accepted moving profile is retained. The nine case invokes the
already accepted same-row moving56 dual obstruction. -/
theorem caps_phase56_fifteen_moving_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+56) []).take 3=[14,12,15]) :
    ∃ w : Fin 19, ∃ d : Fin 2, MovingProfile rows base w d := by
  obtain ⟨z,w,d,p⟩ := Terminal56SixOrFifteen.caps_global_moving56_profile
    width rows hc base hb
  have z15 : z.val=15 := p.zval.trans (take_value _ _ 3 2 (by decide) hentry)
  have q56 : (rows.getD (base+56) []).take 4=[14,12,15,w.val] := by
    simpa only [z15] using p.q56
  have q57 : (rows.getD (base+57) []).take 3=row57 w d := by
    simpa only [z15,row57] using p.q57
  have value57 : (rows.getD (base+57) []).getD 2 0=(row57 w d).getD 2 0 :=
    take_value _ _ 3 2 (by decide) q57
  have chosen := moving_certificate w d (by rw [←value57]; exact p.selected)
  have selection : MovingSelection w.val d.val ((rows.getD (base+57) []).getD 2 0) := by
    rw [value57]
    exact chosen
  have nine_one : w.val=9 →
      highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 3=1 := by
    intro nine
    have d0 := (moving_nine _ _ _ selection nine).1
    have q56nine : (rows.getD (base+56) []).take 4=[14,12,15,9] := by
      simpa only [nine] using q56
    have cut56 : highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 4=0 :=
      p.dcut.symm.trans d0
    exact Terminal56FifteenNineDual.caps_phase56_fifteen_nine_cut_one
      width rows hc base hb q56nine cut56
  exact ⟨w,d,{
    prior := ⟨z,p⟩
    wval := p.wval
    dcut := p.dcut
    q56 := q56
    q57 := q57
    selection := selection
    nine_one := nine_one }⟩

structure IncomingProfile (rows : List (List Nat)) (base : Nat)
    (z : Fin 10) (x w : Fin 19) (c d : Fin 2) : Prop where
  moving : MovingProfile rows base w d
  earlier : Terminal57SevenClosed.EarlierTrace rows base
  zval : z.val=(rows.getD (base+55) []).getD 2 0
  xval : x.val=(rows.getD (base+55) []).getD 3 0
  ccut : c.val=highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 4
  q55 : (rows.getD (base+55) []).take 4=[7,6,z.val,x.val]
  image56 : row56 z x c=[14,12,15,w.val]
  cut55_two : highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 2=0
  cut55_three : highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 3=1
  scalar : IncomingSelection z.val x.val c.val w.val

/-- The source55 bound comes from its actual cut2-zero suffix. Its cut4 and the
target56 cut4 stay separate, alongside the complete accepted earlier/later traces. -/
theorem caps_phase56_fifteen_incoming_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+56) []).take 3=[14,12,15]) :
    ∃ z : Fin 10, ∃ x w : Fin 19, ∃ c d : Fin 2,
      IncomingProfile rows base z x w c d := by
  obtain ⟨w,d,p⟩ := caps_phase56_fifteen_moving_profile width rows hc base hb hentry
  have hw4 : 4≤width := Nat.le_trans (by decide : 4≤5) (caps_width_five width rows hc)
  have hw2 : 2≤width := Nat.le_trans (by decide : 2≤4) hw4
  obtain ⟨lap,hlap⟩ := base_index base hb
  have time53 := time_index base lap hlap 53
  have time55 := time_index base lap hlap 55
  have time56 := time_index base lap hlap 56
  have earlier : Terminal57SevenClosed.EarlierTrace rows base := by
    have old := OuterSecond53.caps_second_trace width rows hw2 hc lap
    simpa only [Terminal57SevenClosed.EarlierTrace,time53,time55,time56,highCarryAt] using old
  have ports55 := edge_ports width (base+55) _ _
    (actual_edge width rows hc _ (phase_lt base 55 hb (by decide)))
  let zv := (rows.getD (base+55) []).getD 2 0
  let xv := (rows.getD (base+55) []).getD 3 0
  have three55 : (rows.getD (base+55) []).take 3=[7,6,zv] := by
    calc
      _ = (rows.getD (base+55) []).take 2 ++ [zv] :=
        take_succ_getD _ 2 (by
          rw [ports55.1]
          exact Nat.lt_of_lt_of_le (by decide : 2<4) hw4)
      _ = [7,6,zv] := congrArg (fun q : List Nat => q ++ [zv]) earlier.2.2.1
  have four55 : (rows.getD (base+55) []).take 4=[7,6,zv,xv] := by
    calc
      _ = (rows.getD (base+55) []).take 3 ++ [xv] :=
        take_succ_getD _ 3 (by
          rw [ports55.1]
          exact Nat.lt_of_lt_of_le (by decide : 3<4) hw4)
      _ = [7,6,zv,xv] := congrArg (fun q : List Nat => q ++ [xv]) three55
  have rec55 := highCarryAt_eq (rows.getD (base+55) []) (scalarCarry (base+55)) 2 (by
    rw [ports55.1]
    exact Nat.lt_of_lt_of_le (by decide : 2<4) hw4)
  change highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 2=
    (zv+highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 3)/10 at rec55
  have zsmall : zv≤9 := upper_of_zero _ _ (rec55.symm.trans earlier.1)
  let z : Fin 10 := ⟨zv,Nat.lt_succ_of_le zsmall⟩
  have xb : xv≤18 := ports55.2.2.1 xv
    (List.mem_of_mem_take (by rw [four55]; simp))
  let x : Fin 19 := ⟨xv,Nat.lt_succ_of_le xb⟩
  have q55 : (rows.getD (base+55) []).take 4=[7,6,z.val,x.val] := four55
  obtain ⟨c,ccut,out55⟩ := actual_forward width rows hc base hb
    55 (by decide) 4 (by decide) hw4 4 (by decide)
  have image56 : row56 z x c=[14,12,15,w.val] := by
    change (rows.getD (base+56) []).take 4=
      (step 55 ((rows.getD (base+55) []).take 4) c.val).take 4 at out55
    rw [q55] at out55
    exact out55.symm.trans p.q56
  have imageThree : (row56 z x c).take 3=[14,12,15] :=
    congrArg (List.take 3) image56
  have imageFourth : (row56 z x c).getD 3 0=w.val :=
    congrArg (fun q : List Nat => q.getD 3 0) image56
  have wvalues := (moving_values _ _ _ p.selection).1
  have selected := incoming_certificate z x c imageThree
    (by rw [imageFourth]; exact wvalues)
  have scalar : IncomingSelection z.val x.val c.val w.val := by
    simpa only [imageFourth] using selected
  have cut55_three : highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 3=1 := by
    have link := actual_cut3 width rows hc (base+55) (phase_lt base 55 hb (by decide))
      hw4 [7,6,z.val,x.val] q55 c ccut
    change highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 3=
      (x.val+c.val)/10 at link
    exact link.trans (incoming_values _ _ _ _ scalar).2.1
  exact ⟨z,x,w,c,d,{
    moving := p
    earlier := earlier
    zval := rfl
    xval := rfl
    ccut := ccut
    q55 := q55
    image56 := image56
    cut55_two := earlier.1
    cut55_three := cut55_three
    scalar := scalar }⟩

structure FiveProfile (rows : List (List Nat)) (base : Nat)
    (z : Fin 10) (x w : Fin 19) (c d : Fin 2) : Prop where
  incoming : IncomingProfile rows base z x w c d
  later57 : ∃ u : Fin 19, ∃ a b e f : Fin 2,
    Terminal57NineComplete.ActualProfile rows base u a b e f
  xvalues : x.val=9 ∨ x.val=14
  q55 : (rows.getD (base+55) []).take 4=[7,6,7,x.val]
  q56 : (rows.getD (base+56) []).take 4=[14,12,15,9]
  q57 : (rows.getD (base+57) []).take 3=[8,9,5]
  cut55_three : highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 3=1
  cut55_four : highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 4=1
  cut56_four : highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 4=0
  cut57_three : highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 3=1
  second61 : (rows.getD (base+61) []).getD 1 0=8

/-- The actual57 five branch forces its source56 fifteen/nine route, with no
additional width or high-carry premise. Both complete source and future profiles remain. -/
theorem caps_phase57_five_correlated_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5) :
    ∃ z : Fin 10, ∃ x w : Fin 19, ∃ c d : Fin 2,
      FiveProfile rows base z x w c d := by
  have source15 : (rows.getD (base+56) []).take 3=[14,12,15] := by
    rcases Terminal53RemainingReturn.caps_phase56_six_or_fifteen_prefix
      width rows hc base hb with six | fifteen
    · have seven := Terminal56SixOrFifteen.caps_phase56_six_phase57_seven
        width rows hc base hb six
      exact False.elim ((by decide : (5 : Nat)≠7) (hfive.symm.trans seven))
    · exact fifteen
  obtain ⟨z,x,w,c,d,p⟩ := caps_phase56_fifteen_incoming_profile
    width rows hc base hb source15
  have wd := moving_five _ _ _ p.moving.selection hfive
  have source := incoming_nine _ _ _ _ p.scalar wd.1
  have q55 : (rows.getD (base+55) []).take 4=[7,6,7,x.val] := by
    simpa only [source.1] using p.q55
  have q56 : (rows.getD (base+56) []).take 4=[14,12,15,9] := by
    simpa only [wd.1] using p.moving.q56
  have cut55_four : highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 4=1 :=
    p.ccut.symm.trans source.2.2
  have cut56_four : highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 4=0 :=
    p.moving.dcut.symm.trans wd.2
  have cut57_three := p.moving.nine_one wd.1
  obtain ⟨z56,old⟩ := p.moving.prior
  obtain ⟨u,A,B,C,D,later⟩ := old.prior.later57
  have u5 : u.val=5 := later.third57_eq.trans hfive
  have A1 : A.val=1 := later.carry57_eq.trans cut57_three
  have second61 := later_eight _ _ _ _ later.selection u5 A1
  have q57 : (rows.getD (base+57) []).take 3=[8,9,5] :=
    later.prefix57.trans (congrArg (fun v : Nat => [8,9,v]) u5)
  exact ⟨z,x,w,c,d,{
    incoming := p
    later57 := ⟨u,A,B,C,D,later⟩
    xvalues := source.2.1
    q55 := q55
    q56 := q56
    q57 := q57
    cut55_three := p.cut55_three
    cut55_four := cut55_four
    cut56_four := cut56_four
    cut57_three := cut57_three
    second61 := second61 }⟩

theorem caps_phase57_five_source_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5) :
    ((rows.getD (base+55) []).take 4=[7,6,7,9] ∨
      (rows.getD (base+55) []).take 4=[7,6,7,14]) ∧
    highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 3=1 ∧
    highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 4=1 ∧
    (rows.getD (base+56) []).take 4=[14,12,15,9] ∧
    highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 4=0 ∧
    highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 3=1 ∧
    (rows.getD (base+57) []).take 3=[8,9,5] ∧
    (rows.getD (base+61) []).getD 1 0=8 := by
  obtain ⟨z,x,w,c,d,p⟩ := caps_phase57_five_correlated_profile width rows hc base hb hfive
  have q55 : (rows.getD (base+55) []).take 4=[7,6,7,9] ∨
      (rows.getD (base+55) []).take 4=[7,6,7,14] := by
    rcases p.xvalues with nine | fourteen
    · exact Or.inl (by simpa only [nine] using p.q55)
    · exact Or.inr (by simpa only [fourteen] using p.q55)
  exact ⟨q55,p.cut55_three,p.cut55_four,p.q56,p.cut56_four,
    p.cut57_three,p.q57,p.second61⟩

theorem caps_phase57_five_cut_one
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5) :
    highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 3=1 := by
  obtain ⟨z,x,w,c,d,p⟩ := caps_phase57_five_correlated_profile width rows hc base hb hfive
  exact p.cut57_three

#print axioms caps_phase56_fifteen_moving_profile
#print axioms caps_phase56_fifteen_incoming_profile
#print axioms caps_phase57_five_correlated_profile
#print axioms caps_phase57_five_source_values
#print axioms caps_phase57_five_cut_one
end W20ScalarT240.Terminal56FifteenProfile
