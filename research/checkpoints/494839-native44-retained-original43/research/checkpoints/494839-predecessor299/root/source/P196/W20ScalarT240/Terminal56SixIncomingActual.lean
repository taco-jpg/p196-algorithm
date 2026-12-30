import P196.W20ScalarT240.Terminal56SixIncomingAlgebra
import P196.W20ScalarT240.Terminal56SixCompleteActual
import P196.W20ScalarT240.OuterSecond53
import P196.W20ScalarT240.ExceptionalHead

namespace W20ScalarT240.Terminal56SixIncoming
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

private theorem base_index (base : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) : ∃ k : Fin 3, base=80*k.val := by
  rcases hb with rfl | rfl | rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩

private theorem time_index (base : Nat) (k : Fin 3) (hk : base=80*k.val) (s : Nat) :
    s+80*k.val=base+s := by omega

private theorem upper_of_zero (z c : Nat) (h : (z+c)/10=0) : z≤9 := by
  omega

private theorem phase54_head
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    (rows.getD (base+54) []).getD 0 0=5 := by
  have h45 : (base+54)%80≠45 := by
    rcases hb with rfl | rfl | rfl <;> decide
  have head := caps_head_bulk_except45 width rows hc (base+54)
    (phase_lt base 54 hb (by decide)) h45
  have fixed : (leftRow (base+54)).getD (cut (base+54)%20) 0=5 := by
    rcases hb with rfl | rfl | rfl <;> rfl
  exact head.trans fixed

/-- The same actual54 edge excludes this full actual55 prefix.
Its cut2 and cut4 are separate actual suffix carries. -/
theorem caps_phase55_three_zero_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h55 : (rows.getD (base+55) []).take 4=[7,6,3,0]) : False := by
  have hw4 : 4≤width := Nat.le_trans (by decide : 4≤5) (caps_width_five width rows hc)
  have hw2 : 2≤width := Nat.le_trans (by decide : 2≤4) hw4
  have ports54 := edge_ports width (base+54) _ _
    (actual_edge width rows hc _ (phase_lt base 54 hb (by decide)))
  have head54 := phase54_head width rows hc base hb
  let yv := (rows.getD (base+54) []).getD 1 0
  let zv := (rows.getD (base+54) []).getD 2 0
  let vv := (rows.getD (base+54) []).getD 3 0
  have one54 : (rows.getD (base+54) []).take 1=[5] := by
    have one := take_succ_getD (rows.getD (base+54) []) 0 (by
      rw [ports54.1]
      exact Nat.lt_of_lt_of_le (by decide : 0<4) hw4)
    simpa only [List.take_zero,List.nil_append,head54] using one
  have two54 : (rows.getD (base+54) []).take 2=[5,yv] := by
    calc
      _ = (rows.getD (base+54) []).take 1 ++ [yv] :=
        take_succ_getD _ 1 (by
          rw [ports54.1]
          exact Nat.lt_of_lt_of_le (by decide : 1<4) hw4)
      _ = [5,yv] := congrArg (fun q : List Nat => q ++ [yv]) one54
  have three54 : (rows.getD (base+54) []).take 3=[5,yv,zv] := by
    calc
      _ = (rows.getD (base+54) []).take 2 ++ [zv] :=
        take_succ_getD _ 2 (by
          rw [ports54.1]
          exact Nat.lt_of_lt_of_le (by decide : 2<4) hw4)
      _ = [5,yv,zv] := congrArg (fun q : List Nat => q ++ [zv]) two54
  have four54 : (rows.getD (base+54) []).take 4=[5,yv,zv,vv] := by
    calc
      _ = (rows.getD (base+54) []).take 3 ++ [vv] :=
        take_succ_getD _ 3 (by
          rw [ports54.1]
          exact Nat.lt_of_lt_of_le (by decide : 3<4) hw4)
      _ = [5,yv,zv,vv] := congrArg (fun q : List Nat => q ++ [vv]) three54
  have byv : yv≤18 := ports54.2.2.1 yv
    (List.mem_of_mem_take (by rw [four54]; simp))
  have bzv : zv≤18 := ports54.2.2.1 zv
    (List.mem_of_mem_take (by rw [four54]; simp))
  have bvv : vv≤18 := ports54.2.2.1 vv
    (List.mem_of_mem_take (by rw [four54]; simp))
  let y : Fin 19 := ⟨yv,Nat.lt_succ_of_le byv⟩
  let z : Fin 19 := ⟨zv,Nat.lt_succ_of_le bzv⟩
  let v : Fin 19 := ⟨vv,Nat.lt_succ_of_le bvv⟩
  have q54two : (rows.getD (base+54) []).take 2=[5,y.val] := two54
  have q54four : (rows.getD (base+54) []).take 4=[5,y.val,z.val,v.val] := four54
  have q55two : (rows.getD (base+55) []).take 2=[7,6] := by
    have cropped := congrArg (List.take 2) h55
    simpa only [List.take_take] using cropped
  obtain ⟨t,tcut,out54two⟩ := actual_forward width rows hc base hb
    54 (by decide) 2 (by decide) hw2 2 (by decide)
  have pairImage : (step 54 [5,y.val] t.val).take 2=[7,6] := by
    change (rows.getD (base+55) []).take 2=
      (step 54 ((rows.getD (base+54) []).take 2) t.val).take 2 at out54two
    rw [q54two] at out54two
    exact out54two.symm.trans q55two
  have selected := pair_inverse y t pairImage
  obtain ⟨b,bcut,out54four⟩ := actual_forward width rows hc base hb
    54 (by decide) 4 (by decide) hw4 4 (by decide)
  have image : (step 54 [5,y.val,z.val,v.val] b.val).take 4=[7,6,3,0] := by
    change (rows.getD (base+55) []).take 4=
      (step 54 ((rows.getD (base+54) []).take 4) b.val).take 4 at out54four
    rw [q54four] at out54four
    exact out54four.symm.trans h55
  exact zero_excluded y.val z v b selected image

structure IncomingProfile (rows : List (List Nat)) (base : Nat)
    (w x : Fin 19) (d e a b : Fin 2) : Prop where
  original : Terminal56SixProfile.ActualProfile rows base w x d e a
  earlier : Terminal57SevenClosed.EarlierTrace rows base
  bcut : b.val=highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 4
  bzero : b.val=0
  wten : w.val=10
  q55 : (rows.getD (base+55) []).take 4=[7,6,3,5]
  q56 : (rows.getD (base+56) []).take 4=[14,12,6,10]
  cut55three : highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 3=0

/-- Original caps/base and the actual56 triple suffice.
The accepted earlier55 cut2 is transported through its identical source row. -/
theorem caps_phase56_six_incoming_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6]) :
    ∃ w x : Fin 19, ∃ d e a b : Fin 2, IncomingProfile rows base w x d e a b := by
  obtain ⟨w,x,d,e,a,p⟩ := Terminal56SixProfile.caps_phase56_six_complete_profile
    width rows hc base hb h56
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
  let vv := (rows.getD (base+55) []).getD 3 0
  have three55 : (rows.getD (base+55) []).take 3=[7,6,zv] := by
    calc
      _ = (rows.getD (base+55) []).take 2 ++ [zv] :=
        take_succ_getD _ 2 (by
          rw [ports55.1]
          exact Nat.lt_of_lt_of_le (by decide : 2<4) hw4)
      _ = [7,6,zv] := congrArg (fun q : List Nat => q ++ [zv]) earlier.2.2.1
  have four55 : (rows.getD (base+55) []).take 4=[7,6,zv,vv] := by
    calc
      _ = (rows.getD (base+55) []).take 3 ++ [vv] :=
        take_succ_getD _ 3 (by
          rw [ports55.1]
          exact Nat.lt_of_lt_of_le (by decide : 3<4) hw4)
      _ = [7,6,zv,vv] := congrArg (fun q : List Nat => q ++ [vv]) three55
  have bzv : zv≤18 := ports55.2.2.1 zv
    (List.mem_of_mem_take (by rw [four55]; simp))
  have bvv : vv≤18 := ports55.2.2.1 vv
    (List.mem_of_mem_take (by rw [four55]; simp))
  let z : Fin 19 := ⟨zv,Nat.lt_succ_of_le bzv⟩
  let v : Fin 19 := ⟨vv,Nat.lt_succ_of_le bvv⟩
  have q55 : (rows.getD (base+55) []).take 4=[7,6,z.val,v.val] := four55
  have rec55 := highCarryAt_eq (rows.getD (base+55) []) (scalarCarry (base+55)) 2 (by
    rw [ports55.1]
    exact Nat.lt_of_lt_of_le (by decide : 2<4) hw4)
  change highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 2=
    (z.val+highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 3)/10 at rec55
  have zsmall : z.val≤9 := upper_of_zero _ _ (rec55.symm.trans earlier.1)
  obtain ⟨b,bcut,out55⟩ := actual_forward width rows hc base hb
    55 (by decide) 4 (by decide) hw4 4 (by decide)
  have image : (step 55 [7,6,z.val,v.val] b.val).take 4=[14,12,6,w.val] := by
    change (rows.getD (base+56) []).take 4=
      (step 55 ((rows.getD (base+55) []).take 4) b.val).take 4 at out55
    rw [q55] at out55
    exact out55.symm.trans p.q56four
  rcases p.inverse with w1 | w10
  · have imageOne : (step 55 [7,6,z.val,v.val] b.val).take 4=[14,12,6,1] := by
      simpa only [w1] using image
    obtain ⟨z3,v0,b1⟩ := one_inverse z v b zsmall imageOne
    have q55zero : (rows.getD (base+55) []).take 4=[7,6,3,0] := by
      simpa only [z3,v0] using q55
    exact False.elim (caps_phase55_three_zero_excluded width rows hc base hb q55zero)
  · have imageTen : (step 55 [7,6,z.val,v.val] b.val).take 4=[14,12,6,10] := by
      simpa only [w10] using image
    obtain ⟨z3,v5,b0⟩ := ten_inverse z v b zsmall imageTen
    have q55fixed : (rows.getD (base+55) []).take 4=[7,6,3,5] := by
      simpa only [z3,v5] using q55
    have q56fixed : (rows.getD (base+56) []).take 4=[14,12,6,10] := by
      simpa only [w10] using p.q56four
    have cut55three : highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 3=0 := by
      have rec := actual_cut width rows hc (base+55) (phase_lt base 55 hb (by decide))
        3 hw4 [7,6,3,5] q55fixed b bcut
      simpa only [b0] using rec
    exact ⟨w,x,d,e,a,b,{
      original := p
      earlier := earlier
      bcut := bcut
      bzero := b0
      wten := w10
      q55 := q55fixed
      q56 := q56fixed
      cut55three := cut55three }⟩

theorem caps_phase56_six_fourth_ten
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6]) :
    (rows.getD (base+56) []).getD 3 0=10 := by
  obtain ⟨w,x,d,e,a,b,p⟩ := caps_phase56_six_incoming_profile width rows hc base hb h56
  exact p.original.wval.symm.trans p.wten

theorem caps_phase56_six_source55
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6]) :
    (rows.getD (base+55) []).take 4=[7,6,3,5] ∧
    highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 3=0 ∧
    highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 4=0 := by
  obtain ⟨w,x,d,e,a,b,p⟩ := caps_phase56_six_incoming_profile width rows hc base hb h56
  exact ⟨p.q55,p.cut55three,p.bcut.symm.trans p.bzero⟩

#print axioms caps_phase55_three_zero_excluded
#print axioms caps_phase56_six_incoming_profile
#print axioms caps_phase56_six_fourth_ten
#print axioms caps_phase56_six_source55
end W20ScalarT240.Terminal56SixIncoming
