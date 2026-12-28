import P196.W20ScalarT240.Terminal49LowSixActual
import P196.W20ScalarT240.Terminal49LowSixLater53Algebra

namespace W20ScalarT240.Terminal49LowSixLater53
open ExceptionalPrefix Terminal76Boundary ActualPrefixForward ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem phase_lt (base s : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s≤57) : base+s<240 := by
  omega

private theorem next_index (base s : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s≤56) :
    (base+s+1)%240=base+(s+1) := by
  omega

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

/-- Extend the existing prefix projection only in its time bound. The scalar
inlet and omitted suffix remain at the original time base+s. -/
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

private theorem take_getD (q : List Nat) (n i : Nat) (hi : i<n) :
    (q.take n).getD i 0=q.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte]

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value := congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [take_getD q n i hi] using value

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

structure ActualProfile (rows : List (List Nat)) (base : Nat)
    (k : Fin 2) (x : Fin 19) (a b c d : Fin 2) : Prop where
  prior : ∃ z : Fin 19, ∃ A B C D : Fin 2,
    Terminal49LowSix.ActualProfile rows base z A B C D
  third53 : (rows.getD (base+53) []).getD 2 0=10+k.val
  xval : x.val=(rows.getD (base+53) []).getD 3 0
  acut : a.val=highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 4
  bcut : b.val=highCarryAt (rows.getD (base+54) []) (scalarCarry (base+54)) 4
  ccut : c.val=highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 4
  dcut : d.val=highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 4
  q53 : (rows.getD (base+53) []).take 4=[12,14,10+k.val,x.val]
  q54 : (rows.getD (base+54) []).take 4=row54 k x a
  q55 : (rows.getD (base+55) []).take 4=row55 k x a b
  q56 : (rows.getD (base+56) []).take 4=row56 k x a b c
  q57 : (rows.getD (base+57) []).take 3=row57 k x a b c d
  cut53_link : highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 3=
    (x.val+a.val)/10
  cut54_link : highCarryAt (rows.getD (base+54) []) (scalarCarry (base+54)) 3=
    ((row54 k x a).getD 3 0+b.val)/10
  cut55_link : highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 3=
    ((row55 k x a b).getD 3 0+c.val)/10
  cut56_link : highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 3=
    ((row56 k x a b c).getD 3 0+d.val)/10
  history : OuterThird53Ports.CarryHistory (10+k.val)
    (highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 3)
    (highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 3)
    (highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 3)
  selected : Result k.val x.val ((rows.getD (base+57) []).take 3)

theorem caps_phase49_low_six_later53_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hpair : (rows.getD (base+49) []).take 2=[10,6]) :
    ∃ k : Fin 2, ∃ x : Fin 19, ∃ a b c d : Fin 2,
      ActualProfile rows base k x a b c d := by
  have hw : 4≤width := Nat.le_trans (by decide : 4≤5) (caps_width_five width rows hc)
  obtain ⟨z,A,B,C,D,prior⟩ := Terminal49LowSix.caps_phase49_low_six_profile
    width rows hc base hb hpair
  obtain ⟨k,third53⟩ : ∃ k : Fin 2,
      (rows.getD (base+53) []).getD 2 0=10+k.val := by
    rcases prior.selection53 with ⟨h,_⟩ | ⟨h,_⟩
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
  have ports := edge_ports width (base+53) _ _
    (actual_edge width rows hc _ (phase_lt base 53 hb (by decide)))
  have q53three : (rows.getD (base+53) []).take 3=[12,14,10+k.val] := by
    rw [take_succ_getD _ 2
      (by rw [ports.1]; exact Nat.lt_of_lt_of_le (by decide) hw),prior.pair53,third53]
    rfl
  let x0 := (rows.getD (base+53) []).getD 3 0
  have q53raw : (rows.getD (base+53) []).take 4=[12,14,10+k.val,x0] := by
    rw [take_succ_getD _ 3
      (by rw [ports.1]; exact Nat.lt_of_lt_of_le (by decide) hw),q53three]
    rfl
  have xb : x0≤18 := ports.2.2.1 x0
    (List.mem_of_mem_take (by rw [q53raw]; simp))
  let x : Fin 19 := ⟨x0,Nat.lt_succ_of_le xb⟩
  have q53 : (rows.getD (base+53) []).take 4=[12,14,10+k.val,x.val] := q53raw
  have inputSelection : Terminal49LowSix.Selection (10+k.val) x.val := by
    simpa only [third53] using prior.selection53
  obtain ⟨a,acut,e53⟩ := actual_forward width rows hc base hb
    53 (by decide) 4 (by decide) hw 4 (by decide)
  have q54 : (rows.getD (base+54) []).take 4=row54 k x a := by
    simpa only [q53,row54] using e53
  obtain ⟨b,bcut,e54⟩ := actual_forward width rows hc base hb
    54 (by decide) 4 (by decide) hw 4 (by decide)
  have q55 : (rows.getD (base+55) []).take 4=row55 k x a b := by
    simpa only [q54,row55] using e54
  obtain ⟨c,ccut,e55⟩ := actual_forward width rows hc base hb
    55 (by decide) 4 (by decide) hw 4 (by decide)
  have q56 : (rows.getD (base+56) []).take 4=row56 k x a b c := by
    simpa only [q55,row56] using e55
  obtain ⟨d,dcut,e56⟩ := actual_forward width rows hc base hb
    56 (by decide) 4 (by decide) hw 3 (by decide)
  have q57 : (rows.getD (base+57) []).take 3=row57 k x a b c d := by
    simpa only [q56,row57] using e56
  have cut53 := actual_cut3 width rows hc _ (phase_lt base 53 hb (by decide))
    hw [12,14,10+k.val,x.val] q53 a acut
  have cut54 := actual_cut3 width rows hc _ (phase_lt base 54 hb (by decide))
    hw (row54 k x a) q54 b bcut
  have cut55 := actual_cut3 width rows hc _ (phase_lt base 55 hb (by decide))
    hw (row55 k x a b) q55 c ccut
  have cut56 := actual_cut3 width rows hc _ (phase_lt base 56 hb (by decide))
    hw (row56 k x a b c) q56 d dcut
  obtain ⟨lap,hlap⟩ := base_index base hb
  have time53 := time_index base lap hlap 53
  have time55 := time_index base lap hlap 55
  have time56 := time_index base lap hlap 56
  have history : OuterThird53Ports.CarryHistory (10+k.val)
      (highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 3)
      (highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 3)
      (highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 3) := by
    have old := OuterThird53Ports.caps_high_port_history width rows
      (Nat.le_trans (by decide) hw) hc lap
    simpa only [time53,time55,time56,third53,JointChargeSupport.highCarry,highCarryAt] using old
  have computedHistory : OuterThird53Ports.CarryHistory (10+k.val)
      ((x.val+a.val)/10)
      (((row55 k x a b).getD 3 0+c.val)/10)
      (((row56 k x a b c).getD 3 0+d.val)/10) := by
    simpa only [cut53,cut55,cut56] using history
  have selected := certificate k x a b c d inputSelection computedHistory
  exact ⟨k,x,a,b,c,d,{
    prior := ⟨z,A,B,C,D,prior⟩
    third53 := third53
    xval := rfl
    acut := acut
    bcut := bcut
    ccut := ccut
    dcut := dcut
    q53 := q53
    q54 := q54
    q55 := q55
    q56 := q56
    q57 := q57
    cut53_link := cut53
    cut54_link := cut54
    cut55_link := cut55
    cut56_link := cut56
    history := history
    selected := by rw [q57]; exact selected
  }⟩

theorem caps_phase49_low_pair_later57
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hpair : (rows.getD (base+49) []).take 2=[10,6]) :
    ((rows.getD (base+53) []).getD 2 0=10 ∧
      (rows.getD (base+57) []).take 2=[8,9] ∧
      (rows.getD (base+57) []).getD 2 0∈[11,12,13,14,15]) ∨
    ((rows.getD (base+53) []).getD 2 0=11 ∧
      (rows.getD (base+53) []).getD 3 0∈[7,8,9] ∧
      (rows.getD (base+57) []).take 2=[8,2] ∧
      (rows.getD (base+57) []).getD 2 0∈[9,10,11,12,13,14,15,16,17]) := by
  obtain ⟨k,x,a,b,c,d,p⟩ := caps_phase49_low_six_later53_profile width rows hc base hb hpair
  have result : Result k.val x.val (rows.getD (base+57) []) := by
    simpa only [Result,List.take_take,take_getD _ 3 2 (by decide)] using p.selected
  rcases result with ⟨hk,hpair57,hrange⟩ | ⟨hk,hx,hpair57,hrange⟩
  · exact Or.inl ⟨by rw [p.third53,hk]; rfl,hpair57,hrange⟩
  · exact Or.inr ⟨by rw [p.third53,hk]; rfl,
      by simpa only [p.xval] using hx,hpair57,hrange⟩

#print axioms caps_phase49_low_six_later53_profile
#print axioms caps_phase49_low_pair_later57
end W20ScalarT240.Terminal49LowSixLater53
