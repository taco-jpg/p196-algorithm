import P196.W20ScalarT240.Terminal53TwoFourthAlgebra
import P196.W20ScalarT240.OuterThird53Ports
import P196.W20ScalarT240.OuterSecond57
import P196.W20ScalarT240.ActualPrefixForward
import P196.W20ScalarT240.ColumnNormalization

namespace W20ScalarT240.Terminal53TwoFourth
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

private theorem history_two (u v w : Nat)
    (h : OuterThird53Ports.CarryHistory 2 u v w) : v=1 := by
  simpa [OuterThird53Ports.CarryHistory] using h

/-- The complete accepted depth2 trace remains available alongside the
separate depth4 witnesses introduced below. -/
def SecondTrace (rows : List (List Nat)) (base : Nat) : Prop :=
  highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 2=0 ∧
  (((rows.getD (base+53) []).getD 1 0=10 ∧
    highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 2=0) ∨
   ((rows.getD (base+53) []).getD 1 0=14 ∧
    highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 2=1)) ∧
  (rows.getD (base+55) []).take 2=[7,6] ∧
  (rows.getD (base+56) []).take 2=[14,12]

structure ActualProfile (rows : List (List Nat)) (base : Nat)
    (x : Fin 19) (a b c d : Fin 2) : Prop where
  xval : x.val=(rows.getD (base+53) []).getD 3 0
  acut : a.val=highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 4
  bcut : b.val=highCarryAt (rows.getD (base+54) []) (scalarCarry (base+54)) 4
  ccut : c.val=highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 4
  dcut : d.val=highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 4
  q53 : (rows.getD (base+53) []).take 4=[12,10,2,x.val]
  q54 : (rows.getD (base+54) []).take 4=row54 x a
  q55 : (rows.getD (base+55) []).take 4=row55 x a b
  q56 : (rows.getD (base+56) []).take 4=row56 x a b c
  q57 : (rows.getD (base+57) []).take 3=row57 x a b c d
  history : OuterThird53Ports.CarryHistory 2
    (highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 3)
    (highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 3)
    (highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 3)
  trace53 : SecondTrace rows base
  cut55 : highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 3=1
  gate55 : ((row55 x a b).getD 3 0+c.val)/10=1
  second57 : (rows.getD (base+57) []).getD 1 0∈[2,7,9]
  selected : x.val∉[0,1,5,10]

theorem caps_phase53_two_fourth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 4≤width)
    (hentry : (rows.getD (base+53) []).take 3=[12,10,2]) :
    ∃ x : Fin 19, ∃ a b c d : Fin 2, ActualProfile rows base x a b c d := by
  have hw3 : 3≤width := Nat.le_trans (by decide) hw
  have hw2 : 2≤width := Nat.le_trans (by decide) hw
  obtain ⟨lap,hlap⟩ := base_index base hb
  have time53 := time_index base lap hlap 53
  have time55 := time_index base lap hlap 55
  have time56 := time_index base lap hlap 56
  have time57 := time_index base lap hlap 57
  have third53 : (rows.getD (base+53) []).getD 2 0=2 :=
    take_value _ _ 3 2 (by decide) hentry
  have history : OuterThird53Ports.CarryHistory 2
      (highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 3)
      (highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 3)
      (highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 3) := by
    have old := OuterThird53Ports.caps_high_port_history width rows hw3 hc lap
    simpa only [time53,time55,time56,third53,JointChargeSupport.highCarry,highCarryAt] using old
  have cut55 := history_two _ _ _ history
  have trace53 : SecondTrace rows base := by
    have old := OuterSecond53.caps_second_trace width rows hw2 hc lap
    simpa only [SecondTrace,time53,time55,time56,highCarryAt] using old
  have second57 : (rows.getD (base+57) []).getD 1 0∈[2,7,9] := by
    have old := OuterSecond57.caps_outer_second57 width rows hw2 hc lap
    dsimp only at old
    simpa only [time57,List.mem_cons,List.not_mem_nil,or_false] using old

  have ports53 := edge_ports width (base+53) _ _
    (actual_edge width rows hc (base+53) (phase_lt base 53 hb (by decide)))
  have ports55 := edge_ports width (base+55) _ _
    (actual_edge width rows hc (base+55) (phase_lt base 55 hb (by decide)))
  let value := (rows.getD (base+53) []).getD 3 0
  have q53raw : (rows.getD (base+53) []).take 4=[12,10,2,value] := by
    calc
      _ = (rows.getD (base+53) []).take 3 ++ [value] :=
        take_succ_getD _ 3 (by rw [ports53.1]; exact Nat.lt_of_lt_of_le (by decide) hw)
      _ = [12,10,2,value] :=
        congrArg (fun q : List Nat => q ++ [value]) hentry
  have bound : value≤18 := ports53.2.2.1 value
    (List.mem_of_mem_take (by rw [q53raw]; simp))
  let x : Fin 19 := ⟨value,Nat.lt_succ_of_le bound⟩
  have q53 : (rows.getD (base+53) []).take 4=[12,10,2,x.val] := q53raw

  obtain ⟨a,acut,e53⟩ := actual_forward width rows hc base hb
    53 (by decide) 4 (by decide) hw 4 (by decide)
  have q54 : (rows.getD (base+54) []).take 4=row54 x a := by
    change (rows.getD (base+54) []).take 4=
      (step 53 ((rows.getD (base+53) []).take 4) a.val).take 4 at e53
    rw [q53] at e53
    exact e53
  obtain ⟨b,bcut,e54⟩ := actual_forward width rows hc base hb
    54 (by decide) 4 (by decide) hw 4 (by decide)
  have q55 : (rows.getD (base+55) []).take 4=row55 x a b := by
    change (rows.getD (base+55) []).take 4=
      (step 54 ((rows.getD (base+54) []).take 4) b.val).take 4 at e54
    rw [q54] at e54
    exact e54
  obtain ⟨c,ccut,e55⟩ := actual_forward width rows hc base hb
    55 (by decide) 4 (by decide) hw 4 (by decide)
  have q56 : (rows.getD (base+56) []).take 4=row56 x a b c := by
    change (rows.getD (base+56) []).take 4=
      (step 55 ((rows.getD (base+55) []).take 4) c.val).take 4 at e55
    rw [q55] at e55
    exact e55
  obtain ⟨d,dcut,e56⟩ := actual_forward width rows hc base hb
    56 (by decide) 4 (by decide) hw 3 (by decide)
  have q57 : (rows.getD (base+57) []).take 3=row57 x a b c d := by
    change (rows.getD (base+57) []).take 3=
      (step 56 ((rows.getD (base+56) []).take 4) d.val).take 3 at e56
    rw [q56] at e56
    exact e56

  have gate55 : ((row55 x a b).getD 3 0+c.val)/10=1 := by
    have link := highCarryAt_eq (rows.getD (base+55) []) (scalarCarry (base+55)) 3
      (by rw [ports55.1]; exact Nat.lt_of_lt_of_le (by decide) hw)
    have value55 := take_value _ _ 4 3 (by decide) q55
    rw [cut55,←ccut,value55] at link
    exact link.symm
  have middle55 : (row55 x a b).take 2=[7,6] := by
    rw [←q55,List.take_take]
    exact trace53.2.2.1
  have middle56 : (row56 x a b c).take 2=[14,12] := by
    rw [←q56,List.take_take]
    exact trace53.2.2.2
  have last57 : (row57 x a b c d).getD 1 0∈[2,7,9] := by
    rw [←q57,take_getD _ 3 1 (by decide)]
    exact second57
  have selected : x.val∉[0,1,5,10] := by
    intro bad
    exact certificate x a b c d bad gate55 middle55 middle56 last57
  exact ⟨x,a,b,c,d,{
    xval := rfl,
    acut := acut, bcut := bcut, ccut := ccut, dcut := dcut,
    q53 := q53, q54 := q54, q55 := q55, q56 := q56, q57 := q57,
    history := history, trace53 := trace53, cut55 := cut55,
    gate55 := gate55, second57 := second57, selected := selected }⟩

theorem caps_phase53_two_fourth_not_mem
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 4≤width)
    (hentry : (rows.getD (base+53) []).take 3=[12,10,2]) :
    (rows.getD (base+53) []).getD 3 0∉[0,1,5,10] := by
  obtain ⟨x,a,b,c,d,p⟩ := caps_phase53_two_fourth_profile width rows hc base hb hw hentry
  simpa only [p.xval] using p.selected

theorem caps_phase53_two_fourth_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 4≤width)
    (hentry : (rows.getD (base+53) []).take 3=[12,10,2])
    (hbad : (rows.getD (base+53) []).getD 3 0∈[0,1,5,10]) : False :=
  caps_phase53_two_fourth_not_mem width rows hc base hb hw hentry hbad

#print axioms caps_phase53_two_fourth_profile
#print axioms caps_phase53_two_fourth_not_mem
#print axioms caps_phase53_two_fourth_excluded
end W20ScalarT240.Terminal53TwoFourth
