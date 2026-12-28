import P196.W20ScalarT240.Terminal53SevenReturnAlgebra
import P196.W20ScalarT240.Terminal53CarryDomain
import P196.W20ScalarT240.Terminal57NineCompleteActual
import P196.W20ScalarT240.Terminal57TwoFullClosedActual

namespace W20ScalarT240.Terminal53SevenReturn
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

structure ActualProfile (rows : List (List Nat)) (base : Nat)
    (w : Fin 19) (a b c d : Fin 2) : Prop where
  later57 : ∃ z : Fin 19, ∃ A B C D : Fin 2,
    Terminal57NineComplete.ActualProfile rows base z A B C D
  history : OuterThird53Ports.CarryHistory 7
    (highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 3)
    (highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 3)
    (highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 3)
  wval : w.val=(rows.getD (base+53) []).getD 3 0
  acut : a.val=highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 4
  bcut : b.val=highCarryAt (rows.getD (base+54) []) (scalarCarry (base+54)) 4
  ccut : c.val=highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 4
  dcut : d.val=highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 4
  q53 : (rows.getD (base+53) []).take 4=[12,10,7,w.val]
  q54 : (rows.getD (base+54) []).take 4=row54 w a
  q55 : (rows.getD (base+55) []).take 4=row55 w a b
  q56 : (rows.getD (base+56) []).take 4=row56 w a b c
  q57 : (rows.getD (base+57) []).take 3=row57 w a b c d
  cut53 : highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 3=0
  cut55 : highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 3=1
  gate53 : (w.val+a.val)/10=0
  gate55 : ((row55 w a b).getD 3 0+c.val)/10=1
  selection : Selection w.val a.val c.val ((row56 w a b c).getD 3 0)
    ((row57 w a b c d).getD 2 0)
  nine_cut : (row56 w a b c).getD 3 0=9 → d.val=0
  triple54 : (rows.getD (base+54) []).take 3=[5,1,15]
  triple55 : (rows.getD (base+55) []).take 3=[7,6,7]
  triple56 : (rows.getD (base+56) []).take 3=[14,12,15]
  pair57 : (rows.getD (base+57) []).take 2=[8,9]

/-- Four cut4 inlets and the complete later57 profile are attached to the
same original rows. The two cut3 gates come from the accepted carry history. -/
theorem caps_phase53_seven_return_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+53) []).take 3=[12,10,7]) :
    ∃ w : Fin 19, ∃ a b c d : Fin 2, ActualProfile rows base w a b c d := by
  have hw : 4≤width := Nat.le_trans (by decide : 4≤5) (caps_width_five width rows hc)
  obtain ⟨lap,hlap⟩ := base_index base hb
  have time53 : 53+80*lap.val=base+53 := by omega
  have time55 : 55+80*lap.val=base+55 := by omega
  have time56 : 56+80*lap.val=base+56 := by omega
  have history := OuterThird53Ports.caps_high_port_history width rows
    (Nat.le_trans (by decide : 3≤4) hw) hc lap
  rw [time53,time55,time56] at history
  change OuterThird53Ports.CarryHistory ((rows.getD (base+53) []).getD 2 0)
    (highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 3)
    (highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 3)
    (highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 3) at history
  have third53 : (rows.getD (base+53) []).getD 2 0=7 :=
    take_value _ _ 3 2 (by decide) hentry
  rw [third53] at history
  have cuts : highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 3=0 ∧
      highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 3=1 := by
    simpa [OuterThird53Ports.CarryHistory] using history
  have ports53 := edge_ports width (base+53) _ _
    (actual_edge width rows hc _ (phase_lt base 53 hb (by decide)))
  let w0 := (rows.getD (base+53) []).getD 3 0
  have q53raw : (rows.getD (base+53) []).take 4=[12,10,7,w0] := by
    calc
      _ = (rows.getD (base+53) []).take 3 ++ [w0] :=
        take_succ_getD _ 3 (by
          rw [ports53.1]
          exact Nat.lt_of_lt_of_le (by decide : 3<4) hw)
      _ = [12,10,7,w0] := congrArg (fun q : List Nat => q ++ [w0]) hentry
  have wb : w0≤18 := ports53.2.2.1 w0
    (List.mem_of_mem_take (by rw [q53raw]; simp))
  let w : Fin 19 := ⟨w0,Nat.lt_succ_of_le wb⟩
  have q53 : (rows.getD (base+53) []).take 4=[12,10,7,w.val] := q53raw
  obtain ⟨a,acut,out53⟩ := actual_forward width rows hc base hb
    53 (by decide) 4 (by decide) hw 4 (by decide)
  have q54 : (rows.getD (base+54) []).take 4=row54 w a := by
    change (rows.getD (base+54) []).take 4=
      (step 53 ((rows.getD (base+53) []).take 4) a.val).take 4 at out53
    simpa only [q53,row54] using out53
  obtain ⟨b,bcut,out54⟩ := actual_forward width rows hc base hb
    54 (by decide) 4 (by decide) hw 4 (by decide)
  have q55 : (rows.getD (base+55) []).take 4=row55 w a b := by
    change (rows.getD (base+55) []).take 4=
      (step 54 ((rows.getD (base+54) []).take 4) b.val).take 4 at out54
    simpa only [q54,row55] using out54
  obtain ⟨c,ccut,out55⟩ := actual_forward width rows hc base hb
    55 (by decide) 4 (by decide) hw 4 (by decide)
  have q56 : (rows.getD (base+56) []).take 4=row56 w a b c := by
    change (rows.getD (base+56) []).take 4=
      (step 55 ((rows.getD (base+55) []).take 4) c.val).take 4 at out55
    simpa only [q55,row56] using out55
  obtain ⟨d,dcut,out56⟩ := actual_forward width rows hc base hb
    56 (by decide) 4 (by decide) hw 3 (by decide)
  have q57 : (rows.getD (base+57) []).take 3=row57 w a b c d := by
    change (rows.getD (base+57) []).take 3=
      (step 56 ((rows.getD (base+56) []).take 4) d.val).take 3 at out56
    simpa only [q56,row57] using out56
  have link53 := actual_cut3 width rows hc (base+53)
    (phase_lt base 53 hb (by decide)) hw _ q53 a acut
  have gate53 : (w.val+a.val)/10=0 := link53.symm.trans cuts.1
  have link55 := actual_cut3 width rows hc (base+55)
    (phase_lt base 55 hb (by decide)) hw _ q55 c ccut
  have gate55 : ((row55 w a b).getD 3 0+c.val)/10=1 :=
    link55.symm.trans cuts.2
  have pair57 := Terminal57TwoFullClosed.caps_phase57_nine_pair width rows hc base hb
  obtain ⟨z,A,B,C,D,later⟩ :=
    Terminal57NineComplete.caps_phase57_nine_complete_profile width rows hc base hb pair57
  have third57 : (rows.getD (base+57) []).getD 2 0∈[0,1,2,3,5,7] := by
    rw [←later.third57_eq]
    exact later.third57_values
  have value57 : (rows.getD (base+57) []).getD 2 0=
      (row57 w a b c d).getD 2 0 := take_value _ _ 3 2 (by decide) q57
  have result := certificate w a b c d gate53 gate55
    (by rw [←value57]; exact third57)
  have triple54 : (rows.getD (base+54) []).take 3=[5,1,15] := by
    have crop : (rows.getD (base+54) []).take 3=(row54 w a).take 3 := by
      simpa only [List.take_take] using congrArg (List.take 3) q54
    exact crop.trans result.2.2.1
  have triple55 : (rows.getD (base+55) []).take 3=[7,6,7] := by
    have crop : (rows.getD (base+55) []).take 3=(row55 w a b).take 3 := by
      simpa only [List.take_take] using congrArg (List.take 3) q55
    exact crop.trans result.2.2.2.1
  have triple56 : (rows.getD (base+56) []).take 3=[14,12,15] := by
    have crop : (rows.getD (base+56) []).take 3=(row56 w a b c).take 3 := by
      simpa only [List.take_take] using congrArg (List.take 3) q56
    exact crop.trans result.2.2.2.2.1
  exact ⟨w,a,b,c,d,{
    later57 := ⟨z,A,B,C,D,later⟩
    history := history
    wval := rfl
    acut := acut
    bcut := bcut
    ccut := ccut
    dcut := dcut
    q53 := q53
    q54 := q54
    q55 := q55
    q56 := q56
    q57 := q57
    cut53 := cuts.1
    cut55 := cuts.2
    gate53 := gate53
    gate55 := gate55
    selection := result.1
    nine_cut := result.2.1
    triple54 := triple54
    triple55 := triple55
    triple56 := triple56
    pair57 := pair57 }⟩

theorem caps_phase53_seven_return_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+53) []).take 3=[12,10,7]) :
    (rows.getD (base+53) []).getD 3 0∈[1,2,4,6,8,9] ∧
    (rows.getD (base+56) []).getD 3 0∈[1,9,10] ∧
    ((rows.getD (base+57) []).getD 2 0=5 ∨
      (rows.getD (base+57) []).getD 2 0=7) := by
  obtain ⟨w,a,b,c,d,p⟩ := caps_phase53_seven_return_profile width rows hc base hb hentry
  have values := selected_values _ _ _ _ _ p.selection
  refine ⟨?_,?_,?_⟩
  · rw [←p.wval]
    exact values.1
  · rw [take_value _ _ 4 3 (by decide) p.q56]
    exact values.2.1
  · rw [take_value _ _ 3 2 (by decide) p.q57]
    exact values.2.2

theorem caps_phase53_seven_nine_cut_zero
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+53) []).take 3=[12,10,7])
    (hnine : (rows.getD (base+56) []).getD 3 0=9) :
    highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 4=0 := by
  obtain ⟨w,a,b,c,d,p⟩ := caps_phase53_seven_return_profile width rows hc base hb hentry
  have nine : (row56 w a b c).getD 3 0=9 :=
    (take_value _ _ 4 3 (by decide) p.q56).symm.trans hnine
  exact p.dcut.symm.trans (p.nine_cut nine)

#print axioms caps_phase53_seven_return_profile
#print axioms caps_phase53_seven_return_values
#print axioms caps_phase53_seven_nine_cut_zero
end W20ScalarT240.Terminal53SevenReturn
