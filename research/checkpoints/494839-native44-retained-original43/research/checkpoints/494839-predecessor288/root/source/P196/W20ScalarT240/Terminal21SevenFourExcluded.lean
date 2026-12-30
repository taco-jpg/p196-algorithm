import P196.W20ScalarT240.Terminal17FifteenFutureActual
import P196.W20ScalarT240.Terminal21ThirteenLowFourthReduced

namespace W20ScalarT240.Terminal21SevenFour
open ExceptionalPrefix Terminal76Boundary ActualPrefixForward ColumnNormalization
open Terminal17FifteenFuture
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem phase_lt (base t : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (ht : t≤25) : base+t<240 := by omega

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte] using value

private theorem small_division (x : Nat) (hx : x≤1) :
    (7+x)/10=0 ∧ (4+x)/10=0 := by omega

private theorem seven_zero_profile (b c d : Nat) (q22 q23 q24 q25 : List Nat)
    (p : Terminal21ThirteenLowFourth.Profile 7 0 b c d q22 q23 q24 q25) :
    c=1 ∧ q25=[8,12,14] := by
  rcases p.2.2.2 with p | p | p | p | p
  · rcases p.1 with s | s <;> omega
  · rcases p.1 with s | s <;> omega
  · rcases p with ⟨choices,gone,_q23,_q24,q25eq⟩
    rcases choices with bad | good
    · omega
    · exact ⟨gone,q25eq⟩
  · rcases p.1 with s | s <;> omega
  · rcases p.1 with s | s | s <;> omega

private theorem tail_four_ports (e f g h : Nat)
    (p : TailSelected 1 4 e f g h) : e=0 ∧ g=0 ∧ h=1 := by
  rcases p with wrong | middle | wrong
  · have bad : (1 : Nat)=0 := wrong.1
    omega
  · rcases middle.2 with low | high
    · rcases low.2 with s | s | s | s <;> omega
    · rcases high.2.2 with four | eight
      · exact ⟨four.2,high.1,high.2.1⟩
      · omega
  · have bad : (1 : Nat)=2 := wrong.1
    omega

/-- The generic actual phase21 seven/four branch enters the existing phase24
moving trap. The accepted tail certificate is reused without a new table. -/
theorem caps_phase21_951374_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 5≤width)
    (q21 : (rows.getD (base+21) []).take 5=[9,5,13,7,4]) : False := by
  have hw4 : 4≤width := Nat.le_trans (by decide : 4≤5) hw
  have ports21 := edge_ports width (base+21) _ _
    (actual_edge width rows hc _ (phase_lt base 21 hb (by decide)))
  have value3 : (rows.getD (base+21) []).getD 3 0=7 :=
    take_value _ _ 5 3 (by decide) q21
  have value4 : (rows.getD (base+21) []).getD 4 0=4 :=
    take_value _ _ 5 4 (by decide) q21
  have rec3 : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 3=
      ((rows.getD (base+21) []).getD 3 0+
        highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 4)/10 :=
    highCarryAt_eq _ _ 3
      (by rw [ports21.1]; exact Nat.lt_of_lt_of_le (by decide : 3<5) hw)
  rw [value3] at rec3
  have cut3 : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 3=0 :=
    rec3.trans (small_division _ (ports21.2.2.2.2.1 4)).1
  have rec4 : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 4=
      ((rows.getD (base+21) []).getD 4 0+
        highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 5)/10 :=
    highCarryAt_eq _ _ 4
      (by rw [ports21.1]; exact Nat.lt_of_lt_of_le (by decide : 4<5) hw)
  rw [value4] at rec4
  have cut4 : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 4=0 :=
    rec4.trans (small_division _ (ports21.2.2.2.2.1 5)).2
  have q21three : (rows.getD (base+21) []).take 3=[9,5,13] := by
    have crop := congrArg (List.take 3) q21
    simpa only [List.take_take] using crop
  have prior := Terminal21ThirteenLowFourth.caps_phase21_thirteen_low_fourth_profile
    width rows hc base hb hw4 q21three cut3
  have fixed := prior.1
  rw [value3,cut4] at fixed
  obtain ⟨cut23,q25three⟩ := seven_zero_profile _ _ _ _ _ _ _ fixed
  have future := Terminal25OtherFourth.caps_phase25_fourteen_profile
    width rows hc base hb hw4 q25three
  obtain ⟨e,ee,f21⟩ := caps_forward_prefix width rows hc base hb
    21 (by decide) 5 (by decide) hw 5 (by decide)
  have ecut : e.val=highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 5 := ee
  have q22 : (rows.getD (base+22) []).take 5=tail22 1 4 e := by
    change (rows.getD (base+22) []).take 5=
      (step 21 ((rows.getD (base+21) []).take 5) e.val).take 5 at f21
    simpa only [q21,tail22] using f21
  obtain ⟨f,ff,f22⟩ := caps_forward_prefix width rows hc base hb
    22 (by decide) 5 (by decide) hw 5 (by decide)
  have fcut : f.val=highCarryAt (rows.getD (base+22) []) (scalarCarry (base+22)) 5 := ff
  have q23 : (rows.getD (base+23) []).take 5=tail23 1 4 e f := by
    change (rows.getD (base+23) []).take 5=
      (step 22 ((rows.getD (base+22) []).take 5) f.val).take 5 at f22
    simpa only [q22,tail23] using f22
  obtain ⟨g,gg,f23⟩ := caps_forward_prefix width rows hc base hb
    23 (by decide) 5 (by decide) hw 5 (by decide)
  have gcut : g.val=highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 5 := gg
  have q24 : (rows.getD (base+24) []).take 5=tail24 1 4 e f g := by
    change (rows.getD (base+24) []).take 5=
      (step 23 ((rows.getD (base+23) []).take 5) g.val).take 5 at f23
    simpa only [q23,tail24] using f23
  obtain ⟨h,hh,f24⟩ := caps_forward_prefix width rows hc base hb
    24 (by decide) 5 (by decide) hw 4 (by decide)
  have hcut : h.val=highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 5 := hh
  have q25 : (rows.getD (base+25) []).take 4=tail25 1 4 e f g h := by
    change (rows.getD (base+25) []).take 4=
      (step 24 ((rows.getD (base+24) []).take 5) h.val).take 4 at f24
    simpa only [q24,tail25] using f24
  have gate21 : (4+e.val)/10=0 := (small_division e.val (Nat.le_of_lt_succ e.isLt)).2
  have ports23 := edge_ports width (base+23) _ _
    (actual_edge width rows hc _ (phase_lt base 23 hb (by decide)))
  have v23 : (rows.getD (base+23) []).getD 4 0=(tail23 1 4 e f).getD 4 0 :=
    take_value _ _ 5 4 (by decide) q23
  have rec23 : highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 4=
      ((rows.getD (base+23) []).getD 4 0+
        highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 5)/10 :=
    highCarryAt_eq _ _ 4
      (by rw [ports23.1]; exact Nat.lt_of_lt_of_le (by decide : 4<5) hw)
  rw [v23,←gcut,cut23] at rec23
  have gate23 : ((tail23 1 4 e f).getD 4 0+g.val)/10=1 := rec23.symm
  have futureTyped := future
  unfold Terminal25OtherFourth.ActualProfile at futureTyped
  have values := fourteen_fourth_values (1 : Fin 3) rfl
    _ _ _ _ _ _ _ _ _ futureTyped
  have v25 : (rows.getD (base+25) []).getD 3 0=(tail25 1 4 e f g h).getD 3 0 :=
    take_value _ _ 4 3 (by decide) q25
  rw [v25] at values
  have selected := tail_certificate (1 : Fin 3) (4 : Fin 19) e f g h gate21 gate23 values
  obtain ⟨ezero,gzero,hone⟩ := tail_four_ports _ _ _ _ selected
  have ee0 : e=(0 : Fin 2) := Fin.ext ezero
  have gg0 : g=(0 : Fin 2) := Fin.ext gzero
  have hh1 : h=(1 : Fin 2) := Fin.ext hone
  have exactRows := middle_large_rows f
  have q24literal : (rows.getD (base+24) []).take 5=[14,3,18,5,9] :=
    q24.trans (by simpa only [ee0,gg0] using exactRows.1)
  have q25literal : (rows.getD (base+25) []).take 4=[8,12,14,15] :=
    q25.trans (by simpa only [ee0,gg0,hh1] using exactRows.2.1)
  have v25literal : (rows.getD (base+25) []).getD 3 0=15 :=
    take_value _ _ 4 3 (by decide) q25literal
  rw [v25literal] at futureTyped
  have cut25 : highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 4=1 :=
    fourteen_fifteen_cut _ _ _ _ _ _ _ _ futureTyped
  exact caps_phase24_five_nine_excluded width rows hc base hb hw
    q24literal (hcut.symm.trans hone) cut25

#print axioms caps_phase21_951374_excluded
end W20ScalarT240.Terminal21SevenFour
