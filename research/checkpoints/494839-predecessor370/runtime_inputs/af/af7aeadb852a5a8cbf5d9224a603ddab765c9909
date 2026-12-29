import P196.W20ScalarT240.Terminal21SixTailProfile
import P196.W20ScalarT240.Terminal17SixEightElevenTenElevenAlgebra
import P196.W20ScalarT240.Terminal17SixEightElevenFuture

namespace W20ScalarT240.Terminal17SixEightElevenTenEleven
open ExceptionalPrefix Terminal76Boundary ActualPrefixForward ColumnNormalization
open Terminal17FifteenFuture Terminal17FifteenOuter
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem phase_lt (base : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) : base+21<240 := by omega

structure ActualProfile (rows : List (List Nat)) (base : Nat) (i : Fin 2)
    (a b c d : Fin 2) (t : Fin 19) (e f g h : Fin 2) : Prop where
  acut : a.val=highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 6
  bcut : b.val=highCarryAt (rows.getD (base+18) []) (scalarCarry (base+18)) 6
  ccut : c.val=highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 6
  dcut : d.val=highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 6
  q17 : (rows.getD (base+17) []).take 6=[10,7,6,8,11,10+i.val]
  q18 : (rows.getD (base+18) []).take 6=[1,15,12,17,3,1+2*i.val+a.val]
  q19 : (rows.getD (base+19) []).take 6=[6,7,9,11,11,4+2*i.val+a.val]
  q20 : (rows.getD (base+20) []).take 6=[12,15,9,3,3,9+4*i.val+2*a.val+c.val]
  tformula : t.val=(9+4*i.val+2*a.val+c.val)%10+3+
    (9+4*i.val+2*a.val+c.val+d.val)/10
  prior17 : ∃ a0 b0 c0 d0 : Fin 2,
    Terminal17SixEightElevenFuture.ActualProfile rows base a0 b0 c0 d0
  tail : Terminal21SixTail.ActualProfile rows base t e f g h
  out : ZeroOutput t.val e.val

/-- Both candidate sixth coefficients use the same actual rows17..25.
The prior five-cell profile and the later accepted tail profile stay intact. -/
theorem caps_phase17_six_eight_eleven_ten_eleven_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 6≤width)
    (i : Fin 2)
    (q17 : (rows.getD (base+17) []).take 6=[10,7,6,8,11,10+i.val]) :
    ∃ a b c d : Fin 2, ∃ t : Fin 19, ∃ e f g h : Fin 2,
      ActualProfile rows base i a b c d t e f g h := by
  have hw5 : 5≤width := Nat.le_trans (by decide : 5≤6) hw
  have q17five : (rows.getD (base+17) []).take 5=[10,7,6,8,11] := by
    have crop := congrArg (List.take 5) q17
    simpa only [List.take_take] using crop
  have prior17 := Terminal17SixEightElevenFuture.caps_phase17_six_eight_eleven_profile
    width rows hc base hb hw5 q17five
  obtain ⟨a,aa,f17⟩ := caps_forward_prefix width rows hc base hb
    17 (by decide) 6 (by decide) hw 6 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 6 := aa
  have q18 : (rows.getD (base+18) []).take 6=row18 i a := by
    change (rows.getD (base+18) []).take 6=
      (step 17 ((rows.getD (base+17) []).take 6) a.val).take 6 at f17
    simpa only [q17,row18] using f17
  obtain ⟨b,ba,f18⟩ := caps_forward_prefix width rows hc base hb
    18 (by decide) 6 (by decide) hw 6 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+18) []) (scalarCarry (base+18)) 6 := ba
  have q19 : (rows.getD (base+19) []).take 6=row19 i a b := by
    change (rows.getD (base+19) []).take 6=
      (step 18 ((rows.getD (base+18) []).take 6) b.val).take 6 at f18
    simpa only [q18,row19] using f18
  obtain ⟨c,ca,f19⟩ := caps_forward_prefix width rows hc base hb
    19 (by decide) 6 (by decide) hw 6 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 6 := ca
  have q20 : (rows.getD (base+20) []).take 6=row20 i a b c := by
    change (rows.getD (base+20) []).take 6=
      (step 19 ((rows.getD (base+19) []).take 6) c.val).take 6 at f19
    simpa only [q19,row20] using f19
  obtain ⟨d,da,f20⟩ := caps_forward_prefix width rows hc base hb
    20 (by decide) 6 (by decide) hw 5 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 6 := da
  have q21 : (rows.getD (base+21) []).take 5=row21 i a b c d := by
    change (rows.getD (base+21) []).take 5=
      (step 20 ((rows.getD (base+20) []).take 6) d.val).take 5 at f20
    simpa only [q20,row21] using f20
  have tr := trace i a b c d
  let n := (9+4*i.val+2*a.val+c.val)%10+3+
    (9+4*i.val+2*a.val+c.val+d.val)/10
  have q21literal : (rows.getD (base+21) []).take 5=[9,5,13,6,n] :=
    q21.trans tr.2.2.2
  have ports21 := edge_ports width (base+21) _ _
    (actual_edge width rows hc _ (phase_lt base hb))
  have nb : n≤18 :=
    ports21.2.2.1 n (List.mem_of_mem_take (by rw [q21literal]; simp))
  let t : Fin 19 := ⟨n,Nat.lt_succ_of_le nb⟩
  obtain ⟨e,f,g,h,tail⟩ := Terminal21SixTail.caps_phase21_six_tail_profile
    width rows hc base hb hw5 t q21literal
  have out := zero_selection_output _ _ _ _ _ tail.selected
  exact ⟨a,b,c,d,t,e,f,g,h,{
    acut := acut
    bcut := bcut
    ccut := ccut
    dcut := dcut
    q17 := q17
    q18 := q18.trans tr.1
    q19 := q19.trans tr.2.1
    q20 := q20.trans tr.2.2.1
    tformula := rfl
    prior17 := prior17
    tail := tail
    out := out }⟩

theorem caps_phase17_six_eight_eleven_ten_future
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 6≤width)
    (q17 : (rows.getD (base+17) []).take 6=[10,7,6,8,11,10]) :
    highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 6=0 ∧
    highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 6=1 ∧
    highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 5=0 ∧
    highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 5=1 ∧
    (rows.getD (base+21) []).take 5=[9,5,13,6,4] ∧
    (rows.getD (base+23) []).take 5=[16,11,8,10,12] ∧
    (rows.getD (base+24) []).take 5=[14,3,18,1,6] ∧
    (rows.getD (base+25) []).take 4=[8,12,10,7] := by
  obtain ⟨a,b,c,d,t,e,f,g,h,p⟩ := caps_phase17_six_eight_eleven_ten_eleven_profile
    width rows hc base hb hw 0 q17
  have eq : t.val=(9+2*a.val+c.val)%10+3+(9+2*a.val+c.val+d.val)/10 :=
    p.tformula
  obtain ⟨azero,cone,tv,ezero⟩ := ten_select a.val c.val d.val e.val t.val
    (Nat.le_of_lt_succ a.isLt) (Nat.le_of_lt_succ c.isLt)
    (Nat.le_of_lt_succ d.isLt) eq p.out
  obtain ⟨gone,r23,r24,r25⟩ := ten_tail_rows t e f g h p.tail.selected tv ezero
  exact ⟨p.acut.symm.trans azero,p.ccut.symm.trans cone,
    p.tail.ecut.symm.trans ezero,p.tail.gcut.symm.trans gone,
    by simpa only [tv] using p.tail.q21,
    p.tail.q23.trans r23,p.tail.q24.trans r24,p.tail.q25.trans r25⟩

theorem caps_phase17_six_eight_eleven_eleven_future
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 6≤width)
    (q17 : (rows.getD (base+17) []).take 6=[10,7,6,8,11,11]) :
    (highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 6=0 ∧
      highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 6=0 ∧
      (rows.getD (base+21) []).take 5=[9,5,13,6,7]) ∨
    (highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 6=0 ∧
      highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 6=1 ∧
      (rows.getD (base+21) []).take 5=[9,5,13,6,8]) ∨
    (highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 6=1 ∧
      highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 6=0 ∧
      highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 5=0 ∧
      (rows.getD (base+21) []).take 5=[9,5,13,6,9]) := by
  obtain ⟨a,b,c,d,t,e,f,g,h,p⟩ := caps_phase17_six_eight_eleven_ten_eleven_profile
    width rows hc base hb hw 1 q17
  have eq : t.val=(13+2*a.val+c.val)%10+3+(13+2*a.val+c.val+d.val)/10 :=
    p.tformula
  have alternatives := eleven_select a.val c.val d.val e.val t.val
    (Nat.le_of_lt_succ a.isLt) (Nat.le_of_lt_succ c.isLt)
    (Nat.le_of_lt_succ d.isLt) eq p.out
  rcases alternatives with first | second | third
  · exact Or.inl ⟨p.acut.symm.trans first.1,p.ccut.symm.trans first.2.1,
      by simpa only [first.2.2] using p.tail.q21⟩
  · exact Or.inr (Or.inl ⟨p.acut.symm.trans second.1,p.ccut.symm.trans second.2.1,
      by simpa only [second.2.2] using p.tail.q21⟩)
  · exact Or.inr (Or.inr ⟨p.acut.symm.trans third.1,p.ccut.symm.trans third.2.1,
      p.tail.ecut.symm.trans third.2.2.2,
      by simpa only [third.2.2.1] using p.tail.q21⟩)

#print axioms caps_phase17_six_eight_eleven_ten_eleven_profile
#print axioms caps_phase17_six_eight_eleven_ten_future
#print axioms caps_phase17_six_eight_eleven_eleven_future
end W20ScalarT240.Terminal17SixEightElevenTenEleven
