import P196.W20ScalarT240.ShiftedColumnDeadEnds
import P196.W20ScalarT240.Terminal17ElevenNinePortsAlgebra
import P196.W20ScalarT240.Terminal17ElevenReturnClosed

namespace W20ScalarT240.Terminal17ElevenNinePorts
open ExceptionalPrefix Terminal76Boundary ColumnNormalization ActualPrefixForward
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem phase_lt (base t : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (ht : t≤23) : base+t<240 := by omega

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have h : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte] using h

private theorem carry_gate (q : List Nat) (input i oldCut newCut value : Nat)
    (hi : i<q.length)
    (hold : highCarryAt q input i=oldCut)
    (hnext : highCarryAt q input (i+1)=newCut)
    (hvalue : q.getD i 0=value) : (value+newCut)/10=oldCut := by
  have h := highCarryAt_eq q input i hi
  rw [hold,hnext,hvalue] at h
  exact h.symm

private theorem phases (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    (base+18)-1=base+17 ∧ (base+17+1)%240=base+18 ∧
    (base+18+1)%240=base+19 ∧
    clock ((base+18)-1)=0 ∧ advance ((base+18)-1)≠1 ∧
    clock (base+18)=1 ∧ advance (base+18)≠1 := by
  rcases hb with rfl | rfl | rfl <;> decide

private theorem low17_one (l : Nat) (hl : l≤1) :
    (norm [10,7,8,11,11,9] l).2=1 := by
  have h : l=0 ∨ l=1 := by omega
  rcases h with rfl | rfl <;> rfl

private theorem low18_zero (l : Nat) (hl : l≤1) :
    (norm [1,15,17,3,3,9] l).2=0 := by
  have h : l=0 ∨ l=1 := by omega
  rcases h with rfl | rfl <;> rfl

private theorem nine_zero (a : Nat) (ha : a≤1) (h : (9+a)/10=0) : a=0 := by
  omega

private theorem remaining_zero (a b : Nat) (h : a+b=1) (ha : a=1) : b=0 := by
  omega

theorem caps_phase17_107811119_zero_cuts_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 6≤width)
    (q17 : (rows.getD (base+17) []).take 6=[10,7,8,11,11,9])
    (cut17 : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 6=0)
    (cut18 : highCarryAt (rows.getD (base+18) []) (scalarCarry (base+18)) 6=0)
    (cut19 : highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 6=0) : False := by
  obtain ⟨prev,next17,next18,clockA,advanceA,clockB,advanceB⟩ := phases base hb
  have edgeA0 := actual_edge width rows hc (base+17) (phase_lt base 17 hb (by decide))
  have edgeA : edgeB width ((base+18)-1) (rows.getD (base+17) [])
      (rows.getD (base+18) [])=true := by
    simpa only [prev,next17] using edgeA0
  have edgeB0 := actual_edge width rows hc (base+18) (phase_lt base 18 hb (by decide))
  have edgeB' : edgeB width (base+18) (rows.getD (base+18) [])
      (rows.getD (base+19) [])=true := by
    simpa only [next18] using edgeB0
  obtain ⟨a,araw,e17⟩ := caps_forward_prefix width rows hc base hb
    17 (by decide) 6 (by decide) hw 6 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 6 := araw
  have a0 : a.val=0 := acut.trans cut17
  change (rows.getD (base+18) []).take 6=
    (step 17 ((rows.getD (base+17) []).take 6) a.val).take 6 at e17
  rw [q17,a0] at e17
  have q18 : (rows.getD (base+18) []).take 6=[1,15,17,3,3,9] := e17
  have lowA : lowCarryAt (rows.getD (base+17) [])
      (leftLow ((base+18)-1) (cut ((base+18)-1))) 6=1 := by
    change (norm ((rows.getD (base+17) []).take 6)
      (leftLow ((base+18)-1) (cut ((base+18)-1)))).2=1
    rw [q17]
    exact low17_one _ (leftLow_le_one _ _)
  have highA : highCarryAt (rows.getD (base+17) []) (scalarCarry ((base+18)-1)) 6=0 := by
    simpa only [prev] using cut17
  have lowB : lowCarryAt (rows.getD (base+18) [])
      (leftLow (base+18) (cut (base+18))) 6=0 := by
    change (norm ((rows.getD (base+18) []).take 6)
      (leftLow (base+18) (cut (base+18)))).2=0
    rw [q18]
    exact low18_zero _ (leftLow_le_one _ _)
  have ports18 := edge_ports width (base+18) _ _ edgeB'
  have value18 : (rows.getD (base+18) []).getD 5 0=9 :=
    take_value _ _ 6 5 (by decide) q18
  have previous : highDigitAt (rows.getD (base+18) []) (scalarCarry (base+18)) 5=9 := by
    rw [highDigitAt_eq _ _ 5 (by rw [ports18.1]; exact Nat.lt_of_lt_of_le (by decide) hw)]
    change ((rows.getD (base+18) []).getD 5 0+
      highCarryAt (rows.getD (base+18) []) (scalarCarry (base+18)) 6)%10=9
    rw [value18,cut18]
  have highC : highCarryAt (rows.getD (base+19) [])
      (scalarCarry ((base+18+1)%240)) 6=0 := by
    simpa only [next18] using cut19
  exact ShiftedColumnDeadEnds.shifted_no_low_dead_end width (base+18)
    (rows.getD (base+17) []) (rows.getD (base+18) []) (rows.getD (base+19) [])
    edgeA edgeB' clockA advanceA clockB advanceB 6 (by decide) hw
    lowA highA lowB cut18 highC previous

structure ActualNineProfile (rows : List (List Nat)) (base : Nat) : Prop where
  cut17 : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 6=0
  cut18 : highCarryAt (rows.getD (base+18) []) (scalarCarry (base+18)) 6=0
  cut19 : highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 6=1
  cut21 : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 5=0
  cut23 : highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 5=0
  q17 : (rows.getD (base+17) []).take 6=[10,7,8,11,11,9]
  q18 : (rows.getD (base+18) []).take 6=[1,15,17,3,3,9]
  q19 : (rows.getD (base+19) []).take 6=[6,7,14,11,6,12]
  q20 : (rows.getD (base+20) []).take 6=[12,15,9,3,14,5]
  q21 : (rows.getD (base+21) []).take 5=[9,5,13,8,10]
  q22 : (rows.getD (base+22) []).take 5=[18,11,6,18,0]
  q23 : (rows.getD (base+23) []).take 5=[16,11,8,15,9]

theorem caps_low11_high13_eleven_sixth_nine_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (hv : (rows.getD (base+17) []).getD 4 0=11)
    (hsixth : (rows.getD (base+17) []).getD 5 0=9) : ActualNineProfile rows base := by
  have hw := Terminal11LowWidthBoundary.caps_low11_width_six width rows hc base hb k11 hentry
  have hw5 : 5≤width := Nat.le_trans (by decide : 5≤6) hw
  have zero17 := Terminal17ElevenSixth.caps_low11_high13_eleven_cut5_zero
    width rows hc base hb k11 hentry h13one hv
  have links := Terminal17ElevenReturn.caps_low11_high13_eleven_return_cuts
    width rows hc base hb k11 hentry h13one hv
  obtain ⟨j,x,a,b,c,d,e,f,p⟩ := Terminal17HighSixth.caps_low11_high13_sixth_profile
    width rows hc base hb k11 hentry h13one
  have j1 : j=1 := Terminal17ElevenSixth.index_eleven j (p.jval.trans hv)
  subst j
  have x9 : x=(9 : Fin 19) := Fin.ext (p.xval.trans hsixth)
  subst x
  have agate : (9+a.val)/10=0 := p.inner17.symm.trans zero17
  have a0 : a=(0 : Fin 2) := Fin.ext (nine_zero a.val (Nat.le_of_lt_succ a.isLt) agate)
  subst a
  have one19 : highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 5=1 :=
    p.inner19.trans (row19_inner_one b c)
  have one21 : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 4=1 :=
    links.1.trans one19
  have zero23 : highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 4=0 :=
    remaining_zero _ _ links.2.1 one19
  obtain ⟨f2,fraw,e22⟩ := caps_forward_prefix width rows hc base hb
    22 (by decide) 5 (by decide) hw5 5 (by decide)
  have fcut : f2.val=highCarryAt (rows.getD (base+22) []) (scalarCarry (base+22)) 5 := fraw
  have feq : f2=f := Fin.ext (fcut.trans p.fcut.symm)
  subst f2
  change (rows.getD (base+23) []).take 5=
    (step 22 ((rows.getD (base+22) []).take 5) f.val).take 5 at e22
  rw [p.q22] at e22
  have q23 : (rows.getD (base+23) []).take 5=row23 b c d e f := e22
  have ports23 := edge_ports width (base+23) _ _
    (actual_edge width rows hc (base+23) (phase_lt base 23 hb (by decide)))
  let g : Fin 2 := ⟨highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 5,
    Nat.lt_succ_of_le (ports23.2.2.2.2.1 5)⟩
  have gate23 : ((row23 b c d e f).getD 4 0+g.val)/10=0 :=
    carry_gate (rows.getD (base+23) []) (scalarCarry (base+23)) 4 0 g.val _
      (by rw [ports23.1]; exact Nat.lt_of_lt_of_le (by decide) hw5)
      zero23 rfl (take_value _ _ 5 4 (by decide) q23)
  obtain ⟨bzero,choice⟩ := nine_gate b c d e f g (p.inner21.symm.trans one21) gate23
  have b0 : b=(0 : Fin 2) := Fin.ext bzero
  subst b
  have q17 : (rows.getD (base+17) []).take 6=[10,7,8,11,11,9] := p.q17six
  have cut17 : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 6=0 := p.acut.symm
  have cut18 : highCarryAt (rows.getD (base+18) []) (scalarCarry (base+18)) 6=0 := p.bcut.symm
  rcases choice with ⟨c0,_e1⟩ | ⟨c1,e0⟩
  · exact False.elim (caps_phase17_107811119_zero_cuts_excluded width rows hc base hb hw
      q17 cut17 cut18 (p.ccut.symm.trans c0))
  · have ceq : c=(1 : Fin 2) := Fin.ext c1
    have eeq : e=(0 : Fin 2) := Fin.ext e0
    subst c
    subst e
    obtain ⟨r18,r19,r20,r21,r22,r23⟩ := nine_rows d f
    have q23fixed : (rows.getD (base+23) []).take 5=[16,11,8,15,9] := q23.trans r23
    rw [r23] at gate23
    have g0 : g.val=0 := nine_zero g.val (Nat.le_of_lt_succ g.isLt) gate23
    exact {
      cut17 := cut17, cut18 := cut18, cut19 := p.ccut.symm,
      cut21 := p.ecut.symm, cut23 := g0,
      q17 := q17, q18 := p.q18.trans r18, q19 := p.q19.trans r19,
      q20 := p.q20.trans r20, q21 := p.q21.trans r21,
      q22 := p.q22.trans r22, q23 := q23fixed }

theorem caps_low11_high13_eleven_sixth_nine_cut19_one
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (hv : (rows.getD (base+17) []).getD 4 0=11)
    (hsixth : (rows.getD (base+17) []).getD 5 0=9) :
    highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 6=1 := by
  exact (caps_low11_high13_eleven_sixth_nine_profile
    width rows hc base hb k11 hentry h13one hv hsixth).cut19

#print axioms caps_phase17_107811119_zero_cuts_excluded
#print axioms caps_low11_high13_eleven_sixth_nine_profile
#print axioms caps_low11_high13_eleven_sixth_nine_cut19_one
end W20ScalarT240.Terminal17ElevenNinePorts
