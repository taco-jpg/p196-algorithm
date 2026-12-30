import Lean
import P196.W20ScalarT240.Terminal53TwelveSixteenClosedAlgebra
import P196.W20ScalarT240.Terminal53TwelveIncomingActual
import P196.W20ScalarT240.Terminal49HistoryJoinActual
import P196.W20ScalarT240.WidthFive

namespace W20ScalarT240.Terminal53TwelveSixteenClosed
open ExceptionalPrefix ColumnNormalization ActualPrefixForward
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

elab "p196TwelveSixteenHelper0" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal53IncomingBoundsActual
    `W20ScalarT240.Terminal53IncomingBounds.actual_edge)
private abbrev actual_edge := p196TwelveSixteenHelper0

elab "p196TwelveSixteenHelper1" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal53IncomingBoundsActual
    `W20ScalarT240.Terminal53IncomingBounds.phase_lt)
private abbrev phase_lt := p196TwelveSixteenHelper1

elab "p196TwelveSixteenHelper2" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal53IncomingBoundsActual
    `W20ScalarT240.Terminal53IncomingBounds.actual_forward)
private abbrev actual_forward := p196TwelveSixteenHelper2

elab "p196TwelveSixteenHelper3" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal53IncomingBoundsActual
    `W20ScalarT240.Terminal53IncomingBounds.take_value)
private abbrev take_value := p196TwelveSixteenHelper3

elab "p196TwelveSixteenHelper4" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal53IncomingBoundsActual
    `W20ScalarT240.Terminal53IncomingBounds.getD_bound)
private abbrev getD_bound := p196TwelveSixteenHelper4

elab "p196TwelveSixteenHelper5" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal53IncomingBoundsActual
    `W20ScalarT240.Terminal53IncomingBounds.extend_three)
private abbrev extend_three := p196TwelveSixteenHelper5

private theorem extend_actual
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 5≤width)
    (s : Nat) (hs : s≤65) («prefix» : List Nat)
    (entry : (rows.getD (base+s) []).take 3=«prefix») :
    ∃ r n : Fin 19,
      (rows.getD (base+s) []).take 5=«prefix» ++ [r.val,n.val] := by
  have ports := edge_ports width (base+s) _ _
    (actual_edge width rows hc (base+s) (phase_lt base s hb hs))
  let r : Fin 19 := ⟨(rows.getD (base+s) []).getD 3 0,
    Nat.lt_succ_of_le (getD_bound _ 3 ports.2.2.1)⟩
  let n : Fin 19 := ⟨(rows.getD (base+s) []).getD 4 0,
    Nat.lt_succ_of_le (getD_bound _ 4 ports.2.2.1)⟩
  have length5 : 5≤(rows.getD (base+s) []).length := by
    rw [ports.1]
    exact hw
  have image := extend_three (rows.getD (base+s) []) length5
  rw [entry] at image
  exact ⟨r,n,image⟩

private theorem actual_cut3
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 5≤width)
    (k m n : Nat) (e : Fin 2)
    (entry : (rows.getD (base+51) []).take 5=[6,8,k,m,n])
    (ecut : e.val=highCarryAt (rows.getD (base+51) [])
      (scalarCarry (base+51)) 5) :
    highCarryAt (rows.getD (base+51) []) (scalarCarry (base+51)) 3=
      (m+(n+e.val)/10)/10 := by
  have ports := edge_ports width (base+51) _ _
    (actual_edge width rows hc (base+51) (phase_lt base 51 hb (by decide)))
  have i3 : 3<(rows.getD (base+51) []).length := by
    rw [ports.1]
    exact Nat.lt_of_lt_of_le (by decide : 3<5) hw
  have i4 : 4<(rows.getD (base+51) []).length := by
    rw [ports.1]
    exact Nat.lt_of_lt_of_le (by decide : 4<5) hw
  have first := highCarryAt_eq (rows.getD (base+51) [])
    (scalarCarry (base+51)) 3 i3
  have second := highCarryAt_eq (rows.getD (base+51) [])
    (scalarCarry (base+51)) 4 i4
  rw [take_value _ _ 5 4 (by decide) entry,←ecut] at second
  rw [take_value _ _ 5 3 (by decide) entry,second] at first
  exact first

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat) : Prop where
  width5 : 5≤width
  earlier49 : ∃ u v : Fin 2, ∃ x y : Fin 19, ∃ a b c d : Fin 2,
    Terminal49HistoryJoin.JoinedProfile rows base u v x y a b c d
  incoming52 : ∃ s t u v : Fin 19, ∃ d : Fin 2,
    Terminal53TwelveIncoming.ActualProfile rows base s t u v d
  earlier : EarlierCases
    ((rows.getD (base+50) []).take 3)
    ((rows.getD (base+51) []).take 3)
    ((rows.getD (base+52) []).take 3)
    (highCarryAt (rows.getD (base+51) []) (scalarCarry (base+51)) 3)

/-- Full accepted49 history and the current incoming52 history share the
original rows/base. No new inlet or width is supplied by the caller. -/
theorem caps_phase53_twelve_earlier_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+53) []).take 3=[12,14,12]) :
    ActualProfile width rows base := by
  obtain ⟨u,v,x,y,a,b,c,d,prior⟩ :=
    Terminal49HistoryJoin.caps_phase49_joined_profile width rows hc base hb
  have third53 : (rows.getD (base+53) []).getD 2 0=12 :=
    take_value _ _ 3 2 (by decide) entry
  have selected : Terminal49FourthFuture.FourthCover
      u.val v.val x.val y.val a.val 12 := by
    simpa only [third53] using prior.prior.selected
  have v1 := source51_high u.val v.val x.val y.val a.val prior.joined selected
  obtain ⟨a3,b3,c3,d3,h3,early⟩ := prior.prior.early
  have entry2 : (rows.getD (base+53) []).take 2=[12,14] := by
    have cropped := congrArg (List.take 2) entry
    simpa only [List.take_take] using cropped
  have selectedEarlier := earlier_sources u.val v.val x.val
    a3.val b3.val c3.val h3.val _ _ _ _ prior.joined v1 early.reduced entry2
  have actualEarlier : EarlierCases
      ((rows.getD (base+50) []).take 3)
      ((rows.getD (base+51) []).take 3)
      ((rows.getD (base+52) []).take 3)
      (highCarryAt (rows.getD (base+51) []) (scalarCarry (base+51)) 3) := by
    simpa only [early.ccut] using selectedEarlier
  exact {
    width5 := caps_width_five width rows hc
    earlier49 := ⟨u,v,x,y,a,b,c,d,prior⟩
    incoming52 := Terminal53TwelveIncoming.caps_phase53_twelve_incoming_profile
      width rows hc base hb entry
    earlier := actualEarlier }

private theorem row_contradiction
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 5≤width)
    (s t k c : Nat)
    (shape : (s=17 ∧ t=14 ∧ k=13 ∧ c=0) ∨
      (s=17 ∧ t=18 ∧ k=17 ∧ c=1) ∨ (s=8 ∧ t=9 ∧ k=17 ∧ c=1))
    (entry50 : (rows.getD (base+50) []).take 3=[0,s,t])
    (entry51 : (rows.getD (base+51) []).take 3=[6,8,k])
    (cut51 : highCarryAt (rows.getD (base+51) []) (scalarCarry (base+51)) 3=c)
    (four52 : (rows.getD (base+52) []).getD 3 0=6)
    (five52 : (rows.getD (base+52) []).getD 4 0=9) : False := by
  obtain ⟨r,n50,q50⟩ := extend_actual width rows hc base hb hw
    50 (by decide) [0,s,t] entry50
  obtain ⟨m,n51,q51⟩ := extend_actual width rows hc base hb hw
    51 (by decide) [6,8,k] entry51
  change (rows.getD (base+50) []).take 5=[0,s,t,r.val,n50.val] at q50
  change (rows.getD (base+51) []).take 5=[6,8,k,m.val,n51.val] at q51
  obtain ⟨b,bcut,forward50⟩ := actual_forward width rows hc base hb
    50 (by decide) 5 (by decide) hw 5 (by decide)
  obtain ⟨e,ecut,forward51⟩ := actual_forward width rows hc base hb
    51 (by decide) 5 (by decide) hw 5 (by decide)
  have imageAt51 : (rows.getD (base+51) []).take 5=
      image50 s t r.val n50.val b.val := by
    change (rows.getD (base+51) []).take 5=
      (Terminal76Boundary.step 50 ((rows.getD (base+50) []).take 5) b.val).take 5
      at forward50
    rw [q50] at forward50
    exact forward50
  have imageAt52 : (rows.getD (base+52) []).take 5=
      image51 k m.val n51.val e.val := by
    change (rows.getD (base+52) []).take 5=
      (Terminal76Boundary.step 51 ((rows.getD (base+51) []).take 5) e.val).take 5
      at forward51
    rw [q51] at forward51
    exact forward51
  have gate : (m.val+(n51.val+e.val)/10)/10=c := by
    have recurrence := actual_cut3 width rows hc base hb hw k m.val n51.val e q51 ecut
    rw [cut51] at recurrence
    exact recurrence.symm
  have modelFour52 : (image51 k m.val n51.val e.val).getD 3 0=6 :=
    (take_value _ _ 5 3 (by decide) imageAt52).symm.trans four52
  have modelFive52 : (image51 k m.val n51.val e.val).getD 4 0=9 :=
    (take_value _ _ 5 4 (by decide) imageAt52).symm.trans five52
  have modelFour51 : (image50 s t r.val n50.val b.val).getD 3 0=m.val :=
    (take_value _ _ 5 3 (by decide) imageAt51).symm.trans
      (take_value _ _ 5 3 (by decide) q51)
  have modelFive51 : (image50 s t r.val n50.val b.val).getD 4 0=n51.val :=
    (take_value _ _ 5 4 (by decide) imageAt51).symm.trans
      (take_value _ _ 5 4 (by decide) q51)
  have rm : r.val≤18 := Nat.le_of_lt_succ r.isLt
  have nm : n50.val≤18 := Nat.le_of_lt_succ n50.isLt
  have mm : m.val≤18 := Nat.le_of_lt_succ m.isLt
  have nn : n51.val≤18 := Nat.le_of_lt_succ n51.isLt
  have bb : b.val≤1 := Nat.le_of_lt_succ b.isLt
  have ee : e.val≤1 := Nat.le_of_lt_succ e.isLt
  rcases shape with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
  · have m2 := source51_low_fourth m.val n51.val e.val mm nn ee gate modelFour52
    exact source50_fourteen_not_two r.val n50.val b.val rm nm bb
      (modelFour51.trans m2)
  · have ports := source51_high_fifth m.val n51.val e.val mm nn ee
      gate modelFour52 modelFive52
    have upper := source50_high_fifth_upper 17 18 r.val n50.val b.val rm nm bb
      (Or.inl ⟨rfl,rfl⟩) (modelFour51.trans ports.1)
    have fourteen := modelFive51.trans ports.2.1
    omega
  · have ports := source51_high_fifth m.val n51.val e.val mm nn ee
      gate modelFour52 modelFive52
    have upper := source50_high_fifth_upper 8 9 r.val n50.val b.val rm nm bb
      (Or.inr ⟨rfl,rfl⟩) (modelFour51.trans ports.1)
    have fourteen := modelFive51.trans ports.2.1
    omega

/-- Equality16 is excluded by the earlier50/51 delayed digit, with the
complete accepted49 and current incoming52 histories still attached. -/
theorem caps_phase53_twelve_sixteen_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+53) []).take 4=[12,14,12,16]) : False := by
  have entry3 : (rows.getD (base+53) []).take 3=[12,14,12] := by
    have cropped := congrArg (List.take 3) entry
    simpa only [List.take_take] using cropped
  have sixteen : (rows.getD (base+53) []).getD 3 0=16 :=
    take_value _ _ 4 3 (by decide) entry
  have p := caps_phase53_twelve_earlier_profile width rows hc base hb entry3
  obtain ⟨s,t,u,v,d,incoming⟩ := p.incoming52
  have ports := incoming.sixteen_ports sixteen
  rcases p.earlier with ⟨q50,q51,_q52,cut51⟩ |
      ⟨q50,q51,_q52,cut51⟩ | ⟨q50,q51,_q52,cut51⟩
  · exact row_contradiction width rows hc base hb p.width5 17 14 13 0
      (Or.inl ⟨rfl,rfl,rfl,rfl⟩) q50 q51 cut51 ports.1 ports.2.1
  · exact row_contradiction width rows hc base hb p.width5 17 18 17 1
      (Or.inr (Or.inl ⟨rfl,rfl,rfl,rfl⟩)) q50 q51 cut51 ports.1 ports.2.1
  · exact row_contradiction width rows hc base hb p.width5 8 9 17 1
      (Or.inr (Or.inr ⟨rfl,rfl,rfl,rfl⟩)) q50 q51 cut51 ports.1 ports.2.1

#print axioms caps_phase53_twelve_earlier_profile
#print axioms caps_phase53_twelve_sixteen_excluded
end W20ScalarT240.Terminal53TwelveSixteenClosed
