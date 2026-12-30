import P196.W20ScalarT240.Terminal17SixEightSelected
import P196.W20ScalarT240.Terminal25TenFullActual

namespace W20ScalarT240.Terminal21EightFourteen
open ExceptionalPrefix Terminal76Boundary ActualPrefixForward ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row22 (i : Fin 3) (a : Fin 2) : List Nat :=
  (step 21 [9,5,13,8,13+i.val] a.val).take 5
def row23 (i : Fin 3) (a b : Fin 2) : List Nat :=
  (step 22 (row22 i a) b.val).take 5
def row24 (i : Fin 3) (a b c : Fin 2) : List Nat :=
  (step 23 (row23 i a b) c.val).take 5
def row25 (i : Fin 3) (a b c d : Fin 2) : List Nat :=
  (step 24 (row24 i a b c) d.val).take 4

def Gate (i : Fin 3) (a b c d : Fin 2) : Prop :=
  (13+i.val+a.val)/10=1 →
  ((row23 i a b).getD 4 0+c.val)/10=0 →
  ((row25 i a b c d).getD 3 0=1 ∨
   (row25 i a b c d).getD 3 0=3 ∨
   (row25 i a b c d).getD 3 0=5 ∨
   (row25 i a b c d).getD 3 0=7 ∨
   (row25 i a b c d).getD 3 0=8) →
  i.val=1 ∧ a.val=1 ∧ b.val=1 ∧ c.val=0 ∧ d.val=1 ∧
  row22 i a=[18,11,6,18,9] ∧
  row23 i a b=[16,11,8,15,9] ∧
  row24 i a b c=[14,3,18,10,9] ∧
  row25 i a b c d=[8,12,10,1]

set_option synthInstance.maxSize 4096 in
private instance (i : Fin 3) (a b c d : Fin 2) : Decidable (Gate i a b c d) := by
  unfold Gate
  infer_instance

theorem certificate : ∀ i : Fin 3, ∀ a b c d : Fin 2, Gate i a b c d := by
  decide +kernel

private theorem phase_lt (base t : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (ht : t≤25) : base+t<240 := by omega

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem take_getD (q : List Nat) (n i : Nat) (hi : i<n) :
    (q.take n).getD i 0=q.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte]

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hq : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hq
  simpa only [take_getD q n i hi] using value

private theorem bit_zero (a : Nat) (ha : a≤1) (hne : a≠1) : a=0 := by omega

private theorem reduced_eight_cuts (a b c d : Nat) (q22 q23 q24 q25 : List Nat)
    (p : Terminal21ThirteenLowFourth.ReducedProfile 8 a b c d q22 q23 q24 q25) :
    a=1 ∧ c=0 ∧ q25=[8,12,10] := by
  rcases p.2.2.2 with p | p | p
  · rcases p.1 with s | s <;> omega
  · rcases p.1 with s | s <;> omega
  · rcases p with ⟨choices,c0,_q23,_q24,q25eq⟩
    rcases choices with s | s | ⟨_v,a1,_q22⟩
    · omega
    · omega
    · exact ⟨a1,c0,q25eq⟩

private theorem ten_fourth_values (x a c h : Nat) (q26 q27 q28 q29 : List Nat)
    (p : Terminal25TenFull.Profile x a c h q26 q27 q28 q29) :
    x=1 ∨ x=3 ∨ x=5 ∨ x=7 ∨ x=8 := by
  rcases p.2 with p | p | p | p | p | p <;> omega

private theorem quotient_at_four (q p : List Nat) (s c r : Nat)
    (hn : 4<q.length) (hq : q.take 5=p)
    (cut5 : highCarryAt q s 5=c) (cut4 : highCarryAt q s 4=r) :
    (p.getD 4 0+c)/10=r := by
  have value := take_value q p 5 4 (by decide) hq
  have recurrence : highCarryAt q s 4=(q.getD 4 0+highCarryAt q s 5)/10 :=
    highCarryAt_eq q s 4 hn
  rw [value,cut5,cut4] at recurrence
  exact recurrence.symm

def ActualProfile (rows : List (List Nat)) (base : Nat) : Prop :=
  Terminal21ThirteenLowFourth.ActualProfile rows base ∧
  Terminal25TenFull.ActualProfile rows base ∧
  highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 5=1 ∧
  highCarryAt (rows.getD (base+22) []) (scalarCarry (base+22)) 5=1 ∧
  highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 5=0 ∧
  highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 5=1 ∧
  (rows.getD (base+21) []).take 5=[9,5,13,8,14] ∧
  (rows.getD (base+22) []).take 5=[18,11,6,18,9] ∧
  (rows.getD (base+23) []).take 5=[16,11,8,15,9] ∧
  (rows.getD (base+24) []).take 5=[14,3,18,10,9] ∧
  (rows.getD (base+25) []).take 4=[8,12,10,1]

theorem caps_phase21_eight_thirteen_fifteen_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 5≤width)
    (n : Nat) (hn : n=13 ∨ n=14 ∨ n=15)
    (q21five : (rows.getD (base+21) []).take 5=[9,5,13,8,n]) :
    n=14 ∧ ActualProfile rows base := by
  obtain ⟨i,ni⟩ : ∃ i : Fin 3, n=13+i.val := by
    rcases hn with rfl | rfl | rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
  have triple : (rows.getD (base+21) []).take 3=[9,5,13] := by
    have cropped : ((rows.getD (base+21) []).take 5).take 3=[9,5,13] :=
      congrArg (List.take 3) q21five
    simpa only [List.take_take] using cropped
  have ports21 := edge_ports width (base+21) _ _
    (actual_edge width rows hc (base+21) (phase_lt base 21 hb (by decide)))
  have cut21three : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 3=0 :=
    bit_zero _ (ports21.2.2.2.2.1 3)
      (fun h => Terminal21ThirteenHigh.caps_phase21_thirteen_high_excluded
        width rows hc base hb (Nat.le_trans (by decide) hw) triple h)
  have prior := Terminal21ThirteenLowFourth.caps_phase21_thirteen_low_fourth_profile
    width rows hc base hb (Nat.le_trans (by decide) hw) triple cut21three
  have values := Terminal25TwoValues.caps_phase25_two_values width rows hc base hb
  have reduced : Terminal21ThirteenLowFourth.ActualReducedRows rows base :=
    Terminal21ThirteenLowFourth.profile_reduce _ _ _ _ _ _ _ _ _ prior.1
      (by simpa only [take_getD _ 3 2 (by decide)] using values)
  have value21four : (rows.getD (base+21) []).getD 3 0=8 :=
    take_value _ [9,5,13,8,n] 5 3 (by decide) q21five
  unfold Terminal21ThirteenLowFourth.ActualReducedRows at reduced
  rw [value21four] at reduced
  have cuts := reduced_eight_cuts _ _ _ _ _ _ _ _ reduced
  have third25 : (rows.getD (base+25) []).getD 2 0=10 :=
    take_value _ [8,12,10] 3 2 (by decide) cuts.2.2
  have later := Terminal25TenFull.caps_phase25_ten_full_profile width rows hc base hb third25
  have cover25 := ten_fourth_values _ _ _ _ _ _ _ _ later
  have q21 : (rows.getD (base+21) []).take 5=[9,5,13,8,13+i.val] := by
    simpa only [ni] using q21five
  obtain ⟨a,aa,e21⟩ := caps_forward_prefix width rows hc base hb
    21 (by decide) 5 (by decide) hw 5 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+21) [])
      (scalarCarry (base+21)) 5 := aa
  have q22 : (rows.getD (base+22) []).take 5=row22 i a := by
    change (rows.getD (base+22) []).take 5=
      (step 21 ((rows.getD (base+21) []).take 5) a.val).take 5 at e21
    simpa only [q21,row22] using e21
  obtain ⟨b,ba,e22⟩ := caps_forward_prefix width rows hc base hb
    22 (by decide) 5 (by decide) hw 5 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+22) [])
      (scalarCarry (base+22)) 5 := ba
  have q23 : (rows.getD (base+23) []).take 5=row23 i a b := by
    change (rows.getD (base+23) []).take 5=
      (step 22 ((rows.getD (base+22) []).take 5) b.val).take 5 at e22
    simpa only [q22,row23] using e22
  obtain ⟨c,ca,e23⟩ := caps_forward_prefix width rows hc base hb
    23 (by decide) 5 (by decide) hw 5 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+23) [])
      (scalarCarry (base+23)) 5 := ca
  have q24 : (rows.getD (base+24) []).take 5=row24 i a b c := by
    change (rows.getD (base+24) []).take 5=
      (step 23 ((rows.getD (base+23) []).take 5) c.val).take 5 at e23
    simpa only [q23,row24] using e23
  obtain ⟨d,da,e24⟩ := caps_forward_prefix width rows hc base hb
    24 (by decide) 5 (by decide) hw 4 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+24) [])
      (scalarCarry (base+24)) 5 := da
  have q25 : (rows.getD (base+25) []).take 4=row25 i a b c d := by
    change (rows.getD (base+25) []).take 4=
      (step 24 ((rows.getD (base+24) []).take 5) d.val).take 4 at e24
    simpa only [q24,row25] using e24
  have gate21 : (13+i.val+a.val)/10=1 :=
    quotient_at_four _ [9,5,13,8,13+i.val] _ _ _
      (by rw [ports21.1]; exact Nat.lt_of_lt_of_le (by decide : 4<5) hw)
      q21 acut.symm cuts.1
  have len23 := (edge_ports width (base+23) _ _
    (actual_edge width rows hc (base+23) (phase_lt base 23 hb (by decide)))).1
  have gate23 : ((row23 i a b).getD 4 0+c.val)/10=0 :=
    quotient_at_four _ (row23 i a b) _ _ _
      (by rw [len23]; exact Nat.lt_of_lt_of_le (by decide : 4<5) hw)
      q23 ccut.symm cuts.2.1
  have value25 : (rows.getD (base+25) []).getD 3 0=(row25 i a b c d).getD 3 0 :=
    take_value _ (row25 i a b c d) 4 3 (by decide) q25
  have selected := certificate i a b c d gate21 gate23
    (by simpa only [value25] using cover25)
  obtain ⟨i1,a1,b1,c0,d1,r22,r23,r24,r25⟩ := selected
  have n14 : n=14 := by rw [ni,i1]
  refine ⟨n14,prior,later,acut.symm.trans a1,bcut.symm.trans b1,
    ccut.symm.trans c0,dcut.symm.trans d1,?_,
    q22.trans r22,q23.trans r23,q24.trans r24,q25.trans r25⟩
  simpa only [n14] using q21five

theorem caps_phase21_eight_thirteen_fifteen_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 5≤width)
    (n : Nat) (hn : n=13 ∨ n=15)
    (q21 : (rows.getD (base+21) []).take 5=[9,5,13,8,n]) : False := by
  have n14 := (caps_phase21_eight_thirteen_fifteen_profile
    width rows hc base hb hw n (by omega) q21).1
  omega

#print axioms certificate
#print axioms caps_phase21_eight_thirteen_fifteen_profile
#print axioms caps_phase21_eight_thirteen_fifteen_excluded
end W20ScalarT240.Terminal21EightFourteen
