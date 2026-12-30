import P196.W20ScalarT240.Terminal21EightFourteenActual
import P196.W20ScalarT240.Terminal21ThirteenNineExcluded
import P196.W20ScalarT240.Terminal13SevenElevenHighSeventh

namespace W20ScalarT240.Terminal17SixteenSixteen
open ExceptionalPrefix Terminal76Boundary ActualPrefixForward ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row18 (a : Fin 2) : List Nat :=
  (step 17 [10,7,6,8,16,16] a.val).take 6
def row19 (a b : Fin 2) : List Nat := (step 18 (row18 a) b.val).take 6
def row20 (a b c : Fin 2) : List Nat := (step 19 (row19 a b) c.val).take 6
def row21 (a b c d : Fin 2) : List Nat := (step 20 (row20 a b c) d.val).take 5

theorem trace_cover : ∀ a b c d : Fin 2,
    row21 a b c d=[9,5,13,8,13] ∨ row21 a b c d=[9,5,13,8,14] ∨
    row21 a b c d=[9,5,13,8,15] ∨ row21 a b c d=[9,5,13,9,6] := by
  decide +kernel

def Route (a c d : Nat) (q18 q19 q20 : List Nat) : Prop :=
  (a=0 ∧ c=1 ∧ q18=[1,15,12,17,13,13] ∧
    q19=[6,7,9,11,12,8] ∧ q20=[12,15,9,3,5,18]) ∨
  (a=1 ∧ c=0 ∧ d=0 ∧ q18=[1,15,12,17,13,14] ∧
    q19=[6,7,9,11,12,9] ∧ q20=[12,15,9,3,5,9])

set_option synthInstance.maxSize 4096 in
private instance (a c d : Nat) (q18 q19 q20 : List Nat) :
    Decidable (Route a c d q18 q19 q20) := by
  unfold Route
  infer_instance

theorem route_certificate : ∀ a b c d : Fin 2,
    row21 a b c d=[9,5,13,8,14] →
    Route a.val c.val d.val (row18 a) (row19 a b) (row20 a b c) := by
  decide +kernel

def ActualProfile (rows : List (List Nat)) (base : Nat) : Prop :=
  Terminal21EightFourteen.ActualProfile rows base ∧
  ∃ a b c d : Fin 2,
    a.val=highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 6 ∧
    b.val=highCarryAt (rows.getD (base+18) []) (scalarCarry (base+18)) 6 ∧
    c.val=highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 6 ∧
    d.val=highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 6 ∧
    Route a.val c.val d.val ((rows.getD (base+18) []).take 6)
      ((rows.getD (base+19) []).take 6) ((rows.getD (base+20) []).take 6)

theorem caps_phase17_sixteen_sixteen_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 6≤width)
    (q17 : (rows.getD (base+17) []).take 6=[10,7,6,8,16,16]) :
    ActualProfile rows base := by
  obtain ⟨a,aa,e17⟩ := caps_forward_prefix width rows hc base hb
    17 (by decide) 6 (by decide) hw 6 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+17) [])
      (scalarCarry (base+17)) 6 := aa
  have q18 : (rows.getD (base+18) []).take 6=row18 a := by
    change (rows.getD (base+18) []).take 6=
      (step 17 ((rows.getD (base+17) []).take 6) a.val).take 6 at e17
    simpa only [q17,row18] using e17
  obtain ⟨b,ba,e18⟩ := caps_forward_prefix width rows hc base hb
    18 (by decide) 6 (by decide) hw 6 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+18) [])
      (scalarCarry (base+18)) 6 := ba
  have q19 : (rows.getD (base+19) []).take 6=row19 a b := by
    change (rows.getD (base+19) []).take 6=
      (step 18 ((rows.getD (base+18) []).take 6) b.val).take 6 at e18
    simpa only [q18,row19] using e18
  obtain ⟨c,ca,e19⟩ := caps_forward_prefix width rows hc base hb
    19 (by decide) 6 (by decide) hw 6 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+19) [])
      (scalarCarry (base+19)) 6 := ca
  have q20 : (rows.getD (base+20) []).take 6=row20 a b c := by
    change (rows.getD (base+20) []).take 6=
      (step 19 ((rows.getD (base+19) []).take 6) c.val).take 6 at e19
    simpa only [q19,row20] using e19
  obtain ⟨d,da,e20⟩ := caps_forward_prefix width rows hc base hb
    20 (by decide) 6 (by decide) hw 5 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+20) [])
      (scalarCarry (base+20)) 6 := da
  have q21 : (rows.getD (base+21) []).take 5=row21 a b c d := by
    change (rows.getD (base+21) []).take 5=
      (step 20 ((rows.getD (base+20) []).take 6) d.val).take 5 at e20
    simpa only [q20,row21] using e20
  have hw5 : 5≤width := Nat.le_trans (by decide) hw
  have late : Terminal21EightFourteen.ActualProfile rows base := by
    rcases trace_cover a b c d with p | p | p | p
    · exact False.elim
        (Terminal21EightFourteen.caps_phase21_eight_thirteen_fifteen_excluded
          width rows hc base hb hw5 13 (Or.inl rfl) (q21.trans p))
    · exact (Terminal21EightFourteen.caps_phase21_eight_thirteen_fifteen_profile
        width rows hc base hb hw5 14 (Or.inr (Or.inl rfl)) (q21.trans p)).2
    · exact False.elim
        (Terminal21EightFourteen.caps_phase21_eight_thirteen_fifteen_excluded
          width rows hc base hb hw5 15 (Or.inr rfl) (q21.trans p))
    · have four : (rows.getD (base+21) []).take 4=[9,5,13,9] := by
        have cropped : ((rows.getD (base+21) []).take 5).take 4=[9,5,13,9] :=
          congrArg (List.take 4) (q21.trans p)
        simpa only [List.take_take] using cropped
      exact False.elim (Terminal21ThirteenNine.caps_phase21_95139_excluded
        width rows hc base hb (Nat.le_trans (by decide) hw) four)
  have q21fourteen : (rows.getD (base+21) []).take 5=[9,5,13,8,14] :=
    late.2.2.2.2.2.2.1
  have selected := route_certificate a b c d (q21.symm.trans q21fourteen)
  refine ⟨late,a,b,c,d,acut,bcut,ccut,dcut,?_⟩
  simpa only [q18,q19,q20] using selected

theorem caps_phase17_sixteen_sixteen_return
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 6≤width)
    (q17 : (rows.getD (base+17) []).take 6=[10,7,6,8,16,16]) :
    (rows.getD (base+21) []).take 5=[9,5,13,8,14] ∧
    (rows.getD (base+25) []).take 4=[8,12,10,1] := by
  have result := caps_phase17_sixteen_sixteen_profile width rows hc base hb hw q17
  obtain ⟨_prior,_later,_a,_b,_c,_d,q21,_q22,_q23,_q24,q25⟩ := result.1
  exact ⟨q21,q25⟩

theorem caps_low11_phase13_seven_eleven_high_late_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=11)
    (hcut : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1) :
    Terminal13SevenElevenHighSeventh.ActualProfile rows base ∧
    ActualProfile rows base := by
  have early := Terminal13SevenElevenHighSeventh.caps_low11_phase13_seven_eleven_high_seventh_profile
    width rows hc base hb k11 hentry hfifth hsixth hcut
  have q17 : (rows.getD (base+17) []).take 6=[10,7,6,8,16,16] := by
    obtain ⟨_b,_d,_a7,_b7,_b6,_c7,_d7,_q13,_q14,_q15,_q16,q17⟩ := early.2
    exact q17
  have hw := Terminal13SevenSixthResidual.caps_low11_phase13_seven_width_seven
    width rows hc base hb k11 hentry hfifth
  exact ⟨early,caps_phase17_sixteen_sixteen_profile
    width rows hc base hb (Nat.le_trans (by decide) hw) q17⟩

#print axioms trace_cover
#print axioms route_certificate
#print axioms caps_phase17_sixteen_sixteen_profile
#print axioms caps_phase17_sixteen_sixteen_return
#print axioms caps_low11_phase13_seven_eleven_high_late_profile
end W20ScalarT240.Terminal17SixteenSixteen
