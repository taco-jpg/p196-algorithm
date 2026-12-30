import P196.W20ScalarT240.Terminal5FourteenSixteenNineClosedAlgebra
import P196.W20ScalarT240.Terminal5FourteenThirdActual
import P196.W20ScalarT240.Terminal11SevenFutureActual
import P196.W20ScalarT240.ShiftedColumnDualTrap

namespace W20ScalarT240.Terminal5FourteenSixteenNineClosed
open ExceptionalPrefix ActualPrefixForward Terminal76Boundary ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

private abbrev actual_edge := p196FiveFourteenEdge
private abbrev take_getD := p196FiveFourteenTakeGetD
abbrev Q (rows : List (List Nat)) (base s : Nat) : List Nat := rows.getD (base+s) []

private theorem take_value (q model : List Nat) (n i : Nat)
    (hi : i<n) (entry : q.take n=model) :
    q.getD i 0=model.getD i 0 := by
  have value : (q.take n).getD i 0=model.getD i 0 :=
    congrArg (fun p : List Nat => p.getD i 0) entry
  rw [take_getD q n i hi] at value
  exact value

abbrev Prior (width : Nat) (rows : List (List Nat)) (base : Nat) : Prop :=
  ∃ p5 p6 p7 p8 a b c d e f : Fin 2,
    Terminal5FourteenThird.ActualProfile width rows base 16 p5 p6 p7 p8 a b c d e f

abbrev ReturnHistory (rows : List (List Nat)) (base n : Nat) : Prop :=
  n≤9 ∧ ∃ a b c d e f s u v w z : Nat,
    a≤1 ∧ b≤1 ∧ c≤1 ∧ d≤1 ∧ e≤1 ∧ f≤1 ∧
    a=highCarryAt (Q rows base 11) (scalarCarry (base+11)) 3 ∧
    b=highCarryAt (Q rows base 12) (scalarCarry (base+12)) 3 ∧
    c=highCarryAt (Q rows base 13) (scalarCarry (base+13)) 2 ∧
    d=highCarryAt (Q rows base 14) (scalarCarry (base+14)) 2 ∧
    e=highCarryAt (Q rows base 15) (scalarCarry (base+15)) 2 ∧
    f=highCarryAt (Q rows base 16) (scalarCarry (base+16)) 2 ∧
    Terminal11SevenFuture.FutureTrace n a b c d e f s u v w z ∧
    Terminal11SevenFuture.FutureProfile n a c e u v w z ∧
    (Q rows base 12).take 3=[3,14,s] ∧
    (Q rows base 13).take 2=[8,u] ∧
    (Q rows base 14).take 2=[17,v] ∧
    (Q rows base 15).take 2=[8,w] ∧
    (Q rows base 16).take 2=[17,z] ∧
    (Q rows base 17).take 1=[10]

abbrev SixHistory (rows : List (List Nat)) (base n : Nat) : Prop :=
  n=6 ∧
  highCarryAt (Q rows base 11) (scalarCarry (base+11)) 3=0 ∧
  highCarryAt (Q rows base 13) (scalarCarry (base+13)) 2=0 ∧
  highCarryAt (Q rows base 15) (scalarCarry (base+15)) 2=1 ∧
  (Q rows base 12).take 3=[3,14,12] ∧
  (Q rows base 13).take 2=[8,8] ∧
  (Q rows base 14).take 2=[17,16] ∧
  (Q rows base 15).take 2=[8,15] ∧
  (Q rows base 16).take 2=[17,11] ∧
  (Q rows base 17).take 1=[10]

/-- The complete phase5 supplier and accepted phase11 return are retained.
The six exterior cuts here are actual cut4/cut3 values, not earlier cuts. -/
structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (A B C D E F : Fin 2) : Prop where
  width_four : 4≤width
  prior : Prior width rows base
  entry : (Q rows base 5).take 4=[7,14,16,9]
  Acut : A.val=highCarryAt (Q rows base 5) (scalarCarry (base+5)) 4
  Bcut : B.val=highCarryAt (Q rows base 6) (scalarCarry (base+6)) 4
  Ccut : C.val=highCarryAt (Q rows base 7) (scalarCarry (base+7)) 4
  Dcut : D.val=highCarryAt (Q rows base 8) (scalarCarry (base+8)) 4
  Ecut : E.val=highCarryAt (Q rows base 9) (scalarCarry (base+9)) 3
  Fcut : F.val=highCarryAt (Q rows base 10) (scalarCarry (base+10)) 3
  source_link : (9+A.val)/10=0
  source_zero : A.val=0
  image5 : (Q rows base 6).take 4=(step 5 ((Q rows base 5).take 4) A.val).take 4
  image6 : (Q rows base 7).take 4=(step 6 ((Q rows base 6).take 4) B.val).take 4
  image7 : (Q rows base 8).take 4=(step 7 ((Q rows base 7).take 4) C.val).take 4
  image8 : (Q rows base 9).take 3=(step 8 ((Q rows base 8).take 4) D.val).take 3
  image9 : (Q rows base 10).take 3=(step 9 ((Q rows base 9).take 3) E.val).take 3
  image10 : (Q rows base 11).take 3=(step 10 ((Q rows base 10).take 3) F.val).take 3
  q6 : (Q rows base 6).take 4=[15,9,13,9]
  q7 : (Q rows base 7).take 4=[10,6,4,3+B.val]
  q8 : (Q rows base 8).take 4=[1,13,8,w8 B.val C.val]
  q9 : (Q rows base 9).take 3=[5,12,t9 (w8 B.val C.val) D.val]
  q10 : (Q rows base 10).take 3=[11,5,r10 (t9 (w8 B.val C.val) D.val) E.val]
  q11 : (Q rows base 11).take 3=
    [1,7,l11 (r10 (t9 (w8 B.val C.val) D.val) E.val) F.val]
  return_history : ReturnHistory rows base
    (l11 (r10 (t9 (w8 B.val C.val) D.val) E.val) F.val)
  phase11_lower : 6≤l11 (r10 (t9 (w8 B.val C.val) D.val) E.val) F.val
  six_history : SixHistory rows base
    (l11 (r10 (t9 (w8 B.val C.val) D.val) E.val) F.val)
  selected : B.val=0 ∧ C.val=0 ∧ w8 B.val C.val=6 ∧
    t9 (w8 B.val C.val) D.val=14 ∧ E.val=1 ∧
    r10 (t9 (w8 B.val C.val) D.val) E.val=10
  phase6_cut4_zero : highCarryAt (Q rows base 6) (scalarCarry (base+6)) 4=0
  phase7_cut4_zero : highCarryAt (Q rows base 7) (scalarCarry (base+7)) 4=0

theorem caps_phase5_fourteen_sixteen_nine_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+5) []).take 4=[7,14,16,9]) :
    ∃ A B C D E F : Fin 2, ActualProfile width rows base A B C D E F := by
  have hw4 := caps_width_four width rows hc
  have hw3 : 3≤width := by omega
  have entry3 : (Q rows base 5).take 3=[7,14,16] := by
    have crop := congrArg (List.take 3) entry
    simpa only [List.take_take] using crop
  obtain ⟨p5,p6,p7,p8,a,b,c,d,e,f,prior⟩ :=
    Terminal5FourteenThird.caps_phase5_fourteen_third_profile
      width rows hc base hb 16 entry3
  obtain ⟨A,Acut,out5⟩ := caps_forward_prefix width rows hc base hb
    5 (by decide) 4 (by decide) hw4 4 (by decide)
  change A.val=highCarryAt (Q rows base 5) (scalarCarry (base+5)) 4 at Acut
  change (Q rows base 6).take 4=(step 5 ((Q rows base 5).take 4) A.val).take 4 at out5
  have Ab : A.val≤1 := Nat.le_of_lt_succ A.isLt
  have len5 : (Q rows base 5).length=width :=
    (caps_head_data width rows hc (base+5) (by omega)).source_length
  have rec5 := highCarryAt_eq (Q rows base 5) (scalarCarry (base+5)) 3
    (by rw [len5]; omega)
  change highCarryAt (Q rows base 5) (scalarCarry (base+5)) 3=
    ((Q rows base 5).getD 3 0+
      highCarryAt (Q rows base 5) (scalarCarry (base+5)) 4)/10 at rec5
  rw [prior.phase5_cut3_zero,take_value _ _ 4 3 (by decide) entry,←Acut] at rec5
  have source_link : (9+A.val)/10=0 := rec5.symm
  have Azero := source_cut_zero A.val Ab source_link
  have q6 : (Q rows base 6).take 4=[15,9,13,9] := by
    simpa only [entry,Azero,image5] using out5
  obtain ⟨B,Bcut,out6⟩ := caps_forward_prefix width rows hc base hb
    6 (by decide) 4 (by decide) hw4 4 (by decide)
  change B.val=highCarryAt (Q rows base 6) (scalarCarry (base+6)) 4 at Bcut
  change (Q rows base 7).take 4=(step 6 ((Q rows base 6).take 4) B.val).take 4 at out6
  have Bb : B.val≤1 := Nat.le_of_lt_succ B.isLt
  have q7 : (Q rows base 7).take 4=[10,6,4,3+B.val] := by
    simpa only [q6,image6 B.val Bb] using out6
  obtain ⟨C,Ccut,out7⟩ := caps_forward_prefix width rows hc base hb
    7 (by decide) 4 (by decide) hw4 4 (by decide)
  change C.val=highCarryAt (Q rows base 7) (scalarCarry (base+7)) 4 at Ccut
  change (Q rows base 8).take 4=(step 7 ((Q rows base 7).take 4) C.val).take 4 at out7
  have Cb : C.val≤1 := Nat.le_of_lt_succ C.isLt
  have q8 : (Q rows base 8).take 4=[1,13,8,w8 B.val C.val] := by
    simpa only [q7,image7 B.val C.val Bb Cb] using out7
  have wb := w8_bounds B.val C.val Bb Cb
  obtain ⟨D,Dcut,out8⟩ := caps_forward_prefix width rows hc base hb
    8 (by decide) 4 (by decide) hw4 3 (by decide)
  change D.val=highCarryAt (Q rows base 8) (scalarCarry (base+8)) 4 at Dcut
  change (Q rows base 9).take 3=(step 8 ((Q rows base 8).take 4) D.val).take 3 at out8
  have Db : D.val≤1 := Nat.le_of_lt_succ D.isLt
  have q9 : (Q rows base 9).take 3=[5,12,t9 (w8 B.val C.val) D.val] := by
    simpa only [q8,image8 _ D.val wb.2 Db] using out8
  have tb := t9_bounds (w8 B.val C.val) D.val wb.1 wb.2 Db
  obtain ⟨E,Ecut,out9⟩ := caps_forward_prefix width rows hc base hb
    9 (by decide) 3 (by decide) hw3 3 (by decide)
  change E.val=highCarryAt (Q rows base 9) (scalarCarry (base+9)) 3 at Ecut
  change (Q rows base 10).take 3=(step 9 ((Q rows base 9).take 3) E.val).take 3 at out9
  have Eb : E.val≤1 := Nat.le_of_lt_succ E.isLt
  have q10 : (Q rows base 10).take 3=
      [11,5,r10 (t9 (w8 B.val C.val) D.val) E.val] := by
    simpa only [q9,image9 _ E.val tb.1 tb.2 Eb] using out9
  have rb := r10_bounds (t9 (w8 B.val C.val) D.val) E.val tb.1 tb.2 Eb
  obtain ⟨F,Fcut,out10⟩ := caps_forward_prefix width rows hc base hb
    10 (by decide) 3 (by decide) hw3 3 (by decide)
  change F.val=highCarryAt (Q rows base 10) (scalarCarry (base+10)) 3 at Fcut
  change (Q rows base 11).take 3=(step 10 ((Q rows base 10).take 3) F.val).take 3 at out10
  have Fb : F.val≤1 := Nat.le_of_lt_succ F.isLt
  have q11 : (Q rows base 11).take 3=
      [1,7,l11 (r10 (t9 (w8 B.val C.val) D.val) E.val) F.val] := by
    simpa only [q10,image10 _ F.val rb.2 Fb] using out10
  have late : ReturnHistory rows base
      (l11 (r10 (t9 (w8 B.val C.val) D.val) E.val) F.val) :=
    Terminal11SevenFuture.caps_phase11_17_future_profile
      width rows hc base hb hw3 _ q11
  have lower := third11_lower _ F.val rb.1 rb.2 Fb late.1
  have six : SixHistory rows base
      (l11 (r10 (t9 (w8 B.val C.val) D.val) E.val) F.val) :=
    Terminal11SevenFuture.caps_phase11_17_third_six
      width rows hc base hb hw3 _ lower q11
  have selected := ports_from_six B.val C.val D.val E.val F.val
    Bb Cb Db Eb Fb six.1
  refine ⟨A,B,C,D,E,F,?_⟩
  exact {
    width_four := hw4
    prior := ⟨p5,p6,p7,p8,a,b,c,d,e,f,prior⟩
    entry := entry
    Acut := Acut
    Bcut := Bcut
    Ccut := Ccut
    Dcut := Dcut
    Ecut := Ecut
    Fcut := Fcut
    source_link := source_link
    source_zero := Azero
    image5 := out5
    image6 := out6
    image7 := out7
    image8 := out8
    image9 := out9
    image10 := out10
    q6 := q6
    q7 := q7
    q8 := q8
    q9 := q9
    q10 := q10
    q11 := q11
    return_history := late
    phase11_lower := lower
    six_history := six
    selected := selected
    phase6_cut4_zero := Bcut.symm.trans selected.1
    phase7_cut4_zero := Ccut.symm.trans selected.2.1 }

/-- A direct SAME shifted6 trap, independent of the earlier phase5 classifier. -/
theorem caps_phase6_thirteen_nine_dual_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+6) []).take 4=[15,9,13,9])
    (zero6 : highCarryAt (rows.getD (base+6) []) (scalarCarry (base+6)) 4=0)
    (zero7 : highCarryAt (rows.getD (base+7) []) (scalarCarry (base+7)) 4=0) :
    False := by
  have hw4 := caps_width_four width rows hc
  have wrap6 : ((base+5)+1)%240=base+6 := by omega
  have wrap7 : ((base+6)+1)%240=base+7 := by omega
  have previous_time : base+6-1=base+5 := by omega
  have edge5 := actual_edge width rows hc (base+5) (by omega)
  rw [wrap6] at edge5
  have edgeA : edgeB width (base+6-1) (Q rows base 5) (Q rows base 6)=true := by
    simpa only [previous_time] using edge5
  have edge6 := actual_edge width rows hc (base+6) (by omega)
  rw [wrap7] at edge6
  have clock5 : clock (base+6-1)=0 := by
    rcases hb with rfl | rfl | rfl <;> decide
  have advance5 : advance (base+6-1)≠1 := by
    rcases hb with rfl | rfl | rfl <;> decide
  have clock6 : clock (base+6)=1 := by
    rcases hb with rfl | rfl | rfl <;> decide
  have advance6 : advance (base+6)≠1 := by
    rcases hb with rfl | rfl | rfl <;> decide
  have low : lowCarryAt (Q rows base 6) (leftLow (base+6) (cut (base+6))) 4=1 := by
    unfold lowCarryAt
    rw [entry]
    rcases hb with rfl | rfl | rfl <;> rfl
  have len6 : (Q rows base 6).length=width :=
    (caps_head_data width rows hc (base+6) (by omega)).source_length
  have previous := highDigitAt_eq (Q rows base 6) (scalarCarry (base+6)) 3
    (by rw [len6]; omega)
  change highDigitAt (Q rows base 6) (scalarCarry (base+6)) 3=
    ((Q rows base 6).getD 3 0+
      highCarryAt (Q rows base 6) (scalarCarry (base+6)) 4)%10 at previous
  rw [take_value _ _ 4 3 (by decide) entry,zero6] at previous
  have target : highCarryAt (Q rows base 7) (scalarCarry ((base+6+1)%240)) 4=0 := by
    simpa only [wrap7] using zero7
  exact ShiftedColumnDualTrap.shifted_no_dual_trap width (base+6)
    (Q rows base 5) (Q rows base 6) (Q rows base 7)
    edgeA edge6 clock5 advance5 clock6 advance6
    4 (by decide) hw4 low zero6 target previous

theorem caps_phase5_fourteen_sixteen_nine_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+5) []).take 4=[7,14,16,9]) : False := by
  obtain ⟨A,B,C,D,E,F,profile⟩ :=
    caps_phase5_fourteen_sixteen_nine_profile width rows hc base hb entry
  exact caps_phase6_thirteen_nine_dual_excluded width rows hc base hb
    profile.q6 profile.phase6_cut4_zero profile.phase7_cut4_zero

theorem caps_phase5_fourteen_sixteen_eight_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+5) []).take 4=[7,14,16,8]) : False := by
  have hw4 := caps_width_four width rows hc
  have entry3 : (Q rows base 5).take 3=[7,14,16] := by
    have crop := congrArg (List.take 3) entry
    simpa only [List.take_take] using crop
  obtain ⟨p5,p6,p7,p8,a,b,c,d,e,f,prior⟩ :=
    Terminal5FourteenThird.caps_phase5_fourteen_third_profile
      width rows hc base hb 16 entry3
  have cOldZero : c.val=0 := by
    have choice := prior.selected
    unfold Terminal5FourteenThird.Selection at choice
    rcases choice with choice | choice <;> omega
  have old7 : highCarryAt (Q rows base 7) (scalarCarry (base+7)) 3=0 :=
    prior.ccut.symm.trans cOldZero
  obtain ⟨A,Acut,out5⟩ := caps_forward_prefix width rows hc base hb
    5 (by decide) 4 (by decide) hw4 4 (by decide)
  change A.val=highCarryAt (Q rows base 5) (scalarCarry (base+5)) 4 at Acut
  change (Q rows base 6).take 4=(step 5 ((Q rows base 5).take 4) A.val).take 4 at out5
  have Ab : A.val≤1 := Nat.le_of_lt_succ A.isLt
  have q6 : (Q rows base 6).take 4=[15,9,13,17+A.val] := by
    simpa only [entry,image5_eight A.val Ab] using out5
  obtain ⟨B,Bcut,out6⟩ := caps_forward_prefix width rows hc base hb
    6 (by decide) 4 (by decide) hw4 4 (by decide)
  change B.val=highCarryAt (Q rows base 6) (scalarCarry (base+6)) 4 at Bcut
  change (Q rows base 7).take 4=(step 6 ((Q rows base 6).take 4) B.val).take 4 at out6
  have Bb : B.val≤1 := Nat.le_of_lt_succ B.isLt
  have q7 : (Q rows base 7).take 4=[10,6,4,12+A.val] := by
    simpa only [q6,image6_eight A.val B.val Ab Bb] using out6
  obtain ⟨C,Ccut,out7⟩ := caps_forward_prefix width rows hc base hb
    7 (by decide) 4 (by decide) hw4 4 (by decide)
  change C.val=highCarryAt (Q rows base 7) (scalarCarry (base+7)) 4 at Ccut
  have Cb : C.val≤1 := Nat.le_of_lt_succ C.isLt
  have len7 : (Q rows base 7).length=width :=
    (caps_head_data width rows hc (base+7) (by omega)).source_length
  have rec7 := highCarryAt_eq (Q rows base 7) (scalarCarry (base+7)) 3
    (by rw [len7]; omega)
  change highCarryAt (Q rows base 7) (scalarCarry (base+7)) 3=
    ((Q rows base 7).getD 3 0+
      highCarryAt (Q rows base 7) (scalarCarry (base+7)) 4)/10 at rec7
  rw [old7,take_value _ _ 4 3 (by decide) q7,←Ccut] at rec7
  exact eighth_gate_impossible A.val C.val Ab Cb rec7.symm

#print axioms caps_phase5_fourteen_sixteen_eight_excluded
#print axioms caps_phase5_fourteen_sixteen_nine_profile
#print axioms caps_phase6_thirteen_nine_dual_excluded
#print axioms caps_phase5_fourteen_sixteen_nine_excluded
end W20ScalarT240.Terminal5FourteenSixteenNineClosed
