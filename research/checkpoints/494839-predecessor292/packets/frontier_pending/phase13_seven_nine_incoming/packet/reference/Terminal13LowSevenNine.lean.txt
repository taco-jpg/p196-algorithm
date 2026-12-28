import P196.W20ScalarT240.Terminal13LowFifthActual
import P196.W20ScalarT240.Terminal11LowWidthBoundary
import P196.W20ScalarT240.Terminal17SixEightSelected
import P196.W20ScalarT240.ShiftedColumnDeadEnds

/-! The original low13 fifth7/sixth9 branch retains its actual six-column
inlets. The phase17 selected exclusion fixes the phase14 inlet, and the
accepted shared-column dead end fixes the phase15 inlet. -/
namespace W20ScalarT240.Terminal13LowSevenNine
open ExceptionalPrefix Terminal76Boundary ActualPrefixForward ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem phase_lt (base t : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (ht : t≤21) : base+t<240 := by omega

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem caps_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (base t : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (ht : t≤20) :
    edgeB width (base+t) (rows.getD (base+t) [])
      (rows.getD (base+(t+1)) [])=true := by
  have h := actual_edge width rows hc (base+t) (phase_lt base t hb (by omega))
  simpa only [Nat.add_assoc,Nat.mod_eq_of_lt (phase_lt base (t+1) hb (by omega))] using h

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

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte] using value

private theorem fifth_seven_cut (k a : Nat)
    (h : Terminal13LowFifth.FifthCover k 7 a) : a=1 := by
  unfold Terminal13LowFifth.FifthCover at h
  omega

private theorem nine_cut_one (a : Nat) (ha : a≤1)
    (h : 1=(9+a)/10) : a=1 := by omega

private theorem bit_one_of_ne_zero (a : Nat) (ha : a≤1) (hz : a≠0) : a=1 := by omega

private theorem bit_zero_of_ne_one (a : Nat) (ha : a≤1) (hz : a≠1) : a=0 := by omega

private theorem nine_or_ten (c : Nat) (hc : c≤1) : 9+c=9 ∨ 9+c=10 := by omega

private theorem eleven_cut_one (a high : Nat) (ha : a≤1)
    (h : a=(11+high)/10) : a=1 := by omega

/-- The high dead-end adapter reuses the accepted shifted columns and
the accepted trace theorem, including the SAME A endpoint at full width. -/
theorem shifted_no_high_dead_end (width t : Nat) (A B C : List Nat)
    (edgeA : edgeB width (t-1) A B=true)
    (edgeB' : edgeB width t B C=true)
    (clockA : clock (t-1)=0) (advanceA : advance (t-1)≠1)
    (clockB : clock t=1) (advanceB : advance t≠1)
    (i : Nat) (hi : 0<i) (hiw : i≤width)
    (la : lowCarryAt A (leftLow (t-1) (cut (t-1))) i=0)
    (ha : highCarryAt A (scalarCarry (t-1)) i=1)
    (lb : lowCarryAt B (leftLow t (cut t)) i=1)
    (hb : highCarryAt B (scalarCarry t) i=1)
    (hc : highCarryAt C (scalarCarry ((t+1)%240)) i=1)
    (prev : highDigitAt B (scalarCarry t) (i-1)=0) : False := by
  have columns := ShiftedColumnDeadEnds.shifted_columns
    width t A B C edgeA edgeB' clockA advanceA clockB advanceB
  rcases edge_ports width (t-1) A B edgeA with
    ⟨_lenA,_lenB,_boundA,_lowA,_highA,_zeroA,endA,_startA,exitA⟩
  have sharedExit :
      (ShiftedColumnTrap.actualState t A B C width).loA=
        (ShiftedColumnTrap.actualState t A B C width).hiA :=
    endA.trans exitA.symm
  have entry : MovingColumnDeadEnds.HighDeadEnd
      (ShiftedColumnTrap.actualState t A B C i) := by
    refine ⟨la,ha,lb,hb,hc,?_⟩
    simpa only [ShiftedColumnTrap.actualState,show i≠0 by omega,↓reduceIte] using prev
  exact MovingColumnDeadEnds.trace_no_dead_end width i
    (ShiftedColumnTrap.actualState t A B C) hi hiw columns sharedExit (Or.inl entry)

def row14 : List Nat := (step 13 [8,6,6,8,7,9] 1).take 6
def row15 (b : Fin 2) : List Nat := (step 14 row14 b.val).take 6
def row16 (b c : Fin 2) : List Nat := (step 15 (row15 b) c.val).take 6
def row17 (b c d : Fin 2) : List Nat := (step 16 (row16 b c) d.val).take 5

theorem seven_nine_trace : ∀ b c d : Fin 2,
    row14=[17,12,12,16,15,9] ∧
    row15 b=[8,11,6,10,13,5+b.val] ∧
    row16 b c=[17,2,14,1,7,11+2*b.val+c.val] ∧
    row17 b c d=[10,7,6,8,9+2*b.val+c.val] := by
  decide +kernel

private theorem caps_high14_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 6≤width)
    (q13 : (rows.getD (base+13) []).take 6=[8,6,6,8,7,9])
    (q14 : (rows.getD (base+14) []).take 6=[17,12,12,16,15,9])
    (h13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1)
    (h14 : highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 6=1)
    (h15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6=1) : False := by
  have prevIndex : base+14-1=base+13 := by omega
  have nextIndex : (base+14+1)%240=base+15 := by
    simpa only [Nat.add_assoc] using
      Nat.mod_eq_of_lt (phase_lt base 15 hb (by decide))
  have edge13 : edgeB width (base+14-1) (rows.getD (base+13) [])
      (rows.getD (base+14) [])=true := by
    rw [prevIndex]
    exact caps_edge width rows hc base 13 hb (by decide)
  have edge14 := caps_edge width rows hc base 14 hb (by decide)
  have ports14 := edge_ports width (base+14) _ _ edge14
  have low13 : lowCarryAt (rows.getD (base+13) [])
      (leftLow (base+13) (cut (base+13))) 6=0 := by
    unfold lowCarryAt
    rw [q13]
    rcases hb with rfl | rfl | rfl <;> decide
  have low14 : lowCarryAt (rows.getD (base+14) [])
      (leftLow (base+14) (cut (base+14))) 6=1 := by
    unfold lowCarryAt
    rw [q14]
    rcases hb with rfl | rfl | rfl <;> decide
  have value14 : (rows.getD (base+14) []).getD 5 0=9 :=
    take_value _ _ 6 5 (by decide) q14
  have digit14 : highDigitAt (rows.getD (base+14) [])
      (scalarCarry (base+14)) 5=0 := by
    rw [highDigitAt_eq _ _ 5
      (by rw [ports14.1]; exact Nat.lt_of_lt_of_le (by decide) hw)]
    change ((rows.getD (base+14) []).getD 5 0+
      highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 6)%10=0
    rw [value14,h14]
  exact shifted_no_high_dead_end width (base+14)
    (rows.getD (base+13) []) (rows.getD (base+14) []) (rows.getD (base+15) [])
    edge13 edge14
    (by rw [prevIndex]; rcases hb with rfl | rfl | rfl <;> decide)
    (by rw [prevIndex]; rcases hb with rfl | rfl | rfl <;> decide)
    (by rcases hb with rfl | rfl | rfl <;> decide)
    (by rcases hb with rfl | rfl | rfl <;> decide)
    6 (by decide) hw
    (by simpa only [prevIndex] using low13)
    (by simpa only [prevIndex] using h13)
    low14 h14 (by simpa only [nextIndex] using h15) digit14

/-- All suffix witnesses are the actual inlets of the original rows.
The phase16 inlet remains separate even though these prefixes do not constrain it. -/
theorem caps_low11_phase13_seven_nine_future
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=9) :
    ∃ d : Fin 2,
      d.val=highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 6 ∧
      highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1 ∧
      highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 6=1 ∧
      highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6=0 ∧
      highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 4=1 ∧
      (rows.getD (base+13) []).take 6=[8,6,6,8,7,9] ∧
      (rows.getD (base+14) []).take 6=[17,12,12,16,15,9] ∧
      (rows.getD (base+15) []).take 6=[8,11,6,10,13,6] ∧
      (rows.getD (base+16) []).take 6=[17,2,14,1,7,13] ∧
      (rows.getD (base+17) []).take 5=[10,7,6,8,11] := by
  have hw := Terminal11LowWidthBoundary.caps_low11_width_six width rows hc base hb k11 hentry
  obtain ⟨k,v,a5,b5,c5,d5,e4,_ka,vv,a5cut,_b5cut,_c5cut,_d5cut,_e4cut,q13five,prior⟩ :=
    Terminal13LowFifth.caps_phase13_low_fifth_profile width rows hc base hb
      (Nat.le_trans (by decide) hw) k11 hentry
  have vSeven : v.val=7 := vv.trans hfifth
  have cover := Terminal13LowFifth.profile_cover
    k.val v.val a5.val b5.val c5.val d5.val e4.val _ _ _ _ prior
  rw [vSeven] at cover
  have high13five : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 5=1 :=
    a5cut.symm.trans (fifth_seven_cut k.val a5.val cover)
  have q13five' : (rows.getD (base+13) []).take 5=[8,6,6,8,7] := by
    simpa only [vSeven] using q13five
  have ports13 := edge_ports width (base+13) _ _ (caps_edge width rows hc base 13 hb (by decide))
  have ports17 := edge_ports width (base+17) _ _ (caps_edge width rows hc base 17 hb (by decide))
  have q13 : (rows.getD (base+13) []).take 6=[8,6,6,8,7,9] := by
    rw [take_succ_getD _ 5
      (by rw [ports13.1]; exact Nat.lt_of_lt_of_le (by decide) hw),q13five',hsixth]
    rfl
  obtain ⟨a,aa,e13⟩ := caps_forward_prefix width rows hc base hb
    13 (by decide) 6 (by decide) hw 6 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6 := aa
  have rec13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 5=
      ((rows.getD (base+13) []).getD 5 0+
        highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6)/10 :=
    highCarryAt_eq _ _ 5
      (by rw [ports13.1]; exact Nat.lt_of_lt_of_le (by decide) hw)
  rw [high13five,hsixth,←acut] at rec13
  have aOne : a.val=1 := nine_cut_one a.val (Nat.le_of_lt_succ a.isLt) rec13
  have high13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1 :=
    acut.symm.trans aOne
  have e14src : (rows.getD (base+14) []).take 6=row14 := by
    change (rows.getD (base+14) []).take 6=
      (step 13 ((rows.getD (base+13) []).take 6) a.val).take 6 at e13
    rw [q13,aOne] at e13
    exact e13
  obtain ⟨b,ba,e14⟩ := caps_forward_prefix width rows hc base hb
    14 (by decide) 6 (by decide) hw 6 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 6 := ba
  have e15src : (rows.getD (base+15) []).take 6=row15 b := by
    change (rows.getD (base+15) []).take 6=
      (step 14 ((rows.getD (base+14) []).take 6) b.val).take 6 at e14
    rw [e14src] at e14
    exact e14
  obtain ⟨c,ca,e15⟩ := caps_forward_prefix width rows hc base hb
    15 (by decide) 6 (by decide) hw 6 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6 := ca
  have e16src : (rows.getD (base+16) []).take 6=row16 b c := by
    change (rows.getD (base+16) []).take 6=
      (step 15 ((rows.getD (base+15) []).take 6) c.val).take 6 at e15
    rw [e15src] at e15
    exact e15
  obtain ⟨d,da,e16⟩ := caps_forward_prefix width rows hc base hb
    16 (by decide) 6 (by decide) hw 5 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 6 := da
  have e17src : (rows.getD (base+17) []).take 5=row17 b c d := by
    change (rows.getD (base+17) []).take 5=
      (step 16 ((rows.getD (base+16) []).take 6) d.val).take 5 at e16
    rw [e16src] at e16
    exact e16
  have trace := seven_nine_trace b c d
  have q14 := e14src.trans trace.1
  have q15 := e15src.trans trace.2.1
  have q16 := e16src.trans trace.2.2.1
  have q17 := e17src.trans trace.2.2.2
  have bOne : b.val=1 := bit_one_of_ne_zero b.val (Nat.le_of_lt_succ b.isLt) (by
    intro bz
    have q17bad : (rows.getD (base+17) []).take 5=[10,7,6,8,9+c.val] := by
      simpa only [bz,Nat.mul_zero,Nat.add_zero] using q17
    exact Terminal17SixEightSelected.caps_phase17_six_eight_nine_ten_excluded
      width rows hc base hb (Nat.le_trans (by decide) hw) (9+c.val)
      (nine_or_ten c.val (Nat.le_of_lt_succ c.isLt)) q17bad)
  have high14 : highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 6=1 :=
    bcut.symm.trans bOne
  have cZero : c.val=0 := bit_zero_of_ne_one c.val (Nat.le_of_lt_succ c.isLt) (by
    intro co
    exact caps_high14_excluded width rows hc base hb hw q13 q14 high13 high14
      (ccut.symm.trans co))
  have low15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6=0 :=
    ccut.symm.trans cZero
  have q15' : (rows.getD (base+15) []).take 6=[8,11,6,10,13,6] := by
    simpa only [bOne] using q15
  have q16' : (rows.getD (base+16) []).take 6=[17,2,14,1,7,13] := by
    simpa only [bOne,cZero] using q16
  have q17' : (rows.getD (base+17) []).take 5=[10,7,6,8,11] := by
    simpa only [bOne,cZero] using q17
  have value17 : (rows.getD (base+17) []).getD 4 0=11 :=
    take_value _ _ 5 4 (by decide) q17'
  have rec17 : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 4=
      ((rows.getD (base+17) []).getD 4 0+
        highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 5)/10 :=
    highCarryAt_eq _ _ 4
      (by rw [ports17.1]; exact Nat.lt_of_lt_of_le (by decide) hw)
  rw [value17] at rec17
  have high17 : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 4=1 :=
    eleven_cut_one _ _ (ports17.2.2.2.2.1 4) rec17
  exact ⟨d,dcut,high13,high14,low15,high17,q13,q14,q15',q16',q17'⟩

#print axioms shifted_no_high_dead_end
#print axioms seven_nine_trace
#print axioms caps_low11_phase13_seven_nine_future
end W20ScalarT240.Terminal13LowSevenNine
