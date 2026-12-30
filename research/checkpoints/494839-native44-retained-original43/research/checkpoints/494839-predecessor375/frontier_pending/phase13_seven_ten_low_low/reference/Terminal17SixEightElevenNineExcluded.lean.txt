import P196.W20ScalarT240.Terminal17SixEightElevenClosed

namespace W20ScalarT240.Terminal17SixEightElevenNine
open ExceptionalPrefix Terminal76Boundary ActualPrefixForward ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row18 : List Nat := (step 17 [10,7,6,8,11,9] 1).take 6
def row19 (b : Fin 2) : List Nat := (step 18 row18 b.val).take 6
def row20 (b c : Fin 2) : List Nat := (step 19 (row19 b) c.val).take 6
def row21 (b c d : Fin 2) : List Nat := (step 20 (row20 b c) d.val).take 5

theorem nine_trace : ∀ b c d : Fin 2,
    row18=[1,15,12,17,3,0] ∧
    row19 b=[6,7,9,11,11,3] ∧
    row20 b c=[12,15,9,3,3,7+c.val] ∧
    row21 b c d=[9,5,13,6,10+c.val] := by
  decide +kernel

private theorem phase_lt (base t : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (ht : t≤21) : base+t<240 := by omega

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte] using value

private theorem nine_inlet_one (a : Nat) (ha : a≤1) (hq : 1=(9+a)/10) :
    a=1 := by omega

private theorem positive_quotient (c h : Nat) (hz : 0=(10+c+h)/10) :
    False := by omega

/-- A full actual six-coefficient phase17 branch contradicts the actual
phase21 cut4. No independently selected late row or suffix is a premise. -/
theorem caps_phase17_six_eight_eleven_nine_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 6≤width)
    (q17 : (rows.getD (base+17) []).take 6=[10,7,6,8,11,9]) : False := by
  have q17five : (rows.getD (base+17) []).take 5=[10,7,6,8,11] := by
    have cropped : ((rows.getD (base+17) []).take 6).take 5=[10,7,6,8,11] :=
      congrArg (List.take 5) q17
    simpa only [List.take_take] using cropped
  have hw5 : 5≤width := Nat.le_trans (by decide : 5≤6) hw
  have cut17 := Terminal17SixEightElevenFuture.caps_phase17_six_eight_eleven_cut5_one
    width rows hc base hb hw q17five
  have cut21 := (Terminal17SixEightElevenFuture.caps_phase17_six_eight_eleven_carry
    width rows hc base hb hw5 q17five).2
  have ports17 := edge_ports width (base+17) _ _
    (actual_edge width rows hc (base+17) (phase_lt base 17 hb (by decide)))
  have value17 : (rows.getD (base+17) []).getD 5 0=9 :=
    take_value _ _ 6 5 (by decide) q17
  obtain ⟨a,aa,f17⟩ := caps_forward_prefix width rows hc base hb
    17 (by decide) 6 (by decide) hw 6 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 6 := aa
  have rec17 : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 5=
      ((rows.getD (base+17) []).getD 5 0+
        highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 6)/10 :=
    highCarryAt_eq _ _ 5
      (by rw [ports17.1]; exact Nat.lt_of_lt_of_le (by decide : 5<6) hw)
  rw [value17,←acut,cut17] at rec17
  have aone : a.val=1 := nine_inlet_one a.val (Nat.le_of_lt_succ a.isLt) rec17
  have q18 : (rows.getD (base+18) []).take 6=row18 := by
    change (rows.getD (base+18) []).take 6=
      (step 17 ((rows.getD (base+17) []).take 6) a.val).take 6 at f17
    simpa only [q17,aone,row18] using f17
  obtain ⟨b,ba,f18⟩ := caps_forward_prefix width rows hc base hb
    18 (by decide) 6 (by decide) hw 6 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+18) []) (scalarCarry (base+18)) 6 := ba
  have q19 : (rows.getD (base+19) []).take 6=row19 b := by
    change (rows.getD (base+19) []).take 6=
      (step 18 ((rows.getD (base+18) []).take 6) b.val).take 6 at f18
    simpa only [q18,row19] using f18
  obtain ⟨c,ca,f19⟩ := caps_forward_prefix width rows hc base hb
    19 (by decide) 6 (by decide) hw 6 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 6 := ca
  have q20 : (rows.getD (base+20) []).take 6=row20 b c := by
    change (rows.getD (base+20) []).take 6=
      (step 19 ((rows.getD (base+19) []).take 6) c.val).take 6 at f19
    simpa only [q19,row20] using f19
  obtain ⟨d,da,f20⟩ := caps_forward_prefix width rows hc base hb
    20 (by decide) 6 (by decide) hw 5 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 6 := da
  have q21 : (rows.getD (base+21) []).take 5=row21 b c d := by
    change (rows.getD (base+21) []).take 5=
      (step 20 ((rows.getD (base+20) []).take 6) d.val).take 5 at f20
    simpa only [q20,row21] using f20
  have q21literal : (rows.getD (base+21) []).take 5=[9,5,13,6,10+c.val] :=
    q21.trans (nine_trace b c d).2.2.2
  have value21 : (rows.getD (base+21) []).getD 4 0=10+c.val :=
    take_value _ _ 5 4 (by decide) q21literal
  have ports21 := edge_ports width (base+21) _ _
    (actual_edge width rows hc (base+21) (phase_lt base 21 hb (by decide)))
  have rec21 : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 4=
      ((rows.getD (base+21) []).getD 4 0+
        highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 5)/10 :=
    highCarryAt_eq _ _ 4
      (by rw [ports21.1]; exact Nat.lt_of_lt_of_le (by decide : 4<6) hw)
  rw [value21,cut21] at rec21
  exact positive_quotient c.val _ rec21

#print axioms nine_trace
#print axioms caps_phase17_six_eight_eleven_nine_excluded
end W20ScalarT240.Terminal17SixEightElevenNine
