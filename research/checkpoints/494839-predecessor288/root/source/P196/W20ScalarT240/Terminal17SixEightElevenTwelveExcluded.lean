import P196.W20ScalarT240.Terminal21SevenFourExcluded
import P196.W20ScalarT240.Terminal17SixEightElevenFuture

namespace W20ScalarT240.Terminal17SixEightElevenTwelve
open ExceptionalPrefix Terminal76Boundary ActualPrefixForward ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row18 (a : Fin 2) : List Nat :=
  (step 17 [10,7,6,8,11,12] a.val).take 6
def row19 (a b : Fin 2) : List Nat := (step 18 (row18 a) b.val).take 6
def row20 (a b c : Fin 2) : List Nat := (step 19 (row19 a b) c.val).take 6
def row21 (a b c d : Fin 2) : List Nat := (step 20 (row20 a b c) d.val).take 5

/-- This is a new literal sixth12 transport; the previously accepted late
phase21 table is not regenerated or evaluated in the author lane. -/
theorem twelve_trace : ∀ a b c d e : Fin 2,
    ((row21 a b c d).getD 4 0+e.val)/10=0 →
    a.val=1 ∧ c.val=1 ∧ row21 a b c d=[9,5,13,7,4] := by
  decide +kernel

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem phase_lt (base t : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (ht : t≤21) : base+t<240 := by omega

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte] using value

theorem caps_phase17_six_eight_eleven_twelve_future
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 6≤width)
    (q17 : (rows.getD (base+17) []).take 6=[10,7,6,8,11,12]) :
    highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 6=1 ∧
    highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 6=1 ∧
    (rows.getD (base+21) []).take 5=[9,5,13,7,4] := by
  have q17five : (rows.getD (base+17) []).take 5=[10,7,6,8,11] := by
    have crop := congrArg (List.take 5) q17
    simpa only [List.take_take] using crop
  have hw5 : 5≤width := Nat.le_trans (by decide : 5≤6) hw
  have cut21 := (Terminal17SixEightElevenFuture.caps_phase17_six_eight_eleven_carry
    width rows hc base hb hw5 q17five).2
  obtain ⟨a,aa,f17⟩ := caps_forward_prefix width rows hc base hb
    17 (by decide) 6 (by decide) hw 6 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 6 := aa
  have q18 : (rows.getD (base+18) []).take 6=row18 a := by
    change (rows.getD (base+18) []).take 6=
      (step 17 ((rows.getD (base+17) []).take 6) a.val).take 6 at f17
    simpa only [q17,row18] using f17
  obtain ⟨b,ba,f18⟩ := caps_forward_prefix width rows hc base hb
    18 (by decide) 6 (by decide) hw 6 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+18) []) (scalarCarry (base+18)) 6 := ba
  have q19 : (rows.getD (base+19) []).take 6=row19 a b := by
    change (rows.getD (base+19) []).take 6=
      (step 18 ((rows.getD (base+18) []).take 6) b.val).take 6 at f18
    simpa only [q18,row19] using f18
  obtain ⟨c,ca,f19⟩ := caps_forward_prefix width rows hc base hb
    19 (by decide) 6 (by decide) hw 6 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 6 := ca
  have q20 : (rows.getD (base+20) []).take 6=row20 a b c := by
    change (rows.getD (base+20) []).take 6=
      (step 19 ((rows.getD (base+19) []).take 6) c.val).take 6 at f19
    simpa only [q19,row20] using f19
  obtain ⟨d,da,f20⟩ := caps_forward_prefix width rows hc base hb
    20 (by decide) 6 (by decide) hw 5 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 6 := da
  have q21 : (rows.getD (base+21) []).take 5=row21 a b c d := by
    change (rows.getD (base+21) []).take 5=
      (step 20 ((rows.getD (base+20) []).take 6) d.val).take 5 at f20
    simpa only [q20,row21] using f20
  have value21 : (rows.getD (base+21) []).getD 4 0=(row21 a b c d).getD 4 0 :=
    take_value _ _ 5 4 (by decide) q21
  have ports21 := edge_ports width (base+21) _ _
    (actual_edge width rows hc _ (phase_lt base 21 hb (by decide)))
  let e : Fin 2 := ⟨highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 5,
    Nat.lt_succ_of_le (ports21.2.2.2.2.1 5)⟩
  have ecut : e.val=highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 5 := rfl
  have rec21 : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 4=
      ((rows.getD (base+21) []).getD 4 0+
        highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 5)/10 :=
    highCarryAt_eq _ _ 4
      (by rw [ports21.1]; exact Nat.lt_of_lt_of_le (by decide : 4<6) hw)
  rw [value21,←ecut,cut21] at rec21
  obtain ⟨aone,cone,literal⟩ := twelve_trace a b c d e rec21.symm
  exact ⟨acut.symm.trans aone,ccut.symm.trans cone,q21.trans literal⟩

/-- The complete original sixth12 branch is excluded by the actual late trap. -/
theorem caps_phase17_six_eight_eleven_twelve_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 6≤width)
    (q17 : (rows.getD (base+17) []).take 6=[10,7,6,8,11,12]) : False := by
  have future := caps_phase17_six_eight_eleven_twelve_future width rows hc base hb hw q17
  exact Terminal21SevenFour.caps_phase21_951374_excluded
    width rows hc base hb (Nat.le_trans (by decide : 5≤6) hw) future.2.2

#print axioms twelve_trace
#print axioms caps_phase17_six_eight_eleven_twelve_future
#print axioms caps_phase17_six_eight_eleven_twelve_excluded
end W20ScalarT240.Terminal17SixEightElevenTwelve
