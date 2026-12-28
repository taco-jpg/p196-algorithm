import P196.W20ScalarT240.Terminal17SixteenSixthFutureActual
import P196.W20ScalarT240.Terminal13HighEarlyInverse

namespace W20ScalarT240.Terminal13HighEarlyFourInverse
open ColumnNormalization Terminal13TwelveSixth Terminal13TwelveConditional
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def FourInverse (x a b c : Nat) : Prop :=
  EarlyInverse x a b c ∧ (x=13 → c=1-a) ∧ (x=18 → c=0)

private theorem thirteen_both_one : ∀ b d : Fin 2,
    fifth17 13 1 b.val 1 d.val=16 := by decide +kernel

private theorem eighteen_one : ∀ b d : Fin 2,
    fifth17 18 0 b.val 1 d.val=16 := by decide +kernel

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte] using value

theorem caps_low11_high13_four_inverse_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1) :
    ∃ x y : Fin 19, ∃ a b c d e f : Fin 2,
      ActualProfile rows base x.val y.val a.val b.val c.val d.val e.val f.val ∧
      FourInverse x.val a.val b.val c.val := by
  obtain ⟨x,y,a,b,c,d,e,f,p,r⟩ :=
    Terminal13HighEarlyInverse.caps_low11_high13_early_profile
      width rows hc base hb k11 hentry h13one
  have value17 : (rows.getD (base+17) []).getD 4 0=
      fifth17 x.val a.val b.val c.val d.val :=
    take_value _ _ 5 4 (by decide) p.q17five
  have not16 : fifth17 x.val a.val b.val c.val d.val≠16 := by
    intro h
    exact Terminal17SixteenSixthFuture.caps_low11_high13_sixteen_excluded
      width rows hc base hb k11 hentry h13one (value17.trans h)
  have thirteen : x.val=13 → c.val=1-a.val := by
    intro xv
    have az := r.2.2.2.2.2 xv
    have bad : a.val=1 → c.val=1 → False := by
      intro a1 c1
      apply not16
      rw [xv,a1,c1]
      exact thirteen_both_one b d
    have ab := a.isLt
    have cb := c.isLt
    have acases : a.val=0 ∨ a.val=1 := by omega
    rcases acases with a0 | a1
    · have c1 := az a0
      rw [c1,a0]
    · have cnot : c.val≠1 := bad a1
      have c0 : c.val=0 := by omega
      rw [c0,a1]
  have eighteen : x.val=18 → c.val=0 := by
    intro xv
    have a0 := r.2.1 xv
    have bad : c.val=1 → False := by
      intro c1
      apply not16
      rw [xv,a0,c1]
      exact eighteen_one b d
    have cb := c.isLt
    have ccases : c.val=0 ∨ c.val=1 := by omega
    rcases ccases with c0 | c1
    · exact c0
    · exact (bad c1).elim
  exact ⟨x,y,a,b,c,d,e,f,p,r,thirteen,eighteen⟩

theorem caps_low11_high13_four_inverse
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1) :
    FourInverse ((rows.getD (base+13) []).getD 5 0)
      (highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6)
      (highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 6)
      (highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6) := by
  obtain ⟨x,y,a,b,c,d,e,f,p,r⟩ :=
    caps_low11_high13_four_inverse_profile width rows hc base hb k11 hentry h13one
  rw [←p.xval,←p.acut,←p.bcut,←p.ccut]
  exact r

theorem caps_low11_high13_thirteen_carry_complement
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (hx : (rows.getD (base+13) []).getD 5 0=13) :
    highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6=
      1-highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6 := by
  exact (caps_low11_high13_four_inverse width rows hc base hb k11 hentry h13one).2.1 hx

theorem caps_low11_high13_eighteen_cut15_zero
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (hx : (rows.getD (base+13) []).getD 5 0=18) :
    highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6=0 := by
  exact (caps_low11_high13_four_inverse width rows hc base hb k11 hentry h13one).2.2 hx

#print axioms caps_low11_high13_four_inverse_profile
#print axioms caps_low11_high13_four_inverse
#print axioms caps_low11_high13_thirteen_carry_complement
#print axioms caps_low11_high13_eighteen_cut15_zero
end W20ScalarT240.Terminal13HighEarlyFourInverse
