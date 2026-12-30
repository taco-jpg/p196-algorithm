import P196.W20ScalarT240.Terminal77FourEightFifth
import P196.W20ScalarT240.Terminal76ThreeFourSixthTransport
import P196.W20ScalarT240.Terminal76FifthThirteenNineAlgebra

/-! Direct explicit fifth4 and fifth13 closure using the general phase77 bound. -/
namespace W20ScalarT240.Terminal76FourThirteenClosed
open ColumnNormalization ExceptionalPrefix ActualPrefixForward LatePrefixTransport
open Terminal76Boundary Terminal76FifthFourZero Terminal76FifthThirteenDirect
open Terminal76ThreeFourSixth Terminal76FifthThirteenNine Terminal77FourEightFifth
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
set_option profiler true
set_option profiler.threshold 100

private theorem take_getD (q : List Nat) (n i : Nat) (hi : i<n) :
    (q.take n).getD i 0=q.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte]

private theorem take_succ_getD (q : List Nat) (n : Nat) (hn : n<q.length) :
    q.take (n+1)=q.take n++[q.getD n 0] := by
  induction q generalizing n with
  | nil => simp at hn
  | cons x q ih =>
      cases n with
      | zero => rfl
      | succ n =>
          have hn' : n<q.length := by
            simpa only [List.length_cons,Nat.succ_lt_succ_iff] using hn
          change x :: q.take (n+1)=x :: (q.take n++[q.getD n 0])
          exact congrArg (List.cons x) (ih n hn')

private theorem four_lower (w a : Nat) : 3≤w%10+4+(w+a)/10 := by omega
private theorem thirteen_lower (w a : Nat) : 3≤(w+1)%10+3+(w+a)/10 := by omega

private theorem four_gate (w a : Nat) (hw : w≤18) (ha : a≤1)
    (h : w%10+4+(w+a)/10=4) : w=0 := by
  have wc : w=0 ∨ w=1 ∨ w=2 ∨ w=3 ∨ w=4 ∨ w=5 ∨ w=6 ∨ w=7 ∨ w=8 ∨ w=9 ∨ w=10 ∨ w=11 ∨ w=12 ∨ w=13 ∨ w=14 ∨ w=15 ∨ w=16 ∨ w=17 ∨ w=18 := by omega
  have ac : a=0 ∨ a=1 := by omega
  rcases wc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases ac with rfl | rfl <;> omega

private theorem thirteen_gate (w a : Nat) (hw : w≤18) (ha : a≤1)
    (h : (w+1)%10+3+(w+a)/10=4) : w=0 ∨ (w=9 ∧ a=1) := by
  have wc : w=0 ∨ w=1 ∨ w=2 ∨ w=3 ∨ w=4 ∨ w=5 ∨ w=6 ∨ w=7 ∨ w=8 ∨ w=9 ∨ w=10 ∨ w=11 ∨ w=12 ∨ w=13 ∨ w=14 ∨ w=15 ∨ w=16 ∨ w=17 ∨ w=18 := by omega
  have ac : a=0 ∨ a=1 := by omega
  rcases wc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases ac with rfl | rfl <;> omega

private theorem zero_bound (z a : Nat) (hz : z≤18) (ha : a≤1) :
    z%10+(z+a)/10≤10 := by
  have hq : (z+a)/10≤1 := by omega
  have hr := Nat.mod_lt z (by decide : 0<10)
  omega

private theorem incompatible_bounds (z : Nat) (hlo : 11≤z) (hhi : z≤10) : False := by omega

private theorem seven_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 7≤width)
    (p w z : Nat) (hp : p=4 ∨ p=13)
    (hentry : (rows.getD (base+76) []).take 7=[1,2,0,4,p,w,z]) : False := by
  let a6 := highCarryAt (rows.getD (base+76) []) (scalarCarry (base+76)) 6
  let a7 := highCarryAt (rows.getD (base+76) []) (scalarCarry (base+76)) 7
  have entry6 : (rows.getD (base+76) []).take 6=[1,2,0,4,p,w] := by
    have h := congrArg (fun q : List Nat => q.take 6) hentry
    simpa only [List.take_take] using h
  have e6 := caps_late_partial_edge width rows hc base hb
    76 (by decide) (by decide) 6 (by decide) (by omega)
  have e7 := caps_late_partial_edge width rows hc base hb
    76 (by decide) (by decide) 7 (by decide) hw
  have f6 := partial_edge_forward 76 _ _ a6 e6
  have f7 := partial_edge_forward 76 _ _ a7 e7
  have raw6 : (rows.getD (base+77) []).take 5=step 76 [1,2,0,4,p,w] a6 := by
    have h := f6.2
    change (rows.getD (base+77) []).take 5=
      step 76 ((rows.getD (base+76) []).take 6) a6 at h
    rw [entry6] at h
    exact h
  have raw7 : (rows.getD (base+77) []).take 6=step 76 [1,2,0,4,p,w,z] a7 := by
    have h := f7.2
    change (rows.getD (base+77) []).take 6=
      step 76 ((rows.getD (base+76) []).take 7) a7 at h
    rw [hentry] at h
    exact h
  have source7 := e7
  simp only [partialEdgeB,Bool.and_eq_true,decide_eq_true_eq] at source7
  rcases source7 with ⟨⟨⟨⟨⟨⟨_,_⟩,hsrc⟩,_⟩,_⟩,_⟩,_⟩
  have wb : w≤18 := by
    have hm : w∈(rows.getD (base+76) []).take 7 := by rw [hentry]; simp
    exact of_decide_eq_true (List.all_eq_true.mp hsrc w hm)
  have zb : z≤18 := by
    have hm : z∈(rows.getD (base+76) []).take 7 := by rw [hentry]; simp
    exact of_decide_eq_true (List.all_eq_true.mp hsrc z hm)
  have col76 : (rows.getD (base+76) []).getD 6 0=z := by
    have h : ((rows.getD (base+76) []).take 7).getD 6 0=z :=
      congrArg (fun q : List Nat => q.getD 6 0) hentry
    rw [take_getD _ 7 6 (by decide)] at h
    exact h
  have len76 := (caps_head_data width rows hc (base+76) (by omega)).source_length
  have rec76 : a6=(z+a7)/10 := by
    have h := highCarryAt_eq (rows.getD (base+76) []) (scalarCarry (base+76)) 6 (by omega)
    change a6=((rows.getD (base+76) []).getD 6 0+a7)/10 at h
    rw [col76] at h
    exact h
  rcases hp with rfl | rfl
  · rw [step76_three_four 4 w a6 (Or.inr rfl) wb f6.1] at raw6
    have selected := caps_phase77_3248_fifth_selected width rows hc base hb (by omega)
      (w%10+4+(w+a6)/10) (four_lower w a6) raw6
    have w0 := four_gate w a6 wb f6.1 selected.1
    rw [w0,zero_seventh_step76 z a7 zb f7.1] at raw7
    have lower := caps_phase77_3248_sixth_lower width rows hc base hb (by omega)
      4 (z%10+(z+a7)/10) (by decide) raw7
    exact incompatible_bounds _ lower (zero_bound z a7 zb f7.1)
  · rw [thirteen_step76_general w a6 wb f6.1] at raw6
    have selected := caps_phase77_3248_fifth_selected width rows hc base hb (by omega)
      ((w+1)%10+3+(w+a6)/10) (thirteen_lower w a6) raw6
    rcases thirteen_gate w a6 wb f6.1 selected.1 with w0 | ⟨w9,aone⟩
    · rw [w0,thirteen_zero_seventh_step76 z a7 zb f7.1] at raw7
      have lower := caps_phase77_3248_sixth_lower width rows hc base hb (by omega)
        4 (z%10+(z+a7)/10) (by decide) raw7
      exact incompatible_bounds _ lower (zero_bound z a7 zb f7.1)
    · rw [w9,nine_step76_of_carry z a7 zb f7.1 (rec76.symm.trans aone)] at raw7
      have lower := caps_phase77_3248_sixth_lower width rows hc base hb (by omega)
        4 ((z+1)%10) (by decide) raw7
      exact incompatible_bounds _ lower (Nat.le_of_lt (Nat.mod_lt _ (by decide : 0<10)))

theorem caps_phase76_1204_four_thirteen_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 7≤width)
    (p : Nat) (hp : p=4 ∨ p=13)
    (hentry : (rows.getD (base+76) []).take 5=[1,2,0,4,p]) : False := by
  let w := (rows.getD (base+76) []).getD 5 0
  let z := (rows.getD (base+76) []).getD 6 0
  have len76 := (caps_head_data width rows hc (base+76) (by omega)).source_length
  have entry6 : (rows.getD (base+76) []).take 6=[1,2,0,4,p,w] := by
    have h := take_succ_getD (rows.getD (base+76) []) 5 (by omega)
    rw [hentry] at h
    exact h
  have entry7 : (rows.getD (base+76) []).take 7=[1,2,0,4,p,w,z] := by
    have h := take_succ_getD (rows.getD (base+76) []) 6 (by omega)
    rw [entry6] at h
    exact h
  exact seven_excluded width rows hc base hb hw p w z hp entry7

theorem caps_phase76_12044_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 7≤width)
    (hentry : (rows.getD (base+76) []).take 5=[1,2,0,4,4]) : False :=
  caps_phase76_1204_four_thirteen_excluded width rows hc base hb hw 4 (Or.inl rfl) hentry

theorem caps_phase76_120413_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 7≤width)
    (hentry : (rows.getD (base+76) []).take 5=[1,2,0,4,13]) : False :=
  caps_phase76_1204_four_thirteen_excluded width rows hc base hb hw 13 (Or.inr rfl) hentry

#print axioms caps_phase76_1204_four_thirteen_excluded
#print axioms caps_phase76_12044_excluded
#print axioms caps_phase76_120413_excluded
end W20ScalarT240.Terminal76FourThirteenClosed
