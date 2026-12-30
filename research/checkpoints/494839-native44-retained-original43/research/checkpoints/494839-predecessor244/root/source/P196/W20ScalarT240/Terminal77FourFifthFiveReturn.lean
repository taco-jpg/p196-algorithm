import P196.W20ScalarT240.Terminal77FourFifthFiveAlgebra
import P196.W20ScalarT240.Terminal0SixElevenFifth
import P196.W20ScalarT240.LatePrefixBoundary
import P196.W20ScalarT240.LatePrefixTransport
import P196.W20ScalarT240.ColumnNormalization

/-! The same actual Q77 prefix32485 returns the early prefix1736119. -/
namespace W20ScalarT240.Terminal77FourFifthFiveReturn
open ColumnNormalization ExceptionalPrefix ActualPrefixForward LatePrefixTransport
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

private theorem take_getD (q : List Nat) (n i : Nat) (hi : i<n) :
    (q.take n).getD i 0=q.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte]

theorem caps_phase77_32485_nine_of_return
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 5≤width)
    (hentry : (rows.getD (base+77) []).take 5=[3,2,4,8,5])
    (hrequired : highCarryAt (rows.getD (base+79) [])
      (scalarCarry (base+79)) 4=0) :
    highCarryAt (rows.getD (base+77) []) (scalarCarry (base+77)) 5=1 ∧
    highCarryAt (rows.getD (base+79) []) (scalarCarry (base+79)) 5=0 ∧
    (rows.getD ((base+80)%240) []).take 5=[17,3,6,11,9] := by
  let b := highCarryAt (rows.getD (base+77) []) (scalarCarry (base+77)) 5
  let c := highCarryAt (rows.getD (base+78) []) (scalarCarry (base+78)) 5
  let e := highCarryAt (rows.getD (base+79) []) (scalarCarry (base+79)) 5
  let w := (9+b)%10+(8+b+e)%10
  have e77 := caps_late_partial_edge width rows hc base hb
    77 (by decide) (by decide) 5 (by decide) hw
  have e78 := caps_late_partial_edge width rows hc base hb
    78 (by decide) (by decide) 5 (by decide) hw
  have e79 := LatePrefixBoundary.caps_phase79_partial_edge width rows hc base hb
    5 (by decide) hw
  have f77 := partial_edge_forward 77 _ _ b e77
  have f78 := partial_edge_forward 78 _ _ c e78
  have f79 := partial_edge_forward 79 _ _ e e79
  have q78 : (rows.getD (base+78) []).take 5=[7,4,8,16,10+b] := by
    have h := f77.2
    change (rows.getD (base+78) []).take 5=
      step 77 ((rows.getD (base+77) []).take 5) b at h
    rw [hentry,five_step77 b f77.1] at h
    exact h
  have q79 : (rows.getD (base+79) []).take 5=[8,11,12,15,8+b] := by
    have h := f78.2
    change (rows.getD (base+79) []).take 5=
      step 78 ((rows.getD (base+78) []).take 5) c at h
    rw [q78,five_step78 b c f77.1 f78.1] at h
    exact h
  have fifth : (rows.getD (base+79) []).getD 4 0=8+b := by
    have h : ((rows.getD (base+79) []).take 5).getD 4 0=8+b :=
      congrArg (fun q : List Nat => q.getD 4 0) q79
    rw [take_getD _ 5 4 (by decide)] at h
    exact h
  have len79 := (caps_head_data width rows hc (base+79) (by omega)).source_length
  have cut : 0=(8+b+e)/10 := by
    have h : highCarryAt (rows.getD (base+79) []) (scalarCarry (base+79)) 4=
        ((rows.getD (base+79) []).getD 4 0+e)/10 :=
      highCarryAt_eq (rows.getD (base+79) []) (scalarCarry (base+79)) 4 (by omega)
    rw [fifth,hrequired] at h
    exact h
  have q80 : (rows.getD ((base+80)%240) []).take 5=[17,3,6,11,w] := by
    have h := f79.2
    change (rows.getD ((base+80)%240) []).take 5=
      step 79 ((rows.getD (base+79) []).take 5) e at h
    rw [q79,five_step79 b e f77.1 f79.1,←cut,Nat.add_zero] at h
    exact h
  have wb : w≤18 := by
    have m1 := Nat.mod_lt (9+b) (by decide : 0<10)
    have m2 := Nat.mod_lt (8+b+e) (by decide : 0<10)
    dsimp [w]
    omega
  have cover := Terminal0SixElevenFifth.caps_next_base_173611_fifth_cover
    width rows hc base hb hw w wb q80
  have gate := five_return_gate b e f77.1 f79.1 cut cover
  refine ⟨gate.1,gate.2.1,?_⟩
  have w9 : w=9 := gate.2.2
  simpa only [w9] using q80

theorem caps_phase76_12044_one_ten_nine_of_return
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 6≤width)
    (d : Nat) (hd : d=1 ∨ d=10)
    (hentry : (rows.getD (base+76) []).take 6=[1,2,0,4,4,d])
    (hrequired : highCarryAt (rows.getD (base+79) [])
      (scalarCarry (base+79)) 4=0) :
    highCarryAt (rows.getD (base+77) []) (scalarCarry (base+77)) 5=1 ∧
    highCarryAt (rows.getD (base+79) []) (scalarCarry (base+79)) 5=0 ∧
    (rows.getD ((base+80)%240) []).take 5=[17,3,6,11,9] := by
  let a := highCarryAt (rows.getD (base+76) []) (scalarCarry (base+76)) 6
  have e76 := caps_late_partial_edge width rows hc base hb
    76 (by decide) (by decide) 6 (by decide) hw
  have f76 := partial_edge_forward 76 _ _ a e76
  have q77 : (rows.getD (base+77) []).take 5=[3,2,4,8,5] := by
    have h := f76.2
    change (rows.getD (base+77) []).take 5=
      step 76 ((rows.getD (base+76) []).take 6) a at h
    rw [hentry,five_step76 d a hd f76.1] at h
    exact h
  exact caps_phase77_32485_nine_of_return width rows hc base hb (by omega) q77 hrequired

#print axioms caps_phase77_32485_nine_of_return
#print axioms caps_phase76_12044_one_ten_nine_of_return
end W20ScalarT240.Terminal77FourFifthFiveReturn
