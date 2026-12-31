import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! Complete phase30 tail obstruction. A source beginning at least8
with reverse inlet1/value0 has a large first aligned cell. Its literal
outer0/base8 padded map cannot have target reverse inlet0/value0.
No nonempty source-tail assumption or source/image carry equality is used.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581DSourceNinePhaseThirtyTailObstruction

private theorem source_decimal (s v : Nat)
    (h : (8+s+v)/10=0) :
    (8+s)/10=0 ∧ (8+s)%10=8+s ∧
      (8+s+v)%10=8+s+v ∧
      16≤16+2*s+v ∧ 16+2*s+v≤18 ∧
      (8+s)+(8+s+v)=16+2*s+v := by
  constructor
  · omega
  constructor
  · omega
  constructor
  · omega
  constructor
  · omega
  constructor <;> omega

private theorem image_decimal (g u : Nat)
    (hglo : 16≤g) (hghi : g≤18) (hu : u≤1) :
    (g+u)/10=1 ∧ 15≤g%10+9 := by
  constructor <;> omega

private theorem reverse_zero_head_impossible (y q : Nat)
    (hy : 10≤y) (h : (y+q)/10=0) : False := by
  omega

theorem phase30_eight_tail_reverse_zero_impossible
    (T W : List Nat) (s : Nat)
    (hReverse : exitCarry ((8+s)::T).reverse 1=0)
    (hImage : bounded (aligned ((8+s)::T) 0 1))
    (hTarget : exitCarry W.reverse 0=0)
    (hMap : paddedScan (aligned ((8+s)::T) 0 1) 0 0
      (8+exitCarry (aligned ((8+s)::T) 0 1).reverse 0) 2=W) :
    False := by
  let v := exitCarry T.reverse 1
  have hSource : (8+s+v)/10=0 := by
    simpa only [List.reverse_cons,exit_append,exitCarry,v] using hReverse
  have hDigits := source_decimal s v hSource
  let g := 16+2*s+v
  let G := aligned T 0 1
  have hForm : aligned ((8+s)::T) 0 1=g::G := by
    simpa only [aligned_cons,Nat.add_zero,hDigits.1,hDigits.2.1,
      hDigits.2.2.1,hDigits.2.2.2.2.2,g,G,v]
  have hG : bounded G := fun x hx => hImage x
    (by rw [hForm]; exact List.mem_cons_of_mem g hx)
  let u := exitCarry G.reverse 0
  have hu : u≤1 := exit_bound G.reverse 0 (by decide)
    (fun x hx => hG x (List.mem_reverse.mp hx))
  have hCarry := image_decimal g u hDigits.2.2.2.1 hDigits.2.2.2.2.1 hu
  have hWhole : exitCarry (aligned ((8+s)::T) 0 1).reverse 0=1 := by
    simpa only [hForm,List.reverse_cons,exit_append,exitCarry,u]
      using hCarry.1
  have hFull : paddedScan (g::G) 0 0 9 2=W := by
    have hh := hMap
    rw [hWhole,hForm] at hh
    simpa only [Nat.reduceAdd] using hh
  let U := paddedScan G (g/10) 0 ((g+u)%10) 2
  have hWord : W=(g%10+9)::U := by
    simpa only [padded_scan_cons,Nat.add_zero,u,U] using hFull.symm
  have hZero : (g%10+9+exitCarry U.reverse 0)/10=0 := by
    simpa only [hWord,List.reverse_cons,exit_append,exitCarry] using hTarget
  exact reverse_zero_head_impossible (g%10+9) (exitCarry U.reverse 0)
    (Nat.le_trans (by decide : 10≤15) hCarry.2) hZero

end B581DSourceNinePhaseThirtyTailObstruction
end UniformCapLeftTailDynamics
#print axioms UniformCapLeftTailDynamics.B581DSourceNinePhaseThirtyTailObstruction.phase30_eight_tail_reverse_zero_impossible
