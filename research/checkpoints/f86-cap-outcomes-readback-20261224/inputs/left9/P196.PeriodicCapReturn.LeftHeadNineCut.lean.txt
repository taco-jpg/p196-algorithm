import P196.PeriodicCapReturn.LeftHeadNinePhysical

namespace PeriodicCapReturn.LeftHeadNine
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PeriodicCapGluing
set_option Elab.async false
set_option maxRecDepth 1000
set_option maxHeartbeats 4000000

def CutSecond (x b : Nat) : Prop :=
  (x=9 ∧ b=1) ∨ x=10 ∨ x=11 ∨ x=12 ∨ (x=14 ∧ b=1) ∨
    x=15 ∨ x=16 ∨ (x=17 ∧ b=0)

private theorem trace_last
    {a9 a10 a11 a12 a13 a14 a15 b9 b11 b13 b15 : Nat}
    (h : Trace a9 a10 a11 a12 a13 a14 a15 b9 b11 b13 b15) :
    a15=11 ∧ b15=1 := by
  simp only [Trace,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h
  all_goals
    have ha := congrArg (fun L : List Nat => L.getD 6 0) h
    have hb := congrArg (fun L : List Nat => L.getD 10 0) h
    constructor
    · simpa using ha
    · simpa using hb

private theorem cut_second_head {f : CapFrame} {a x z : Nat} {A Z : List Nat}
    (h : Accept f (a::x::A) (z::Z))
    (hl : f.lowIn=0) (hh0 : f.highLeft0=[])
    (hh1 : f.highLeft1=[]) (ht : f.targetLeft=[3]) :
    z=(x+a/10)%10+(x+exitCarry A.reverse f.highIn)%10 := by
  have hw := congrArg (fun L : List Nat => L.tail.headD 0) h.2.2.1
  simpa only [frameWindow,hl,hh0,hh1,ite_self,ht,odd_window,
    aligned_cons,List.cons_append,List.nil_append,List.tail_cons,
    List.headD_cons,Nat.add_zero] using hw.symm

private theorem cut_second_arithmetic (x b z : Nat)
    (hx : x≤18) (hb : b≤1) (hp : (x+b)/10=1)
    (he : z=(x+1)%10+(x+b)%10)
    (hz : z≤6 ∨ (10≤z ∧ z≤15)) : CutSecond x b := by
  unfold CutSecond
  by_cases h : x<10
  · omega
  · rcases hz with hz|hz <;> omega

/-- The same complete edges also restrict the second source coefficient
at the phase15 cut, including its actual deeper reverse exit. -/
theorem actual_cut15_second
    (W : Nat → ResetTile) (a : Nat → Nat) (A : Nat → List Nat)
    (h : ∀ t, 9≤t → t≤18 → Accept (ResetTiles.leftFrameAt W t)
      (a t::A t) (a (t+1)::A (t+1)))
    (x : Nat) (B : List Nat) (hA : A 15=x::B) :
    CutSecond x (exitCarry B.reverse (ResetTiles.leftFrameAt W 15).highIn) := by
  have ht := actual_trace9 W a A (fun t hl hu=>h t hl (by omega))
  have hc := actual_after_cut W a A (fun t hl hu=>h t (by omega) hu)
  have hl := trace_last ht.1
  have h15 := h 15 (by decide) (by decide)
  rw [hl.1,hA] at h15
  have hx : x≤18 := h15.1 x (by simp)
  have hb : exitCarry B.reverse (ResetTiles.leftFrameAt W 15).highIn≤1 :=
    exit_bound _ _ (Dynamics.left_shape W 15).highIn
      (fun y hy=>h15.1 y
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_reverse.mp hy))))
  have hp := hl.2
  change exitCarry (A 15).reverse (ResetTiles.leftFrameAt W 15).highIn=1 at hp
  rw [hA,high_cons] at hp
  have he := cut_second_head h15 rfl rfl rfl rfl
  change a 16=(x+1)%10+(x+exitCarry B.reverse
    (ResetTiles.leftFrameAt W 15).highIn)%10 at he
  exact cut_second_arithmetic x _ (a 16) hx hb hp he hc.1

#print axioms actual_cut15_second
end PeriodicCapReturn.LeftHeadNine
