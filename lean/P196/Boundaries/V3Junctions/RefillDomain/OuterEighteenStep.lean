import P196.Boundaries.V3Junctions.RefillDomain.OuterEighteen
import P196.Boundaries.V3Junctions.NeutralChannel.PairedPrefix

/-! A sufficient next LEFT port for the source-derived head18 class.
The remaining suffix is arbitrary and bounded. The actual RIGHT exit is
retained; this one-pair transport is not a closed returning class. -/
namespace V3RefillDomain.OuterEighteenStep
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel V3NeutralChannel.PairedPrefix
open V3ReturnContract.OuterPort V3RefillDomain.OuterEighteen
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

def nextEven (y : Nat) (D : List Nat) : List Nat := evenWhole 8 (18::y::D)
def nextInlet (y : Nat) (D : List Nat) : Nat :=
  (norm 10 ((nextEven y D).drop 2).reverse 0).2

private theorem next_even_shape (y : Nat) (D : List Nat)
    (hy0 : 16≤y) (hy1 : y≤18) (hD : ∀ v ∈ D, v≤18) :
    nextEven y D=13::y::(nextEven y D).drop 2 := by
  have hDr : ∀ v ∈ D.reverse, v≤18 := by
    intro v hv; exact hD v (List.mem_reverse.mp hv)
  have he := norm_carry_le_one 10 (by decide) D.reverse 1 hDr (by decide)
  have hdiv : (y+(norm 10 D.reverse 1).2)/10=1 := by omega
  have hmod : (y+1)%10=y-9 := by omega
  have hd : rightCarry 8=1 := by decide +kernel
  have hu : mwcU 10 (B 8) (U 8)=1 := by decide +kernel
  have hx : (norm 10 (U 8).reverse 1).1.headD 0=4 := by decide +kernel
  have hp : (nextEven y D).take 2=[13,y] := by
    simp only [nextEven,evenWhole,List.reverse_cons,norm_append,norm_cons,norm_nil,
      hu,hd,hdiv,hx,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,
      List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
      List.singleton_append,List.zipWith_cons_cons,List.take_succ_cons,List.take_zero,hmod]
    have hy : y-9+9=y := by omega
    rw [hy]
  simpa only [hp,List.cons_append,List.nil_append] using
    (List.take_append_drop 2 (nextEven y D)).symm

private theorem next_bound (y : Nat) (D : List Nat) : ∀ v ∈ nextEven y D, v≤18 :=
  evenWhole_bounded _ _

private theorem next_inlet_le (y : Nat) (D : List Nat) : nextInlet y D≤1 := by
  apply norm_carry_le_one 10 (by decide) _ 0 _ (by decide)
  intro v hv
  exact next_bound y D v (List.mem_of_mem_drop (List.mem_reverse.mp hv))

private theorem next_high_exit (y : Nat) (D : List Nat)
    (hy0 : 16≤y) (hy1 : y≤18) (hD : ∀ v ∈ D, v≤18) :
    mweJb 10 (B 9) (U 9) (nextEven y D) (V 9) (C 9)=
      P8UniversalPump.highCarry (phase 9) := by
  have hK := next_even_shape y D hy0 hy1 hD
  have he := next_inlet_le y D
  have hdiv : (y+nextInlet y D)/10=1 := by omega
  have hd : rightCarry 9=0 := by decide +kernel
  have hh : P8UniversalPump.highCarry (phase 9)=1 := by decide +kernel
  have heq : nextInlet y D=(norm 10 ((nextEven y D).drop 2).reverse 0).2 := rfl
  unfold mweJb
  rw [right_carry 9 (nextEven y D) (next_bound y D),hd,hK]
  simp only [List.reverse_cons,norm_append,norm_cons,norm_nil,←heq,hdiv,hh,
    Nat.reduceAdd,Nat.reduceDiv]

/-- The returned large neighbor is preserved by the even step. The next
odd prefix is determined by the actual remainder of that complete even
successor, rather than by a separately chosen inlet. -/
theorem eighteen_pair_prefix (y : Nat) (D : List Nat)
    (hy0 : 16≤y) (hy1 : y≤18) (hD : ∀ v ∈ D, v≤18) :
    (nextEven y D).take 2=[13,y] ∧
      (oddWhole 9 (nextEven y D)).take 2=[8,2*y-19+nextInlet y D] ∧
      nextInlet y D≤1 := by
  have hK := next_even_shape y D hy0 hy1 hD
  have he := next_inlet_le y D
  have hdiv : (y+nextInlet y D)/10=1 := by omega
  have hm0 : (y+1)%10=y-9 := by omega
  have hm1 : (y+nextInlet y D)%10=y-10+nextInlet y D := by omega
  have hd : rightCarry 9=0 := by decide +kernel
  have hu : mwcU 10 (B 9) (U 9)=1 := by decide +kernel
  have heq : nextInlet y D=(norm 10 ((nextEven y D).drop 2).reverse 0).2 := rfl
  refine ⟨?_,?_,he⟩
  · rw [hK]
    simp
  · rw [hK]
    simp only [oddWhole,oddMiddle,List.reverse_cons,norm_append,norm_cons,norm_nil,
      hu,hd,←heq,hdiv,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,
      List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
      List.singleton_append,List.zipWith_cons_cons,List.take_succ_cons,List.take_zero,hm0,hm1]
    congr 2
    omega

/-- For every bounded remainder, the source-derived head18/large-neighbor
class supplies the complete next odd LEFT port. The remaining physical
condition is exactly the actual RIGHT low exit; no RIGHT cap return is
implicitly asserted. -/
theorem eighteen_odd_splice_iff (y : Nat) (D : List Nat)
    (hy0 : 16≤y) (hy1 : y≤18) (hD : ∀ v ∈ D, v≤18) :
    (mwNextJ 10 (B 9) (U 9) (nextEven y D) (V 9) (C 9)=
      U 10++(oddWhole 9 (nextEven y D)++V 10)) ↔
      mweJ 10 (B 9) (U 9) (nextEven y D)=0 := by
  have hh := next_high_exit y D hy0 hy1 hD
  have h := odd_splice_iff 9 (nextEven y D) (oddWhole 9 (nextEven y D))
    (by decide) (next_bound y D)
  simpa only [Nat.reduceAdd,hh,oddWhole,true_and,and_true] using h

#print axioms eighteen_pair_prefix
#print axioms eighteen_odd_splice_iff
end V3RefillDomain.OuterEighteenStep
