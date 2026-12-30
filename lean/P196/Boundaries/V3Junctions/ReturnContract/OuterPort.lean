import P196.Boundaries.V3Junctions.SourceConnection.WeakRefill
import P196.Boundaries.V3Junctions.SourceConnection.LeftPort

/-! Exact outer-port residual for the phase4 producer/refill block.
Both carries below are computed from complete literal successor remainders.
The relation is sufficient for this block; it is not claimed invariant. -/
namespace V3ReturnContract.OuterPort
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel V3ComplementBuffer.Transport V3ComplementBuffer.Buffer
open V3ComplementBuffer.Boundary V3RefillFibre.BufferedPair V3SourceConnection.WeakRefill
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def source (A : List Nat) : List Nat := 2::A
def firstMiddle (A : List Nat) : List Nat := middle 4 (source A)
def firstWhole (A : List Nat) : List Nat := firstMiddle A++buffer 5
def firstCarry (A : List Nat) : Nat := (norm 10 (firstWhole A).tail.reverse 1).2
def qPrefix (A : List Nat) : List Nat := returnedPrefix 4 (source A)
def finalMiddle (A : List Nat) : List Nat := weakMiddle 6 (balancedPrefix 4 (source A))
def secondCarry (A : List Nat) : Nat := (norm 10 (finalMiddle A).tail.reverse 1).2
def finishPrefix (A : List Nat) : List Nat := repairedPrefix 6 (balancedPrefix 4 (source A))
def firstPort (A : List Nat) : Prop :=
  leftPort 5 (norm 10 (secondPrefix 4 (source A)).reverse
    (1-exitLow 5 [2,5,4,6,5,2])).2=U 6
def secondPort (A : List Nat) : Prop :=
  leftPort 7 (norm 10 (finalMiddle A++buffer 7).reverse
    (1-exitLow 7 [15,6,9,11,4,5])).2=U 8

private theorem append_bound (X Y : List Nat)
    (hX : ∀ v ∈ X, v≤18) (hY : ∀ v ∈ Y, v≤18) :
    ∀ v ∈ X++Y, v≤18 := by
  intro v hv
  rcases List.mem_append.mp hv with hv | hv
  · exact hX v hv
  · exact hY v hv

private theorem buffer_bound (t : Nat) : ∀ v ∈ buffer t, v≤18 := by
  intro v hv
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hv
  omega

private theorem odd_bound (t d : Nat) (X : List Nat) :
    ∀ v ∈ leftOdd t X d, v≤18 := by
  apply Agent2Exterior.zip_digit_bound
  · intro v hv
    have h := norm_digit_lt 10 (by decide) X (mwcU 10 (B t) (U t)) v hv
    omega
  · intro v hv
    have h := norm_digit_lt 10 (by decide) X.reverse d v (List.mem_reverse.mp hv)
    omega

private theorem first_middle_bound (A : List Nat) : ∀ v ∈ firstMiddle A, v≤18 :=
  V3NeutralChannel.Recharge.leftPrefix_bounded _ _ _
private theorem first_whole_bound (A : List Nat) : ∀ v ∈ firstWhole A, v≤18 :=
  append_bound _ _ (first_middle_bound A) (buffer_bound 5)
private theorem q_bound (A : List Nat) : ∀ v ∈ qPrefix A, v≤18 := odd_bound _ _ _
private theorem final_middle_bound (A : List Nat) : ∀ v ∈ finalMiddle A, v≤18 :=
  append_bound _ _ (V3NeutralChannel.Recharge.leftPrefix_bounded _ _ _)
    (by intro v hv; exact buffer_bound 7 v (List.mem_of_mem_drop hv))

private theorem first_carry_le (A : List Nat) : firstCarry A≤1 := by
  apply norm_carry_le_one 10 (by decide) _ 1 _ (by decide)
  intro v hv
  exact first_whole_bound A v (List.mem_of_mem_tail (List.mem_reverse.mp hv))
private theorem second_carry_le (A : List Nat) : secondCarry A≤1 := by
  apply norm_carry_le_one 10 (by decide) _ 1 _ (by decide)
  intro v hv
  exact final_middle_bound A v (List.mem_of_mem_tail (List.mem_reverse.mp hv))

private theorem prefix_head (t x w : Nat) (D : List Nat) :
    (V3NeutralChannel.Recharge.leftPrefix t (x::D) w).headD 0 =
      (x+mwcU 10 (B t) (U t))%10 +
        (norm 10 (U t).reverse ((x+(norm 10 D.reverse (w/10)).2)/10)).1.headD 0 := by
  simp [V3NeutralChannel.Recharge.leftPrefix,List.reverse_cons,
    norm_append,norm_cons,norm_nil]

private theorem odd_head_append (t x d : Nat) (D T : List Nat) :
    (leftOdd t (x::D) d++T).headD 0 =
      (x+mwcU 10 (B t) (U t))%10+(x+(norm 10 D.reverse d).2)%10 := by
  simp [leftOdd,List.reverse_cons,norm_append,norm_cons,norm_nil]

private theorem odd_head (t x d : Nat) (D : List Nat) :
    (leftOdd t (x::D) d).headD 0 =
      (x+mwcU 10 (B t) (U t))%10+(x+(norm 10 D.reverse d).2)%10 := by
  simpa only [List.append_nil] using odd_head_append t x d D []

private theorem first_middle_head (A : List Nat) (hA : ∀ v ∈ A, v≤18) :
    (firstMiddle A).headD 0=3 := by
  have hAr : ∀ v ∈ A.reverse, v≤18 := by
    intro v hv; exact hA v (List.mem_reverse.mp hv)
  have hc := norm_carry_le_one 10 (by decide) A.reverse 0 hAr (by decide)
  have hc0 : (2+(norm 10 A.reverse 0).2)/10=0 := by omega
  have hb : (buffer 4).headD 0=8 := by decide +kernel
  have hu : mwcU 10 (B 4) (U 4)=0 := by decide +kernel
  have hh : (norm 10 (U 4).reverse 0).1.headD 0=1 := by decide +kernel
  simp only [firstMiddle,source,middle,prefix_head,hb,Nat.reduceDiv,hu,hc0,hh]

private theorem q_head (A : List Nat) (hA : ∀ v ∈ A, v≤18) :
    (qPrefix A).headD 0=7+firstCarry A := by
  have hm := first_middle_head A hA
  have hc := first_carry_le A
  have hu : mwcU 10 (B 5) (U 5)=1 := by decide +kernel
  cases hw : firstMiddle A with
  | nil => simp [hw] at hm
  | cons x D =>
    have hx : x=3 := by simpa only [hw,List.headD_cons] using hm
    subst x
    have hQ : qPrefix A=leftOdd 5 (3::(D++buffer 5)) 1 := by
      change leftOdd 5 (firstMiddle A++buffer 5) 1=_
      rw [hw,List.cons_append]
    have hd : firstCarry A=(norm 10 (D++buffer 5).reverse 1).2 := by
      simp only [firstCarry,firstWhole,hw,List.cons_append,List.tail_cons]
    rw [hQ,odd_head,hu,← hd]
    omega

private theorem first_normal_exit (A : List Nat) (hA : ∀ v ∈ A, v≤18) :
    (norm 10 (firstMiddle A).reverse 1).2=0 := by
  have hm := first_middle_head A hA
  cases hw : firstMiddle A with
  | nil => simp [hw] at hm
  | cons x D =>
    have hx : x=3 := by simpa only [hw,List.headD_cons] using hm
    have hD : ∀ v ∈ D.reverse, v≤18 := by
      intro v hv
      exact first_middle_bound A v (by rw [hw]; simp [List.mem_reverse.mp hv])
    have hc := norm_carry_le_one 10 (by decide) D.reverse 1 hD (by decide)
    simp only [hw,List.reverse_cons,norm_append,norm_cons,norm_nil,hx]
    omega

private theorem middle_reassociation (A : List Nat) :
    finalMiddle A=middle 6 (qPrefix A) := by
  have hb : ∀ v ∈ [2,5,4,6,5,2], v≤18 := by simp
  have hp : capPort 5 [2,5,4,6,5,2]=V 6 := by decide +kernel
  have hq := balanced_return_weak 4 (source A) [2,5,4,6,5,2]
    (by decide) hb hp
  change qPrefix A=balancedPrefix 4 (source A)++weak 6 at hq
  have hbal : ∀ v ∈ balancedPrefix 4 (source A), v≤18 := by
    intro v hv
    exact q_bound A v (by rw [hq]; exact List.mem_append_left _ hv)
  have hR : ∀ v ∈ [5,10,8,12,10,4,10,10]++[4], v≤18 := by simp
  have hpR : capPort 6 ([5,10,8,12,10,4,10,10]++[4])=V 7 := by decide +kernel
  have hf : exitLow 6 ([5,10,8,12,10,4,10,10]++[4])=0 := by decide +kernel
  have h := even_weak_transport 6 4 (balancedPrefix 4 (source A))
    [5,10,8,12,10,4,10,10] (by decide) hbal hR hpR
  rw [← hq] at h
  have hv : (buffer 6).headD 0=14 := by decide +kernel
  simpa only [finalMiddle,evenPrefix,hf,Nat.sub_zero,Nat.reduceSub,
    middle,V3NeutralChannel.Recharge.leftPrefix,hv,Nat.reduceDiv] using h.symm

private theorem final_middle_head (A : List Nat) (hA : ∀ v ∈ A, v≤18) :
    (finalMiddle A).headD 0=8+firstCarry A := by
  have hq := q_head A hA
  have hd := first_carry_le A
  have hu : mwcU 10 (B 6) (U 6)=0 := by decide +kernel
  have hh : (norm 10 (U 6).reverse 0).1.headD 0=1 := by decide +kernel
  have hb : (buffer 6).headD 0=14 := by decide +kernel
  rw [middle_reassociation]
  cases hw : qPrefix A with
  | nil => simp [hw] at hq; omega
  | cons x D =>
    have hx : x=7+firstCarry A := by simpa only [hw,List.headD_cons] using hq
    have hD : ∀ v ∈ D.reverse, v≤18 := by
      intro v hv
      exact q_bound A v (by rw [hw]; simp [List.mem_reverse.mp hv])
    have hc := norm_carry_le_one 10 (by decide) D.reverse 1 hD (by decide)
    have hx0 : (x+(norm 10 D.reverse 1).2)/10=0 := by omega
    have hxm : x%10=x := by omega
    simp only [hw,middle,prefix_head,hb,Nat.reduceDiv,hu,hx0,hh,Nat.add_zero,hxm]
    omega

private theorem final_normal_exit (A : List Nat) (hA : ∀ v ∈ A, v≤18) :
    (norm 10 (finalMiddle A).reverse 1).2=(8+firstCarry A+secondCarry A)/10 := by
  have hm := final_middle_head A hA
  cases hw : finalMiddle A with
  | nil => simp [hw] at hm; omega
  | cons x D =>
    have hx : x=8+firstCarry A := by simpa only [hw,List.headD_cons] using hm
    simp only [hw,List.reverse_cons,norm_append,norm_cons,norm_nil,
      secondCarry,hw,List.tail_cons,hx]

theorem block_first_port (A : List Nat) (hA : ∀ v ∈ A, v≤18) : firstPort A := by
  have hm := append_bound _ _ (first_middle_bound A) (buffer_bound 5)
  have hr : ∀ v ∈ [2,5,4,6,5,2], v≤18 := by simp
  have hp : capPort 5 [2,5,4,6,5,2]=V 6 := by decide +kernel
  have h := V3SourceConnection.LeftPort.odd_buffer_port_iff 5
    (firstMiddle A++buffer 5) [2,5,4,6,5,2] (by decide) hm hr hp
  apply h.mpr
  have hb : (norm 10 (buffer 5).reverse 1).2=1 := by decide +kernel
  have hh : P8UniversalPump.highCarry (phase 5)=0 := by decide +kernel
  simpa only [List.reverse_append,norm_append,hb,hh] using first_normal_exit A hA

/-- Exact obstruction using the two actual correlated remainders. -/
theorem block_second_port_iff (A : List Nat) (hA : ∀ v ∈ A, v≤18) :
    secondPort A ↔ firstCarry A+secondCarry A≤1 := by
  have hr : ∀ v ∈ [15,6,9,11,4,5], v≤18 := by simp
  have hp : capPort 7 [15,6,9,11,4,5]=V 8 := by decide +kernel
  have h := V3SourceConnection.LeftPort.odd_buffer_port_iff 7
    (finalMiddle A) [15,6,9,11,4,5] (by decide) (final_middle_bound A) hr hp
  have hh : P8UniversalPump.highCarry (phase 7)=0 := by decide +kernel
  change secondPort A ↔ _ at h
  rw [hh,final_normal_exit A hA] at h
  have hd := first_carry_le A
  have hf := second_carry_le A
  constructor
  · intro hp; have hz := h.mp hp; omega
  · intro hc; apply h.mpr; omega

/-- An accepted block can return heads16,17,18. No single literal band
head is silently imposed at the target. -/
theorem finish_head_of_ports (A : List Nat) (hA : ∀ v ∈ A, v≤18)
    (hp : secondPort A) :
    (finishPrefix A).headD 0=16+2*firstCarry A+secondCarry A := by
  have hm := final_middle_head A hA
  have hc := (block_second_port_iff A hA).mp hp
  have hd := first_carry_le A
  have hf := second_carry_le A
  have hu : mwcU 10 (B 7) (U 7)=0 := by decide +kernel
  cases hw : finalMiddle A with
  | nil => simp [hw] at hm; omega
  | cons x D =>
    have hx : x=8+firstCarry A := by simpa only [hw,List.headD_cons] using hm
    have hfd : secondCarry A=(norm 10 D.reverse 1).2 := by
      simp only [secondCarry,hw,List.tail_cons]
    have hxm : x%10=x := by omega
    have hxm2 : (x+(norm 10 D.reverse 1).2)%10=x+(norm 10 D.reverse 1).2 := by omega
    change (leftOdd 7 (finalMiddle A) 1++buffer 8).headD 0=_
    rw [hw,odd_head_append,hu]
    simp only [Nat.add_zero,hxm,hxm2]
    omega

/-- A source-compatible sufficient relation. Both quantities are literal
normalization exits; their preservation by a later block remains open. -/
theorem opposed_remainders_suffice (A : List Nat) (hA : ∀ v ∈ A, v≤18)
    (hc : firstCarry A+secondCarry A=1) :
    firstPort A ∧ secondPort A ∧
      ((finishPrefix A).headD 0=17 ∨ (finishPrefix A).headD 0=18) := by
  have hp := (block_second_port_iff A hA).mpr (by omega)
  refine ⟨block_first_port A hA,hp,?_⟩
  rw [finish_head_of_ports A hA hp]
  have hd := first_carry_le A
  omega

#print axioms block_first_port
#print axioms block_second_port_iff
#print axioms finish_head_of_ports
#print axioms opposed_remainders_suffice
end V3ReturnContract.OuterPort
