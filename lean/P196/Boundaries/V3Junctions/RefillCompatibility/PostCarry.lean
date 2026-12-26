import P196.Boundaries.V3Junctions.RefillFibre.Suffix
import P196.Boundaries.V3Junctions.SourceConnection.WeakRefill

/-! A reached refill source fixes the next actual middle carry.
The arbitrary earlier finite prefix may grow. No cap return, LEFT port,
or complete future edge is inferred from this suffix condition alone. -/
namespace V3RefillCompatibility.PostCarry
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel
open V3ComplementBuffer.Transport V3ComplementBuffer.Buffer
open V3ComplementBuffer.Boundary V3RefillFibre.Suffix
open V3RefillFibre.BufferedPair V3SourceConnection.WeakRefill
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

private theorem odd_bound (t d : Nat) (P : List Nat) :
    ∀ v ∈ leftOdd t P d, v≤18 := by
  apply Agent2Exterior.zip_digit_bound
  · intro v hv
    have h := norm_digit_lt 10 (by decide) P (mwcU 10 (B t) (U t)) v hv
    omega
  · intro v hv
    have h := norm_digit_lt 10 (by decide) P.reverse d v (List.mem_reverse.mp hv)
    omega

private theorem buffer_two (t : Nat) (ht : t%6=2) : buffer t=[8,14,8] := by
  simp [buffer,dual,V3ComplementBuffer.Transport.flip,V,ht,N76AssemblyMod11.innerBands]

private theorem weak_one (t : Nat) (ht : t%6=1) : weak t=[13] := by
  simp [weak,buffer,dual,V3ComplementBuffer.Transport.flip,V,ht,N76AssemblyMod11.innerBands]

private theorem odd_last (t z d : Nat) (P : List Nat) :
    leftOdd t (P++[z]) d=
      leftOdd t P ((z+d)/10)++[(z+lowCarry t P)%10+(z+d)%10] := by
  unfold leftOdd
  simp only [norm_append,norm_cons,norm_nil,List.reverse_append,List.reverse_cons,
    List.reverse_nil,List.nil_append,List.singleton_append,List.reverse_reverse,
    List.reverse_cons]
  rw [List.zipWith_append (by simp [norm_length])]
  simp only [List.zipWith_cons_cons,List.zipWith_nil_left]
  rfl

/-- A physical phase2 outside prefix ending7 or8 forces the next actual
middle carry. The entire earlier prefix remains arbitrary and bounded. -/
theorem terminal_seven_eight_forces_middle (t z : Nat) (P : List Nat)
    (ht : t%6=2) (hz0 : 7≤z) (hz1 : z≤8) (hP : ∀ v ∈ P, v≤18) :
    lowCarry (t+1) (middle t (P++[z]))=1 := by
  have hp := norm_carry_le_one 10 (by decide) P _ hP (background_hyp t P hP).cU_le
  change lowCarry t P≤1 at hp
  have hzero : lowCarry t (P++[z])=0 := by
    simp only [lowCarry,norm_append,norm_cons,norm_nil]
    change (z+lowCarry t P)/10=0
    omega
  have hb := buffer_two t ht
  have hr : lastMiddle t P z=8+z := by
    simp only [lastMiddle,hb,List.headD_cons,hzero,Nat.add_zero,
      Nat.reduceMod,Nat.reduceDiv]
    omega
  have hS : ∀ v ∈ stem t P z, v≤18 := by
    intro v hv
    apply V3NeutralChannel.Recharge.leftPrefix_bounded t (P++[z]) ((buffer t).headD 0) v
    change v ∈ middle t (P++[z])
    rw [middle_suffix]
    exact List.mem_append_left _ hv
  have hc := norm_carry_le_one 10 (by decide) (stem t P z) _ hS
    (background_hyp (t+1) (stem t P z) hS).cU_le
  change lowCarry (t+1) (stem t P z)≤1 at hc
  rw [middle_actual_exit,hr]
  omega

/-- The complete buffered-refill output supplies the next middle carry
for every earlier finite prefix. This discharges a reached-source carry,
not a complete next splice or a recurrent cap relation. -/
theorem refill_output_forces_middle (t : Nat) (P : List Nat) (ht : t%6=0) :
    lowCarry (t+3) (middle (t+2) (returnedPrefix t P))=1 := by
  have he : t%2=0 := by omega
  have ho : (t+1)%2=1 := by omega
  have hR : ∀ v ∈ ([0] : List Nat), v≤18 := by simp
  have hp : capPort (t+1) [0]=V (t+2) := by
    have hr : rightCarry (t+1)=0 := by
      have hm : (t+1)%6=1 := by omega
      simp [rightCarry,hm]
    have h := (odd_port_arithmetic (t+1) 0 0 ho (by decide) (by decide)).2.mpr rfl
    simpa [capPort,ho,highCarry,capIn,hr,norm_cons,norm_nil,Nat.add_assoc] using h
  have hs := balanced_return_weak t P [0] he hR hp
  have hw : weak (t+2)=[8] := by
    unfold weak
    rw [buffer_two (t+2) (by omega)]
    rfl
  rw [hw] at hs
  have hS : ∀ v ∈ balancedPrefix t P, v≤18 := by
    intro v hv
    apply odd_bound (t+1) 1 (middle t P++buffer (t+1)) v
    change v ∈ returnedPrefix t P
    rw [hs]
    exact List.mem_append_left _ hv
  have h := terminal_seven_eight_forces_middle (t+2) 8 (balancedPrefix t P)
    (by omega) (by decide) (by decide) hS
  simpa only [←hs,Nat.add_assoc] using h

/-- The weaker one-cell refill also supplies the next middle carry. Its
unbuffered outside prefix ends7 or8 with the actual earlier exit retained. -/
theorem weak_refill_output_forces_middle (t : Nat) (P : List Nat) (ht : t%6=0) :
    lowCarry (t+3) (middle (t+2) (leftOdd (t+1) (weakMiddle t P) 1))=1 := by
  let T := V3NeutralChannel.Recharge.leftPrefix t P ((weak t).headD 0)
  have hT : ∀ v ∈ T, v≤18 := V3NeutralChannel.Recharge.leftPrefix_bounded _ _ _
  have he := norm_carry_le_one 10 (by decide) T _ hT (background_hyp (t+1) T hT).cU_le
  change lowCarry (t+1) T≤1 at he
  have hW : weakMiddle t P=T++[13] := by
    simp only [weakMiddle,weak_one (t+1) (by omega),T]
  have hO : leftOdd (t+1) (weakMiddle t P) 1=
      leftOdd (t+1) T 1++[7+lowCarry (t+1) T] := by
    rw [hW,odd_last]
    have hm : (13+lowCarry (t+1) T)%10=3+lowCarry (t+1) T := by omega
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,hm]
    congr 2
    omega
  have h := terminal_seven_eight_forces_middle (t+2) (7+lowCarry (t+1) T)
    (leftOdd (t+1) T 1) (by omega) (by omega) (by omega) (odd_bound _ _ _)
  simpa only [←hO,Nat.add_assoc] using h

#print axioms terminal_seven_eight_forces_middle
#print axioms refill_output_forces_middle
#print axioms weak_refill_output_forces_middle
end V3RefillCompatibility.PostCarry
