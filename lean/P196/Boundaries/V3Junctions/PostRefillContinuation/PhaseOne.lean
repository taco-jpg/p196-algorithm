import P196.Boundaries.V3Junctions.PostRefillContinuation.Port

/-! The actual following phase1 map, including absorption of the complete
phase0 port when its first coefficient is4. Every inlet and exit remains
the quotient of a complete normalization. No LEFT edge or return is assumed. -/
namespace V3PostRefillContinuation.PhaseOne
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel V3NineRefill V3RefillSources
open V3RefillCompatibility.PostRefill
open V3PostRefillContinuation.Core
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

def actualPort0 (a : Nat) : List Nat := [4+tailCarry a,2,5]
def absorbed (a : Nat) : List Nat := forward0 a++actualPort0 a
def high1 (a : Nat) := norm 10 (forward0 a).reverse 0
def inlet1 (a : Nat) : Nat := 1-(high1 a).2
def low1 (a : Nat) := norm 10 (forward0 a) (inlet1 a)
def exit1 (a : Nat) : Nat := (low1 a).2
def core1 (a : Nat) : List Nat := List.zipWith (·+·) (low1 a).1 (high1 a).1.reverse
def actualTail1 (a : Nat) : List Nat := [8+2*tailCarry a+exit1 a,4,10]

private theorem forward_data (a : Nat) (ha : a≤7) :
    (∀ z ∈ forward0 a, z≤18) ∧ (forward0 a).length=6 := by
  have hn := (phase0_forward 0 a (by decide) ha).2.2.1
  constructor
  · rw [←hn,even_cap_whole 0 _ (by decide)]
    apply Agent2Exterior.zip_digit_bound
    · intro z hz
      have h := norm_digit_lt 10 (by decide) (nextCore a) (capIn 0 (nextCore a)) z hz
      omega
    · intro z hz
      simp only [List.mem_cons,List.mem_reverse] at hz
      rcases hz with rfl | hz
      · omega
      · have h := norm_digit_lt 10 (by decide) (nextCore a).reverse (rightCarry 0) z hz
        omega
  · rw [←hn,cap_length]
    exact (next_core_data a ha).2.1

private theorem exit_bound (a : Nat) (ha : a≤7) : exit1 a≤1 :=
  norm_carry_le_one 10 (by decide) _ _ (forward_data a ha).1 (by unfold inlet1;omega)

private theorem unit_map (t a : Nat) (ht : t%6=1) :
    highCarry t (forward0 a)=(high1 a).2 ∧
    capIn t (forward0 a)=inlet1 a ∧ capNext t (forward0 a)=core1 a := by
  have ho : t%2=1 := by omega
  have hd : rightCarry t=0 := by simp [rightCarry,ht]
  have hh : highCarry t (forward0 a)=(high1 a).2 := by simp [highCarry,hd,high1]
  have hi : capIn t (forward0 a)=inlet1 a := by simp only [capIn,hh,inlet1]
  refine ⟨hh,hi,?_⟩
  simp only [capNext,if_pos ho,capOdd,hi,hd,core1,low1,high1]

private theorem unit_port (t a : Nat) (ht : t%6=1) (ha : a≤7) :
    capPort t (forward0 a)=[10+exit1 a,4,10] := by
  have ho : t%2=1 := by omega
  have hd : rightCarry t=0 := by simp [rightCarry,ht]
  have hi := (unit_map t a ht).2.1
  have hc := exit_bound a ha
  have q : (5+exit1 a)/10=0 := by omega
  have r : (5+exit1 a)%10=5+exit1 a := by omega
  simp only [capPort,if_pos ho,hi]
  change rightPort t (exit1 a)=_
  simp [rightPort,V,ht,N76AssemblyMod11.innerBands,norm_cons,hd,q,r]
  omega

/-- Both physically relevant phase1 sources are evaluated completely.
The absorbed source keeps the actual phase0 port for either value of w.
Its phase1 RIGHT port is automatic; its new internal tail is actualTail1. -/
theorem phase1_transport (t a : Nat) (ht : t%6=1) (ha : a≤7) :
    exit1 a≤1 ∧ (core1 a).length=6 ∧
    capNext t (forward0 a)=core1 a ∧
    capPort t (forward0 a)=[10+exit1 a,4,10] ∧
    highCarry t (absorbed a)=(high1 a).2 ∧
    capIn t (absorbed a)=inlet1 a ∧
    capNext t (absorbed a)=core1 a++actualTail1 a ∧
    capPort t (absorbed a)=V (t+1) := by
  have ho : t%2=1 := by omega
  have hd : rightCarry t=0 := by simp [rightCarry,ht]
  have hw := (next_core_data a ha).2.2.2
  have hc := exit_bound a ha
  have q0 : (4+tailCarry a)/10=0 := by omega
  have r0 : (4+tailCarry a)%10=4+tailCarry a := by omega
  have q1 : (4+tailCarry a+exit1 a)/10=0 := by omega
  have r1 : (4+tailCarry a+exit1 a)%10=4+tailCarry a+exit1 a := by omega
  have hpH : norm 10 (actualPort0 a).reverse 0=((actualPort0 a).reverse,0) := by
    simp [actualPort0,norm_cons,norm_nil,q0,r0]
  have hpL : norm 10 (actualPort0 a) (exit1 a)=([4+tailCarry a+exit1 a,2,5],0) := by
    simp [actualPort0,norm_cons,norm_nil,q1,r1]
  have hh : highCarry t (absorbed a)=(high1 a).2 := by
    simp [absorbed,highCarry,List.reverse_append,norm_append,hd,hpH,high1]
  have hi : capIn t (absorbed a)=inlet1 a := by simp only [capIn,hh,inlet1]
  have hL : norm 10 (absorbed a) (inlet1 a)=
      ((low1 a).1++[4+tailCarry a+exit1 a,2,5],0) := by
    unfold absorbed
    rw [norm_append]
    change ((low1 a).1++(norm 10 (actualPort0 a) (exit1 a)).1,
      (norm 10 (actualPort0 a) (exit1 a)).2)=_
    rw [hpL]
  have hH : (norm 10 (absorbed a).reverse 0).1.reverse=
      (high1 a).1.reverse++actualPort0 a := by
    simp [absorbed,List.reverse_append,norm_append,hpH,high1]
  have hlen : (core1 a).length=6 := by
    simp [core1,low1,high1,norm_length,(forward_data a ha).2]
  refine ⟨hc,hlen,(unit_map t a ht).2.2,unit_port t a ht ha,hh,hi,?_,?_⟩
  · simp only [capNext,if_pos ho,capOdd,hi,hd]
    rw [hL,hH,List.zipWith_append (by simp [low1,high1,norm_length])]
    simp only [core1,actualPort0,actualTail1,List.zipWith_cons_cons,List.zipWith_nil_left]
    congr 2
    omega
  · simp only [capPort,if_pos ho,hi,hL]
    exact (odd_port_arithmetic t 0 0 ho (by decide) (by decide)).2.mpr rfl

/-- A return to the six-coefficient phase2 family from the unit-cut
source forces exactly one terminal tile and no neutral emission. -/
theorem unit_return_cut_iff (t a b j p : Nat) (ht : t%6=1) (ha : a≤7) :
    (capNext t (forward0 a)++capPort t (forward0 a)=
      List.replicate j 9++(returned b++rp (V (t+1)) p)) ↔
    j=0 ∧ p=1 ∧ exit1 a=0 ∧ core1 a=returned b := by
  obtain ⟨hc,hlen,hn,hp,_,_,_,_⟩ := phase1_transport t a ht ha
  have hv : V (t+1)=[10,4,10] := by
    simp [V,show (t+1)%6=2 by omega,N76AssemblyMod11.innerBands]
  rw [hn,hp]
  constructor
  · intro hs
    have hl := congrArg List.length hs
    simp only [List.length_append,List.length_replicate,length_rp,hlen,hv,
      returned,List.length_cons,List.length_nil] at hl
    have hple : p≤1 := by omega
    have hp1 : p=1 := by
      by_cases hp0 : p=0
      · have hlast := congrArg (fun W : List Nat => W.reverse.getD 1 0) hs
        simp [hp0,rp,List.reverse_append,returned] at hlast
      · omega
    have hj : j=0 := by omega
    have he : exit1 a=0 := by
      have hlast := congrArg (fun W : List Nat => W.reverse.getD 2 0) hs
      simp [hp1,hj,hv,rp,List.reverse_append] at hlast
      omega
    refine ⟨hj,hp1,he,?_⟩
    simpa [hj,hp1,he,hv,rp] using hs
  · rintro ⟨rfl,rfl,he,hcore⟩
    simp [he,hcore,hv,rp]

/-- Absorbing the complete phase0 port requires two terminal tiles to
return to the phase2 family. Both computed carries are forced. -/
theorem absorbed_return_cut_iff (t a b j p : Nat) (ht : t%6=1) (ha : a≤7) :
    (capNext t (absorbed a)++capPort t (absorbed a)=
      List.replicate j 9++(returned b++rp (V (t+1)) p)) ↔
    j=0 ∧ p=2 ∧ tailCarry a=1 ∧ exit1 a=0 ∧ core1 a=returned b := by
  obtain ⟨hc,hlen,_,_,_,_,hn,hp⟩ := phase1_transport t a ht ha
  have hw := (next_core_data a ha).2.2.2
  have hv : V (t+1)=[10,4,10] := by
    simp [V,show (t+1)%6=2 by omega,N76AssemblyMod11.innerBands]
  rw [hn,hp]
  constructor
  · intro hs
    have hl := congrArg List.length hs
    simp only [List.length_append,List.length_replicate,length_rp,hlen,hv,
      actualTail1,returned,List.length_cons,List.length_nil] at hl
    have hple : p≤2 := by omega
    have hp2 : p=2 := by
      by_cases hp0 : p=0
      · have hlast := congrArg (fun W : List Nat => W.reverse.getD 1 0) hs
        simp [hp0,rp,List.reverse_append,hv,returned] at hlast
      · by_cases hp1 : p=1
        · have hlast := congrArg (fun W : List Nat => W.reverse.getD 4 0) hs
          simp [hp1,rp,List.reverse_append,hv,actualTail1,returned] at hlast
        · omega
    have hj : j=0 := by omega
    have heq : 8+2*tailCarry a+exit1 a=10 := by
      have hlast := congrArg (fun W : List Nat => W.reverse.getD 5 0) hs
      simpa [hp2,hj,hv,rp,List.reverse_append,actualTail1] using hlast
    have hw1 : tailCarry a=1 := by omega
    have he : exit1 a=0 := by omega
    refine ⟨hj,hp2,hw1,he,?_⟩
    simpa [hj,hp2,hw1,he,hv,rp,actualTail1,List.append_assoc] using hs
  · rintro ⟨rfl,rfl,hw1,he,hcore⟩
    simp [hw1,he,hcore,hv,rp,actualTail1,List.append_assoc]

#print axioms phase1_transport
#print axioms unit_return_cut_iff
#print axioms absorbed_return_cut_iff
end V3PostRefillContinuation.PhaseOne
