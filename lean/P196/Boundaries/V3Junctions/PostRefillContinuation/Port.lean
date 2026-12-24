import P196.Boundaries.V3Junctions.PostRefillContinuation.Core

/-! The next source-derived port guard. A positive inner-tile cut is
constrained by the actual complete cap-plus-port word, not an independently
selected inlet. This does not assert a LEFT edge or a return. -/
namespace V3PostRefillContinuation.Port
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel V3NineRefill V3RefillFibre V3RefillSources
open V3RefillCompatibility.PostRefill
open V3PostRefillContinuation.Core
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

theorem phase0_unit_port_iff (t a : Nat) (ht : t%6=0) (ha : a≤7) :
    capPort t (nextCore a)=V (t+1) ↔ tailCarry a=1 := by
  have ht1 : (t+1)%6=1 := by omega
  have hp := (phase0_forward t a ht ha).2.2.2
  rw [hp]
  simp [V,ht1,N76AssemblyMod11.innerBands]
  omega

theorem positive_trim_requires_one (t a j p : Nat) (R : List Nat)
    (ht : t%6=0) (ha : a≤7) (hp : 0<p)
    (hcut : capNext t (nextCore a)++capPort t (nextCore a)=
      List.replicate j 9++(R++rp (V (t+1)) p)) : tailCarry a=1 := by
  have ht1 : (t+1)%6=1 := by omega
  have hv : V (t+1)=[5,2,5] := by simp [V,ht1,N76AssemblyMod11.innerBands]
  obtain ⟨k,hk⟩ : ∃ k,p=k+1 := ⟨p-1,by omega⟩
  rw [(phase0_forward t a ht ha).2.2.2,hk,rp_succ'] at hcut
  have htail := congrArg (fun W : List Nat => W.reverse.getD 2 0) hcut
  simp [List.reverse_append,hv] at htail
  omega

theorem zero_carry_cut_source (t a j p : Nat) (R : List Nat)
    (ht : t%6=0) (ha : a≤7) (hw : tailCarry a=0)
    (hcut : capNext t (nextCore a)++capPort t (nextCore a)=
      List.replicate j 9++(R++rp (V (t+1)) p)) :
    p=0 ∧ forward0 a++[4,2,5]=List.replicate j 9++R := by
  have hp : p=0 := by
    by_cases hp : p=0
    · exact hp
    have hone := positive_trim_requires_one t a j p R ht ha (by omega) hcut
    omega
  refine ⟨hp,?_⟩
  simpa only [(phase0_forward t a ht ha).2.2.1,
    (phase0_forward t a ht ha).2.2.2,hw,hp,rp_zero,List.append_nil,
    Nat.add_zero] using hcut

#print axioms phase0_unit_port_iff
#print axioms positive_trim_requires_one
#print axioms zero_carry_cut_source
end V3PostRefillContinuation.Port
