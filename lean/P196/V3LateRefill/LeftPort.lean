import P196.V3LateRefill.LeftPacket
import P196.V3PostRefillContinuation.AbsorbedPair

/-! The original finite U-source condition supplies the physical phase9
LEFT port. The published normalization/front lemmas are reused. The added
six-to-four prefix table is an exact source-data check, not an invariant
or a replenishment of the finite source tile. -/
namespace V3LateRefill.LeftPort
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel
open V3ComplementBuffer.Transport V3ComplementBuffer.Buffer
open V3ComplementBuffer.Boundary
open V3PostRefillContinuation.LeftPacket
open V3PostRefillContinuation.OuterPort
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem odd_bound (t d : Nat) (P : List Nat) :
    ∀ z ∈ leftOdd t P d,z≤18 := by
  apply Agent2Exterior.zip_digit_bound
  · intro z hz
    have h := norm_digit_lt 10 (by decide) P _ z hz
    omega
  · intro z hz
    have h := norm_digit_lt 10 (by decide) P.reverse d z (List.mem_reverse.mp hz)
    omega

private theorem odd_six_data : ∀ t : Fin 8, ∀ e : Fin 2,
    t.val%2=1 →
      (oddFront t.val ((U t.val).take 6) e.val).take 4=
        (U (t.val+1)).take 4 := by
  decide +kernel

private theorem odd_six_front (t e : Nat) (ht : t%2=1) (he : e≤1) :
    (oddFront t ((U t).take 6) e).take 4=(U (t+1)).take 4 := by
  have hp0 : phase t=phase (t%8) := by apply Fin.ext; simp [phase]
  have hp1 : phase (t+1)=phase (t%8+1) := by
    apply Fin.ext
    dsimp [phase]
    omega
  have hb : B t=B (t%8) := congrArg P8UniversalPump.cap hp0
  have hu : U t=U (t%8) := congrArg P8UniversalPump.tile hp0
  have hun : U (t+1)=U (t%8+1) := congrArg P8UniversalPump.tile hp1
  have h := odd_six_data ⟨t%8,Nat.mod_lt _ (by decide)⟩
    ⟨e,Nat.lt_succ_of_le he⟩ (by change (t%8)%2=1; omega)
  simpa only [oddFront,hb,hu,hun] using h

/-- The next actual odd prefix step retains four old-band coefficients
from six, with the entire unknown remainder and its actual carry. -/
theorem odd_six_prefix (t d : Nat) (P : List Nat)
    (ht : t%2=1) (hd : d≤1) (hP : ∀ z ∈ P,z≤18)
    (hfront : ((U t).take 6).IsPrefix P) :
    ((U (t+1)).take 4).IsPrefix (leftOdd t P d) := by
  rcases hfront with ⟨A,rfl⟩
  let K := (U t).take 6
  have hA : ∀ z ∈ A.reverse,z≤18 := by
    intro z hz
    exact hP z (List.mem_append_right _ (List.mem_reverse.mp hz))
  have he := norm_carry_le_one 10 (by decide) A.reverse d hA hd
  have hlen : K.length=6 := by
    simp only [K,List.length_take,(background_sizes t).1]
    decide
  have h := odd_front_eq t d K A
  have htake := congrArg (fun L : List Nat => L.take 4) h
  simp only [hlen,List.take_take,Nat.min_eq_left (by decide : 4≤6)] at htake
  have hf := odd_six_front t (norm 10 A.reverse d).2 ht he
  have hx : (leftOdd t (K++A) d).take 4=(U (t+1)).take 4 :=
    htake.trans hf
  have hp : ((U (t+1)).take 4).IsPrefix (leftOdd t (K++A) d) := by
    rw [←hx]
    exact List.take_prefix _ _
  simpa only [K] using hp

-- These small head facts generalize the existing private head arithmetic
-- in V3SourceConnection.LeftPort to an arbitrary even prefix parameter.
private theorem head_exit_data : ∀ t : Fin 8, ∀ e : Fin 2,
    ((U t.val).headD 0+e.val)/10=P8UniversalPump.highCarry (phase t.val) := by
  decide +kernel

private theorem even_head_data : ∀ t : Fin 8, t.val%2=0 →
    ((U t.val).headD 0+mwcU 10 (B t.val) (U t.val))%10+
      (norm 10 (U t.val).reverse (P8UniversalPump.highCarry (phase t.val))).1.headD 0=
        (U (t.val+1)).headD 0 := by
  decide +kernel

private theorem head_exit (t e : Nat) (he : e≤1) :
    ((U t).headD 0+e)/10=P8UniversalPump.highCarry (phase t) := by
  have hp : phase t=phase (t%8) := by apply Fin.ext; simp [phase]
  have hu : U t=U (t%8) := congrArg P8UniversalPump.tile hp
  simpa only [hu,hp] using head_exit_data
    ⟨t%8,Nat.mod_lt _ (by decide)⟩ ⟨e,Nat.lt_succ_of_le he⟩

private theorem even_head_formula (t : Nat) (ht : t%2=0) :
    ((U t).headD 0+mwcU 10 (B t) (U t))%10+
      (norm 10 (U t).reverse (P8UniversalPump.highCarry (phase t))).1.headD 0=
        (U (t+1)).headD 0 := by
  have hp0 : phase t=phase (t%8) := by apply Fin.ext; simp [phase]
  have hp1 : phase (t+1)=phase (t%8+1) := by
    apply Fin.ext
    dsimp [phase]
    omega
  have hb : B t=B (t%8) := congrArg P8UniversalPump.cap hp0
  have hu : U t=U (t%8) := congrArg P8UniversalPump.tile hp0
  have hun : U (t+1)=U (t%8+1) := congrArg P8UniversalPump.tile hp1
  simpa only [hb,hu,hun,hp0] using even_head_data
    ⟨t%8,Nat.mod_lt _ (by decide)⟩ (by change (t%8)%2=0; omega)

private theorem reverse_exit_of_head (t d : Nat) (P : List Nat)
    (hd : d≤1) (hP : ∀ z ∈ P,z≤18) (hne : P≠[])
    (hhead : P.headD 0=(U t).headD 0) :
    (norm 10 P.reverse d).2=P8UniversalPump.highCarry (phase t) := by
  cases P with
  | nil => exact False.elim (hne rfl)
  | cons x A =>
    have hx : x=(U t).headD 0 := by simpa only [List.headD_cons] using hhead
    have hA : ∀ z ∈ A.reverse,z≤18 := by
      intro z hz
      exact hP z (List.mem_cons_of_mem x (List.mem_reverse.mp hz))
    have he := norm_carry_le_one 10 (by decide) A.reverse d hA hd
    simpa only [List.reverse_cons,norm_append,norm_cons,norm_nil,hx] using
      head_exit t (norm 10 A.reverse d).2 he

/-- Every bounded even prefix parameter preserves the old-band head's
actual reverse-exit condition. This uses the full finite remainder. -/
theorem even_prefix_reverse_exit (t w : Nat) (P : List Nat)
    (ht : t%2=0) (hw : w≤18) (hP : ∀ z ∈ P,z≤18) (hne : P≠[])
    (hhead : P.headD 0=(U t).headD 0) :
    (norm 10 (Recharge.leftPrefix t P w).reverse 1).2=
      P8UniversalPump.highCarry (phase (t+1)) := by
  cases P with
  | nil => exact False.elim (hne rfl)
  | cons x A =>
    have hx : x=(U t).headD 0 := by simpa only [List.headD_cons] using hhead
    have hA : ∀ z ∈ A.reverse,z≤18 := by
      intro z hz
      exact hP z (List.mem_cons_of_mem x (List.mem_reverse.mp hz))
    have he := norm_carry_le_one 10 (by decide) A.reverse (w/10) hA (by omega)
    have hr := head_exit t (norm 10 A.reverse (w/10)).2 he
    let M := Recharge.leftPrefix t (x::A) w
    have hMh : M.headD 0=(U (t+1)).headD 0 := by
      have hh := even_head_formula t ht
      rw [←hr] at hh
      simpa [M,Recharge.leftPrefix,List.reverse_cons,norm_cons,norm_append,
        norm_nil,hx] using hh
    have hMl : M.length=A.length+2 := by
      simp [M,Recharge.leftPrefix,norm_length,Nat.add_assoc]
    have hMn : M≠[] := by
      intro hm
      rw [hm] at hMl
      simp only [List.length_nil] at hMl
      omega
    exact reverse_exit_of_head (t+1) 1 M (by decide)
      (Recharge.leftPrefix_bounded _ _ _) hMn hMh

/-- Four literal old-band coefficients remain at the actual phase8 prefix. -/
theorem reached_phase8_front (s : Nat) (P : List Nat)
    (hs : s%6=0) (hP : ∀ z ∈ P,z≤18) (hU : (U s).IsPrefix P) :
    ((U (s+8)).take 4).IsPrefix
      (advance (s+6) (V3PostRefillContinuation.LeftPacket.nextPrefix s P)) := by
  let N := V3PostRefillContinuation.LeftPacket.nextPrefix s P
  have hN : ∀ z ∈ N,z≤18 := odd_bound _ _ _
  have h8 := reached_band_prefix s P hs hP hU
  have h6 := middle_band_prefix (s+6) 6 N (by omega) (by decide) hN h8
  have h6' : ((U (s+7)).take 6).IsPrefix (middle (s+6) N) := by
    simpa only [Nat.add_assoc,Nat.reduceAdd,Nat.reduceMul,Nat.reduceSub] using h6
  have h4 := odd_six_prefix (s+7) 1 (middle (s+6) N)
    (by omega) (by decide) (Recharge.leftPrefix_bounded _ _ _) h6'
  simpa only [advance,N,Nat.add_assoc,Nat.reduceAdd] using h4

/-- The remaining phase9 prefix has the exact actual reverse exit required
by the original LEFT port, from the same original finite U-source premise. -/
theorem reached_remainder_exit (s : Nat) (P : List Nat)
    (hs : s%6=0) (hP : ∀ z ∈ P,z≤18) (hU : (U s).IsPrefix P) :
    (norm 10
      (Recharge.leftPrefix (s+8) (V3PostRefillContinuation.AbsorbedPair.prefixStem2 s P)
        (5+2*carriedBit s P)).reverse 1).2=
      P8UniversalPump.highCarry (phase (s+9)) := by
  let N := V3PostRefillContinuation.LeftPacket.nextPrefix s P
  let S := V3PostRefillContinuation.AbsorbedPair.prefixStem2 s P
  let c := carriedBit s P
  have hA : ∀ z ∈ advance (s+6) N,z≤18 := odd_bound _ _ _
  have hpref : advance (s+6) N=S++[5+2*c,14,8] := by
    dsimp only [N,S,c]
    rw [V3PostRefillContinuation.PacketForward.reached_packet_pair s P hs hP]
    simp only [V3PostRefillContinuation.AbsorbedPair.prefixStem2,
      List.append_assoc,List.cons_append,List.nil_append]
  have hfront := reached_phase8_front s P hs hP hU
  have hheadA : (advance (s+6) N).headD 0=(U (s+8)).headD 0 := by
    obtain ⟨D,hD⟩ := hfront
    have hlen := (background_sizes (s+8)).1
    cases hu : U (s+8) with
    | nil => simp [hu] at hlen
    | cons x L =>
      have hh := congrArg (fun Q : List Nat => Q.headD 0) hD
      simpa only [N,hu,List.take_succ,List.cons_append,List.headD_cons] using hh.symm
  have hSn : S≠[] := by
    intro hh
    have hl := congrArg List.length hh
    simp only [S,V3PostRefillContinuation.AbsorbedPair.prefixStem2,
      List.length_append,List.length_cons,List.length_nil] at hl
    omega
  have hSh : S.headD 0=(U (s+8)).headD 0 := by
    rw [hpref] at hheadA
    cases hS : S with
    | nil => exact False.elim (hSn hS)
    | cons x A =>
      simpa only [hS,List.cons_append,List.headD_cons] using hheadA
  have hSB : ∀ z ∈ S,z≤18 := by
    intro z hz
    apply hA z
    rw [hpref]
    exact List.mem_append_left _ hz
  have hc : c≤1 := (canonical_source_packet s P hs hP).1
  have h := even_prefix_reverse_exit (s+8) (5+2*c) S
    (by omega) (by omega) hSB hSn hSh
  simpa only [S,c,Nat.add_assoc,Nat.reduceAdd] using h

/-- No new LEFT-port premise is needed at phase9 for the reached family. -/
theorem reached_odd_left_port (s : Nat) (P : List Nat)
    (hs : s%6=0) (hP : ∀ z ∈ P,z≤18) (hU : (U s).IsPrefix P) :
    leftPort (s+9)
      (norm 10
        (V3PostRefillContinuation.NextTrim.newPrefix (s+8)
          (V3PostRefillContinuation.AbsorbedPair.prefixStem2 s P)
          (carriedBit s P)).reverse 1).2=U (s+10) := by
  let K := Recharge.leftPrefix (s+8)
    (V3PostRefillContinuation.AbsorbedPair.prefixStem2 s P) (5+2*carriedBit s P)
  have hK : ∀ z ∈ K,z≤18 := Recharge.leftPrefix_bounded _ _ _
  have hc := (canonical_source_packet s P hs hP).1
  have he : (norm 10 K.reverse 1).2=P8UniversalPump.highCarry (phase (s+9)) :=
    reached_remainder_exit s P hs hP hU
  have h := (V3LateRefill.LeftPacket.partial_left_port_iff
    (s+9) (carriedBit s P) 1 K (by omega) hc (by decide) hK).mpr he
  simpa only [V3PostRefillContinuation.NextTrim.newPrefix,
    V3LateRefill.LeftPacket.partialPrefix,K,Nat.add_assoc,Nat.reduceAdd] using h

#print axioms odd_six_prefix
#print axioms even_prefix_reverse_exit
#print axioms reached_phase8_front
#print axioms reached_remainder_exit
#print axioms reached_odd_left_port
end V3LateRefill.LeftPort
