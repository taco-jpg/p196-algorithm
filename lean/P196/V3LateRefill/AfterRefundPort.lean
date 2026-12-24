import P196.V3LateRefill.LeftPort
import P196.V3LateRefill.OriginalRefund

/-! The original finite U prefix supplies the physical phase11 LEFT port
after the attained refund and zero-trim absorption. No new U reserve or
freely assigned boundary carry is introduced. -/
namespace V3LateRefill.AfterRefundPort
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel
open V3ComplementBuffer.Transport V3ComplementBuffer.Buffer
open V3ComplementBuffer.Boundary
open V3PostRefillContinuation.LeftPacket
open V3PostRefillContinuation.OuterPort
set_option Elab.async false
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

private theorem odd_short_data : ∀ t : Fin 8, ∀ n e : Fin 2,
    t.val%2=1 →
      (oddFront t.val ((U t.val).take (5+n.val)) e.val).take (4+n.val)=
        (U (t.val+1)).take (4+n.val) := by
  decide +kernel

private theorem even_five_data : ∀ t : Fin 8, ∀ e : Fin 2,
    t.val%2=0 →
      evenFront t.val ((U t.val).take 5) e.val=(U (t.val+1)).take 5 := by
  decide +kernel

private theorem odd_short_front (t n e : Nat)
    (ht : t%2=1) (hn : n≤1) (he : e≤1) :
    (oddFront t ((U t).take (5+n)) e).take (4+n)=(U (t+1)).take (4+n) := by
  have hp0 : phase t=phase (t%8) := by apply Fin.ext; simp [phase]
  have hp1 : phase (t+1)=phase (t%8+1) := by
    apply Fin.ext
    dsimp [phase]
    omega
  have hb : B t=B (t%8) := congrArg P8UniversalPump.cap hp0
  have hu : U t=U (t%8) := congrArg P8UniversalPump.tile hp0
  have hun : U (t+1)=U (t%8+1) := congrArg P8UniversalPump.tile hp1
  have h := odd_short_data ⟨t%8,Nat.mod_lt _ (by decide)⟩
    ⟨n,Nat.lt_succ_of_le hn⟩ ⟨e,Nat.lt_succ_of_le he⟩
    (by change (t%8)%2=1; omega)
  simpa only [oddFront,hb,hu,hun] using h

private theorem even_five_front (t e : Nat) (ht : t%2=0) (he : e≤1) :
    evenFront t ((U t).take 5) e=(U (t+1)).take 5 := by
  have hp0 : phase t=phase (t%8) := by apply Fin.ext; simp [phase]
  have hp1 : phase (t+1)=phase (t%8+1) := by
    apply Fin.ext
    dsimp [phase]
    omega
  have hb : B t=B (t%8) := congrArg P8UniversalPump.cap hp0
  have hu : U t=U (t%8) := congrArg P8UniversalPump.tile hp0
  have hun : U (t+1)=U (t%8+1) := congrArg P8UniversalPump.tile hp1
  have h := even_five_data ⟨t%8,Nat.mod_lt _ (by decide)⟩
    ⟨e,Nat.lt_succ_of_le he⟩ (by change (t%8)%2=0; omega)
  simpa only [evenFront,hb,hu,hun] using h

private theorem odd_short_prefix (t n d : Nat) (P : List Nat)
    (ht : t%2=1) (hn : n≤1) (hd : d≤1) (hP : ∀ z ∈ P,z≤18)
    (hfront : ((U t).take (5+n)).IsPrefix P) :
    ((U (t+1)).take (4+n)).IsPrefix (leftOdd t P d) := by
  rcases hfront with ⟨A,rfl⟩
  let K := (U t).take (5+n)
  have hA : ∀ z ∈ A.reverse,z≤18 := by
    intro z hz
    exact hP z (List.mem_append_right _ (List.mem_reverse.mp hz))
  have he := norm_carry_le_one 10 (by decide) A.reverse d hA hd
  have hlen : K.length=5+n := by
    simp only [K,List.length_take,(background_sizes t).1]
    omega
  have h := odd_front_eq t d K A
  have htake := congrArg (fun L : List Nat => L.take (4+n)) h
  simp only [hlen,List.take_take,Nat.min_eq_left (by omega : 4+n≤5+n)] at htake
  have hf := odd_short_front t n (norm 10 A.reverse d).2 ht hn he
  have hx : (leftOdd t (K++A) d).take (4+n)=(U (t+1)).take (4+n) :=
    htake.trans hf
  have hp : ((U (t+1)).take (4+n)).IsPrefix (leftOdd t (K++A) d) := by
    rw [←hx]
    exact List.take_prefix _ _
  simpa only [K] using hp

private theorem even_five_prefix (t w : Nat) (P : List Nat)
    (ht : t%2=0) (hw : w≤18) (hP : ∀ z ∈ P,z≤18)
    (hfront : ((U t).take 5).IsPrefix P) :
    ((U (t+1)).take 5).IsPrefix (Recharge.leftPrefix t P w) := by
  rcases hfront with ⟨A,rfl⟩
  let K := (U t).take 5
  have hA : ∀ z ∈ A.reverse,z≤18 := by
    intro z hz
    exact hP z (List.mem_append_right _ (List.mem_reverse.mp hz))
  have he := norm_carry_le_one 10 (by decide) A.reverse (w/10) hA (by omega)
  have hlen : K.length=5 := by
    simp only [K,List.length_take,(background_sizes t).1]
    decide
  have h := even_front_eq t w K A
  rw [hlen] at h
  have hx : (Recharge.leftPrefix t (K++A) w).take 5=(U (t+1)).take 5 :=
    h.trans (even_five_front t _ ht he)
  have hp : ((U (t+1)).take 5).IsPrefix (Recharge.leftPrefix t (K++A) w) := by
    rw [←hx]
    exact List.take_prefix _ _
  simpa only [K] using hp

private theorem phase8_five (s : Nat) (P : List Nat)
    (hs : s%6=0) (hP : ∀ z ∈ P,z≤18) (hU : (U s).IsPrefix P) :
    ((U (s+8)).take 5).IsPrefix
      (advance (s+6) (V3PostRefillContinuation.LeftPacket.nextPrefix s P)) := by
  let N := V3PostRefillContinuation.LeftPacket.nextPrefix s P
  have hN : ∀ z ∈ N,z≤18 := odd_bound _ _ _
  have h8 := reached_band_prefix s P hs hP hU
  have h6 := middle_band_prefix (s+6) 6 N (by omega) (by decide) hN h8
  have h6' : ((U (s+7)).take 6).IsPrefix (middle (s+6) N) := by
    simpa only [Nat.add_assoc,Nat.reduceAdd,Nat.reduceMul,Nat.reduceSub] using h6
  have h5 := odd_short_prefix (s+7) 1 1 (middle (s+6) N)
    (by omega) (by decide) (by decide) (Recharge.leftPrefix_bounded _ _ _) h6'
  simpa only [advance,N,Nat.add_assoc,Nat.reduceAdd] using h5

private theorem trim_is_middle (t c : Nat) (S : List Nat)
    (ht : t%6=2) (hc : c≤1) (hS : ∀ z ∈ S,z≤18) :
    V3PostRefillContinuation.NextTrim.newPrefix t S c =
      middle t (V3PostRefillContinuation.NextTrim.oldPrefix S c) := by
  have h := (V3PostRefillContinuation.NextTrim.actual_prefix_frame t c S []
    ht hc hS (by simp)).2.1
  have hi : capIn t [10]≤1 := by unfold capIn; omega
  have hf : exitLow t [10]=1 := by
    simp only [exitLow,norm_cons,norm_nil]
    omega
  have hb : (buffer t).headD 0=8 := by
    simp [buffer,dual,V3ComplementBuffer.Transport.flip,V,ht,N76AssemblyMod11.innerBands]
  rw [←h]
  simp only [evenPrefix,List.nil_append,hf,Nat.sub_self,Nat.reduceSub,
    middle,Recharge.leftPrefix,hb,Nat.reduceDiv,lowCarry]

def remainder (s : Nat) (P : List Nat) : List Nat :=
  Recharge.leftPrefix (s+8) (V3PostRefillContinuation.AbsorbedPair.prefixStem2 s P)
    (5+2*carriedBit s P)

def beforeNine (s : Nat) (P : List Nat) : List Nat :=
  V3PostRefillContinuation.NextTrim.newPrefix (s+8)
    (V3PostRefillContinuation.AbsorbedPair.prefixStem2 s P) (carriedBit s P)

def afterNine (s : Nat) (P : List Nat) : List Nat :=
  V3LateRefill.LeftPacket.nextPrefix (s+9) (remainder s P) (carriedBit s P) 1

/-- The actual phase9 source outside is exactly the preceding even
middle, with no independently chosen prefix. -/
theorem beforeNine_eq_middle (s : Nat) (P : List Nat)
    (hs : s%6=0) (hP : ∀ z ∈ P,z≤18) :
    beforeNine s P =
      middle (s+8) (advance (s+6) (V3PostRefillContinuation.LeftPacket.nextPrefix s P)) := by
  let S := V3PostRefillContinuation.AbsorbedPair.prefixStem2 s P
  let c := carriedBit s P
  let N := V3PostRefillContinuation.LeftPacket.nextPrefix s P
  have hc : c≤1 := (canonical_source_packet s P hs hP).1
  have hp : V3PostRefillContinuation.NextTrim.oldPrefix S c=advance (s+6) N := by
    rw [V3PostRefillContinuation.PacketForward.reached_packet_pair s P hs hP]
    simp only [V3PostRefillContinuation.NextTrim.oldPrefix,S,c,
      V3PostRefillContinuation.AbsorbedPair.prefixStem2,List.append_assoc,
      List.cons_append,List.nil_append]
  have hA : ∀ z ∈ advance (s+6) N,z≤18 := odd_bound _ _ _
  have hS : ∀ z ∈ S,z≤18 := by
    intro z hz
    apply hA z
    rw [←hp]
    exact List.mem_append_left _ hz
  have h := trim_is_middle (s+8) c S (by omega) hc hS
  simpa only [beforeNine,S,c,hp,N] using h

/-- The attained packet is the full actual odd normalization. -/
theorem afterNine_eq_odd (s : Nat) (P : List Nat)
    (hs : s%6=0) (hP : ∀ z ∈ P,z≤18) :
    afterNine s P=leftOdd (s+9) (beforeNine s P) 1 := by
  have hc := (canonical_source_packet s P hs hP).1
  have hK : ∀ z ∈ remainder s P,z≤18 := Recharge.leftPrefix_bounded _ _ _
  have h := V3LateRefill.LeftPacket.partial_odd_transport (s+9) (carriedBit s P) 1
    (remainder s P) hc (by decide) hK
  simpa only [afterNine,beforeNine,V3PostRefillContinuation.NextTrim.newPrefix,
    V3LateRefill.LeftPacket.partialPrefix,remainder] using h.symm

/-- Four literal old-band coefficients survive into the exact prefix
before the refunded buffer. The remainder is still arbitrary and bounded. -/
theorem afterNine_front (s : Nat) (P : List Nat)
    (hs : s%6=0) (hP : ∀ z ∈ P,z≤18) (hU : (U s).IsPrefix P) :
    ((U (s+10)).take 4).IsPrefix (afterNine s P) := by
  let A := advance (s+6) (V3PostRefillContinuation.LeftPacket.nextPrefix s P)
  have hA : ∀ z ∈ A,z≤18 := odd_bound _ _ _
  have hfront := phase8_five s P hs hP hU
  have hb : (buffer (s+8)).headD 0=8 := by
    have ht : (s+8)%6=2 := by omega
    simp [buffer,dual,V3ComplementBuffer.Transport.flip,V,ht,N76AssemblyMod11.innerBands]
  have h5 := even_five_prefix (s+8) 8 A (by omega) (by decide) hA hfront
  have h5' : ((U (s+9)).take 5).IsPrefix (beforeNine s P) := by
    rw [beforeNine_eq_middle s P hs hP]
    simpa only [middle,hb,A,Nat.add_assoc,Nat.reduceAdd] using h5
  have hB : ∀ z ∈ beforeNine s P,z≤18 := by
    rw [beforeNine_eq_middle s P hs hP]
    exact Recharge.leftPrefix_bounded _ _ _
  have h4 := odd_short_prefix (s+9) 0 1 (beforeNine s P)
    (by omega) (by decide) (by decide) hB h5'
  rw [afterNine_eq_odd s P hs hP]
  simpa only [Nat.add_assoc,Nat.reduceAdd] using h4

/-- The original source U premise discharges the complete physical
phase11 LEFT port after refund and actual zero-trim absorption. -/
theorem reached_after_absorption_port (s : Nat) (P : List Nat)
    (hs : s%6=0) (hP : ∀ z ∈ P,z≤18) (hU : (U s).IsPrefix P) :
    leftPort (s+11)
      (norm 10 (middle (s+10) (afterNine s P)).reverse 1).2=U (s+12) := by
  have hp := afterNine_front s P hs hP hU
  have hB : ∀ z ∈ afterNine s P,z≤18 := by
    rw [afterNine_eq_odd s P hs hP]
    exact odd_bound _ _ _
  have hn : afterNine s P≠[] := by
    intro hz
    obtain ⟨D,hD⟩ := hp
    have hl := congrArg List.length hD
    rw [hz] at hl
    simp only [List.length_append,List.length_take,(background_sizes (s+10)).1,
      List.length_nil] at hl
    omega
  have hh : (afterNine s P).headD 0=(U (s+10)).headD 0 := by
    obtain ⟨D,hD⟩ := hp
    have hlen := (background_sizes (s+10)).1
    cases hu : U (s+10) with
    | nil => simp [hu] at hlen
    | cons x L =>
      have he := congrArg (fun Q : List Nat => Q.headD 0) hD
      simpa only [hu,List.take_succ,List.cons_append,List.headD_cons] using he.symm
  have hb : (buffer (s+10)).headD 0=8 := by
    have ht : (s+10)%6=4 := by omega
    simp [buffer,dual,V3ComplementBuffer.Transport.flip,V,ht,N76AssemblyMod11.innerBands]
  have he := V3LateRefill.LeftPort.even_prefix_reverse_exit (s+10) 8 (afterNine s P)
    (by omega) (by decide) hB hn hh
  have he' : (norm 10 (middle (s+10) (afterNine s P)).reverse 1).2=
      P8UniversalPump.highCarry (phase (s+11)) := by
    simpa only [middle,hb,Nat.add_assoc,Nat.reduceAdd] using he
  have hR : ∀ z ∈ (middle (s+10) (afterNine s P)).reverse,z≤18 := by
    intro z hz
    exact Recharge.leftPrefix_bounded _ _ _ z (List.mem_reverse.mp hz)
  have hc := norm_carry_le_one 10 (by decide) _ 1 hR (by decide)
  have h := (odd_port_arithmetic (s+11) 0
    (norm 10 (middle (s+10) (afterNine s P)).reverse 1).2
    (by omega) (by decide) hc).1.mpr he'
  simpa only [Nat.add_assoc,Nat.reduceAdd] using h

#print axioms beforeNine_eq_middle
#print axioms afterNine_eq_odd
#print axioms afterNine_front
#print axioms reached_after_absorption_port
end V3LateRefill.AfterRefundPort
