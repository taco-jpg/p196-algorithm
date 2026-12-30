import P196.Boundaries.V3Junctions.RefillFibre.Coupled

/-! The actual odd LEFT port of the buffered refill pair.
The sufficient source head is the existing rec0 band head, not a new
temporal head itinerary. No repeated prefix condition is asserted. -/
namespace V3SourceConnection.LeftPort
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel V3NineRefill V3RefillFibre
open V3ComplementBuffer.Transport V3ComplementBuffer.Buffer
open V3ComplementBuffer.Boundary V3RefillFibre.BufferedPair
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

private theorem append_bound (P Q : List Nat)
    (hP : ∀ v ∈ P, v≤18) (hQ : ∀ v ∈ Q, v≤18) :
    ∀ v ∈ P++Q, v≤18 := by
  intro v hv
  rcases List.mem_append.mp hv with hv | hv
  · exact hP v hv
  · exact hQ v hv

private theorem buffer_bound (t : Nat) : ∀ v ∈ buffer t, v≤18 := by
  intro v hv
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hv
  omega

private theorem odd_buffer_reverse (t : Nat) (ht : t%2=1) :
    (norm 10 (buffer t).reverse 1).2=1 := by
  have hm : t%6=1 ∨ t%6=3 ∨ t%6=5 := by omega
  rcases hm with hm | hm | hm
  all_goals simp [buffer,dual,V3ComplementBuffer.Transport.flip,V,
    N76AssemblyMod11.innerBands,hm,norm_cons,norm_nil]

/-- A true odd RIGHT port lets one strip the actual complementary buffer
from the LEFT carry calculation. The remaining normalization is literal. -/
theorem odd_buffer_port_iff (t : Nat) (P R : List Nat)
    (ht : t%2=1) (hP : ∀ v ∈ P, v≤18) (hR : ∀ v ∈ R, v≤18)
    (hport : capPort t R=V (t+1)) :
    (leftPort t (norm 10 (P++buffer t).reverse (1-exitLow t R)).2=U (t+1)) ↔
      (norm 10 P.reverse 1).2=P8UniversalPump.highCarry (phase t) := by
  have he : capIn t R≤1 := by unfold capIn; omega
  have hf := norm_carry_le_one 10 (by decide) R (capIn t R) hR he
  have hr : rightPort t (exitLow t R)=V (t+1) := by
    simpa only [capPort,ht,if_true,exitLow] using hport
  have hz : exitLow t R=0 :=
    (odd_port_arithmetic t (exitLow t R) 0 ht hf (by decide)).2.mp hr
  have hp : ∀ v ∈ P.reverse, v≤18 := by
    intro v hv
    exact hP v (List.mem_reverse.mp hv)
  have hc := norm_carry_le_one 10 (by decide) P.reverse 1 hp (by decide)
  rw [hz]
  simp only [Nat.sub_zero,List.reverse_append,norm_append,odd_buffer_reverse t ht]
  exact (odd_port_arithmetic t 0 (norm 10 P.reverse 1).2 ht (by decide) hc).1

private theorem head_data_fin : ∀ t : Fin 8, ∀ e : Fin 2, t.val%2=0 →
    ((U t.val).headD 0+e.val)/10=P8UniversalPump.highCarry (phase t.val) ∧
    ((U t.val).headD 0+mwcU 10 (B t.val) (U t.val))%10+
      (norm 10 (U t.val).reverse (P8UniversalPump.highCarry (phase t.val))).1.headD 0=
      (U (t.val+1)).headD 0 ∧
    ((U (t.val+1)).headD 0+e.val)/10=P8UniversalPump.highCarry (phase (t.val+1)) := by
  decide +kernel

private theorem head_data (t e : Nat) (ht : t%2=0) (he : e≤1) :
    ((U t).headD 0+e)/10=P8UniversalPump.highCarry (phase t) ∧
    ((U t).headD 0+mwcU 10 (B t) (U t))%10+
      (norm 10 (U t).reverse (P8UniversalPump.highCarry (phase t))).1.headD 0=
      (U (t+1)).headD 0 ∧
    ((U (t+1)).headD 0+e)/10=P8UniversalPump.highCarry (phase (t+1)) := by
  have hp0 : phase t=phase (t%8) := by apply Fin.ext; simp [phase]
  have hp1 : phase (t+1)=phase (t%8+1) := by apply Fin.ext; dsimp [phase]; omega
  have hb : B t=B (t%8) := congrArg P8UniversalPump.cap hp0
  have hu : U t=U (t%8) := congrArg P8UniversalPump.tile hp0
  have hun : U (t+1)=U (t%8+1) := congrArg P8UniversalPump.tile hp1
  have hm : (t%8)%2=0 := by omega
  simpa only [hb,hu,hun,hp0,hp1] using
    head_data_fin ⟨t%8,Nat.mod_lt _ (by decide)⟩ ⟨e,Nat.lt_succ_of_le he⟩ hm

/-- The existing band head fixes the actual reverse exit of the whole
computed middle, for every bounded remaining source prefix. -/
theorem middle_reverse_exit_of_band_head (t : Nat) (A : List Nat)
    (ht : t%6=0) (hA : ∀ v ∈ A, v≤18) :
    (norm 10 (middle t ((U t).headD 0 :: A)).reverse 1).2=
      P8UniversalPump.highCarry (phase (t+1)) := by
  have he : t%2=0 := by omega
  have hAr : ∀ v ∈ A.reverse, v≤18 := by
    intro v hv
    exact hA v (List.mem_reverse.mp hv)
  have ha := norm_carry_le_one 10 (by decide) A.reverse 1 hAr (by decide)
  have hb : buffer t=[14,8,8] := by
    simp [buffer,dual,V3ComplementBuffer.Transport.flip,V,ht,N76AssemblyMod11.innerBands]
  have hd := head_data t (norm 10 A.reverse 1).2 he ha
  have hd1 : ((U t).head?.getD 0+(norm 10 A.reverse 1).2)/10=
    P8UniversalPump.highCarry (phase t) := by simpa using hd.1
  have hh : (middle t ((U t).headD 0 :: A)).headD 0=(U (t+1)).headD 0 := by
    simpa [middle,V3NeutralChannel.Recharge.leftPrefix,hb,List.reverse_cons,
      norm_cons,norm_append,norm_nil,hd1] using hd.2.1
  have hlen : (middle t ((U t).headD 0 :: A)).length=A.length+2 := by
    simp [middle,V3NeutralChannel.Recharge.leftPrefix,norm_length,Nat.add_assoc]
  have hm : ∀ v ∈ middle t ((U t).headD 0 :: A), v≤18 :=
    V3NeutralChannel.Recharge.leftPrefix_bounded _ _ _
  cases hw : middle t ((U t).headD 0 :: A) with
  | nil =>
    rw [hw] at hlen
    simp only [List.length_nil] at hlen
    omega
  | cons x D =>
    have hx : x=(U (t+1)).headD 0 := by simpa only [hw,List.headD_cons] using hh
    have hDr : ∀ v ∈ D.reverse, v≤18 := by
      intro v hv
      exact hm v (by rw [hw]; simp [List.mem_reverse.mp hv])
    have hc := norm_carry_le_one 10 (by decide) D.reverse 1 hDr (by decide)
    have hd2 := (head_data t (norm 10 D.reverse 1).2 he hc).2.2
    simpa only [hw,List.reverse_cons,norm_append,norm_cons,norm_nil,hx] using hd2

private theorem target_bound (a : Nat) (ha : a≤7) :
    ∀ v ∈ nineEntryTarget a, v≤18 := by
  intro v hv
  simp only [nineEntryTarget,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals omega

private theorem band_head_bound (t : Nat) : (U t).headD 0≤18 := by
  have hu := P8UniversalPump.tile_bounded (phase t)
  cases h : U t with
  | nil => simp [h]
  | cons x L =>
    exact hu x (by change x ∈ U t; simp [h])

/-- The complete symbolic gauge pair with its physical LEFT port discharged
by an actual source prefix condition. This is one pair, not a persistent
prefix domain or a source-return/counter invariant. -/
theorem buffered_gauge_pair_of_band_head (t a q : Nat) (m : RefillGauge) (A : List Nat)
    (ht : t%6=0) (ha : a≤7) (hA : ∀ v ∈ A, v≤18) :
    mwNextJ 10 (B t) (U t)
        (V3RefillFibre.Coupled.initial t a q m ((U t).headD 0 :: A)) (V t) (C t)=
      U (t+1) ++ (V3RefillFibre.Coupled.intermediate t a q ((U t).headD 0 :: A) ++
        rp (V (t+1)) 2) ∧
    mwNextJ 10 (B (t+1)) (U (t+1))
        (V3RefillFibre.Coupled.intermediate t a q ((U t).headD 0 :: A)) (V (t+1)) (C (t+1))=
      U (t+2) ++ (V3RefillFibre.Coupled.returned t a q ((U t).headD 0 :: A) ++ V (t+2)) := by
  have hP : ∀ v ∈ (U t).headD 0 :: A, v≤18 := by
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact band_head_bound t
    · exact hA v hv
  apply V3RefillFibre.Coupled.buffered_gauge_pair t a q m ((U t).headD 0 :: A) ht ha hP
  have ho : (t+1)%2=1 := by omega
  have hm : ∀ v ∈ middle t ((U t).headD 0 :: A), v≤18 :=
    V3NeutralChannel.Recharge.leftPrefix_bounded _ _ _
  have hp := (nine_entry_phase1 t a ht ha).2.2.2
  have hiff := odd_buffer_port_iff (t+1)
    (middle t ((U t).headD 0 :: A)++buffer (t+1)) (nineEntryTarget a) ho
    (append_bound _ _ hm (buffer_bound _)) (target_bound a ha)
    (by simpa only [Nat.add_assoc] using hp)
  apply hiff.mpr
  simp only [List.reverse_append,norm_append,odd_buffer_reverse (t+1) ho]
  exact middle_reverse_exit_of_band_head t A ht hA

#print axioms odd_buffer_port_iff
#print axioms middle_reverse_exit_of_band_head
#print axioms buffered_gauge_pair_of_band_head
end V3SourceConnection.LeftPort
