import P196.UniformSixRelaxationProbe.SharedPredecessorSix
import P196.UniformSixRelaxationProbe.NormalizedOddThree
import P196.PaperCarryCentralizer.Words

/-! Fixed-normalization transport for the ORIGINAL six-row Supported
predicate. All five bounded hidden coefficient/inlet pairs are retained.
The accepted odd-three normalization exchanges BOTH hidden extremal guards.
No hidden period, global complemented field, support search, saved-history
membership, or successor completeness is introduced.
The final observed row may equal T; every hidden witness is a source row. -/
namespace UniformSixRelaxationProbe.NormalizedSixSupport

open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open SpatialFourRigidity.PeriodFree
open StationaryTripleCycle FiniteNormalizedFieldReadouts
open SharedPredecessorSix

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem complemented_column (p c : Nat) (hp : p<=18) (hc : c<=1) :
    (18-p+(1-c))%10=9-(p+c)%10 ∧
    (18-p+(1-c))/10=1-(p+c)/10 := by
  have hs := P196.PaperCarryCentralizer.complement_column
    (b:=10) (p:=p) (c:=c) (by decide) hp hc
  exact ⟨congrArg Prod.fst hs,congrArg Prod.snd hs⟩

private theorem complemented_remainders (x y : Nat)
    (hx : x<10) (hy : y<10) :
    18-(x+y)=(9-x)+(9-y) := by
  omega

private theorem carry_at_most_one (p k : Nat)
    (hp : p<=18) (hk : k<=1) : (p+k)/10<=1 := by
  omega

private theorem complemented_interval (r v : Nat)
    (hr : r<10) (hv : v<=18) (hlo : r<=v) (hhi : v<=r+9) :
    9-r<=18-v ∧ 18-v<=9-r+9 := by
  omega

private theorem complemented_update (p l n h q : Nat)
    (hp : p<=18) (hl : l<=1) (hn : n<=18) (hh : h<=1)
    (he : q=(p+l)%10+(n+h)%10) :
    18-q=(18-p+(1-l))%10+(18-n+(1-h))%10 := by
  rw [(complemented_column p l hp hl).1,
    (complemented_column n h hn hh).1,he]
  exact complemented_remainders ((p+l)%10) ((n+h)%10)
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))

/-- Exact transport of the existing bounded-Nat witness predicate.
Only the three visible even-source coefficients and the five high ports
need additional bounds. Neither the intermediate observed targets nor the
final observed target acquire an additional coefficient-bound premise. -/
theorem supported_normalized
    (rotation a0 a1 a2 a3 a4 a5 l0 l1 l2 l3 l4 h0 h1 h2 h3 h4 : Nat)
    (ha0 : a0<=18) (ha2 : a2<=18) (ha4 : a4<=18)
    (hh0 : h0<=1) (hh1 : h1<=1) (hh2 : h2<=1)
    (hh3 : h3<=1) (hh4 : h4<=1)
    (h : Supported a0 a1 a2 a3 a4 a5 l0 l1 l2 l3 l4 h0 h1 h2 h3 h4) :
    Supported
      (normalizeCoefficient rotation a0) (normalizeCoefficient rotation a1)
      (normalizeCoefficient rotation a2) (normalizeCoefficient rotation a3)
      (normalizeCoefficient rotation a4) (normalizeCoefficient rotation a5)
      (normalizeInlet rotation l0) (normalizeInlet rotation l1)
      (normalizeInlet rotation l2) (normalizeInlet rotation l3)
      (normalizeInlet rotation l4)
      (normalizeInlet rotation h0) (normalizeInlet rotation h1)
      (normalizeInlet rotation h2) (normalizeInlet rotation h3)
      (normalizeInlet rotation h4) := by
  by_cases hr : rotation%2=0
  · simpa only [normalizeCoefficient,normalizeInlet,if_pos hr] using h
  · simp only [normalizeCoefficient,normalizeInlet,if_neg hr]
    rcases h with ⟨v0,hv0,k0,hk0,v1,hv1,k1,hk1,v2,hv2,k2,hk2,
      v3,hv3,k3,hk3,v4,hv4,k4,hk4,
      hl0,hl1,hl2,hl3,hl4,he01,he23,he45,
      hlo01,hhi01,he12,hlo23,hhi23,he34,hrise,hfall⟩
    have hv0b : v0<=18 := Nat.le_of_lt_succ hv0
    have hk0b : k0<=1 := Nat.le_of_lt_succ hk0
    have hv1b : v1<=18 := Nat.le_of_lt_succ hv1
    have hk1b : k1<=1 := Nat.le_of_lt_succ hk1
    have hv2b : v2<=18 := Nat.le_of_lt_succ hv2
    have hk2b : k2<=1 := Nat.le_of_lt_succ hk2
    have hv3b : v3<=18 := Nat.le_of_lt_succ hv3
    have hk3b : k3<=1 := Nat.le_of_lt_succ hk3
    have hv4b : v4<=18 := Nat.le_of_lt_succ hv4
    have hk4b : k4<=1 := Nat.le_of_lt_succ hk4
    have hl0b : l0<=1 := by
      rw [hl0]
      exact carry_at_most_one v0 k0 hv0b hk0b
    have hl2b : l2<=1 := by
      rw [hl2]
      exact carry_at_most_one v2 k2 hv2b hk2b
    have hl4b : l4<=1 := by
      rw [hl4]
      exact carry_at_most_one v4 k4 hv4b hk4b
    have interval01 := complemented_interval ((v0+k0)%10) v1
      (Nat.mod_lt _ (by decide)) hv1b hlo01 hhi01
    have interval23 := complemented_interval ((v2+k2)%10) v3
      (Nat.mod_lt _ (by decide)) hv3b hlo23 hhi23
    have turns : Turns (18-v1) (18-v2) (18-v3) := by
      simpa only [normalizeCoefficient,if_neg hr] using
        NormalizedOddThree.turns_normalized rotation v1 v2 v3
          hv1b hv2b (And.intro hrise hfall)
    refine ⟨18-v0,Nat.lt_succ_of_le (Nat.sub_le 18 v0),
      1-k0,Nat.lt_succ_of_le (Nat.sub_le 1 k0),
      18-v1,Nat.lt_succ_of_le (Nat.sub_le 18 v1),
      1-k1,Nat.lt_succ_of_le (Nat.sub_le 1 k1),
      18-v2,Nat.lt_succ_of_le (Nat.sub_le 18 v2),
      1-k2,Nat.lt_succ_of_le (Nat.sub_le 1 k2),
      18-v3,Nat.lt_succ_of_le (Nat.sub_le 18 v3),
      1-k3,Nat.lt_succ_of_le (Nat.sub_le 1 k3),
      18-v4,Nat.lt_succ_of_le (Nat.sub_le 18 v4),
      1-k4,Nat.lt_succ_of_le (Nat.sub_le 1 k4),
      ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [(complemented_column _ _ hv0b hk0b).2,hl0]
    · rw [(complemented_column _ _ hv1b hk1b).2,hl1]
    · rw [(complemented_column _ _ hv2b hk2b).2,hl2]
    · rw [(complemented_column _ _ hv3b hk3b).2,hl3]
    · rw [(complemented_column _ _ hv4b hk4b).2,hl4]
    · exact complemented_update a0 l0 v0 h0 a1 ha0 hl0b hv0b hh0 he01
    · exact complemented_update a2 l2 v2 h2 a3 ha2 hl2b hv2b hh2 he23
    · exact complemented_update a4 l4 v4 h4 a5 ha4 hl4b hv4b hh4 he45
    · rw [(complemented_column _ _ hv0b hk0b).1]
      exact interval01.1
    · rw [(complemented_column _ _ hv0b hk0b).1]
      exact interval01.2
    · exact complemented_update v1 k1 v1 h1 v2 hv1b hk1b hv1b hh1 he12
    · rw [(complemented_column _ _ hv2b hk2b).1]
      exact interval23.1
    · rw [(complemented_column _ _ hv2b hk2b).1]
      exact interval23.2
    · exact complemented_update v3 k3 v3 h3 v4 hv3b hk3b hv3b hh3 he34
    · exact turns.1
    · exact turns.2

/-- The original six-row physical support theorem after one fixed
normalization. All ports and all hidden witnesses refer to the SAME field.
The absolute even-start condition is unchanged by clock normalization.
At c=K+k+1 for k:Fin3, origin(u)+3<=K supplies this origin margin. -/
theorem fields_normalized_supported {M T : Nat}
    (E : Nat -> MWEdge) (h : Fields.Laws E M T) (rotation t c : Nat)
    (ht : t+5<=T) (hc : c+2<M) (heven : t%2=0)
    (ho : forall u, t<=u -> u<=t+5 -> origin u+4<=c) :
    Supported
      (normalizeCoefficient rotation (Fields.column E t (c-1)))
      (normalizeCoefficient rotation (Fields.column E (t+1) (c-1)))
      (normalizeCoefficient rotation (Fields.column E (t+2) (c-1)))
      (normalizeCoefficient rotation (Fields.column E (t+3) (c-1)))
      (normalizeCoefficient rotation (Fields.column E (t+4) (c-1)))
      (normalizeCoefficient rotation (Fields.column E (t+5) (c-1)))
      (normalizeInlet rotation (Fields.inlet E t (c-1)))
      (normalizeInlet rotation (Fields.inlet E (t+1) (c-1)))
      (normalizeInlet rotation (Fields.inlet E (t+2) (c-1)))
      (normalizeInlet rotation (Fields.inlet E (t+3) (c-1)))
      (normalizeInlet rotation (Fields.inlet E (t+4) (c-1)))
      (normalizeInlet rotation (Fields.high E t (c-1)))
      (normalizeInlet rotation (Fields.high E (t+1) (c-1)))
      (normalizeInlet rotation (Fields.high E (t+2) (c-1)))
      (normalizeInlet rotation (Fields.high E (t+3) (c-1)))
      (normalizeInlet rotation (Fields.high E (t+4) (c-1))) := by
  have ht0 : t<T := by omega
  have ht1 : t+1<T := by omega
  have ht2 : t+2<T := by omega
  have ht3 : t+3<T := by omega
  have ht4 : t+4<T := by omega
  exact supported_normalized rotation
    (Fields.column E t (c-1)) (Fields.column E (t+1) (c-1))
    (Fields.column E (t+2) (c-1)) (Fields.column E (t+3) (c-1))
    (Fields.column E (t+4) (c-1)) (Fields.column E (t+5) (c-1))
    (Fields.inlet E t (c-1)) (Fields.inlet E (t+1) (c-1))
    (Fields.inlet E (t+2) (c-1)) (Fields.inlet E (t+3) (c-1))
    (Fields.inlet E (t+4) (c-1))
    (Fields.high E t (c-1)) (Fields.high E (t+1) (c-1))
    (Fields.high E (t+2) (c-1)) (Fields.high E (t+3) (c-1))
    (Fields.high E (t+4) (c-1))
    (Physical.column_bound E h t (c-1) ht0)
    (Physical.column_bound E h (t+2) (c-1) ht2)
    (Physical.column_bound E h (t+4) (c-1) ht4)
    (Physical.high_bound E h t (c-1) ht0)
    (Physical.high_bound E h (t+1) (c-1) ht1)
    (Physical.high_bound E h (t+2) (c-1) ht2)
    (Physical.high_bound E h (t+3) (c-1) ht3)
    (Physical.high_bound E h (t+4) (c-1) ht4)
    (SharedPredecessorSix.fields_supported E h t c ht hc heven ho)

/-- Genuine First228 specialization at the six-row horizon t+5.
This supplies local support only, without saved graph entry, successor
completeness, periodic hidden witnesses, or a terminal source law. -/
theorem first228_normalized_supported
    (Q : Nat -> List Nat) (h : First228 Q) (rotation t c : Nat)
    (hc : c+2<(Q 0).length) (heven : t%2=0)
    (ho : forall u, t<=u -> u<=t+5 -> origin u+4<=c) :
    Supported
      (normalizeCoefficient rotation (SpatialFourRigidity.column Q t (c-1)))
      (normalizeCoefficient rotation (SpatialFourRigidity.column Q (t+1) (c-1)))
      (normalizeCoefficient rotation (SpatialFourRigidity.column Q (t+2) (c-1)))
      (normalizeCoefficient rotation (SpatialFourRigidity.column Q (t+3) (c-1)))
      (normalizeCoefficient rotation (SpatialFourRigidity.column Q (t+4) (c-1)))
      (normalizeCoefficient rotation (SpatialFourRigidity.column Q (t+5) (c-1)))
      (normalizeInlet rotation (Fields.inlet (edge228 Q) t (c-1)))
      (normalizeInlet rotation (Fields.inlet (edge228 Q) (t+1) (c-1)))
      (normalizeInlet rotation (Fields.inlet (edge228 Q) (t+2) (c-1)))
      (normalizeInlet rotation (Fields.inlet (edge228 Q) (t+3) (c-1)))
      (normalizeInlet rotation (Fields.inlet (edge228 Q) (t+4) (c-1)))
      (normalizeInlet rotation (Fields.high (edge228 Q) t (c-1)))
      (normalizeInlet rotation (Fields.high (edge228 Q) (t+1) (c-1)))
      (normalizeInlet rotation (Fields.high (edge228 Q) (t+2) (c-1)))
      (normalizeInlet rotation (Fields.high (edge228 Q) (t+3) (c-1)))
      (normalizeInlet rotation (Fields.high (edge228 Q) (t+4) (c-1))) := by
  exact fields_normalized_supported (edge228 Q)
    (First228Fields.first228_column_laws Q h (t+5)) rotation t c
    (Nat.le_refl _) hc heven ho

#print axioms supported_normalized
#print axioms fields_normalized_supported
#print axioms first228_normalized_supported
end UniformSixRelaxationProbe.NormalizedSixSupport
