import P196.UniformSixRelaxationProbe.SharedPredecessorWindow
import P196.UniformSixRelaxationProbe.FiniteNormalizedFieldReadouts
import P196.PaperCarryCentralizer.Words

/-! Transport the ORIGINAL four-row Supported predicate under one fixed
normalization rotation. The same six finite predecessor witnesses are
complemented, without an existential search or a new global Fields object.
Only a0 and a2 need visible coefficient bounds. The last observed row a3
may be the terminal horizon and needs no separate source bound. -/
namespace UniformSixRelaxationProbe.NormalizedFourSupport

open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open SpatialFourRigidity.PeriodFree
open SharedPredecessorWindow FiniteNormalizedFieldReadouts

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

private theorem complemented_update (p l n h q : Nat)
    (hp : p<=18) (hl : l<=1) (hn : n<=18) (hh : h<=1)
    (he : q=(p+l)%10+(n+h)%10) :
    18-q=(18-p+(1-l))%10+(18-n+(1-h))%10 := by
  rw [(complemented_column p l hp hl).1,
    (complemented_column n h hn hh).1,he]
  have hx := Nat.mod_lt (p+l) (show 0<10 by decide)
  have hy := Nat.mod_lt (n+h) (show 0<10 by decide)
  omega

/-- Exact witness transport for the existing Supported predicate.
High carries are normalized as binary ports by the same normalizeInlet
map. Neither a1 nor a3 needs an additional coefficient-bound premise. -/
theorem supported_normalized
    (rotation a0 a1 a2 a3 l0 l1 l2 h0 h1 h2 : Nat)
    (ha0 : a0<=18) (ha2 : a2<=18)
    (hh0 : h0<=1) (hh1 : h1<=1) (hh2 : h2<=1)
    (h : Supported a0 a1 a2 a3 l0 l1 l2 h0 h1 h2) :
    Supported
      (normalizeCoefficient rotation a0) (normalizeCoefficient rotation a1)
      (normalizeCoefficient rotation a2) (normalizeCoefficient rotation a3)
      (normalizeInlet rotation l0) (normalizeInlet rotation l1)
      (normalizeInlet rotation l2) (normalizeInlet rotation h0)
      (normalizeInlet rotation h1) (normalizeInlet rotation h2) := by
  by_cases hr : rotation%2=0
  · simpa only [normalizeCoefficient,normalizeInlet,if_pos hr] using h
  · simp only [normalizeCoefficient,normalizeInlet,if_neg hr]
    rcases h with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,he01,he23,hlo,hhi,he12⟩
    have hv0 : v0.val<=18 := by have hh:=v0.isLt; omega
    have hk0 : k0.val<=1 := by have hh:=k0.isLt; omega
    have hv1 : v1.val<=18 := by have hh:=v1.isLt; omega
    have hk1 : k1.val<=1 := by have hh:=k1.isLt; omega
    have hv2 : v2.val<=18 := by have hh:=v2.isLt; omega
    have hk2 : k2.val<=1 := by have hh:=k2.isLt; omega
    have hl0b : l0<=1 := by omega
    have hl2b : l2<=1 := by omega
    have hrem : (v0.val+k0.val)%10<10 := Nat.mod_lt _ (by decide)
    refine ⟨⟨18-v0.val,by omega⟩,⟨1-k0.val,by omega⟩,
      ⟨18-v1.val,by omega⟩,⟨1-k1.val,by omega⟩,
      ⟨18-v2.val,by omega⟩,⟨1-k2.val,by omega⟩,
      ?_,?_,?_,?_,?_,?_,?_,?_⟩
    · change 1-l0=(18-v0.val+(1-k0.val))/10
      rw [(complemented_column _ _ hv0 hk0).2,hl0]
    · change 1-l1=(18-v1.val+(1-k1.val))/10
      rw [(complemented_column _ _ hv1 hk1).2,hl1]
    · change 1-l2=(18-v2.val+(1-k2.val))/10
      rw [(complemented_column _ _ hv2 hk2).2,hl2]
    · exact complemented_update a0 l0 v0.val h0 a1 ha0 hl0b hv0 hh0 he01
    · exact complemented_update a2 l2 v2.val h2 a3 ha2 hl2b hv2 hh2 he23
    · change (18-v0.val+(1-k0.val))%10<=18-v1.val
      rw [(complemented_column _ _ hv0 hk0).1]
      omega
    · change 18-v1.val<=(18-v0.val+(1-k0.val))%10+9
      rw [(complemented_column _ _ hv0 hk0).1]
      omega
    · exact complemented_update v1.val k1.val v1.val h1 v2.val
        hv1 hk1 hv1 hh1 he12

/-- The accepted actual predecessor window remains supported after a fixed
normalization. All low and high ports still come from the SAME physical
column and source rows. The last row may equal T. -/
theorem fields_normalized_supported {M T : Nat}
    (E : Nat -> MWEdge) (h : Fields.Laws E M T) (rotation t c : Nat)
    (ht : t+3<=T) (hc : c+2<M) (heven : t%2=0)
    (ho : forall u, t<=u -> u<=t+3 -> origin u+3<=c) :
    Supported
      (normalizeCoefficient rotation (Fields.column E t (c-1)))
      (normalizeCoefficient rotation (Fields.column E (t+1) (c-1)))
      (normalizeCoefficient rotation (Fields.column E (t+2) (c-1)))
      (normalizeCoefficient rotation (Fields.column E (t+3) (c-1)))
      (normalizeInlet rotation (Fields.inlet E t (c-1)))
      (normalizeInlet rotation (Fields.inlet E (t+1) (c-1)))
      (normalizeInlet rotation (Fields.inlet E (t+2) (c-1)))
      (normalizeInlet rotation (Fields.high E t (c-1)))
      (normalizeInlet rotation (Fields.high E (t+1) (c-1)))
      (normalizeInlet rotation (Fields.high E (t+2) (c-1))) := by
  have ht0 : t<T := by omega
  have ht1 : t+1<T := by omega
  have ht2 : t+2<T := by omega
  exact supported_normalized rotation
    (Fields.column E t (c-1)) (Fields.column E (t+1) (c-1))
    (Fields.column E (t+2) (c-1)) (Fields.column E (t+3) (c-1))
    (Fields.inlet E t (c-1)) (Fields.inlet E (t+1) (c-1))
    (Fields.inlet E (t+2) (c-1))
    (Fields.high E t (c-1)) (Fields.high E (t+1) (c-1))
    (Fields.high E (t+2) (c-1))
    (Physical.column_bound E h t (c-1) ht0)
    (Physical.column_bound E h (t+2) (c-1) ht2)
    (Physical.high_bound E h t (c-1) ht0)
    (Physical.high_bound E h (t+1) (c-1) ht1)
    (Physical.high_bound E h (t+2) (c-1) ht2)
    (SharedPredecessorWindow.fields_supported E h t c ht hc heven ho)

/-- Original First228 specialization at the exact four-row horizon.
No return, dense-history membership, or periodic hidden witness is added. -/
theorem first228_normalized_supported
    (Q : Nat -> List Nat) (h : First228 Q) (rotation t c : Nat)
    (hc : c+2<(Q 0).length) (heven : t%2=0)
    (ho : forall u, t<=u -> u<=t+3 -> origin u+3<=c) :
    Supported
      (normalizeCoefficient rotation (SpatialFourRigidity.column Q t (c-1)))
      (normalizeCoefficient rotation (SpatialFourRigidity.column Q (t+1) (c-1)))
      (normalizeCoefficient rotation (SpatialFourRigidity.column Q (t+2) (c-1)))
      (normalizeCoefficient rotation (SpatialFourRigidity.column Q (t+3) (c-1)))
      (normalizeInlet rotation (Fields.inlet (edge228 Q) t (c-1)))
      (normalizeInlet rotation (Fields.inlet (edge228 Q) (t+1) (c-1)))
      (normalizeInlet rotation (Fields.inlet (edge228 Q) (t+2) (c-1)))
      (normalizeInlet rotation (Fields.high (edge228 Q) t (c-1)))
      (normalizeInlet rotation (Fields.high (edge228 Q) (t+1) (c-1)))
      (normalizeInlet rotation (Fields.high (edge228 Q) (t+2) (c-1))) := by
  exact fields_normalized_supported (edge228 Q)
    (First228Fields.first228_column_laws Q h (t+3)) rotation t c
    (Nat.le_refl _) hc heven ho

#print axioms supported_normalized
#print axioms fields_normalized_supported
#print axioms first228_normalized_supported
end UniformSixRelaxationProbe.NormalizedFourSupport
