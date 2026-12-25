import P196.NeutralNineCap.EightBulkTwoColumnGraph

/-! Two exact saved prefix cycles for the original304-clock eight band.
Original witness01713896 is retained unchanged. Splice e8469f68 uses its
rows60..74 and the already exported reference rows elsewhere. Both arrays
include the final duplicate. No graph census is recomputed or certified.
These are necessary-prefix witnesses, not complete caps or physical suffixes.
-/
namespace NeutralNineCap.EightBulkTwoColumnCycles

open NeutralNineCap.EightBulkTwoColumnGraph

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

structure Vertex where
  phase : Fin 304
  state : State
  deriving DecidableEq

def zeroVertex : Vertex := ⟨0,⟨0,0,0⟩⟩

def vertexAt (vertices : Array Vertex) (i : Nat) : Vertex :=
  vertices.getD i zeroVertex

/-- Phase advancement is checked separately from the exact original Step. -/
def Arc (u v : Vertex) : Prop :=
  v.phase=clock (u.phase.val+1) ∧ Step u.phase u.state v.state

instance (u v : Vertex) : Decidable (Arc u v) := by
  unfold Arc
  infer_instance

/-- A carry-bit-only difference is deliberately not a coefficient mismatch. -/
def Nonreference (v : Vertex) : Prop :=
  v.state.x.val≠(NeutralNineCap.EightBulkRotation.word v.phase.val).getD 0 0 ∨
  v.state.y.val≠(NeutralNineCap.EightBulkRotation.word v.phase.val).getD 1 0

instance (v : Vertex) : Decidable (Nonreference v) := by
  unfold Nonreference
  infer_instance

/-- The final duplicate is present in the literal array. Every actual edge,
including the edge into that duplicate, is checked. Marking the duplicate
itself is forbidden. Positivity prevents an empty or vacuous certificate. -/
def CheckedCycle (laps : Nat) (vertices : Array Vertex) (marked : Nat) : Prop :=
  0<laps ∧
  vertices.size=304*laps+1 ∧
  vertexAt vertices (304*laps)=vertexAt vertices 0 ∧
  (∀ i : Fin (304*laps),
    Arc (vertexAt vertices i.val) (vertexAt vertices (i.val+1))) ∧
  marked<304*laps ∧ Nonreference (vertexAt vertices marked)

instance (laps : Nat) (vertices : Array Vertex) (marked : Nat) :
    Decidable (CheckedCycle laps vertices marked) := by
  unfold CheckedCycle
  infer_instance

/-- Repetition uses exactly the retained finite witness. -/
def periodicWalk (laps : Nat) (vertices : Array Vertex) (t : Nat) : Vertex :=
  vertexAt vertices (t%(304*laps))

private theorem periodicWalk_arc {laps marked : Nat} {vertices : Array Vertex}
    (h : CheckedCycle laps vertices marked) (t : Nat) :
    Arc (periodicWalk laps vertices t) (periodicWalk laps vertices (t+1)) := by
  rcases h with ⟨hk,_,hclose,hedge,_,_⟩
  have hn : 1<304*laps := by omega
  have hi : t%(304*laps)<304*laps := Nat.mod_lt _ (by omega)
  have he := hedge ⟨t%(304*laps),hi⟩
  change Arc (vertexAt vertices (t%(304*laps)))
    (vertexAt vertices (t%(304*laps)+1)) at he
  have hnext : (t+1)%(304*laps)=(t%(304*laps)+1)%(304*laps) := by
    rw [Nat.add_mod,Nat.mod_eq_of_lt hn]
  by_cases hw : t%(304*laps)+1=304*laps
  · rw [hw,Nat.mod_self] at hnext
    rw [hw,hclose] at he
    simpa only [periodicWalk,hnext] using he
  · have hlt : t%(304*laps)+1<304*laps := by omega
    rw [Nat.mod_eq_of_lt hlt] at hnext
    simpa only [periodicWalk,hnext] using he

private theorem periodicWalk_period (laps : Nat) (vertices : Array Vertex) (t : Nat) :
    periodicWalk laps vertices (t+304*laps)=periodicWalk laps vertices t := by
  simp only [periodicWalk,Nat.add_mod,Nat.mod_self,Nat.add_zero,Nat.mod_mod]

private theorem periodicWalk_multiple (laps : Nat) (vertices : Array Vertex)
    (t k : Nat) :
    periodicWalk laps vertices (t+(304*laps)*k)=periodicWalk laps vertices t := by
  induction k with
  | zero =>
      simp only [Nat.mul_zero,Nat.add_zero]
  | succ k ih =>
      rw [Nat.mul_succ,← Nat.add_assoc,periodicWalk_period]
      exact ih

/-- A positive closed prefix walk at the true original clock.
The states include the same retained carry bit. No omitted physical tail
or complete Accept predicate is asserted by this necessary relation. -/
def ClosedPrefixWalk (walk : Nat → Vertex) (period : Nat) : Prop :=
  0<period ∧
  (∀ i : Fin period,
    Step (clock i.val) (walk i.val).state (walk (i.val+1)).state) ∧
  walk period=walk 0

private theorem one_lap_all_positive {vertices : Array Vertex} {marked : Nat}
    (h : CheckedCycle 1 vertices marked)
    (phases : ∀ i : Fin 304, (vertexAt vertices i.val).phase=i)
    (k : Nat) (hk : 0<k) :
    ClosedPrefixWalk (periodicWalk 1 vertices) (304*k) := by
  have hp (t : Nat) : (periodicWalk 1 vertices t).phase=clock t := by
    have hs := phases (clock t)
    simpa only [periodicWalk,Nat.mul_one,clock] using hs
  refine ⟨by omega,?_,?_⟩
  · intro i
    have he := (periodicWalk_arc h i.val).2
    rw [hp i.val] at he
    exact he
  · have hr := periodicWalk_multiple 1 vertices 0 k
    simpa only [Nat.mul_one,Nat.zero_add] using hr

def originalVertices : Array Vertex := #[
  ⟨0,⟨0,0,0⟩⟩,
  ⟨1,⟨10,0,0⟩⟩,
  ⟨2,⟨0,1,0⟩⟩,
  ⟨3,⟨10,1,0⟩⟩,
  ⟨4,⟨0,3,0⟩⟩,
  ⟨5,⟨10,3,0⟩⟩,
  ⟨6,⟨0,7,0⟩⟩,
  ⟨7,⟨10,7,0⟩⟩,
  ⟨8,⟨15,6,0⟩⟩,
  ⟨9,⟨6,12,0⟩⟩,
  ⟨10,⟨14,4,0⟩⟩,
  ⟨11,⟨5,9,1⟩⟩,
  ⟨12,⟨12,9,0⟩⟩,
  ⟨13,⟨3,2,1⟩⟩,
  ⟨14,⟨7,5,0⟩⟩,
  ⟨15,⟨7,12,1⟩⟩,
  ⟨16,⟨5,8,0⟩⟩,
  ⟨17,⟨12,13,1⟩⟩,
  ⟨18,⟨5,8,0⟩⟩,
  ⟨19,⟨12,13,1⟩⟩,
  ⟨20,⟨5,8,0⟩⟩,
  ⟨21,⟨12,13,1⟩⟩,
  ⟨22,⟨5,8,0⟩⟩,
  ⟨23,⟨13,11,0⟩⟩,
  ⟨24,⟨8,3,0⟩⟩,
  ⟨25,⟨13,11,0⟩⟩,
  ⟨26,⟨8,3,0⟩⟩,
  ⟨27,⟨13,11,0⟩⟩,
  ⟨28,⟨8,3,0⟩⟩,
  ⟨29,⟨13,11,0⟩⟩,
  ⟨30,⟨8,3,0⟩⟩,
  ⟨31,⟨11,0,1⟩⟩,
  ⟨32,⟨3,2,0⟩⟩,
  ⟨33,⟨11,5,0⟩⟩,
  ⟨34,⟨3,11,0⟩⟩,
  ⟨35,⟨11,5,0⟩⟩,
  ⟨36,⟨3,11,0⟩⟩,
  ⟨37,⟨11,5,0⟩⟩,
  ⟨38,⟨11,0,0⟩⟩,
  ⟨39,⟨5,2,1⟩⟩,
  ⟨40,⟨11,5,0⟩⟩,
  ⟨41,⟨5,7,0⟩⟩,
  ⟨42,⟨11,14,0⟩⟩,
  ⟨43,⟨5,7,0⟩⟩,
  ⟨44,⟨11,14,0⟩⟩,
  ⟨45,⟨5,7,0⟩⟩,
  ⟨46,⟨14,9,0⟩⟩,
  ⟨47,⟨7,4,1⟩⟩,
  ⟨48,⟨14,9,0⟩⟩,
  ⟨49,⟨7,4,1⟩⟩,
  ⟨50,⟨14,9,0⟩⟩,
  ⟨51,⟨7,4,1⟩⟩,
  ⟨52,⟨14,9,0⟩⟩,
  ⟨53,⟨7,4,1⟩⟩,
  ⟨54,⟨9,0,0⟩⟩,
  ⟨55,⟨4,10,0⟩⟩,
  ⟨56,⟨9,0,0⟩⟩,
  ⟨57,⟨4,10,0⟩⟩,
  ⟨58,⟨9,0,0⟩⟩,
  ⟨59,⟨4,10,0⟩⟩,
  ⟨60,⟨9,0,0⟩⟩,
  ⟨61,⟨10,0,0⟩⟩,
  ⟨62,⟨0,1,0⟩⟩,
  ⟨63,⟨10,1,0⟩⟩,
  ⟨64,⟨0,3,0⟩⟩,
  ⟨65,⟨10,3,0⟩⟩,
  ⟨66,⟨0,7,0⟩⟩,
  ⟨67,⟨10,7,0⟩⟩,
  ⟨68,⟨0,15,0⟩⟩,
  ⟨69,⟨6,12,0⟩⟩,
  ⟨70,⟨14,4,0⟩⟩,
  ⟨71,⟨5,9,1⟩⟩,
  ⟨72,⟨12,9,0⟩⟩,
  ⟨73,⟨3,2,1⟩⟩,
  ⟨74,⟨7,5,0⟩⟩,
  ⟨75,⟨7,12,1⟩⟩,
  ⟨76,⟨5,8,0⟩⟩,
  ⟨77,⟨12,13,1⟩⟩,
  ⟨78,⟨5,8,0⟩⟩,
  ⟨79,⟨12,13,1⟩⟩,
  ⟨80,⟨5,8,0⟩⟩,
  ⟨81,⟨12,13,1⟩⟩,
  ⟨82,⟨5,8,0⟩⟩,
  ⟨83,⟨12,13,1⟩⟩,
  ⟨84,⟨8,3,0⟩⟩,
  ⟨85,⟨13,11,0⟩⟩,
  ⟨86,⟨8,3,0⟩⟩,
  ⟨87,⟨13,11,0⟩⟩,
  ⟨88,⟨8,3,0⟩⟩,
  ⟨89,⟨13,11,0⟩⟩,
  ⟨90,⟨8,3,0⟩⟩,
  ⟨91,⟨13,11,0⟩⟩,
  ⟨92,⟨3,2,0⟩⟩,
  ⟨93,⟨11,5,0⟩⟩,
  ⟨94,⟨3,11,0⟩⟩,
  ⟨95,⟨11,5,0⟩⟩,
  ⟨96,⟨3,11,0⟩⟩,
  ⟨97,⟨11,5,0⟩⟩,
  ⟨98,⟨3,11,0⟩⟩,
  ⟨99,⟨5,0,0⟩⟩,
  ⟨100,⟨11,0,0⟩⟩,
  ⟨101,⟨5,2,1⟩⟩,
  ⟨102,⟨11,5,0⟩⟩,
  ⟨103,⟨5,7,0⟩⟩,
  ⟨104,⟨11,14,0⟩⟩,
  ⟨105,⟨5,7,0⟩⟩,
  ⟨106,⟨11,14,0⟩⟩,
  ⟨107,⟨7,4,1⟩⟩,
  ⟨108,⟨14,9,0⟩⟩,
  ⟨109,⟨7,4,1⟩⟩,
  ⟨110,⟨14,9,0⟩⟩,
  ⟨111,⟨7,4,1⟩⟩,
  ⟨112,⟨14,9,0⟩⟩,
  ⟨113,⟨7,4,1⟩⟩,
  ⟨114,⟨9,0,0⟩⟩,
  ⟨115,⟨4,10,0⟩⟩,
  ⟨116,⟨9,0,0⟩⟩,
  ⟨117,⟨4,10,0⟩⟩,
  ⟨118,⟨9,0,0⟩⟩,
  ⟨119,⟨4,10,0⟩⟩,
  ⟨120,⟨9,0,0⟩⟩,
  ⟨121,⟨4,10,0⟩⟩,
  ⟨122,⟨0,0,0⟩⟩,
  ⟨123,⟨10,0,0⟩⟩,
  ⟨124,⟨0,1,0⟩⟩,
  ⟨125,⟨10,1,0⟩⟩,
  ⟨126,⟨0,3,0⟩⟩,
  ⟨127,⟨10,3,0⟩⟩,
  ⟨128,⟨0,7,0⟩⟩,
  ⟨129,⟨10,7,0⟩⟩,
  ⟨130,⟨15,6,0⟩⟩,
  ⟨131,⟨6,12,0⟩⟩,
  ⟨132,⟨14,4,0⟩⟩,
  ⟨133,⟨5,9,1⟩⟩,
  ⟨134,⟨12,9,0⟩⟩,
  ⟨135,⟨3,2,1⟩⟩,
  ⟨136,⟨7,5,0⟩⟩,
  ⟨137,⟨12,13,1⟩⟩,
  ⟨138,⟨5,8,0⟩⟩,
  ⟨139,⟨12,13,1⟩⟩,
  ⟨140,⟨5,8,0⟩⟩,
  ⟨141,⟨12,13,1⟩⟩,
  ⟨142,⟨5,8,0⟩⟩,
  ⟨143,⟨12,13,1⟩⟩,
  ⟨144,⟨5,8,0⟩⟩,
  ⟨145,⟨13,11,0⟩⟩,
  ⟨146,⟨8,3,0⟩⟩,
  ⟨147,⟨13,11,0⟩⟩,
  ⟨148,⟨8,3,0⟩⟩,
  ⟨149,⟨13,11,0⟩⟩,
  ⟨150,⟨8,3,0⟩⟩,
  ⟨151,⟨13,11,0⟩⟩,
  ⟨152,⟨3,2,0⟩⟩,
  ⟨153,⟨11,5,0⟩⟩,
  ⟨154,⟨3,11,0⟩⟩,
  ⟨155,⟨11,5,0⟩⟩,
  ⟨156,⟨3,11,0⟩⟩,
  ⟨157,⟨11,5,0⟩⟩,
  ⟨158,⟨3,11,0⟩⟩,
  ⟨159,⟨11,5,0⟩⟩,
  ⟨160,⟨11,0,0⟩⟩,
  ⟨161,⟨5,2,1⟩⟩,
  ⟨162,⟨11,5,0⟩⟩,
  ⟨163,⟨5,7,0⟩⟩,
  ⟨164,⟨11,14,0⟩⟩,
  ⟨165,⟨5,7,0⟩⟩,
  ⟨166,⟨11,14,0⟩⟩,
  ⟨167,⟨5,7,0⟩⟩,
  ⟨168,⟨14,9,0⟩⟩,
  ⟨169,⟨7,4,1⟩⟩,
  ⟨170,⟨14,9,0⟩⟩,
  ⟨171,⟨7,4,1⟩⟩,
  ⟨172,⟨14,9,0⟩⟩,
  ⟨173,⟨7,4,1⟩⟩,
  ⟨174,⟨14,9,0⟩⟩,
  ⟨175,⟨4,10,0⟩⟩,
  ⟨176,⟨9,0,0⟩⟩,
  ⟨177,⟨4,10,0⟩⟩,
  ⟨178,⟨9,0,0⟩⟩,
  ⟨179,⟨4,10,0⟩⟩,
  ⟨180,⟨9,0,0⟩⟩,
  ⟨181,⟨4,10,0⟩⟩,
  ⟨182,⟨9,0,0⟩⟩,
  ⟨183,⟨10,0,0⟩⟩,
  ⟨184,⟨0,1,0⟩⟩,
  ⟨185,⟨10,1,0⟩⟩,
  ⟨186,⟨0,3,0⟩⟩,
  ⟨187,⟨10,3,0⟩⟩,
  ⟨188,⟨0,7,0⟩⟩,
  ⟨189,⟨10,7,0⟩⟩,
  ⟨190,⟨15,6,0⟩⟩,
  ⟨191,⟨6,12,0⟩⟩,
  ⟨192,⟨14,4,0⟩⟩,
  ⟨193,⟨5,9,1⟩⟩,
  ⟨194,⟨12,9,0⟩⟩,
  ⟨195,⟨3,2,1⟩⟩,
  ⟨196,⟨7,5,0⟩⟩,
  ⟨197,⟨7,12,1⟩⟩,
  ⟨198,⟨5,8,0⟩⟩,
  ⟨199,⟨12,13,1⟩⟩,
  ⟨200,⟨5,8,0⟩⟩,
  ⟨201,⟨12,13,1⟩⟩,
  ⟨202,⟨5,8,0⟩⟩,
  ⟨203,⟨12,13,1⟩⟩,
  ⟨204,⟨5,8,0⟩⟩,
  ⟨205,⟨12,13,1⟩⟩,
  ⟨206,⟨8,3,0⟩⟩,
  ⟨207,⟨13,11,0⟩⟩,
  ⟨208,⟨8,3,0⟩⟩,
  ⟨209,⟨13,11,0⟩⟩,
  ⟨210,⟨8,3,0⟩⟩,
  ⟨211,⟨13,11,0⟩⟩,
  ⟨212,⟨8,3,0⟩⟩,
  ⟨213,⟨11,0,1⟩⟩,
  ⟨214,⟨3,2,0⟩⟩,
  ⟨215,⟨11,5,0⟩⟩,
  ⟨216,⟨3,11,0⟩⟩,
  ⟨217,⟨11,5,0⟩⟩,
  ⟨218,⟨3,11,0⟩⟩,
  ⟨219,⟨11,5,0⟩⟩,
  ⟨220,⟨3,11,0⟩⟩,
  ⟨221,⟨5,0,0⟩⟩,
  ⟨222,⟨11,0,0⟩⟩,
  ⟨223,⟨5,2,1⟩⟩,
  ⟨224,⟨11,5,0⟩⟩,
  ⟨225,⟨5,7,0⟩⟩,
  ⟨226,⟨11,14,0⟩⟩,
  ⟨227,⟨5,7,0⟩⟩,
  ⟨228,⟨14,9,0⟩⟩,
  ⟨229,⟨7,4,1⟩⟩,
  ⟨230,⟨14,9,0⟩⟩,
  ⟨231,⟨7,4,1⟩⟩,
  ⟨232,⟨14,9,0⟩⟩,
  ⟨233,⟨7,4,1⟩⟩,
  ⟨234,⟨14,9,0⟩⟩,
  ⟨235,⟨7,4,1⟩⟩,
  ⟨236,⟨9,0,0⟩⟩,
  ⟨237,⟨4,10,0⟩⟩,
  ⟨238,⟨9,0,0⟩⟩,
  ⟨239,⟨4,10,0⟩⟩,
  ⟨240,⟨9,0,0⟩⟩,
  ⟨241,⟨4,10,0⟩⟩,
  ⟨242,⟨9,0,0⟩⟩,
  ⟨243,⟨4,10,0⟩⟩,
  ⟨244,⟨0,0,0⟩⟩,
  ⟨245,⟨10,0,0⟩⟩,
  ⟨246,⟨0,1,0⟩⟩,
  ⟨247,⟨10,1,0⟩⟩,
  ⟨248,⟨0,3,0⟩⟩,
  ⟨249,⟨10,3,0⟩⟩,
  ⟨250,⟨0,7,0⟩⟩,
  ⟨251,⟨7,3,0⟩⟩,
  ⟨252,⟨15,6,0⟩⟩,
  ⟨253,⟨6,12,0⟩⟩,
  ⟨254,⟨14,4,0⟩⟩,
  ⟨255,⟨5,9,1⟩⟩,
  ⟨256,⟨12,9,0⟩⟩,
  ⟨257,⟨3,2,1⟩⟩,
  ⟨258,⟨7,5,0⟩⟩,
  ⟨259,⟨12,13,1⟩⟩,
  ⟨260,⟨5,8,0⟩⟩,
  ⟨261,⟨12,13,1⟩⟩,
  ⟨262,⟨5,8,0⟩⟩,
  ⟨263,⟨12,13,1⟩⟩,
  ⟨264,⟨5,8,0⟩⟩,
  ⟨265,⟨12,13,1⟩⟩,
  ⟨266,⟨8,3,0⟩⟩,
  ⟨267,⟨13,11,0⟩⟩,
  ⟨268,⟨8,3,0⟩⟩,
  ⟨269,⟨13,11,0⟩⟩,
  ⟨270,⟨8,3,0⟩⟩,
  ⟨271,⟨13,11,0⟩⟩,
  ⟨272,⟨8,3,0⟩⟩,
  ⟨273,⟨13,11,0⟩⟩,
  ⟨274,⟨3,2,0⟩⟩,
  ⟨275,⟨11,5,0⟩⟩,
  ⟨276,⟨3,11,0⟩⟩,
  ⟨277,⟨11,5,0⟩⟩,
  ⟨278,⟨3,11,0⟩⟩,
  ⟨279,⟨11,5,0⟩⟩,
  ⟨280,⟨3,11,0⟩⟩,
  ⟨281,⟨11,5,0⟩⟩,
  ⟨282,⟨11,0,0⟩⟩,
  ⟨283,⟨5,2,1⟩⟩,
  ⟨284,⟨11,5,0⟩⟩,
  ⟨285,⟨5,7,0⟩⟩,
  ⟨286,⟨11,14,0⟩⟩,
  ⟨287,⟨5,7,0⟩⟩,
  ⟨288,⟨11,14,0⟩⟩,
  ⟨289,⟨7,4,1⟩⟩,
  ⟨290,⟨14,9,0⟩⟩,
  ⟨291,⟨7,4,1⟩⟩,
  ⟨292,⟨14,9,0⟩⟩,
  ⟨293,⟨7,4,1⟩⟩,
  ⟨294,⟨14,9,0⟩⟩,
  ⟨295,⟨7,4,1⟩⟩,
  ⟨296,⟨14,9,0⟩⟩,
  ⟨297,⟨4,10,0⟩⟩,
  ⟨298,⟨9,0,0⟩⟩,
  ⟨299,⟨4,10,0⟩⟩,
  ⟨300,⟨9,0,0⟩⟩,
  ⟨301,⟨4,10,0⟩⟩,
  ⟨302,⟨9,0,0⟩⟩,
  ⟨303,⟨4,10,0⟩⟩,
  ⟨0,⟨0,0,0⟩⟩
]

def spliceVertices : Array Vertex := #[
  ⟨0,⟨0,16,0⟩⟩,
  ⟨1,⟨10,7,1⟩⟩,
  ⟨2,⟨0,16,0⟩⟩,
  ⟨3,⟨10,7,1⟩⟩,
  ⟨4,⟨0,16,0⟩⟩,
  ⟨5,⟨10,7,1⟩⟩,
  ⟨6,⟨0,16,0⟩⟩,
  ⟨7,⟨10,7,1⟩⟩,
  ⟨8,⟨16,5,0⟩⟩,
  ⟨9,⟨7,12,1⟩⟩,
  ⟨10,⟨16,5,0⟩⟩,
  ⟨11,⟨7,12,1⟩⟩,
  ⟨12,⟨16,5,0⟩⟩,
  ⟨13,⟨7,12,1⟩⟩,
  ⟨14,⟨16,5,0⟩⟩,
  ⟨15,⟨7,12,1⟩⟩,
  ⟨16,⟨5,8,0⟩⟩,
  ⟨17,⟨12,13,1⟩⟩,
  ⟨18,⟨5,8,0⟩⟩,
  ⟨19,⟨12,13,1⟩⟩,
  ⟨20,⟨5,8,0⟩⟩,
  ⟨21,⟨12,13,1⟩⟩,
  ⟨22,⟨5,8,0⟩⟩,
  ⟨23,⟨13,11,0⟩⟩,
  ⟨24,⟨8,3,1⟩⟩,
  ⟨25,⟨13,11,0⟩⟩,
  ⟨26,⟨8,3,1⟩⟩,
  ⟨27,⟨13,11,0⟩⟩,
  ⟨28,⟨8,3,1⟩⟩,
  ⟨29,⟨13,11,0⟩⟩,
  ⟨30,⟨8,3,1⟩⟩,
  ⟨31,⟨11,5,0⟩⟩,
  ⟨32,⟨3,11,1⟩⟩,
  ⟨33,⟨11,5,0⟩⟩,
  ⟨34,⟨3,11,1⟩⟩,
  ⟨35,⟨11,5,0⟩⟩,
  ⟨36,⟨3,11,1⟩⟩,
  ⟨37,⟨11,5,0⟩⟩,
  ⟨38,⟨11,14,0⟩⟩,
  ⟨39,⟨5,7,0⟩⟩,
  ⟨40,⟨11,14,0⟩⟩,
  ⟨41,⟨5,7,0⟩⟩,
  ⟨42,⟨11,14,0⟩⟩,
  ⟨43,⟨5,7,0⟩⟩,
  ⟨44,⟨11,14,0⟩⟩,
  ⟨45,⟨5,7,0⟩⟩,
  ⟨46,⟨14,9,0⟩⟩,
  ⟨47,⟨7,4,1⟩⟩,
  ⟨48,⟨14,9,0⟩⟩,
  ⟨49,⟨7,4,1⟩⟩,
  ⟨50,⟨14,9,0⟩⟩,
  ⟨51,⟨7,4,1⟩⟩,
  ⟨52,⟨14,9,0⟩⟩,
  ⟨53,⟨7,4,1⟩⟩,
  ⟨54,⟨9,0,1⟩⟩,
  ⟨55,⟨4,10,0⟩⟩,
  ⟨56,⟨9,0,1⟩⟩,
  ⟨57,⟨4,10,0⟩⟩,
  ⟨58,⟨9,0,1⟩⟩,
  ⟨59,⟨4,10,0⟩⟩,
  ⟨60,⟨9,0,0⟩⟩,
  ⟨61,⟨10,0,0⟩⟩,
  ⟨62,⟨0,1,0⟩⟩,
  ⟨63,⟨10,1,0⟩⟩,
  ⟨64,⟨0,3,0⟩⟩,
  ⟨65,⟨10,3,0⟩⟩,
  ⟨66,⟨0,7,0⟩⟩,
  ⟨67,⟨10,7,0⟩⟩,
  ⟨68,⟨0,15,0⟩⟩,
  ⟨69,⟨6,12,0⟩⟩,
  ⟨70,⟨14,4,0⟩⟩,
  ⟨71,⟨5,9,1⟩⟩,
  ⟨72,⟨12,9,0⟩⟩,
  ⟨73,⟨3,2,1⟩⟩,
  ⟨74,⟨7,5,0⟩⟩,
  ⟨75,⟨7,12,1⟩⟩,
  ⟨76,⟨5,8,0⟩⟩,
  ⟨77,⟨12,13,1⟩⟩,
  ⟨78,⟨5,8,0⟩⟩,
  ⟨79,⟨12,13,1⟩⟩,
  ⟨80,⟨5,8,0⟩⟩,
  ⟨81,⟨12,13,1⟩⟩,
  ⟨82,⟨5,8,0⟩⟩,
  ⟨83,⟨12,13,1⟩⟩,
  ⟨84,⟨8,3,1⟩⟩,
  ⟨85,⟨13,11,0⟩⟩,
  ⟨86,⟨8,3,1⟩⟩,
  ⟨87,⟨13,11,0⟩⟩,
  ⟨88,⟨8,3,1⟩⟩,
  ⟨89,⟨13,11,0⟩⟩,
  ⟨90,⟨8,3,1⟩⟩,
  ⟨91,⟨13,11,0⟩⟩,
  ⟨92,⟨3,11,1⟩⟩,
  ⟨93,⟨11,5,0⟩⟩,
  ⟨94,⟨3,11,1⟩⟩,
  ⟨95,⟨11,5,0⟩⟩,
  ⟨96,⟨3,11,1⟩⟩,
  ⟨97,⟨11,5,0⟩⟩,
  ⟨98,⟨3,11,1⟩⟩,
  ⟨99,⟨5,7,0⟩⟩,
  ⟨100,⟨11,14,0⟩⟩,
  ⟨101,⟨5,7,0⟩⟩,
  ⟨102,⟨11,14,0⟩⟩,
  ⟨103,⟨5,7,0⟩⟩,
  ⟨104,⟨11,14,0⟩⟩,
  ⟨105,⟨5,7,0⟩⟩,
  ⟨106,⟨11,14,0⟩⟩,
  ⟨107,⟨7,4,1⟩⟩,
  ⟨108,⟨14,9,0⟩⟩,
  ⟨109,⟨7,4,1⟩⟩,
  ⟨110,⟨14,9,0⟩⟩,
  ⟨111,⟨7,4,1⟩⟩,
  ⟨112,⟨14,9,0⟩⟩,
  ⟨113,⟨7,4,1⟩⟩,
  ⟨114,⟨9,0,1⟩⟩,
  ⟨115,⟨4,10,0⟩⟩,
  ⟨116,⟨9,0,1⟩⟩,
  ⟨117,⟨4,10,0⟩⟩,
  ⟨118,⟨9,0,1⟩⟩,
  ⟨119,⟨4,10,0⟩⟩,
  ⟨120,⟨9,0,1⟩⟩,
  ⟨121,⟨4,10,0⟩⟩,
  ⟨122,⟨0,16,0⟩⟩,
  ⟨123,⟨10,7,1⟩⟩,
  ⟨124,⟨0,16,0⟩⟩,
  ⟨125,⟨10,7,1⟩⟩,
  ⟨126,⟨0,16,0⟩⟩,
  ⟨127,⟨10,7,1⟩⟩,
  ⟨128,⟨0,16,0⟩⟩,
  ⟨129,⟨10,7,1⟩⟩,
  ⟨130,⟨16,5,0⟩⟩,
  ⟨131,⟨7,12,1⟩⟩,
  ⟨132,⟨16,5,0⟩⟩,
  ⟨133,⟨7,12,1⟩⟩,
  ⟨134,⟨16,5,0⟩⟩,
  ⟨135,⟨7,12,1⟩⟩,
  ⟨136,⟨16,5,0⟩⟩,
  ⟨137,⟨12,13,1⟩⟩,
  ⟨138,⟨5,8,0⟩⟩,
  ⟨139,⟨12,13,1⟩⟩,
  ⟨140,⟨5,8,0⟩⟩,
  ⟨141,⟨12,13,1⟩⟩,
  ⟨142,⟨5,8,0⟩⟩,
  ⟨143,⟨12,13,1⟩⟩,
  ⟨144,⟨5,8,0⟩⟩,
  ⟨145,⟨13,11,0⟩⟩,
  ⟨146,⟨8,3,1⟩⟩,
  ⟨147,⟨13,11,0⟩⟩,
  ⟨148,⟨8,3,1⟩⟩,
  ⟨149,⟨13,11,0⟩⟩,
  ⟨150,⟨8,3,1⟩⟩,
  ⟨151,⟨13,11,0⟩⟩,
  ⟨152,⟨3,11,1⟩⟩,
  ⟨153,⟨11,5,0⟩⟩,
  ⟨154,⟨3,11,1⟩⟩,
  ⟨155,⟨11,5,0⟩⟩,
  ⟨156,⟨3,11,1⟩⟩,
  ⟨157,⟨11,5,0⟩⟩,
  ⟨158,⟨3,11,1⟩⟩,
  ⟨159,⟨11,5,0⟩⟩,
  ⟨160,⟨11,14,0⟩⟩,
  ⟨161,⟨5,7,0⟩⟩,
  ⟨162,⟨11,14,0⟩⟩,
  ⟨163,⟨5,7,0⟩⟩,
  ⟨164,⟨11,14,0⟩⟩,
  ⟨165,⟨5,7,0⟩⟩,
  ⟨166,⟨11,14,0⟩⟩,
  ⟨167,⟨5,7,0⟩⟩,
  ⟨168,⟨14,9,0⟩⟩,
  ⟨169,⟨7,4,1⟩⟩,
  ⟨170,⟨14,9,0⟩⟩,
  ⟨171,⟨7,4,1⟩⟩,
  ⟨172,⟨14,9,0⟩⟩,
  ⟨173,⟨7,4,1⟩⟩,
  ⟨174,⟨14,9,0⟩⟩,
  ⟨175,⟨4,10,0⟩⟩,
  ⟨176,⟨9,0,1⟩⟩,
  ⟨177,⟨4,10,0⟩⟩,
  ⟨178,⟨9,0,1⟩⟩,
  ⟨179,⟨4,10,0⟩⟩,
  ⟨180,⟨9,0,1⟩⟩,
  ⟨181,⟨4,10,0⟩⟩,
  ⟨182,⟨9,0,1⟩⟩,
  ⟨183,⟨10,7,1⟩⟩,
  ⟨184,⟨0,16,0⟩⟩,
  ⟨185,⟨10,7,1⟩⟩,
  ⟨186,⟨0,16,0⟩⟩,
  ⟨187,⟨10,7,1⟩⟩,
  ⟨188,⟨0,16,0⟩⟩,
  ⟨189,⟨10,7,1⟩⟩,
  ⟨190,⟨16,5,0⟩⟩,
  ⟨191,⟨7,12,1⟩⟩,
  ⟨192,⟨16,5,0⟩⟩,
  ⟨193,⟨7,12,1⟩⟩,
  ⟨194,⟨16,5,0⟩⟩,
  ⟨195,⟨7,12,1⟩⟩,
  ⟨196,⟨16,5,0⟩⟩,
  ⟨197,⟨7,12,1⟩⟩,
  ⟨198,⟨5,8,0⟩⟩,
  ⟨199,⟨12,13,1⟩⟩,
  ⟨200,⟨5,8,0⟩⟩,
  ⟨201,⟨12,13,1⟩⟩,
  ⟨202,⟨5,8,0⟩⟩,
  ⟨203,⟨12,13,1⟩⟩,
  ⟨204,⟨5,8,0⟩⟩,
  ⟨205,⟨12,13,1⟩⟩,
  ⟨206,⟨8,3,1⟩⟩,
  ⟨207,⟨13,11,0⟩⟩,
  ⟨208,⟨8,3,1⟩⟩,
  ⟨209,⟨13,11,0⟩⟩,
  ⟨210,⟨8,3,1⟩⟩,
  ⟨211,⟨13,11,0⟩⟩,
  ⟨212,⟨8,3,1⟩⟩,
  ⟨213,⟨11,5,0⟩⟩,
  ⟨214,⟨3,11,1⟩⟩,
  ⟨215,⟨11,5,0⟩⟩,
  ⟨216,⟨3,11,1⟩⟩,
  ⟨217,⟨11,5,0⟩⟩,
  ⟨218,⟨3,11,1⟩⟩,
  ⟨219,⟨11,5,0⟩⟩,
  ⟨220,⟨3,11,1⟩⟩,
  ⟨221,⟨5,7,0⟩⟩,
  ⟨222,⟨11,14,0⟩⟩,
  ⟨223,⟨5,7,0⟩⟩,
  ⟨224,⟨11,14,0⟩⟩,
  ⟨225,⟨5,7,0⟩⟩,
  ⟨226,⟨11,14,0⟩⟩,
  ⟨227,⟨5,7,0⟩⟩,
  ⟨228,⟨14,9,0⟩⟩,
  ⟨229,⟨7,4,1⟩⟩,
  ⟨230,⟨14,9,0⟩⟩,
  ⟨231,⟨7,4,1⟩⟩,
  ⟨232,⟨14,9,0⟩⟩,
  ⟨233,⟨7,4,1⟩⟩,
  ⟨234,⟨14,9,0⟩⟩,
  ⟨235,⟨7,4,1⟩⟩,
  ⟨236,⟨9,0,1⟩⟩,
  ⟨237,⟨4,10,0⟩⟩,
  ⟨238,⟨9,0,1⟩⟩,
  ⟨239,⟨4,10,0⟩⟩,
  ⟨240,⟨9,0,1⟩⟩,
  ⟨241,⟨4,10,0⟩⟩,
  ⟨242,⟨9,0,1⟩⟩,
  ⟨243,⟨4,10,0⟩⟩,
  ⟨244,⟨0,16,0⟩⟩,
  ⟨245,⟨10,7,1⟩⟩,
  ⟨246,⟨0,16,0⟩⟩,
  ⟨247,⟨10,7,1⟩⟩,
  ⟨248,⟨0,16,0⟩⟩,
  ⟨249,⟨10,7,1⟩⟩,
  ⟨250,⟨0,16,0⟩⟩,
  ⟨251,⟨7,12,1⟩⟩,
  ⟨252,⟨16,5,0⟩⟩,
  ⟨253,⟨7,12,1⟩⟩,
  ⟨254,⟨16,5,0⟩⟩,
  ⟨255,⟨7,12,1⟩⟩,
  ⟨256,⟨16,5,0⟩⟩,
  ⟨257,⟨7,12,1⟩⟩,
  ⟨258,⟨16,5,0⟩⟩,
  ⟨259,⟨12,13,1⟩⟩,
  ⟨260,⟨5,8,0⟩⟩,
  ⟨261,⟨12,13,1⟩⟩,
  ⟨262,⟨5,8,0⟩⟩,
  ⟨263,⟨12,13,1⟩⟩,
  ⟨264,⟨5,8,0⟩⟩,
  ⟨265,⟨12,13,1⟩⟩,
  ⟨266,⟨8,3,1⟩⟩,
  ⟨267,⟨13,11,0⟩⟩,
  ⟨268,⟨8,3,1⟩⟩,
  ⟨269,⟨13,11,0⟩⟩,
  ⟨270,⟨8,3,1⟩⟩,
  ⟨271,⟨13,11,0⟩⟩,
  ⟨272,⟨8,3,1⟩⟩,
  ⟨273,⟨13,11,0⟩⟩,
  ⟨274,⟨3,11,1⟩⟩,
  ⟨275,⟨11,5,0⟩⟩,
  ⟨276,⟨3,11,1⟩⟩,
  ⟨277,⟨11,5,0⟩⟩,
  ⟨278,⟨3,11,1⟩⟩,
  ⟨279,⟨11,5,0⟩⟩,
  ⟨280,⟨3,11,1⟩⟩,
  ⟨281,⟨11,5,0⟩⟩,
  ⟨282,⟨11,14,0⟩⟩,
  ⟨283,⟨5,7,0⟩⟩,
  ⟨284,⟨11,14,0⟩⟩,
  ⟨285,⟨5,7,0⟩⟩,
  ⟨286,⟨11,14,0⟩⟩,
  ⟨287,⟨5,7,0⟩⟩,
  ⟨288,⟨11,14,0⟩⟩,
  ⟨289,⟨7,4,1⟩⟩,
  ⟨290,⟨14,9,0⟩⟩,
  ⟨291,⟨7,4,1⟩⟩,
  ⟨292,⟨14,9,0⟩⟩,
  ⟨293,⟨7,4,1⟩⟩,
  ⟨294,⟨14,9,0⟩⟩,
  ⟨295,⟨7,4,1⟩⟩,
  ⟨296,⟨14,9,0⟩⟩,
  ⟨297,⟨4,10,0⟩⟩,
  ⟨298,⟨9,0,1⟩⟩,
  ⟨299,⟨4,10,0⟩⟩,
  ⟨300,⟨9,0,1⟩⟩,
  ⟨301,⟨4,10,0⟩⟩,
  ⟨302,⟨9,0,1⟩⟩,
  ⟨303,⟨4,10,0⟩⟩,
  ⟨0,⟨0,16,0⟩⟩
]

def originalWalk (t : Nat) : Vertex := periodicWalk 1 originalVertices t

def spliceWalk (t : Nat) : Vertex := periodicWalk 1 spliceVertices t

/-- The original saved304-edge path, with every edge and the final seam. -/
theorem original_cycle_checked : CheckedCycle 1 originalVertices 8 := by
  decide +kernel

private theorem original_clock : ∀ i : Fin 304,
    (vertexAt originalVertices i.val).phase=i := by
  decide +kernel

theorem original_marked_head :
    (originalWalk 8).state.x.val=15 ∧
    (NeutralNineCap.EightBulkRotation.word 8).getD 0 0=16 := by
  decide +kernel

/-- Literal inlet data only. Existing actual carry-escape results can reject
a realization of these seven bits by one coherent physical suffix. -/
theorem original_opening_bits_zero : ∀ i : Fin 7,
    (originalWalk i.val).state.b.val=0 := by
  decide +kernel

/-- Every positive number of304-clock laps repeats this SAME prefix witness.
In particular a nine-lap period cannot repair coefficient rigidity of Step. -/
theorem original_all_positive_laps (k : Nat) (hk : 0<k) :
    ClosedPrefixWalk originalWalk (304*k) ∧
    8<304*k ∧
    (originalWalk 8).state.x.val≠
      (NeutralNineCap.EightBulkRotation.word 8).getD 0 0 := by
  refine ⟨one_lap_all_positive original_cycle_checked original_clock k hk,by omega,?_⟩
  rcases original_marked_head with ⟨ha,hb⟩
  rw [ha,hb]
  decide

theorem original_nine_lap_witness :
    ClosedPrefixWalk originalWalk 2736 ∧
    8<2736 ∧
    (originalWalk 8).state.x.val≠
      (NeutralNineCap.EightBulkRotation.word 8).getD 0 0 := by
  exact original_all_positive_laps 9 (by decide)

/-- The deterministic splice has its own complete304-edge certificate. -/
theorem splice_cycle_checked : CheckedCycle 1 spliceVertices 69 := by
  decide +kernel

private theorem splice_clock : ∀ i : Fin 304,
    (vertexAt spliceVertices i.val).phase=i := by
  decide +kernel

theorem splice_marked_head :
    (spliceWalk 69).state.x.val=6 ∧
    (NeutralNineCap.EightBulkRotation.word 69).getD 0 0=7 := by
  decide +kernel

/-- These are literal opening observations, not a complete physical-cap
or all-phase filter-satisfaction theorem. -/
theorem splice_opening_checks :
    (spliceWalk 0).state.x.val=0 ∧
    (spliceWalk 0).state.y.val=16 ∧
    (spliceWalk 8).state.x.val=16 ∧
    (spliceWalk 1).state.b.val=1 := by
  decide +kernel

theorem splice_all_positive_laps (k : Nat) (hk : 0<k) :
    ClosedPrefixWalk spliceWalk (304*k) ∧
    69<304*k ∧
    (spliceWalk 69).state.x.val≠
      (NeutralNineCap.EightBulkRotation.word 69).getD 0 0 := by
  refine ⟨one_lap_all_positive splice_cycle_checked splice_clock k hk,by omega,?_⟩
  rcases splice_marked_head with ⟨ha,hb⟩
  rw [ha,hb]
  decide

theorem splice_nine_lap_witness :
    ClosedPrefixWalk spliceWalk 2736 ∧
    69<2736 ∧
    (spliceWalk 69).state.x.val≠
      (NeutralNineCap.EightBulkRotation.word 69).getD 0 0 := by
  exact splice_all_positive_laps 9 (by decide)

#print axioms original_cycle_checked
#print axioms original_marked_head
#print axioms original_opening_bits_zero
#print axioms original_all_positive_laps
#print axioms original_nine_lap_witness
#print axioms splice_cycle_checked
#print axioms splice_marked_head
#print axioms splice_opening_checks
#print axioms splice_all_positive_laps
#print axioms splice_nine_lap_witness

end NeutralNineCap.EightBulkTwoColumnCycles
