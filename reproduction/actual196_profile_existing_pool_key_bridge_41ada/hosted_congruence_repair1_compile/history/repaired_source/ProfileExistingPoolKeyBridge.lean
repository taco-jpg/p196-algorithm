import P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileCompactNumericClause

/-! Bind the accepted compact-clause interface to existing native pool rows.
UNCOMPILED source. The physical key constructors represent only the two
strictly typed Python tuple variants consumed by the current adapter.
PoolEvidence must be supplied for a particular retained obj2id snapshot;
this file does not claim that any actual snapshot has already been checked.
No fresh ID, new witness, Python execution, or full-CNF equivalence is asserted. -/
namespace Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.RcLeastWitness.CutExactness.FiniteClause.Separator.Compact.Numeric.ExistingPool
open Agent107.FoldedDFA
open NativeVendor NativeEncodingCompleteness FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- The valid native Python states: ("INIT",), (0,c,e,0), and (1,c,e,d).
These constructors model only values accepted by Python's exact type checks;
they do not coerce raw Python booleans or malformed tuples. -/
inductive NativeTuple where
  | initial
  | phaseZero (carry ending : Fin 2)
  | phaseOne (carry ending : Fin 2) (digit : Fin 10)
  deriving DecidableEq

/-- Exact order of folded.states(10) after INVALID is removed. This is a
literal key table, not a new transducer-state or transition enumeration. -/
private def tupleStates : List NativeTuple :=
  [.initial,
   .phaseZero 0 0,
   .phaseOne 0 0 0, .phaseOne 0 0 1, .phaseOne 0 0 2,
   .phaseOne 0 0 3, .phaseOne 0 0 4, .phaseOne 0 0 5,
   .phaseOne 0 0 6, .phaseOne 0 0 7, .phaseOne 0 0 8, .phaseOne 0 0 9,
   .phaseZero 0 1,
   .phaseOne 0 1 0, .phaseOne 0 1 1, .phaseOne 0 1 2,
   .phaseOne 0 1 3, .phaseOne 0 1 4, .phaseOne 0 1 5,
   .phaseOne 0 1 6, .phaseOne 0 1 7, .phaseOne 0 1 8, .phaseOne 0 1 9,
   .phaseZero 1 0,
   .phaseOne 1 0 0, .phaseOne 1 0 1, .phaseOne 1 0 2,
   .phaseOne 1 0 3, .phaseOne 1 0 4, .phaseOne 1 0 5,
   .phaseOne 1 0 6, .phaseOne 1 0 7, .phaseOne 1 0 8, .phaseOne 1 0 9,
   .phaseZero 1 1,
   .phaseOne 1 1 0, .phaseOne 1 1 1, .phaseOne 1 1 2,
   .phaseOne 1 1 3, .phaseOne 1 1 4, .phaseOne 1 1 5,
   .phaseOne 1 1 6, .phaseOne 1 1 7, .phaseOne 1 1 8, .phaseOne 1 1 9]

def nativeTuple (index : Fin 45) : NativeTuple := tupleStates.get index

/-- Exact arithmetic in the retained route.native_index, restricted to its
accepted tuple shapes. Invalid raw Python values have no inhabitant here. -/
def tupleIndex : NativeTuple → Nat
  | .initial => 0
  | .phaseZero carry ending => 1 + 11 * (2 * carry.val + ending.val)
  | .phaseOne carry ending digit =>
      2 + 11 * (2 * carry.val + ending.val) + digit.val

private theorem tuple_index_round_trip :
    ∀ index : Fin 45, tupleIndex (nativeTuple index) = index.val := by
  decide +kernel

/-- Typed representations of the exact Python keys ("Rc",a,b,native_tuple)
and ("d",a,letter,successor). The tags are disjoint and coordinates do not move. -/
inductive PhysicalKey where
  | rc (a b : Nat) (state : NativeTuple)
  | d (a letter successor : Nat)
  deriving DecidableEq

def physicalKey {N : Nat} : NativeKey N → PhysicalKey
  | .rc index a b => .rc a.val b.val (nativeTuple index.val)
  | .d a letter successor => .d a.val letter.val successor.val

private theorem physical_key_injective {N : Nat} (left right : NativeKey N)
    (hequal : physicalKey left = physicalKey right) : left = right := by
  cases left with
  | rc index a b =>
      cases right with
      | rc other c d =>
          change PhysicalKey.rc a.val b.val (nativeTuple index.val) =
            PhysicalKey.rc c.val d.val (nativeTuple other.val) at hequal
          have hparts := PhysicalKey.rc.inj hequal
          have hi : index.val.val = other.val.val := by
            simpa only [tuple_index_round_trip] using
              congrArg tupleIndex hparts.2.2
          have hindex : index = other := Subtype.ext (Fin.ext hi)
          have ha : a = c := Fin.ext hparts.1
          have hb : b = d := Fin.ext hparts.2.1
          cases hindex
          cases ha
          cases hb
          rfl
      | d _c _letter _successor => cases hequal
  | d a letter successor =>
      cases right with
      | rc _index _b _c => cases hequal
      | d b other target =>
          change PhysicalKey.d a.val letter.val successor.val =
            PhysicalKey.d b.val other.val target.val at hequal
          have hparts := PhysicalKey.d.inj hequal
          have ha : a = b := Fin.ext hparts.1
          have hl : letter = other := Fin.ext hparts.2.1
          have hp : successor = target := Fin.ext hparts.2.2
          cases ha
          cases hl
          cases hp
          rfl

/-- Read-only lookup over the retained Rc/d projection of obj2id.items().
Zero is a missing-key sentinel and can never pass PoolEvidence for a needed key. -/
def lookupId : List (PhysicalKey × Nat) → PhysicalKey → Nat
  | [], _key => 0
  | row :: rest, key => if row.1 = key then row.2 else lookupId rest key

/-- Concrete finite-pool obligations. key_unique is the dictionary property;
bounds/id_unique are the existing preflight's positive, bounded, distinct IDs.
complete requires every canonical Rc/d key, not merely the emitted pivot.
This proposition does not assert that a current Python snapshot satisfies it. -/
structure PoolEvidence (N top : Nat) (pool : List (PhysicalKey × Nat)) : Prop where
  bounds : ∀ row ∈ pool, 0 < row.2 ∧ row.2 ≤ top
  key_unique : ∀ left ∈ pool, ∀ right ∈ pool,
    left.1 = right.1 → left.2 = right.2
  id_unique : ∀ left ∈ pool, ∀ right ∈ pool,
    left.2 = right.2 → left.1 = right.1
  complete : ∀ key : NativeKey N, ∃ value, (physicalKey key, value) ∈ pool

private theorem lookup_of_member (pool : List (PhysicalKey × Nat))
    (key : PhysicalKey) (value : Nat) :
    (∀ left ∈ pool, ∀ right ∈ pool, left.1 = right.1 → left.2 = right.2) →
    (key, value) ∈ pool → lookupId pool key = value := by
  induction pool with
  | nil =>
      intro _hunique hmember
      cases hmember
  | cons row rest ih =>
      intro hunique hmember
      by_cases hequal : row.1 = key
      · have hvalue := hunique row List.mem_cons_self (key, value) hmember hequal
        simpa only [lookupId, if_pos hequal] using hvalue
      · have hrest : (key, value) ∈ rest := by
          rcases List.mem_cons.mp hmember with hhead | htail
          · exact False.elim (hequal (congrArg Prod.fst hhead).symm)
          · exact htail
        have hrest_unique :
            ∀ left ∈ rest, ∀ right ∈ rest,
              left.1 = right.1 → left.2 = right.2 := by
          intro left hleft right hright hkeys
          exact hunique left (List.mem_cons_of_mem row hleft)
            right (List.mem_cons_of_mem row hright) hkeys
        simpa only [lookupId, if_neg hequal] using ih hrest_unique hrest

/-- The accepted abstract interface is constructed from these exact lookup
values. It does not allocate IDs or choose a different map. -/
def existingIds {N top : Nat} (pool : List (PhysicalKey × Nat))
    (evidence : PoolEvidence N top pool) : ExistingIds N where
  value key := lookupId pool (physicalKey key)
  positive key := by
    obtain ⟨value, hmember⟩ := evidence.complete key
    rw [lookup_of_member pool (physicalKey key) value evidence.key_unique hmember]
    exact (evidence.bounds _ hmember).1
  injective left right hequal := by
    change lookupId pool (physicalKey left) = lookupId pool (physicalKey right) at hequal
    obtain ⟨a, ha⟩ := evidence.complete left
    obtain ⟨b, hb⟩ := evidence.complete right
    rw [lookup_of_member pool (physicalKey left) a evidence.key_unique ha,
      lookup_of_member pool (physicalKey right) b evidence.key_unique hb] at hequal
    exact physical_key_injective left right
      (evidence.id_unique _ ha _ hb hequal)

/-- Every resulting ID is an already present bounded pool entry. The full
typed Rc/d map is injective, including between the two distinct key tags. -/
theorem existing_pool_map {N top : Nat} (pool : List (PhysicalKey × Nat))
    (evidence : PoolEvidence N top pool) :
    (∀ key : NativeKey N,
      (physicalKey key, (existingIds pool evidence).value key) ∈ pool ∧
      0 < (existingIds pool evidence).value key ∧
      (existingIds pool evidence).value key ≤ top) ∧
    (∀ left right : NativeKey N,
      (existingIds pool evidence).value left = (existingIds pool evidence).value right →
      left = right) := by
  refine ⟨?_, (existingIds pool evidence).injective⟩
  intro key
  obtain ⟨value, hmember⟩ := evidence.complete key
  change (physicalKey key, lookupId pool (physicalKey key)) ∈ pool ∧
    0 < lookupId pool (physicalKey key) ∧ lookupId pool (physicalKey key) ≤ top
  rw [lookup_of_member pool (physicalKey key) value evidence.key_unique hmember]
  exact ⟨hmember, evidence.bounds _ hmember⟩

/-- Literal Python order: the one Rc pivot, followed by q-major/letter-major
existing d keys at the reference table's chosen successor. Negation is ordinary
signed integer negation, as in clause = [-value for value in ids]. -/
def physicalClause {N : Nat} (pool : List (PhysicalKey × Nat))
    (reference : DFA N) (pivot : Pivot N) : List Int :=
  -(Int.ofNat (lookupId pool
    (.rc pivot.2.1.val pivot.2.2.val (nativeTuple pivot.1.val)))) ::
  (List.ofFn (fun a : Fin N => a)).flatMap (fun a =>
    List.ofFn (fun letter : Fin 19 =>
      -(Int.ofNat (lookupId pool
        (.d a.val letter.val (reference.step a letter.val).val)))))

/-- Exact ordered literal equality, not only equisatisfiability. No fresh
variables, Boolean assignment, transducer row, or DFA witness is introduced. -/
theorem physical_clause_is_numeric {N top : Nat}
    (pool : List (PhysicalKey × Nat)) (evidence : PoolEvidence N top pool)
    (reference : DFA N) (pivot : Pivot N) :
    physicalClause pool reference pivot =
      numericClause (existingIds pool evidence) reference pivot := by
  unfold physicalClause numericClause
  have cons_eq {leftHead rightHead : Int} {leftTail rightTail : List Int}
      (hhead : leftHead = rightHead) (htail : leftTail = rightTail) :
      leftHead :: leftTail = rightHead :: rightTail := by
    cases hhead
    cases htail
    rfl
  apply cons_eq
  · exact (negative_id_is_signed_negation
      ((existingIds pool evidence).value (pivotKey pivot))
      ((existingIds pool evidence).positive (pivotKey pivot))).symm
  · apply congrArg
      (fun f : Fin N → List Int => (List.ofFn (fun a : Fin N => a)).flatMap f)
    funext a
    apply congrArg (fun f : Fin 19 → Int => List.ofFn f)
    funext letter
    exact (negative_id_is_signed_negation
      ((existingIds pool evidence).value
        (.d a letter (reference.step a letter.val)))
      ((existingIds pool evidence).positive
        (.d a letter (reference.step a letter.val)))).symm

/-- The existing checked-cut theorem now applies to the physical pool clause
for the SAME B, rc and assignment. Interpretation and actual snapshot binding
remain explicit; CutSupport is not inferred for an overmarked candidate. -/
theorem physical_clause_valid {N top : Nat}
    (pool : List (PhysicalKey × Nat)) (evidence : PoolEvidence N top pool)
    (assignment : Nat → Bool) (B : Encoding.BooleanDFA N)
    (honehot : B.OneHot) (rc : Nat → Fin N → Fin N → Prop)
    (hinterpretation : Interpretation (existingIds pool evidence) assignment B rc)
    (reference : DFA N) (cells : List (ReachDepth.Cell N)) (pivot : Pivot N)
    (hchecked : checkCertificate reference cells pivot = true)
    (hcuts : CutSupport B.toDFA rc) :
    ClauseHolds assignment (physicalClause pool reference pivot) := by
  rw [physical_clause_is_numeric pool evidence reference pivot]
  exact checked_numeric_clause_valid (existingIds pool evidence) assignment B
    honehot rc hinterpretation reference cells pivot hchecked hcuts

#print axioms existing_pool_map
#print axioms physical_clause_is_numeric
#print axioms physical_clause_valid
end Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.RcLeastWitness.CutExactness.FiniteClause.Separator.Compact.Numeric.ExistingPool
