import P196.UniformSixRelaxationProbe.SavedFiveHistorySeedCoverage

/-!
Sparse coverage of the ORIGINAL retained four-history arrows by the
ORIGINAL saved five-history IDs. No support decision is evaluated here.

A lookup row preserves the full outgoing list, including order and
duplicates. Each cell supplies one existing SeedId and proves its exact
source, target and two four-row projections. Completeness is therefore
checked over the supplied sparse arrows, without searching all 2911
seeds for every arrow.

The finite row certificates remain explicit new obligations. This
module neither certifies a concrete table nor supplies physical Entry,
admissibility of the first five monitor transitions, a six-row arrow,
or realization of a finite relaxation cycle.
-/
namespace UniformSixRelaxationProbe.RetainedFourArrowSavedFive

open SavedFiveHistorySeedCoverage

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/-- The target is the original Nat-valued outgoing entry. Its bound
follows from equality with the target of the supplied saved seed. -/
structure LiftCell where
  target : Nat
  seed : SeedId
deriving DecidableEq

abbrev LiftRows := HistoryId → List LiftCell

/-- Every association is checked against the supplied original Tables.
The support catalog D.cases is not inspected. -/
def CellCorrect (D : Tables) (u : HistoryId) (r : LiftCell) : Prop :=
  (D.seed r.seed).source = u ∧
  (D.seed r.seed).target.val = r.target ∧
  D.four u = (D.seed r.seed).word.prefix ∧
  D.four (D.seed r.seed).target = (D.seed r.seed).word.suffix

instance (D : Tables) (u : HistoryId) (r : LiftCell) :
    Decidable (CellCorrect D u r) := by
  unfold CellCorrect
  infer_instance

/-- The equality preserves the entire original adjacency row. Only
the supplied cells are traversed by the second conjunct. -/
def SeedLiftRow (D : Tables) (L : LiftRows) (u : HistoryId) : Prop :=
  (L u).map LiftCell.target = D.fourOutgoing u ∧
  (L u).all (fun r => decide (CellCorrect D u r)) = true

instance (D : Tables) (L : LiftRows) (u : HistoryId) :
    Decidable (SeedLiftRow D L u) := by
  unfold SeedLiftRow
  infer_instance

def SeedLiftCertificate (D : Tables) (L : LiftRows) : Prop :=
  ∀ u : HistoryId, SeedLiftRow D L u

private theorem five_eq_of_prefix_suffix (x y : Five)
    (hp : x.prefix = y.prefix) (hs : x.suffix = y.suffix) :
    x = y := by
  have ha := congrArg Four.a hp
  have hb := congrArg Four.b hp
  have hc := congrArg Four.c hp
  have hd := congrArg Four.d hp
  have he := congrArg Four.d hs
  cases x
  cases y
  simp only [Five.prefix, Five.suffix] at ha hb hc hd he
  cases ha
  cases hb
  cases hc
  cases hd
  cases he
  rfl

/-- The original source and target IDs are retained exactly. No
injectivity of the four-history table is assumed or required. -/
theorem seed_of_retained_arrow (D : Tables) (L : LiftRows)
    (cert : SeedLiftCertificate D L) (u v : HistoryId)
    (arrow : v.val ∈ D.fourOutgoing u) :
    ∃ q : SeedId,
      (D.seed q).source = u ∧
      (D.seed q).target = v ∧
      D.four u = (D.seed q).word.prefix ∧
      D.four v = (D.seed q).word.suffix := by
  rcases cert u with ⟨hmap, hall⟩
  have hv : v.val ∈ (L u).map LiftCell.target := by
    rw [hmap]
    exact arrow
  rcases List.mem_map.mp hv with ⟨r, hr, ht⟩
  have hcell : CellCorrect D u r :=
    of_decide_eq_true (List.all_eq_true.mp hall r hr)
  rcases hcell with ⟨hsource, htarget, hprefix, hsuffix⟩
  have htargetId : (D.seed r.seed).target = v :=
    Fin.ext (htarget.trans ht)
  refine ⟨r.seed, hsource, htargetId, hprefix, ?_⟩
  simpa only [htargetId] using hsuffix

/-- Exact prefix and suffix equality determines all five bounded
base IDs, hence all readouts attached to those IDs. -/
theorem saved_five_of_exact_arrow (D : Tables) (L : LiftRows)
    (cert : SeedLiftCertificate D L) (w : Five) (u v : HistoryId)
    (hprefix : D.four u = w.prefix)
    (hsuffix : D.four v = w.suffix)
    (arrow : v.val ∈ D.fourOutgoing u) :
    ∃ q : SeedId,
      (D.seed q).source = u ∧
      (D.seed q).target = v ∧
      (D.seed q).word = w := by
  obtain ⟨q, hsource, htarget, hp, hs⟩ :=
    seed_of_retained_arrow D L cert u v arrow
  refine ⟨q, hsource, htarget, ?_⟩
  exact five_eq_of_prefix_suffix (D.seed q).word w
    (hp.symm.trans hprefix) (hs.symm.trans hsuffix)

/-- This premise is definitionally the RetainedFourEdge interface of
FiniteNormalizedFourHistoryEntry. No FourCertificate, named physical
filter or predecessor support decision is repeated by this consumer. -/
theorem saved_five_of_retained_edge (D : Tables) (L : LiftRows)
    (cert : SeedLiftCertificate D L) (w : Five)
    (retained : ∃ u v : HistoryId,
      D.four u = w.prefix ∧ D.four v = w.suffix ∧
      v.val ∈ D.fourOutgoing u) :
    ∃ q : SeedId,
      (D.seed q).word = w ∧
      D.four (D.seed q).source = w.prefix ∧
      D.four (D.seed q).target = w.suffix ∧
      (D.seed q).target.val ∈ D.fourOutgoing (D.seed q).source := by
  obtain ⟨u, v, hp, hs, he⟩ := retained
  obtain ⟨q, hsource, htarget, hword⟩ :=
    saved_five_of_exact_arrow D L cert w u v hp hs he
  refine ⟨q, hword, ?_, ?_, ?_⟩
  · simpa only [hsource] using hp
  · simpa only [htarget] using hs
  · simpa only [hsource, htarget] using he

/-- Reuse the existing finite-block assembler. The 2314 rows fit in
145 blocks of at most16 rows; the final out-of-domain positions are
True under BoundedAt. No monolithic table reduction is introduced. -/
theorem lift_certificate_of_blocks (D : Tables) (L : LiftRows)
    (checks : ∀ b : Fin 145, Block16 (SeedLiftRow D L) b.val) :
    SeedLiftCertificate D L := by
  exact all_of_blocks (P := SeedLiftRow D L) (blocks := 145)
    (by decide) checks

#print axioms seed_of_retained_arrow
#print axioms saved_five_of_exact_arrow
#print axioms saved_five_of_retained_edge
#print axioms lift_certificate_of_blocks

end UniformSixRelaxationProbe.RetainedFourArrowSavedFive
