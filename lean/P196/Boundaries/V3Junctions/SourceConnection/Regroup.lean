import P196.Boundaries.V3Junctions.ComplementBuffer.Transport

/-! Literal complementary-word regrouping.  These identities charge both
copies of each emitted neutral coefficient and every moved inner tile.
They do not assert that a trajectory realizes the displayed factors. -/
namespace V3SourceConnection.Regroup
open Agent120.Neutral LatticeBand MovingWall V3NeutralChannel
open V3ComplementBuffer.Transport

def correlated (P : List Nat) (q : Nat) (R : List Nat) : List Nat :=
  word (P++dual R) q R

private theorem dual_append (R S : List Nat) :
    dual (R++S)=dual S++dual R := by simp [dual,V3ComplementBuffer.Transport.flip]

private theorem dual_nines (j : Nat) :
    dual (List.replicate j 9)=List.replicate j 9 := by simp [dual,V3ComplementBuffer.Transport.flip]

private theorem dual_repeat (V : List Nat) (p : Nat) :
    dual (rp V p)=rp (dual V) p := by
  induction p with
  | zero => simp [dual,V3ComplementBuffer.Transport.flip]
  | succ p ih =>
    rw [rp_succ',dual_append,ih,rp_succ]

/-- Removing j leading neutral coefficients from the RIGHT cap moves its
complementary j coefficients into the same central neutral run. -/
theorem neutral_regroup (P R : List Nat) (q j : Nat) :
    correlated P q (List.replicate j 9++R)=correlated P (q+2*j) R := by
  have hn : List.replicate j 9++(List.replicate q 9++List.replicate j 9)=
      List.replicate (q+2*j) 9 := by
    rw [List.replicate_append_replicate,List.replicate_append_replicate]
    congr 1
    omega
  simp only [correlated,word,dual_append,dual_nines,List.append_assoc]
  rw [←List.append_assoc (List.replicate j 9) (List.replicate q 9)
    (List.replicate j 9++R)]
  have hn' : (List.replicate j 9++List.replicate q 9)++List.replicate j 9=
      List.replicate (q+2*j) 9 := by simpa only [List.append_assoc] using hn
  simpa only [List.append_assoc] using congrArg (fun X => P++(dual R++(X++R))) hn'

/-- Peeling p actual RIGHT tiles leaves p complementary tiles in the
outside prefix.  Absorbing those tiles uses the same equality backwards. -/
theorem tile_regroup (P R V : List Nat) (q p : Nat) :
    correlated P q (R++rp V p)=
      correlated (P++rp (dual V) p) q R++rp V p := by
  simp only [correlated,word,dual_append,dual_repeat,List.append_assoc]

/-- Combined neutral and tile ledger as a literal whole-word identity. -/
theorem neutral_tile_regroup (P R V : List Nat) (q j p : Nat) :
    correlated P q (List.replicate j 9++(R++rp V p))=
      correlated (P++rp (dual V) p) (q+2*j) R++rp V p := by
  rw [neutral_regroup,tile_regroup]

#print axioms neutral_regroup
#print axioms tile_regroup
#print axioms neutral_tile_regroup
end V3SourceConnection.Regroup
