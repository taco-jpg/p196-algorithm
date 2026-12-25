import P196.NeutralNineCap.EightBulkPrefixLift

/-! Fixed bulk responses for the eight-band finite certificate.
The source suffix supplies its actual reverse inlet. The prefix response
is shared by the16 parity/rotation classes. Target crops are not altered.
The pilot checks only explicitly saved raw slots; it is not a graph census. -/
namespace NeutralNineCap.EightBulkRawCachePilot

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open RenewalPrefixBarrier NeutralNineCap.EightBulkRotation

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

macro "existingRawPorts" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkRotation
    `NeutralNineCap.EightBulkRotation.port_facts))
macro "existingRawSchedule" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkRotation
    `NeutralNineCap.EightBulkRotation.schedule_table))
macro "existingRawTile" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkRotation
    `NeutralNineCap.EightBulkRotation.tile))
macro "existingRawLowWord" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkRotation
    `NeutralNineCap.EightBulkRotation.tileLowWord))
macro "existingRawHighWord" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkRotation
    `NeutralNineCap.EightBulkRotation.tileHighWord))

private theorem high_last (W : List Nat) (c : Nat) (hW : 0<W.length) :
    ∃ B, (digits W.reverse c).reverse=
      B++[(W.reverse.headD 0+c)%10] := by
  have hlen : 0<W.reverse.length := by
    simpa only [List.length_reverse] using hW
  cases hw : W.reverse with
  | nil =>
      simp only [hw,List.length_nil] at hlen
      omega
  | cons a xs =>
      refine ⟨(digits xs ((a+c)/10)).reverse,?_⟩
      simp only [hw,List.headD_cons,digits,List.reverse_cons]

private theorem zip_bulk_suffix (A B D E H : List Nat) (a : Nat)
    (hlen : A.length=(B++[a]).length) (hH : H.length≤1) :
    List.zipWith (·+·) (A++D) (H++(B++[a])++E) =
      List.zipWith (·+·) A (H++(B++[a])) ++
        List.zipWith (·+·) D ((if H.length=0 then [] else [a])++E) := by
  cases H with
  | nil =>
      change List.zipWith (·+·) (A++D) ((B++[a])++E)=
        List.zipWith (·+·) A (B++[a])++List.zipWith (·+·) D E
      exact @List.zipWith_append Nat Nat Nat (·+·) A D (B++[a]) E hlen
  | cons h hs =>
      have hz : hs.length=0 := by
        simp only [List.length_cons] at hH
        omega
      have he : hs=[] := List.length_eq_zero_iff.mp hz
      rw [he]
      have hl : A.length=([h]++B).length := by
        simp only [List.length_append,List.length_cons,List.length_nil] at hlen ⊢
        omega
      have hstop : List.zipWith (·+·) A ([h]++(B++[a]))=
          List.zipWith (·+·) A ([h]++B) := by
        have hh := @List.zipWith_append Nat Nat Nat (·+·) A [] ([h]++B) [a] hl
        simpa only [List.append_nil,List.zipWith_nil_left,List.append_assoc] using hh
      change List.zipWith (·+·) (A++D) (([h]++(B++[a]))++E)=
        List.zipWith (·+·) A ([h]++(B++[a]))++
          List.zipWith (·+·) D ([a]++E)
      rw [hstop]
      simpa only [List.append_assoc] using
        (@List.zipWith_append Nat Nat Nat (·+·) A D ([h]++B) ([a]++E) hl)

private theorem prefix_split
    (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame)
    (W P : List Nat) (b : Nat)
    (hW : 0<W.length) (hH : f.highLeft0.length≤1)
    (hhi : f.highLeft1=f.highLeft0) :
    prefixFrame f (W++P) b =
      prefixFrame f W (exitCarry P.reverse b) ++
      List.zipWith (·+·) (digits P (exitCarry W f.lowIn))
        ((if f.highLeft0.length=0 then []
          else [(W.reverse.headD 0+exitCarry P.reverse b)%10]) ++
          (digits P.reverse b).reverse) := by
  obtain ⟨B,hB⟩ := high_last W (exitCarry P.reverse b) hW
  have hlen : (digits W f.lowIn).length=
      (B++[(W.reverse.headD 0+exitCarry P.reverse b)%10]).length := by
    rw [← hB]
    simp only [digits_length,List.length_reverse]
  have hh := zip_bulk_suffix (digits W f.lowIn) B
    (digits P (exitCarry W f.lowIn)) (digits P.reverse b).reverse
    f.highLeft0 ((W.reverse.headD 0+exitCarry P.reverse b)%10) hlen hH
  unfold prefixFrame
  simp only [hhi,ite_self,List.reverse_append,digits_append,List.reverse_append]
  rw [hB]
  simpa only [List.append_assoc] using hh

-- The32 rows below are copied from saved base-two outputs, not a new exporter.
-- Their index is16*c+8*parity+rotation. Each row contains exactly8 coefficients.

def bulkResponses : List (List Nat) :=
  [
    [10,7,12,13,11,5,7,4],
    [7,12,13,11,5,7,4,10],
    [12,13,11,5,7,4,10,7],
    [13,11,5,7,4,10,7,12],
    [11,5,7,4,10,7,12,13],
    [5,7,4,10,7,12,13,11],
    [7,4,10,7,12,13,11,5],
    [4,10,7,12,13,11,5,7],
    [0,16,5,8,3,11,14,8],
    [16,5,8,3,11,14,9,0],
    [5,8,3,11,14,9,0,15],
    [8,3,11,14,9,0,16,4],
    [3,11,14,9,0,16,5,7],
    [11,14,9,0,16,5,8,3],
    [14,9,0,16,5,8,3,11],
    [9,0,16,5,8,3,11,14],
    [10,7,12,13,11,5,7,5],
    [7,12,13,11,5,7,4,10],
    [12,13,11,5,7,4,10,7],
    [13,11,5,7,4,10,7,12],
    [11,5,7,4,10,7,12,13],
    [5,7,4,10,7,12,13,11],
    [7,4,10,7,12,13,11,5],
    [4,10,7,12,13,11,5,7],
    [0,16,5,8,3,11,14,9],
    [16,5,8,3,11,14,9,1],
    [5,8,3,11,14,9,0,16],
    [8,3,11,14,9,0,16,5],
    [3,11,14,9,0,16,5,8],
    [11,14,9,0,16,5,8,4],
    [14,9,0,16,5,8,3,12],
    [9,0,16,5,8,3,11,15]
  ]

def bulkResponse (p r c : Nat) : List Nat :=
  bulkResponses.getD (16*c+8*p+r) []

private theorem bulk_response_table : ∀ p : Fin 2, ∀ r : Fin 8, ∀ c : Fin 2,
    List.zipWith (·+·) (existingRawLowWord p.val r.val)
      (List.replicate (1-p.val) ((existingRawHighWord p.val r.val).getLast?.getD 0) ++
        (digits (existingRawTile p.val r.val).reverse c.val).reverse) =
      bulkResponse p.val r.val c.val := by
  decide +kernel

/-- The32 fixed responses bind to the actual clock using the already
checked schedule and16 bulk normalizer classes. No304-row table is repeated. -/
theorem bulk_response (t : Fin 304) (c : Nat) (hc : c≤1) :
    prefixFrame (rightFrameAt t.val) (word t.val) c =
      bulkResponse (phase t.val%2) (shift t.val) c := by
  let p : Fin 2 := ⟨phase t.val%2,Nat.mod_lt _ (by decide)⟩
  let r : Fin 8 := ⟨shift t.val,Nat.mod_lt _ (by decide)⟩
  let k : Fin 2 := ⟨c,by omega⟩
  have h := bulk_response_table p r k
  change List.zipWith (·+·) (lowWord t.val)
    (List.replicate (1-phase t.val%2) (highA t.val) ++
      (digits (word t.val).reverse c).reverse) =
      bulkResponse (phase t.val%2) (shift t.val) c at h
  unfold prefixFrame
  simp only [rightFrameAt,PeriodicCapGluing.rightFrame,ite_self]
  rw [(existingRawSchedule t).2.2.1]
  exact h

/-- Evaluate only the arbitrary suffix after a shared fixed bulk response.
The reverse inlet is computed from that SAME suffix, including an empty one. -/
def fastRaw (t : Fin 304) (P : List Nat) (b : Nat) : List Nat :=
  let c := exitCarry P.reverse b
  bulkResponse (phase t.val%2) (shift t.val) c ++
    List.zipWith (·+·) (digits P (lowIn t.val))
      ((if 1-phase t.val%2=0 then []
        else [((word t.val).reverse.headD 0+c)%10]) ++
          (digits P.reverse b).reverse)

/-- Exact reusable raw normalization identity. All target and physical
exterior guards remain outside this purely prefix calculation. -/
theorem raw_fast (t : Fin 304) (P : List Nat) (b : Nat)
    (hc : exitCarry P.reverse b≤1) :
    prefixFrame (rightFrameAt t.val) (word t.val++P) b = fastRaw t P b := by
  have hw : 0<(word t.val).length := by
    rw [(existingRawPorts t.val).1]
    decide
  have hH : (rightFrameAt t.val).highLeft0.length≤1 := by
    simp only [rightFrameAt,PeriodicCapGluing.rightFrame,List.length_replicate,
      (existingRawSchedule t).2.2.1]
    omega
  have hhi : (rightFrameAt t.val).highLeft1=(rightFrameAt t.val).highLeft0 := rfl
  have hp := prefix_split (rightFrameAt t.val) (word t.val) P b hw hH hhi
  have hl : exitCarry (word t.val) (lowIn t.val)=lowIn t.val :=
    ((existingRawPorts t.val).2.2.2.2.1 ⟨lowIn t.val,by
      have hb := low_in_le t.val
      omega⟩).1
  rw [bulk_response t (exitCarry P.reverse b) hc] at hp
  simpa only [fastRaw,rightFrameAt,PeriodicCapGluing.rightFrame,
    List.length_replicate,(existingRawSchedule t).2.2.1,hl] using hp

structure SavedCase where
  slot : Nat
  canonicalId : Nat
  originalId : Nat
  t : Fin 304
  cells : List Nat
  inlet : Nat
  expected : List Nat

-- Four existing depth-seven raw slots per each of the16 saved raw classes.
-- Exact canonical/original IDs are retained; no graph search generated these rows.
def savedCases : List SavedCase :=
  [
    ⟨0,0,0,⟨0,by decide⟩,[0,3,13,0,9,0,0],0,[10,7,12,13,11,5,7,4,10,3,7,4,9,9,0]⟩,
    ⟨1,1,1,⟨0,by decide⟩,[0,3,13,0,9,0,0],1,[10,7,12,13,11,5,7,4,10,3,7,4,9,9,0]⟩,
    ⟨2,2,2,⟨0,by decide⟩,[0,3,13,0,9,0,1],0,[10,7,12,13,11,5,7,4,10,3,7,4,9,9,1]⟩,
    ⟨3,3,3,⟨0,by decide⟩,[0,3,13,0,9,0,1],1,[10,7,12,13,11,5,7,4,10,3,7,4,9,9,1]⟩,
    ⟨25327,25327,25327,⟨1,by decide⟩,[10,1,6,10,7,1,0],0,[0,16,5,8,3,11,14,9,0,3,13,0,15,2,0]⟩,
    ⟨25328,25328,25328,⟨1,by decide⟩,[10,1,6,10,7,1,0],1,[0,16,5,8,3,11,14,9,0,3,13,0,15,2,1]⟩,
    ⟨25329,25329,25329,⟨1,by decide⟩,[10,1,6,10,7,1,1],0,[0,16,5,8,3,11,14,9,0,3,13,0,15,2,2]⟩,
    ⟨25330,25330,25330,⟨1,by decide⟩,[10,1,6,10,7,1,1],1,[0,16,5,8,3,11,14,9,0,3,13,0,15,2,3]⟩,
    ⟨30305,47139,47139,⟨8,by decide⟩,[7,5,17,16,3,6,0],0,[7,12,13,11,5,7,4,10,7,12,13,15,10,9,6]⟩,
    ⟨30306,47140,47140,⟨8,by decide⟩,[7,5,17,16,3,6,0],1,[7,12,13,11,5,7,4,10,7,12,13,15,10,9,6]⟩,
    ⟨30307,47141,47141,⟨8,by decide⟩,[7,5,17,16,3,6,1],0,[7,12,13,11,5,7,4,10,7,12,13,15,10,9,7]⟩,
    ⟨30308,47142,47142,⟨8,by decide⟩,[7,5,17,16,3,6,1],1,[7,12,13,11,5,7,4,10,7,12,13,15,10,9,7]⟩,
    ⟨32547,49381,49381,⟨9,by decide⟩,[3,2,18,17,11,2,9],1,[16,5,8,3,11,14,9,0,7,5,17,16,3,6,9]⟩,
    ⟨32548,49382,49382,⟨9,by decide⟩,[3,2,18,17,11,2,10],0,[16,5,8,3,11,14,9,0,7,5,17,16,3,6,0]⟩,
    ⟨32549,49383,49383,⟨9,by decide⟩,[3,2,18,17,11,2,10],1,[16,5,8,3,11,14,9,0,7,5,17,16,3,6,1]⟩,
    ⟨32550,49384,49384,⟨9,by decide⟩,[3,2,18,17,11,2,11],0,[16,5,8,3,11,14,9,0,7,5,17,16,3,6,2]⟩,
    ⟨32870,50692,50692,⟨16,by decide⟩,[5,8,3,11,14,9,0],0,[12,13,11,5,7,4,10,7,12,13,11,5,7,4,10]⟩,
    ⟨32871,50693,50693,⟨16,by decide⟩,[5,8,3,11,14,9,0],1,[12,13,11,5,7,4,10,7,12,13,11,5,7,4,10]⟩,
    ⟨32872,50694,50694,⟨16,by decide⟩,[5,8,3,11,14,9,1],0,[12,13,11,5,7,4,10,7,12,13,11,5,7,4,11]⟩,
    ⟨32873,50695,50695,⟨16,by decide⟩,[5,8,3,11,14,9,1],1,[12,13,11,5,7,4,10,7,12,13,11,5,7,4,11]⟩,
    ⟨32889,50711,50711,⟨17,by decide⟩,[12,13,11,5,7,4,9],1,[5,8,3,11,14,9,0,16,5,8,3,11,14,9,9]⟩,
    ⟨32890,50712,50712,⟨17,by decide⟩,[12,13,11,5,7,4,10],0,[5,8,3,11,14,9,0,16,5,8,3,11,14,9,0]⟩,
    ⟨32891,50713,50713,⟨17,by decide⟩,[12,13,11,5,7,4,10],1,[5,8,3,11,14,9,0,16,5,8,3,11,14,9,1]⟩,
    ⟨32892,50714,50714,⟨17,by decide⟩,[12,13,11,5,7,4,11],0,[5,8,3,11,14,9,0,16,5,8,3,11,14,9,2]⟩,
    ⟨32908,50825,50825,⟨23,by decide⟩,[13,11,5,7,4,10,0],0,[8,3,11,14,9,0,16,5,8,3,11,14,9,0,1]⟩,
    ⟨32909,50826,50826,⟨23,by decide⟩,[13,11,5,7,4,10,0],1,[8,3,11,14,9,0,16,5,8,3,11,14,9,0,2]⟩,
    ⟨32910,50827,50827,⟨23,by decide⟩,[13,11,5,7,4,10,1],0,[8,3,11,14,9,0,16,5,8,3,11,14,9,0,3]⟩,
    ⟨32911,50828,50828,⟨23,by decide⟩,[13,11,5,7,4,10,1],1,[8,3,11,14,9,0,16,5,8,3,11,14,9,0,4]⟩,
    ⟨32927,50844,50844,⟨24,by decide⟩,[8,3,11,14,9,0,0],0,[13,11,5,7,4,10,7,12,13,11,5,7,4,10,0]⟩,
    ⟨32928,50845,50845,⟨24,by decide⟩,[8,3,11,14,9,0,0],1,[13,11,5,7,4,10,7,12,13,11,5,7,4,10,0]⟩,
    ⟨32929,50846,50846,⟨24,by decide⟩,[8,3,11,14,9,0,1],0,[13,11,5,7,4,10,7,12,13,11,5,7,4,10,1]⟩,
    ⟨32930,50847,50847,⟨24,by decide⟩,[8,3,11,14,9,0,1],1,[13,11,5,7,4,10,7,12,13,11,5,7,4,10,1]⟩,
    ⟨32965,51053,51053,⟨31,by decide⟩,[11,5,7,4,10,0,0],0,[3,11,14,9,0,16,5,8,3,11,14,9,0,1,0]⟩,
    ⟨32966,51054,51054,⟨31,by decide⟩,[11,5,7,4,10,0,0],1,[3,11,14,9,0,16,5,8,3,11,14,9,0,1,1]⟩,
    ⟨32967,51055,51055,⟨31,by decide⟩,[11,5,7,4,10,0,1],0,[3,11,14,9,0,16,5,8,3,11,14,9,0,1,2]⟩,
    ⟨32968,51056,51056,⟨31,by decide⟩,[11,5,7,4,10,0,1],1,[3,11,14,9,0,16,5,8,3,11,14,9,0,1,3]⟩,
    ⟨33231,51319,51319,⟨32,by decide⟩,[3,11,14,9,0,1,0],0,[11,5,7,4,10,7,12,13,11,5,7,4,10,1,1]⟩,
    ⟨33232,51320,51320,⟨32,by decide⟩,[3,11,14,9,0,1,0],1,[11,5,7,4,10,7,12,13,11,5,7,4,10,1,1]⟩,
    ⟨33233,51321,51321,⟨32,by decide⟩,[3,11,14,9,0,1,1],0,[11,5,7,4,10,7,12,13,11,5,7,4,10,1,2]⟩,
    ⟨33234,51322,51322,⟨32,by decide⟩,[3,11,14,9,0,1,1],1,[11,5,7,4,10,7,12,13,11,5,7,4,10,1,2]⟩,
    ⟨33763,53447,53447,⟨38,by decide⟩,[11,14,9,0,3,0,0],0,[5,7,4,10,7,12,13,11,5,7,4,10,3,3,0]⟩,
    ⟨33764,53448,53448,⟨38,by decide⟩,[11,14,9,0,3,0,0],1,[5,7,4,10,7,12,13,11,5,7,4,10,3,3,0]⟩,
    ⟨33765,53449,53449,⟨38,by decide⟩,[11,14,9,0,3,0,1],0,[5,7,4,10,7,12,13,11,5,7,4,10,3,3,1]⟩,
    ⟨33766,53450,53450,⟨38,by decide⟩,[11,14,9,0,3,0,1],1,[5,7,4,10,7,12,13,11,5,7,4,10,3,3,1]⟩,
    ⟨40983,60667,60667,⟨39,by decide⟩,[5,7,4,10,1,0,0],0,[11,14,9,0,16,5,8,3,11,14,9,0,3,0,0]⟩,
    ⟨40984,60668,60668,⟨39,by decide⟩,[5,7,4,10,1,0,0],1,[11,14,9,0,16,5,8,3,11,14,9,0,3,0,1]⟩,
    ⟨40985,60669,60669,⟨39,by decide⟩,[5,7,4,10,1,0,1],0,[11,14,9,0,16,5,8,3,11,14,9,0,3,0,2]⟩,
    ⟨40986,60670,60670,⟨39,by decide⟩,[5,7,4,10,1,0,1],1,[11,14,9,0,16,5,8,3,11,14,9,0,3,0,3]⟩,
    ⟨43358,83467,83467,⟨46,by decide⟩,[14,9,0,3,0,1,0],0,[7,4,10,7,12,13,11,5,7,4,10,3,3,1,1]⟩,
    ⟨43359,83468,83468,⟨46,by decide⟩,[14,9,0,3,0,1,0],1,[7,4,10,7,12,13,11,5,7,4,10,3,3,1,1]⟩,
    ⟨43360,83469,83469,⟨46,by decide⟩,[14,9,0,3,0,1,1],0,[7,4,10,7,12,13,11,5,7,4,10,3,3,1,2]⟩,
    ⟨43361,83470,83470,⟨46,by decide⟩,[14,9,0,3,0,1,1],1,[7,4,10,7,12,13,11,5,7,4,10,3,3,1,2]⟩,
    ⟨73587,113696,113696,⟨47,by decide⟩,[7,4,10,1,0,9,0],0,[14,9,0,16,5,8,3,11,14,9,0,3,0,18,0]⟩,
    ⟨73588,113697,113697,⟨47,by decide⟩,[7,4,10,1,0,9,0],1,[14,9,0,16,5,8,3,11,14,9,0,3,0,18,1]⟩,
    ⟨73589,113698,113698,⟨47,by decide⟩,[7,4,10,1,0,9,1],0,[14,9,0,16,5,8,3,11,14,9,0,3,0,18,2]⟩,
    ⟨73590,113699,113699,⟨47,by decide⟩,[7,4,10,1,0,9,1],1,[14,9,0,16,5,8,3,11,14,9,0,3,0,18,3]⟩,
    ⟨79667,143431,143431,⟨54,by decide⟩,[9,0,3,13,0,1,0],0,[4,10,7,12,13,11,5,7,4,10,3,7,4,1,1]⟩,
    ⟨79668,143432,143432,⟨54,by decide⟩,[9,0,3,13,0,1,0],1,[4,10,7,12,13,11,5,7,4,10,3,7,4,1,1]⟩,
    ⟨79669,143433,143433,⟨54,by decide⟩,[9,0,3,13,0,1,1],0,[4,10,7,12,13,11,5,7,4,10,3,7,4,1,2]⟩,
    ⟨79670,143434,143434,⟨54,by decide⟩,[9,0,3,13,0,1,1],1,[4,10,7,12,13,11,5,7,4,10,3,7,4,1,2]⟩,
    ⟨88369,152133,152133,⟨55,by decide⟩,[4,10,1,6,10,5,0],0,[9,0,16,5,8,3,11,14,9,0,3,13,0,11,0]⟩,
    ⟨88370,152134,152134,⟨55,by decide⟩,[4,10,1,6,10,5,0],1,[9,0,16,5,8,3,11,14,9,0,3,13,0,11,1]⟩,
    ⟨88371,152135,152135,⟨55,by decide⟩,[4,10,1,6,10,5,1],0,[9,0,16,5,8,3,11,14,9,0,3,13,0,11,2]⟩,
    ⟨88372,152136,152136,⟨55,by decide⟩,[4,10,1,6,10,5,1],1,[9,0,16,5,8,3,11,14,9,0,3,13,0,11,3]⟩
  ]

def pilotCase (i : Fin 64) : SavedCase :=
  savedCases.getD i.val ⟨0,0,0,⟨0,by decide⟩,[],0,[]⟩

theorem pilot_count : savedCases.length=64 := by decide +kernel

private theorem pilot_checked : ∀ i : Fin 64,
    exitCarry (pilotCase i).cells.reverse (pilotCase i).inlet≤1 ∧
    fastRaw (pilotCase i).t (pilotCase i).cells (pilotCase i).inlet=
      (pilotCase i).expected := by
  decide +kernel

/-- The64 selected saved outputs agree with the exact original prefix
calculation. This checks those slots only, not an entire graph or rank census. -/
theorem pilot_exact (i : Fin 64) :
    prefixFrame (rightFrameAt (pilotCase i).t.val)
      (word (pilotCase i).t.val++(pilotCase i).cells) (pilotCase i).inlet =
      (pilotCase i).expected := by
  rw [raw_fast _ _ _ (pilot_checked i).1]
  exact (pilot_checked i).2

#print axioms bulk_response
#print axioms raw_fast
#print axioms pilot_count
#print axioms pilot_exact
end NeutralNineCap.EightBulkRawCachePilot
