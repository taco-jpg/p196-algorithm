import P196.NeutralNineCap.EightBulkRawCachePilot

/-! Exact frame-cache interfaces for the saved finite prefix certificate.
Raw classes share only the source parity/rotation response. Target crops
retain their original clock dependence and have a separate32-case cache.
No graph or normalization search is performed by this source. -/
namespace NeutralNineCap.EightBulkFrameCache

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge RenewalPrefixBarrier
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkRawCachePilot

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

macro "existingCachedNextWord" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkRotation
    `NeutralNineCap.EightBulkRotation.next_word))

def rawKey (t : Fin 304) : Nat := 8*(phase t.val%2)+shift t.val

def keyOfClass (c : Nat) : Nat :=
  [0,8,1,9,2,10,11,3,12,4,5,13,6,14,7,15].getD c 0

def rawClass (t : Fin 304) : Nat :=
  [0,2,4,7,9,10,12,14,1,3,5,6,8,11,13,15].getD (rawKey t) 0

private theorem raw_key_bound (t : Fin 304) : rawKey t<16 := by
  have hp := Nat.mod_lt (phase t.val) (by decide : 0<2)
  have hr : shift t.val<8 := Nat.mod_lt _ (by decide)
  dsimp only [rawKey]
  omega

private theorem key_inverse : ∀ k : Fin 16,
    keyOfClass ([0,2,4,7,9,10,12,14,1,3,5,6,8,11,13,15].getD k.val 0)=k.val := by
  decide +kernel

private theorem class_key (t : Fin 304) : keyOfClass (rawClass t)=rawKey t :=
  key_inverse ⟨rawKey t,raw_key_bound t⟩

-- This chronological class table is copied from the pinned saved data.
def savedRawClasses : List Nat :=
  [0,1,0,1,0,1,0,1,2,3,2,3,2,3,2,3,4,5,4,5,4,5,4,6,7,6,7,6,7,6,7,8,9,8,9,8,9,8,10,11,10,11,10,11,10,11,12,13,12,13,12,13,12,13,14,15,14,15,14,15,14,1,0,1,0,1,0,1,0,3,2,3,2,3,2,3,4,5,4,5,4,5,4,5,7,6,7,6,7,6,7,6,9,8,9,8,9,8,9,11,10,11,10,11,10,11,10,13,12,13,12,13,12,13,14,15,14,15,14,15,14,15,0,1,0,1,0,1,0,1,2,3,2,3,2,3,2,5,4,5,4,5,4,5,4,6,7,6,7,6,7,6,9,8,9,8,9,8,9,8,10,11,10,11,10,11,10,11,12,13,12,13,12,13,12,15,14,15,14,15,14,15,14,1,0,1,0,1,0,1,2,3,2,3,2,3,2,3,4,5,4,5,4,5,4,5,7,6,7,6,7,6,7,8,9,8,9,8,9,8,9,11,10,11,10,11,10,11,12,13,12,13,12,13,12,13,14,15,14,15,14,15,14,15,0,1,0,1,0,1,0,3,2,3,2,3,2,3,2,5,4,5,4,5,4,5,7,6,7,6,7,6,7,6,9,8,9,8,9,8,9,8,10,11,10,11,10,11,10,13,12,13,12,13,12,13,12,15,14,15,14,15,14,15]

theorem raw_class_table : ∀ t : Fin 304,
    rawClass t=savedRawClasses.getD t.val 0 := by
  decide +kernel

/-- Shared class means equality of the original raw response for the
same arbitrary displayed suffix and same reverse inlet. -/
theorem raw_of_same_class (s t : Fin 304) (P : List Nat) (b : Nat)
    (hclass : rawClass s=rawClass t) (hc : exitCarry P.reverse b≤1) :
    prefixFrame (rightFrameAt s.val) (word s.val++P) b=
      prefixFrame (rightFrameAt t.val) (word t.val++P) b := by
  have hk : rawKey s=rawKey t := by rw [←class_key s,hclass,class_key t]
  have hrs : shift s.val<8 := Nat.mod_lt _ (by decide)
  have hrt : shift t.val<8 := Nat.mod_lt _ (by decide)
  have hps := Nat.mod_lt (phase s.val) (by decide : 0<2)
  have hpt := Nat.mod_lt (phase t.val) (by decide : 0<2)
  dsimp only [rawKey] at hk
  have hp : phase s.val%2=phase t.val%2 := by omega
  have hr : shift s.val=shift t.val := by omega
  rw [raw_fast s P b hc,raw_fast t P b hc]
  simp only [fastRaw,lowIn,word,hp,hr]

/-- The accepted schedule determines the original binary crop uniquely.
It is not replaced by a source-normalization class or a shorter clock. -/
def crop (t : Fin 304) : Nat :=
  if shift (next t.val)=shift t.val then 0 else 1

theorem crop_eq (t : Fin 304) : crop t=(rightFrameAt t.val).targetLeft.length := by
  have hs := (existingRawSchedule t).2.1
  have hm := (existingRawSchedule t).2.2.2
  have hr : shift t.val<8 := Nat.mod_lt _ (by decide)
  simp only [rightFrameAt,PeriodicCapGluing.rightFrame,List.length_replicate]
  unfold crop
  split <;> omega

theorem crop_bound (t : Fin 304) : crop t≤1 := by
  unfold crop
  split <;> decide

-- Saved known target coefficients, indexed by16*crop+8*parity+rotation.
def targetRows : List (List Nat) :=
  [
    [10,7,12,13,11,5,7,4],
    [7,12,13,11,5,7,4,10],
    [12,13,11,5,7,4,10,7],
    [13,11,5,7,4,10,7,12],
    [11,5,7,4,10,7,12,13],
    [5,7,4,10,7,12,13,11],
    [7,4,10,7,12,13,11,5],
    [4,10,7,12,13,11,5,7],
    [0,16,5,8,3,11,14,9],
    [16,5,8,3,11,14,9,0],
    [5,8,3,11,14,9,0,16],
    [8,3,11,14,9,0,16,5],
    [3,11,14,9,0,16,5,8],
    [11,14,9,0,16,5,8,3],
    [14,9,0,16,5,8,3,11],
    [9,0,16,5,8,3,11,14],
    [10,7,12,13,11,5,7,4,10],
    [7,12,13,11,5,7,4,10,7],
    [12,13,11,5,7,4,10,7,12],
    [13,11,5,7,4,10,7,12,13],
    [11,5,7,4,10,7,12,13,11],
    [5,7,4,10,7,12,13,11,5],
    [7,4,10,7,12,13,11,5,7],
    [4,10,7,12,13,11,5,7,4],
    [0,16,5,8,3,11,14,9,0],
    [16,5,8,3,11,14,9,0,16],
    [5,8,3,11,14,9,0,16,5],
    [8,3,11,14,9,0,16,5,8],
    [3,11,14,9,0,16,5,8,3],
    [11,14,9,0,16,5,8,3,11],
    [14,9,0,16,5,8,3,11,14],
    [9,0,16,5,8,3,11,14,9]
  ]

def knownByKey (key : Nat) : List Nat := targetRows.getD key []

def known (t : Fin 304) : List Nat :=
  knownByKey (16*crop t+8*(phase t.val%2)+shift t.val)

private theorem target_table : ∀ p : Fin 2, ∀ r : Fin 8, ∀ m : Fin 2,
    knownByKey (16*m.val+8*p.val+r.val)=
      List.replicate m.val
        ((existingRawTile (1-p.val) ((r.val+m.val)%8)).getLast?.getD 0) ++
        existingRawTile (1-p.val) ((r.val+m.val)%8) := by
  decide +kernel

/-- The cached known target prefix equals the original moving border
followed by the correct next eight-cell word at every clock phase. -/
theorem known_eq (t : Fin 304) : known t=
    (rightFrameAt t.val).targetLeft++word (next t.val) := by
  let p : Fin 2 := ⟨phase t.val%2,Nat.mod_lt _ (by decide)⟩
  let r : Fin 8 := ⟨shift t.val,Nat.mod_lt _ (by decide)⟩
  let m : Fin 2 := ⟨crop t,by have h := crop_bound t; omega⟩
  have h := target_table p r m
  change knownByKey (16*crop t+8*(phase t.val%2)+shift t.val)=
    List.replicate (crop t)
      ((existingRawTile (1-phase t.val%2) ((shift t.val+crop t)%8)).getLast?.getD 0) ++
      existingRawTile (1-phase t.val%2) ((shift t.val+crop t)%8) at h
  have hc : crop t=(tableFrame (t.val%76)).targetLeft.length := by
    simpa only [rightFrameAt,PeriodicCapGluing.rightFrame,List.length_replicate] using crop_eq t
  have hn : existingRawTile (1-phase t.val%2) ((shift t.val+crop t)%8)=
      word (next t.val) := by
    rw [hc]
    exact (existingCachedNextWord t).symm
  rw [hn] at h
  simpa only [known,rightFrameAt,PeriodicCapGluing.rightFrame,vPrev,hc] using h

#print axioms raw_class_table
#print axioms raw_of_same_class
#print axioms crop_eq
#print axioms crop_bound
#print axioms known_eq
end NeutralNineCap.EightBulkFrameCache
