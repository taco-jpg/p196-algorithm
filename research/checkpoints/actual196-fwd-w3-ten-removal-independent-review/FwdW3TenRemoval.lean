import P196.Actual196NongrowthAdjacency.FwdW3SevenRemoval

/-! Finite extension of the accepted seven-removal certificate. The original
FwdW3 tree, inverse, count proof, and retained edges are reused. This file
certifies only the specified ten deletions and finite residual count. It does
not assert a remaining-set invariant, fixed point, or resolution of P196. -/
namespace P196.Actual196NongrowthAdjacency.FwdW3TenRemoval
open SevenColumn SevenColumn.Certificate Agent124.CodeCert
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def newSeeds : List (List Nat) := [[6,2,1],[12,4,3]]
def extra : List (List Nat) := newSeeds ++ [[12,4,2]]
def seeds : List (List Nat) := FwdW3SevenRemoval.bad0 ++ newSeeds
def layer1 : List (List Nat) := FwdW3SevenRemoval.bad1 ++ extra
def removed : List (List Nat) := FwdW3SevenRemoval.bad2 ++ extra

/-- Count only keys not already deleted by the accepted certificate. -/
def countNewlyRemoved (bad more : List Nat) : CodeTree → Nat
  | .empty => 0
  | .node c _ left right => countNewlyRemoved bad more left +
      (if bad.contains c then 0 else if more.contains c then 1 else 0) +
      countNewlyRemoved bad more right

private theorem count_append (bad more : List Nat) (tree : CodeTree) :
    FwdW3SevenRemoval.countUnremoved (bad ++ more) tree +
      countNewlyRemoved bad more tree =
    FwdW3SevenRemoval.countUnremoved bad tree := by
  induction tree with
  | empty => rfl
  | node c _rank left right ihl ihr =>
      simp only [FwdW3SevenRemoval.countUnremoved, countNewlyRemoved]
      by_cases hc : c ∈ bad <;> by_cases he : c ∈ more <;>
        simp [List.contains_eq_mem, List.mem_append, hc, he] <;> omega

private theorem rowCheck_append (bad more : List (List Nat)) (w : List Nat)
    (h : FwdW3SevenRemoval.rowCheck bad w = true) :
    FwdW3SevenRemoval.rowCheck (bad ++ more) w = true := by
  unfold FwdW3SevenRemoval.rowCheck at h ⊢
  apply List.all_eq_true.mpr
  intro p hp
  have hb := List.all_eq_true.mp h p hp
  change ((lookupC Agent124.FwdW3.fset (wordCode p)).isNone ||
    bad.contains p) = true at hb
  change ((lookupC Agent124.FwdW3.fset (wordCode p)).isNone ||
    (bad ++ more).contains p) = true
  rcases Bool.or_eq_true.mp hb with gone | inBad
  · exact Bool.or_eq_true.mpr (Or.inl gone)
  · exact Bool.or_eq_true.mpr (Or.inr (List.contains_iff.mpr
      (List.mem_append_left more (List.contains_iff.mp inBad))))

def retained (w : List Nat) : Bool :=
  FwdW3SevenRemoval.retained w && !extra.contains w

def retainedEdge (w p : List Nat) : Bool :=
  retained w && retained p && (prefixPredecessors w).contains p

private theorem retainedEdge_of_old (w p : List Nat)
    (hold : FwdW3SevenRemoval.retainedEdge w p = true)
    (hw : extra.contains w = false) (hp : extra.contains p = false) :
    retainedEdge w p = true := by
  simpa only [retainedEdge, retained, FwdW3SevenRemoval.retainedEdge,
    hw, hp, Bool.not_false, Bool.and_true] using hold

/-- Three exact nongrowing cells with the final high inlet e shared throughout.
No full-word realizability assertion is part of this finite predicate. -/
def fixedNG3 (a b c x y z e : Nat) : Prop :=
  a < 19 ∧ b < 19 ∧ c < 19 ∧ e < 2 ∧
  carry a (carry b (carry c e)) = 0 ∧
  x = lowDigit a 0 + lowDigit a (carry b (carry c e)) ∧
  y = lowDigit b (carry a 0) + lowDigit b (carry c e) ∧
  z = lowDigit c (carry b (carry a 0)) + lowDigit c e

private theorem fixedNG3_sound (a b c x y z e : Nat)
    (h : fixedNG3 a b c x y z e) :
    NoOverflow [x,y,z] [a,b,c] 0 0 := by
  rcases h with ⟨ha,hb,hc,he,houter,hx,hy,hz⟩
  have hcCarry : carry c e < 2 := by
    unfold carry
    omega
  have hbCarry : carry b (carry c e) < 2 := by
    unfold carry at hcCarry ⊢
    omega
  exact NoOverflow.cons ha hbCarry houter hx
    (NoOverflow.cons hb hcCarry rfl hy
      (NoOverflow.cons hc he rfl hz
        (NoOverflow.nil (carry c (carry b (carry a 0))) e)))

theorem key_bindings :
    newSeeds.map wordCode = [9064,11270] ∧
    extra.map wordCode = [9064,11270,11269] ∧
    removed.length = 10 ∧ (removed.map wordCode).Nodup := by decide
#print axioms P196.Actual196NongrowthAdjacency.FwdW3TenRemoval.key_bindings

theorem additional_predecessor :
    prefixPredecessors [12,4,2] = [[6,2,1]] := by decide
#print axioms P196.Actual196NongrowthAdjacency.FwdW3TenRemoval.additional_predecessor

theorem first_layer :
    FwdW3SevenRemoval.rowCheck seeds [5,13,12] = true ∧
    FwdW3SevenRemoval.rowCheck seeds [11,7,4] = true ∧
    FwdW3SevenRemoval.rowCheck seeds [12,4,2] = true := by
  have old := FwdW3SevenRemoval.first_layer
  have third : FwdW3SevenRemoval.rowCheck seeds [12,4,2] = true := by
    unfold FwdW3SevenRemoval.rowCheck
    rw [additional_predecessor]
    decide
  exact ⟨rowCheck_append _ _ _ old.1,
    rowCheck_append _ _ _ old.2, third⟩
#print axioms P196.Actual196NongrowthAdjacency.FwdW3TenRemoval.first_layer

theorem second_layer :
    FwdW3SevenRemoval.rowCheck layer1 [11,7,5] = true ∧
    FwdW3SevenRemoval.rowCheck layer1 [11,7,6] = true := by
  have old := FwdW3SevenRemoval.second_layer
  exact ⟨rowCheck_append _ _ _ old.1, rowCheck_append _ _ _ old.2⟩
#print axioms P196.Actual196NongrowthAdjacency.FwdW3TenRemoval.second_layer

private theorem leaf0000_additional_count :
    countNewlyRemoved (FwdW3SevenRemoval.bad2.map wordCode)
      (extra.map wordCode) Agent124.FwdW3.leaf0000 = 0 := by decide

private theorem leaf0001_additional_count :
    countNewlyRemoved (FwdW3SevenRemoval.bad2.map wordCode)
      (extra.map wordCode) Agent124.FwdW3.leaf0001 = 0 := by decide

private theorem leaf0002_additional_count :
    countNewlyRemoved (FwdW3SevenRemoval.bad2.map wordCode)
      (extra.map wordCode) Agent124.FwdW3.leaf0002 = 0 := by decide

private theorem leaf0003_additional_count :
    countNewlyRemoved (FwdW3SevenRemoval.bad2.map wordCode)
      (extra.map wordCode) Agent124.FwdW3.leaf0003 = 1 := by decide

private theorem leaf0004_additional_count :
    countNewlyRemoved (FwdW3SevenRemoval.bad2.map wordCode)
      (extra.map wordCode) Agent124.FwdW3.leaf0004 = 0 := by decide

private theorem leaf0005_additional_count :
    countNewlyRemoved (FwdW3SevenRemoval.bad2.map wordCode)
      (extra.map wordCode) Agent124.FwdW3.leaf0005 = 0 := by decide

private theorem leaf0006_additional_count :
    countNewlyRemoved (FwdW3SevenRemoval.bad2.map wordCode)
      (extra.map wordCode) Agent124.FwdW3.leaf0006 = 0 := by decide

private theorem leaf0007_additional_count :
    countNewlyRemoved (FwdW3SevenRemoval.bad2.map wordCode)
      (extra.map wordCode) Agent124.FwdW3.leaf0007 = 0 := by decide

private theorem leaf0008_additional_count :
    countNewlyRemoved (FwdW3SevenRemoval.bad2.map wordCode)
      (extra.map wordCode) Agent124.FwdW3.leaf0008 = 0 := by decide

private theorem leaf0009_additional_count :
    countNewlyRemoved (FwdW3SevenRemoval.bad2.map wordCode)
      (extra.map wordCode) Agent124.FwdW3.leaf0009 = 2 := by decide

private theorem leaf0010_additional_count :
    countNewlyRemoved (FwdW3SevenRemoval.bad2.map wordCode)
      (extra.map wordCode) Agent124.FwdW3.leaf0010 = 0 := by decide

private theorem leaf0011_additional_count :
    countNewlyRemoved (FwdW3SevenRemoval.bad2.map wordCode)
      (extra.map wordCode) Agent124.FwdW3.leaf0011 = 0 := by decide

private theorem leaf0012_additional_count :
    countNewlyRemoved (FwdW3SevenRemoval.bad2.map wordCode)
      (extra.map wordCode) Agent124.FwdW3.leaf0012 = 0 := by decide

private theorem leaf0013_additional_count :
    countNewlyRemoved (FwdW3SevenRemoval.bad2.map wordCode)
      (extra.map wordCode) Agent124.FwdW3.leaf0013 = 0 := by decide

private theorem leaf0014_additional_count :
    countNewlyRemoved (FwdW3SevenRemoval.bad2.map wordCode)
      (extra.map wordCode) Agent124.FwdW3.leaf0014 = 0 := by decide

private theorem leaf0015_additional_count :
    countNewlyRemoved (FwdW3SevenRemoval.bad2.map wordCode)
      (extra.map wordCode) Agent124.FwdW3.leaf0015 = 0 := by decide

theorem newly_removed_count :
    countNewlyRemoved (FwdW3SevenRemoval.bad2.map wordCode)
      (extra.map wordCode) Agent124.FwdW3.fset = 3 := by
  change ((((countNewlyRemoved (FwdW3SevenRemoval.bad2.map wordCode) (extra.map wordCode) Agent124.FwdW3.leaf0000 + 0 + countNewlyRemoved (FwdW3SevenRemoval.bad2.map wordCode) (extra.map wordCode) Agent124.FwdW3.leaf0001) + 0 + (countNewlyRemoved (FwdW3SevenRemoval.bad2.map wordCode) (extra.map wordCode) Agent124.FwdW3.leaf0002 + 0 + countNewlyRemoved (FwdW3SevenRemoval.bad2.map wordCode) (extra.map wordCode) Agent124.FwdW3.leaf0003)) + 0 + ((countNewlyRemoved (FwdW3SevenRemoval.bad2.map wordCode) (extra.map wordCode) Agent124.FwdW3.leaf0004 + 0 + countNewlyRemoved (FwdW3SevenRemoval.bad2.map wordCode) (extra.map wordCode) Agent124.FwdW3.leaf0005) + 0 + (countNewlyRemoved (FwdW3SevenRemoval.bad2.map wordCode) (extra.map wordCode) Agent124.FwdW3.leaf0006 + 0 + countNewlyRemoved (FwdW3SevenRemoval.bad2.map wordCode) (extra.map wordCode) Agent124.FwdW3.leaf0007))) + 0 + (((countNewlyRemoved (FwdW3SevenRemoval.bad2.map wordCode) (extra.map wordCode) Agent124.FwdW3.leaf0008 + 0 + countNewlyRemoved (FwdW3SevenRemoval.bad2.map wordCode) (extra.map wordCode) Agent124.FwdW3.leaf0009) + 0 + (countNewlyRemoved (FwdW3SevenRemoval.bad2.map wordCode) (extra.map wordCode) Agent124.FwdW3.leaf0010 + 0 + countNewlyRemoved (FwdW3SevenRemoval.bad2.map wordCode) (extra.map wordCode) Agent124.FwdW3.leaf0011)) + 0 + ((countNewlyRemoved (FwdW3SevenRemoval.bad2.map wordCode) (extra.map wordCode) Agent124.FwdW3.leaf0012 + 0 + countNewlyRemoved (FwdW3SevenRemoval.bad2.map wordCode) (extra.map wordCode) Agent124.FwdW3.leaf0013) + 0 + (countNewlyRemoved (FwdW3SevenRemoval.bad2.map wordCode) (extra.map wordCode) Agent124.FwdW3.leaf0014 + 0 + countNewlyRemoved (FwdW3SevenRemoval.bad2.map wordCode) (extra.map wordCode) Agent124.FwdW3.leaf0015)))) = 3
  simp only [leaf0000_additional_count,
    leaf0001_additional_count,
    leaf0002_additional_count,
    leaf0003_additional_count,
    leaf0004_additional_count,
    leaf0005_additional_count,
    leaf0006_additional_count,
    leaf0007_additional_count,
    leaf0008_additional_count,
    leaf0009_additional_count,
    leaf0010_additional_count,
    leaf0011_additional_count,
    leaf0012_additional_count,
    leaf0013_additional_count,
    leaf0014_additional_count,
    leaf0015_additional_count, Nat.reduceAdd]
#print axioms P196.Actual196NongrowthAdjacency.FwdW3TenRemoval.newly_removed_count

private theorem subtract_three (n : Nat) (h : n + 3 = 4187) :
    n = 4184 := by omega

theorem remaining_count :
    FwdW3SevenRemoval.countUnremoved [] Agent124.FwdW3.fset = 4194 ∧
    FwdW3SevenRemoval.countUnremoved (removed.map wordCode)
      Agent124.FwdW3.fset = 4184 := by
  constructor
  · exact FwdW3SevenRemoval.original_count
  · have hsplit := count_append (FwdW3SevenRemoval.bad2.map wordCode)
      (extra.map wordCode) Agent124.FwdW3.fset
    rw [newly_removed_count, FwdW3SevenRemoval.remaining_count] at hsplit
    unfold removed
    rw [List.map_append]
    exact subtract_three _ hsplit
#print axioms P196.Actual196NongrowthAdjacency.FwdW3TenRemoval.remaining_count

theorem required_targets_remain :
    retained [8,8,13] = true ∧
    retainedEdge [11,0,11] [5,10,5] = true ∧
    retainedEdge [11,11,0] [5,15,9] = true ∧
    retainedEdge [9,17,2] [4,18,10] = true ∧
    retainedEdge [9,17,11] [4,18,15] = true ∧
    retainedEdge [11,7,12] [5,13,15] = true := by
  rcases FwdW3SevenRemoval.required_targets_remain with ⟨h1,h2,h3,h4,h5⟩
  exact ⟨by decide,
    retainedEdge_of_old _ _ h1 (by decide) (by decide),
    retainedEdge_of_old _ _ h2 (by decide) (by decide),
    retainedEdge_of_old _ _ h3 (by decide) (by decide),
    retainedEdge_of_old _ _ h4 (by decide) (by decide),
    retainedEdge_of_old _ _ h5 (by decide) (by decide)⟩
#print axioms P196.Actual196NongrowthAdjacency.FwdW3TenRemoval.required_targets_remain

theorem carry_witnesses :
    (fixedNG3 6 2 1 12 4 2 0 ∧ NoOverflow [12,4,2] [6,2,1] 0 0) ∧
    (fixedNG3 5 10 5 11 0 11 0 ∧ NoOverflow [11,0,11] [5,10,5] 0 0) ∧
    (fixedNG3 5 15 9 11 11 0 1 ∧ NoOverflow [11,11,0] [5,15,9] 0 0) := by
  have h1 : fixedNG3 6 2 1 12 4 2 0 := by decide
  have h2 : fixedNG3 5 10 5 11 0 11 0 := by decide
  have h3 : fixedNG3 5 15 9 11 11 0 1 := by decide
  exact ⟨⟨h1,fixedNG3_sound _ _ _ _ _ _ _ h1⟩,
    ⟨h2,fixedNG3_sound _ _ _ _ _ _ _ h2⟩,
    ⟨h3,fixedNG3_sound _ _ _ _ _ _ _ h3⟩⟩
#print axioms P196.Actual196NongrowthAdjacency.FwdW3TenRemoval.carry_witnesses

end P196.Actual196NongrowthAdjacency.FwdW3TenRemoval
