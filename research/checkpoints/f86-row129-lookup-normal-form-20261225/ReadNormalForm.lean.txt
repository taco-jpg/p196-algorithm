import P196.PeriodicCapReturn.Full684QuadCertificate.Cut2.Lookup
import Init.Data.Array.Lemmas

/-!
A proof-only normal form for reads of an unchanged literal array.
The tree is indexed by its exact length. No physical relation, certificate,
root predicate, witness bound, or acceptance premise is defined here.
The two search functions below preserve the original lookup fuel and branch
order and can be used only through their pointwise equality theorems.
This source is UNCOMPILED; no performance or numerical result is asserted.
-/
namespace PeriodicCapReturn.Full684QuadCertificate.Cut2.ReadNormalForm
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000
universe u

inductive ReadTree (α : Type u) : Nat → Type u where
  | leaf (xs : Array α) : ReadTree α xs.size
  | join {m n : Nat} (left : ReadTree α m) (right : ReadTree α n) :
      ReadTree α (m+n)

def ReadTree.toList {α : Type u} {n : Nat}
    (tree : ReadTree α n) : List α :=
  match tree with
  | .leaf xs => xs.toList
  | .join left right => left.toList ++ right.toList

def ReadTree.get? {α : Type u} {n : Nat}
    (tree : ReadTree α n) (i : Nat) : Option α :=
  match tree with
  | .leaf xs => xs[i]?
  | @ReadTree.join _ m _ left right =>
      if i<m then left.get? i else right.get? (i-m)

theorem ReadTree.length_toList {α : Type u} {n : Nat}
    (tree : ReadTree α n) : tree.toList.length=n := by
  induction tree with
  | leaf xs => rfl
  | join left right hleft hright =>
      simpa only [ReadTree.toList,List.length_append,hleft,hright]

theorem ReadTree.get_eq_toList {α : Type u} {n : Nat}
    (tree : ReadTree α n) (i : Nat) :
    tree.get? i=tree.toList[i]? := by
  induction tree generalizing i with
  | leaf xs =>
      exact (Array.getElem?_toList (xs:=xs) (i:=i)).symm
  | @join m n left right hleft hright =>
      simp only [ReadTree.get?,ReadTree.toList,List.getElem?_append,
        ReadTree.length_toList]
      by_cases h : i<m
      · simpa only [if_pos h] using hleft i
      · simpa only [if_neg h] using hright (i-m)

theorem ReadTree.get_eq_array {α : Type u} {n : Nat}
    (tree : ReadTree α n) (xs : Array α)
    (hlist : tree.toList=xs.toList) (i : Nat) :
    tree.get? i=xs[i]? := by
  rw [ReadTree.get_eq_toList,hlist]
  exact Array.getElem?_toList

/-- Exact original findLabel recursion with only array reading abstracted. -/
def findLabelRead (read : Nat → Option SparseEntry) (key : Nat) :
    Nat → Nat → Nat → Option Label
  | 0,_,_ => none
  | fuel+1,lo,hi =>
      if lo<hi then
        let mid := lo+(hi-lo)/2
        match read mid with
        | none => none
        | some e =>
            if key=e.code then some ⟨e.rank,0⟩
            else if key<e.code then findLabelRead read key fuel lo mid
            else findLabelRead read key fuel (mid+1) hi
      else none

theorem findLabelRead_eq (xs : Array SparseEntry)
    (read : Nat → Option SparseEntry)
    (hread : ∀ i, read i=xs[i]?)
    (key fuel lo hi : Nat) :
    findLabelRead read key fuel lo hi=findLabel xs key fuel lo hi := by
  induction fuel generalizing lo hi with
  | zero => rfl
  | succ fuel ih =>
      by_cases ht : lo<hi
      · cases hm : xs[lo+(hi-lo)/2]? with
        | none =>
            simp only [findLabelRead,findLabel,if_pos ht,hread,hm]
        | some e =>
            by_cases hk : key=e.code
            · simp only [findLabelRead,findLabel,if_pos ht,hread,hm,if_pos hk]
            · by_cases hl : key<e.code
              · simpa only [findLabelRead,findLabel,if_pos ht,hread,hm,
                  if_neg hk,if_pos hl] using ih lo (lo+(hi-lo)/2)
              · simpa only [findLabelRead,findLabel,if_pos ht,hread,hm,
                  if_neg hk,if_neg hl] using ih (lo+(hi-lo)/2+1) hi
      · simp only [findLabelRead,findLabel,if_neg ht]

/-- Exact original findPeriod recursion with only array reading abstracted. -/
def findPeriodRead (read : Nat → Option PeriodEntry) (key : Nat) :
    Nat → Nat → Nat → Option Nat
  | 0,_,_ => none
  | fuel+1,lo,hi =>
      if lo<hi then
        let mid := lo+(hi-lo)/2
        match read mid with
        | none => none
        | some e =>
            if key=e.rank then some e.value
            else if key<e.rank then findPeriodRead read key fuel lo mid
            else findPeriodRead read key fuel (mid+1) hi
      else none

theorem findPeriodRead_eq (xs : Array PeriodEntry)
    (read : Nat → Option PeriodEntry)
    (hread : ∀ i, read i=xs[i]?)
    (key fuel lo hi : Nat) :
    findPeriodRead read key fuel lo hi=findPeriod xs key fuel lo hi := by
  induction fuel generalizing lo hi with
  | zero => rfl
  | succ fuel ih =>
      by_cases ht : lo<hi
      · cases hm : xs[lo+(hi-lo)/2]? with
        | none =>
            simp only [findPeriodRead,findPeriod,if_pos ht,hread,hm]
        | some e =>
            by_cases hk : key=e.rank
            · simp only [findPeriodRead,findPeriod,if_pos ht,hread,hm,if_pos hk]
            · by_cases hl : key<e.rank
              · simpa only [findPeriodRead,findPeriod,if_pos ht,hread,hm,
                  if_neg hk,if_pos hl] using ih lo (lo+(hi-lo)/2)
              · simpa only [findPeriodRead,findPeriod,if_pos ht,hread,hm,
                  if_neg hk,if_neg hl] using ih (lo+(hi-lo)/2+1) hi
      · simp only [findPeriodRead,findPeriod,if_neg ht]

#print axioms ReadTree.get_eq_array
#print axioms findLabelRead_eq
#print axioms findPeriodRead_eq
end PeriodicCapReturn.Full684QuadCertificate.Cut2.ReadNormalForm
