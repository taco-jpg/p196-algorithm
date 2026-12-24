import P196.RetainedIntervalTree
import P196.CertifiedKeptRank

/-! Soundness of every returned retained ordinal, proved from the actual
disjoint interval constructors. The existing left inverse alone would not
supply this result. The exact-ID guard is simplified only for the SAME tree.
No production predicate or literal data is changed by these identities. -/
namespace P196.RetainedIntervalTree

open P196.CertifiedKeptRank

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 1000

private def leftIn {n : Nat} (m : Nat) (i : Fin n) : Fin (n+m) :=
  ⟨i.val, by have := i.isLt; omega⟩

private def rightIn (n : Nat) {m : Nat} (i : Fin m) : Fin (n+m) :=
  ⟨n+i.val, by have := i.isLt; omega⟩

/-- Every ordinal returned by lookup selects exactly the queried index.
This is a second structural induction, not an inference from lookup_select. -/
theorem select_of_lookup {n k : Nat} (T : Tree n k) :
    ∀ (i : Fin n) (j : Fin k), lookup T i=some j → select T j=i := by
  induction T with
  | skip _ =>
      intro _ j _
      exact Fin.elim0 j
  | keep _ =>
      intro i j h
      change some i=some j at h
      change j=i
      exact (Option.some.inj h).symm
  | @join nl nr kl kr L R ihL ihR =>
      intro i j h
      by_cases hi : i.val<nl
      · let u : Fin nl := ⟨i.val,hi⟩
        have hm : (lookup L u).map (leftIn kr)=some j := by
          simpa only [lookup,dif_pos hi] using h
        cases hL : lookup L u with
        | none =>
            have hn : (none : Option (Fin (kl+kr)))=some j := by
              simpa only [hL,Option.map] using hm
            cases hn
        | some v =>
            have hj : leftIn kr v=j := by
              apply Option.some.inj
              simpa only [hL,Option.map] using hm
            rw [←hj]
            simp only [select,leftIn,dif_pos v.isLt]
            apply Fin.ext
            change (select L v).val=i.val
            rw [ihL u v hL]
      · let u : Fin nr := ⟨i.val-nl,by have := i.isLt; omega⟩
        have hm : (lookup R u).map (rightIn kl)=some j := by
          simpa only [lookup,dif_neg hi] using h
        cases hR : lookup R u with
        | none =>
            have hn : (none : Option (Fin (kl+kr)))=some j := by
              simpa only [hR,Option.map] using hm
            cases hn
        | some v =>
            have hj : rightIn kl v=j := by
              apply Option.some.inj
              simpa only [hR,Option.map] using hm
            have hv : ¬kl+v.val<kl := by omega
            rw [←hj]
            simp only [select,rightIn,dif_neg hv,Nat.add_sub_cancel_left]
            apply Fin.ext
            change nl+(select R v).val=i.val
            rw [ihR u v hR]
            change nl+(i.val-nl)=i.val
            omega

/-- The selected-ID guard always succeeds for a hit from this same tree. -/
theorem checkedLookup_eq_lookup {n k : Nat} (T : Tree n k) (i : Fin n) :
    checkedLookup (select T) (lookup T) i=lookup T i := by
  cases h : lookup T i with
  | none =>
      simp only [checkedLookup,h]
  | some j =>
      have hs : select T j=i := select_of_lookup T i j h
      simp only [checkedLookup,h,if_pos hs]

/-- An exact evaluation rewrite: zero raw rank needs one tree lookup, with no
second select traversal. Complete edge checks still concern certifiedRank. -/
theorem certifiedRank_eq_lookup {n k : Nat} (T : Tree n k)
    (rawRank : Fin n → Nat) (i : Fin n) :
    certifiedRank rawRank (select T) (lookup T) i =
      if rawRank i=0 then
        match lookup T i with
        | none => 1
        | some _ => 0
      else rawRank i := by
  unfold certifiedRank
  rw [checkedLookup_eq_lookup]
  cases hlookup : lookup T i <;> rfl

#print axioms select_of_lookup
#print axioms checkedLookup_eq_lookup
#print axioms certifiedRank_eq_lookup
end P196.RetainedIntervalTree
