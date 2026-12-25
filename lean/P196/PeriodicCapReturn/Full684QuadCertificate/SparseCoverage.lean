import P196.PeriodicCapReturn.Full684QuadCertificate.Cut2.Lookup
import Init.Data.Array.Lemmas

/-! Generic sparse-row coverage for the unchanged complete physical checker.
Every successful lookup originates at an actual stored entry with the exact
requested key. Missing labels remain allowed by nodeAtB. Sorting, unique keys,
valid metadata, or sufficient lookup fuel are not hypotheses.

The sparse Boolean below still calls the original nodeAtB, including all
19*2 physical witnesses and its original successor/rank/color conditions.
This file proves a sufficient condition for the original rowB and checkB;
it changes neither checker, rootB, the sparse certificate, nor any pilot. -/
namespace PeriodicCapReturn.Full684QuadCertificate.SparseCoverage
open N152CarrySeparation Cut2
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/-- Successful finite search returns an entry that is actually in the array.
This needs no ordering, uniqueness, interval, or fuel-completeness premise. -/
theorem findLabel_origin (xs : Array SparseEntry) (key fuel lo hi : Nat)
    (l : Label) (h : findLabel xs key fuel lo hi=some l) :
    ∃ e, e∈xs ∧ e.code=key ∧ l=⟨e.rank,0⟩ := by
  induction fuel generalizing lo hi with
  | zero =>
    simp only [findLabel] at h <;> cases h
  | succ fuel ih =>
    by_cases ht : lo<hi
    · cases hm : xs[lo+(hi-lo)/2]? with
      | none =>
        simp only [findLabel,if_pos ht,hm] at h <;> cases h
      | some e =>
        by_cases hk : key=e.code
        · have hh : (some ⟨e.rank,0⟩ : Option Label)=some l := by
            simpa only [findLabel,if_pos ht,hm,if_pos hk] using h
          exact ⟨e,Array.mem_of_getElem? hm,hk.symm,
            (Option.some.inj hh).symm⟩
        · by_cases hl : key<e.code
          · exact ih lo (lo+(hi-lo)/2) (by
              simpa only [findLabel,if_pos ht,hm,if_neg hk,if_pos hl] using h)
          · exact ih (lo+(hi-lo)/2+1) hi (by
              simpa only [findLabel,if_pos ht,hm,if_neg hk,if_neg hl] using h)
    · simp only [findLabel,if_neg ht] at h <;> cases h

/-- Four ordinary base19 digits. Oversized codes are harmless: the coverage
proof uses this decoder only after a successful exact-key lookup of a
bounded four-cell source. No malformed entry is assumed to be well formed. -/
def unpackedCode (code : Nat) : List Nat :=
  [(code/19/19/19)%19,(code/19/19)%19,(code/19)%19,code%19]

/-- Recover every bounded length-four source from its original packed key. -/
theorem unpackedCode_packedCode (A : List Nat)
    (hlen : A.length=4) (hb : bounded A) :
    unpackedCode (packedCode A)=A := by
  obtain ⟨a,b,c,d,rfl⟩ := four_of_length A hlen
  have ha : a<19 := by have h := hb a (by simp); omega
  have hb' : b<19 := by have h := hb b (by simp); omega
  have hc : c<19 := by have h := hb c (by simp); omega
  have hd : d<19 := by have h := hb d (by simp); omega
  have q0 : (((a*19+b)*19+c)*19+d)/19=(a*19+b)*19+c := by omega
  have q1 : ((a*19+b)*19+c)/19=a*19+b := by omega
  have q2 : (a*19+b)/19=a := by omega
  have r0 : (((a*19+b)*19+c)*19+d)%19=d := by omega
  have r1 : ((a*19+b)*19+c)%19=c := by omega
  have r2 : (a*19+b)%19=b := by omega
  have ra : a%19=a := Nat.mod_eq_of_lt ha
  simp only [unpackedCode,packedCode,q0,q1,q2,r0,r1,r2,ra]

/-- Inspect the original complete node check for each stored source key.
The entry's stored rank is not substituted for the certificate's actual
lookup result, so duplicate keys and unsuccessful searches remain safe. -/
def sparseRowB (rows : Nat → Array SparseEntry) (periods : Array PeriodEntry)
    (s t : Nat) : Bool :=
  (rows t).all (fun e =>
    nodeAtB (sparseCertificate rows periods) s t (unpackedCode e.code))

/-- Every bounded source is covered. A missing label uses the original
true branch; a present label supplies a matching entry checked by sparseRowB. -/
theorem nodeAtB_of_sparseRowB
    (rows : Nat → Array SparseEntry) (periods : Array PeriodEntry)
    (s t : Nat) (A : List Nat) (hlen : A.length=4) (hb : bounded A)
    (hrow : sparseRowB rows periods s t=true) :
    nodeAtB (sparseCertificate rows periods) s t A=true := by
  cases hl : (sparseCertificate rows periods).label t A with
  | none =>
    simp only [nodeAtB,hl]
  | some l =>
    have hf : findLabel (rows t) (packedCode A) 32 0 (rows t).size=some l := by
      simpa only [sparseCertificate,if_pos hlen] using hl
    obtain ⟨e,he,hcode,_⟩ := findLabel_origin (rows t) (packedCode A)
      32 0 (rows t).size l hf
    change (rows t).all (fun e =>
      nodeAtB (sparseCertificate rows periods) s t (unpackedCode e.code))=true at hrow
    have hh := (Array.all_eq_true_iff_forall_mem.mp hrow) e he
    rw [hcode,unpackedCode_packedCode A hlen hb] at hh
    exact hh

private theorem bounded_four (a b c d : Nat)
    (ha : a<19) (hb : b<19) (hc : c<19) (hd : d<19) :
    bounded [a,b,c,d] := by
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> omega

private theorem allStatesB_of_bounded (ok : List Nat → Bool)
    (h : ∀ A, A.length=4 → bounded A → ok A=true) :
    allStatesB ok=true := by
  unfold allStatesB
  apply List.all_eq_true.mpr
  intro a ha
  apply List.all_eq_true.mpr
  intro b hb
  apply List.all_eq_true.mpr
  intro c hc
  apply List.all_eq_true.mpr
  intro d hd
  exact h [a,b,c,d] rfl (bounded_four a b c d
    (List.mem_range.mp ha) (List.mem_range.mp hb)
    (List.mem_range.mp hc) (List.mem_range.mp hd))

/-- Sparse entry coverage implies the unchanged full19^4-source row check.
No root or transition-completeness assumption is added or weakened. -/
theorem rowB_of_sparseRowB
    (rows : Nat → Array SparseEntry) (periods : Array PeriodEntry)
    (s t : Nat) (hrow : sparseRowB rows periods s t=true) :
    rowB (sparseCertificate rows periods) s t=true := by
  apply allStatesB_of_bounded
  intro A hlen hb
  exact nodeAtB_of_sparseRowB rows periods s t A hlen hb hrow

/-- Assemble the unchanged checkB only after its original rootB and every
sparse row equation are supplied. Root membership and all original38
physical witnesses remain mandatory. This is not a numerical certificate. -/
theorem checkB_of_sparseRows
    (rows : Nat → Array SparseEntry) (periods : Array PeriodEntry)
    (s : Nat) (roots : List (List Nat))
    (hr : rootB (sparseCertificate rows periods) roots=true)
    (hrows : ∀ t : Fin 228, sparseRowB rows periods s t.val=true) :
    checkB (sparseCertificate rows periods) s roots=true := by
  apply checkB_of_rows (sparseCertificate rows periods) s roots hr
  intro t
  exact rowB_of_sparseRowB rows periods s t.val (hrows t)

#print axioms findLabel_origin
#print axioms unpackedCode_packedCode
#print axioms nodeAtB_of_sparseRowB
#print axioms rowB_of_sparseRowB
#print axioms checkB_of_sparseRows
end PeriodicCapReturn.Full684QuadCertificate.SparseCoverage
