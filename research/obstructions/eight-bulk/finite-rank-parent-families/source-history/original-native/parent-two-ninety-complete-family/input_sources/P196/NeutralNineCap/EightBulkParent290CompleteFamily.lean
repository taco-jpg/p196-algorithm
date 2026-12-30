import P196.NeutralNineCap.EightBulkRetainedFiberTransfer
import P196.NeutralNineCap.EightBulkParent450RankDirection

/-!
Complete the original nineteen-child family over retained parent290.
The first sixteen source checks are imported from their accepted family.
For the remaining three, the retained-target theorem confines every
original candidate successor to parent450 fibers0..2. The already proved
original direction fields are false at the three sources and true at
those targets, so the original edgeCheck holds without a rank comparison.

No sourceCheck, successor list, rank page, or out page is evaluated here.
The exact D2Inverse, sourceCheck6, rank6, out6, and candidateSuccessors
definitions are unchanged. The only new finite credit is [5526,5529).
This file is source-only until its own original native gates succeed;
RetainedFiberTransfer is a separately required supplier.
-/
namespace NeutralNineCap.EightBulkParent290CompleteFamily

open P196.FiniteRankCertificate P196.PackedRankData
open NeutralNineCap.EightBulkFiniteCertificate
open NeutralNineCap.EightBulkCanonicalDomain
open NeutralNineCap.EightBulkDepthChainProduction
open NeutralNineCap.EightBulkSixZeroCropFamily
open NeutralNineCap.EightBulkRetainedFiberTransfer
open NeutralNineCap.EightBulkParent450RankDirection

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 2000

private theorem last_three_source_out_false (hI : D2Inverse)
    (i : Fin (domain6 hI).count) (hlo : 5526≤i.val) (hhi : i.val<5529) :
    out6 hI i=false := by
  rcases selected_original_positive_fields hI with
    ⟨h5526,h5527,h5528,h8550,h8551,h8552⟩
  have hc : i.val=5526 ∨ i.val=5527 ∨ i.val=5528 := by omega
  rcases hc with h | h | h
  · have hi : i=(⟨5526,by change 5526<701955; omega⟩ :
        Fin (domain6 hI).count) := by
      apply Fin.ext
      exact h
    rw [hi]
    exact h5526.2
  · have hi : i=(⟨5527,by change 5527<701955; omega⟩ :
        Fin (domain6 hI).count) := by
      apply Fin.ext
      exact h
    rw [hi]
    exact h5527.2
  · have hi : i=(⟨5528,by change 5528<701955; omega⟩ :
        Fin (domain6 hI).count) := by
      apply Fin.ext
      exact h
    rw [hi]
    exact h5528.2

private theorem parent450_first_three_out_true (hI : D2Inverse)
    (u : Fin (domain6 hI).count)
    (hparent : parentIndex u=parent450)
    (hf : (fiberIndex u).val≤2) :
    out6 hI u=true := by
  rcases selected_original_positive_fields hI with
    ⟨h5526,h5527,h5528,h8550,h8551,h8552⟩
  have hp := congrArg Fin.val hparent
  change u.val/19=450 at hp
  change u.val%19≤2 at hf
  have hc : u.val=8550 ∨ u.val=8551 ∨ u.val=8552 := by omega
  rcases hc with h | h | h
  · have hu : u=(⟨8550,by change 8550<701955; omega⟩ :
        Fin (domain6 hI).count) := by
      apply Fin.ext
      exact h
    rw [hu]
    exact h8550.2
  · have hu : u=(⟨8551,by change 8551<701955; omega⟩ :
        Fin (domain6 hI).count) := by
      apply Fin.ext
      exact h
    rw [hu]
    exact h8551.2
  · have hu : u=(⟨8552,by change 8552<701955; omega⟩ :
        Fin (domain6 hI).count) := by
      apply Fin.ext
      exact h
    rw [hu]
    exact h8552.2

/-- Every original candidate edge from each of the last three children
passes the SAME original production rank/out predicate. -/
theorem parent290_remaining_children_checked (hI : D2Inverse)
    (e : Fin 19) (he : 16≤e.val) :
    (candidateSuccessors (domain6 hI) (cache6 hI)
      (joinIndex parent290 e)).all
      (edgeCheck (rank6 hI) (out6 hI) (joinIndex parent290 e))=true := by
  have hsource : out6 hI (joinIndex parent290 e)=false := by
    apply last_three_source_out_false hI
    · change 5526≤19*290+e.val
      omega
    · change 19*290+e.val<5529
      have hlt := e.isLt
      omega
  apply List.all_eq_true.mpr
  intro u hu
  have ht := parent290_surviving_fiber_contracts hI e u hu
  exact false_to_true_edgeCheck (rank6 hI) (out6 hI)
    (joinIndex parent290 e) u hsource
    (parent450_first_three_out_true hI u ht.2.1 ht.2.2.1)

/-- The three newly discharged original source indices. -/
theorem source5526_count3 (hI : D2Inverse) :
    ValidRange (sourceCheck6 hI) 5526 3 := by
  intro n hlo hhi
  let e : Fin 19 := ⟨n-5510,by omega⟩
  have he : 16≤e.val := by
    dsimp only [e]
    omega
  have hn : n=(joinIndex parent290 e).val := by
    change n=19*290+(n-5510)
    omega
  rw [hn]
  unfold sourceCheck6
  have hi : (joinIndex parent290 e).val<(domain6 hI).count :=
    (joinIndex parent290 e).isLt
  rw [checkAt,dif_pos hi]
  change (candidateSuccessors (domain6 hI) (cache6 hI)
    (joinIndex parent290 e)).all _=true
  exact parent290_remaining_children_checked hI e he

/-- Typed assembly reuses the accepted first sixteen source checks. -/
theorem source5510_count19 (hI : D2Inverse) :
    ValidRange (sourceCheck6 hI) 5510 19 := by
  exact ValidRange.join (sourceCheck6 hI) 5510 16 3
    (source5510_count16 hI) (source5526_count3 hI)

#print axioms parent290_remaining_children_checked
#print axioms source5526_count3
#print axioms source5510_count19

end NeutralNineCap.EightBulkParent290CompleteFamily
