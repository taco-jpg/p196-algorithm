import P196.OriginalMotifScalarBoundaryLift

/-! SOURCE_ONLY_UNCOMPILED. Shared exact packed-column adapters.
The three proof bodies are preserved verbatim from the existing
EightPhysicalPorts and EightMembership sources. This extraction avoids
importing an unrelated finite graph into new calendar adapters. -/
namespace P196.OriginalMotifScalarPackedColumns
open DecimalDigits FoldedDecimal DecimalQuantitativeMass
open P196.OriginalMotifScalarBoundaryLift
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000

theorem packed_legal_edge_columns (S L x y d x' y' d' g : Nat)
    (hS : 0<S) (h : LegalScalarBoundary S x y d x' y' d' g) :
    let W := S+L+S
    let q := columnSum (scalarPackedDigits S L x y d) W
    let e' := scalarPackedDigits S (L+g) x' y' d'
    carry q W=g ∧ (∀ i, i<W → output q i=e' i) ∧
      (g=1 → e' W=1) := by
  let W := S+L+S
  let e := scalarPackedDigits S L x y d
  let e' := scalarPackedDigits S (L+g) x' y' d'
  let n := scalarPacked S L x y d
  let n' := scalarPacked S (L+g) x' y' d'
  let q := columnSum e W
  have hh := h
  obtain ⟨hx,hyl,hyu,hx',hyl',hyu',hd,hd',hg,_,_,_⟩ := hh
  have hc : Canonical n e W :=
    scalar_packed_canonical S L _ _ _ hS hx hyl hyu (by omega)
  have hcn : Canonical n' e' (W+g) := by
    have he : S+(L+g)+S=W+g := by dsimp [W]; omega
    rw [←he]
    exact scalar_packed_canonical S (L+g) _ _ _ hS hx' hyl' hyu' (by omega)
  have hs : Lychrel196.step n=n' :=
    scalar_packed_step S L _ _ _ _ _ _ _ hS h
  change carry q W=g ∧ (∀ i, i<W → output q i=e' i) ∧
      (g=1 → e' W=1)
  rcases actual_overflow_cases e W hc.2.1 with h0|h1
  · have hnext := canonical_next_no_overflow n e W hc h0
    rw [hs] at hnext
    have hlen := (decimalLength_of_canonical _ _ _ hnext).symm.trans
      (decimalLength_of_canonical _ _ _ hcn)
    have hg0 : g=0 := by omega
    have hcn0 : Canonical n' e' W := by
      simpa only [hg0,Nat.add_zero] using hcn
    refine ⟨h0.trans hg0.symm,?_,?_⟩
    · exact value_injective _ _ W hnext.2.1 hcn0.2.1
        (hnext.2.2.2.trans hcn0.2.2.2.symm)
    · intro hbad
      omega
  · have hnext := canonical_next_overflow n e W hc h1
    rw [hs] at hnext
    have hlen := (decimalLength_of_canonical _ _ _ hnext).symm.trans
      (decimalLength_of_canonical _ _ _ hcn)
    have hg1 : g=1 := by omega
    have hcn1 : Canonical n' e' (W+1) := by
      simpa only [hg1] using hcn
    have he := value_injective _ _ (W+1) hnext.2.1 hcn1.2.1
      (hnext.2.2.2.trans hcn1.2.2.2.symm)
    refine ⟨h1.trans hg1.symm,?_,?_⟩
    · intro i hi
      have ht := he i (by omega)
      simpa only [extended,if_pos hi] using ht
    · intro _
      have ht := he W (by omega)
      simpa only [extended,Nat.lt_irrefl,if_false,h1] using ht.symm

theorem packed_middle_column (S L x y d i : Nat)
    (hl : S≤i) (hu : i<S+L) :
    columnSum (scalarPackedDigits S L x y d) (S+L+S) i=2*d := by
  have hrlo : S≤S+L+S-1-i := by omega
  have hrhi : S+L+S-1-i<S+L := by omega
  have hd (j : Nat) (hjl : S≤j) (hju : j<S+L) :
      scalarPackedDigits S L x y d j=d := by
    change (if j<S then x/10^j%10 else if j<S+L then d
      else y/10^(j-(S+L))%10)=d
    simp only [if_neg (show ¬ j<S by omega),if_pos hju]
  unfold columnSum reflected
  rw [hd i hl hu,hd _ hrlo hrhi]
  omega

theorem packed_outer_pair (S M x y d i : Nat)
    (hM : 7≤M) (hi : i≤S+1) :
    scalarPackedDigits S M x y d i=
      (if i<S then x/10^i%10 else d) ∧
    scalarPackedDigits S M x y d (S+M+S-1-i)=
      (if i<S then y/10^(S-1-i)%10 else d) := by
  change
    (if i<S then x/10^i%10 else if i<S+M then d
      else y/10^(i-(S+M))%10)=_ ∧
    (if S+M+S-1-i<S then x/10^(S+M+S-1-i)%10
      else if S+M+S-1-i<S+M then d
      else y/10^(S+M+S-1-i-(S+M))%10)=_
  by_cases h : i<S
  · have h1 : ¬ S+M+S-1-i<S := by omega
    have h2 : ¬ S+M+S-1-i<S+M := by omega
    simp only [if_pos h,if_neg h1,if_neg h2]
    rw [show S+M+S-1-i-(S+M)=S-1-i by omega]
    exact ⟨rfl,rfl⟩
  · have h1 : i<S+M := by omega
    have h2 : ¬ S+M+S-1-i<S := by omega
    have h3 : S+M+S-1-i<S+M := by omega
    simp only [if_neg h,if_pos h1,if_neg h2,if_pos h3]
    exact ⟨rfl,rfl⟩

#print axioms packed_legal_edge_columns
#print axioms packed_middle_column
#print axioms packed_outer_pair
end P196.OriginalMotifScalarPackedColumns
