import P196.OriginalMotifScalarEightCalendar

/-! SOURCE_ONLY_UNCOMPILED. Actual canonical digit/carry endpoint
adapter for the already published eight-clock graph. The selected
middle cut is S+1, not an arbitrary free graph terminal. The exact
forward and inverse scan-membership proof is still required. -/
namespace P196.OriginalMotifScalarEightPhysicalPorts
open DecimalDigits FoldedDecimal DecimalQuantitativeMass
open P196.OriginalMotifScalarBoundaryLift
open P196.OriginalMotifScalarEightCalendar
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000

/-- A true legal packed step fixes the ordinary carry at the true
width and identifies every ordinary output digit, including the new
leading digit when growth occurs. -/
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

/-- Both actual ordinary digits are the middle digit at a cut inside
the packed uniform middle, even when the two caps are asymmetric. -/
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

/-- The physical delayed slot at positive cut i is the raw upper
output at the preceding column i-1, hence numeric index W-i.
At cut zero each growth slot begins with the actual overflow digit 1. -/
def physicalPort8 (m : Nat) (e : Nat → Nat → Nat)
    (W : Nat → Nat) (i : Nat) : Nat :=
  port8 m
    (fun t => carry (columnSum (e t) (W t)) i)
    (fun t => carry (columnSum (e t) (W t)) (W t-i))
    (fun t => if i=0 then 1 else output (columnSum (e t) (W t)) (W t-i))

/-- For the actual original packed trajectory of ANY positive cap
width, the common cut S+1 has exactly the previously published
homogeneous terminal code. Seven initial middle digits give the
needed two adjacent columns at all eight phases; no finite bound on
S, cap value, or original ancestry is used. -/
theorem packed_legal_eight_ports
    (S : Nat) (x y d g : Nat → Nat) (hS : 0<S)
    (h : ∀ t, LegalScalarBoundary S (x t) (y t) (d t)
      (x (t+1)) (y (t+1)) (d (t+1)) (g t)) :
    let M := grownMiddle g 7
    let W := fun t => S+M t+S
    let e := fun t => scalarPackedDigits S (M t) (x t) (y t) (d t)
    physicalPort8 (mask8 g) e W 0=initialPort8 (mask8 g) ∧
      physicalPort8 (mask8 g) e W (S+1)=terminalPort8 (mask8 g) (d 0) := by
  let M := grownMiddle g 7
  let W := fun t => S+M t+S
  let e := fun t => scalarPackedDigits S (M t) (x t) (y t) (d t)
  let q := fun t => columnSum (e t) (W t)
  have hM : ∀ t, 7≤M t := by
    intro t
    induction t with
    | zero => change 7≤7; exact Nat.le_refl _
    | succ t ih =>
      change 7≤M t+g t
      omega
  have hbound : ∀ t i, i≤W t → carry (q t) i≤1 := by
    intro t i hi
    have ht := h t
    obtain ⟨hx,hyl,hyu,_,_,_,hd,_,_,_,_,_⟩ := ht
    have hc : Canonical (scalarPacked S (M t) (x t) (y t) (d t))
        (e t) (W t) :=
      scalar_packed_canonical S (M t) _ _ _ hS hx hyl hyu (by omega)
    exact carry_bounded _ _ (columnSum_bounded _ _ hc.2.1) i hi
  have hg : ∀ t, t<8 → g t≤1 := by
    intro t _
    obtain ⟨_,_,_,_,_,_,_,_,hb,_,_,_⟩ := h t
    exact hb
  obtain ⟨hd0,hd⟩ := eight_phase_digits S x y d g h
  have hcol : ∀ t i, t<8 → S≤i → i<S+M t →
      q t i=2*phaseDigit (d 0) t := by
    intro t i ht hli hui
    have hc := packed_middle_column S (M t) (x t) (y t) (d t) i hli hui
    change columnSum (e t) (W t) i=2*phaseDigit (d 0) t
    rw [←hd t ht]
    exact hc
  change physicalPort8 (mask8 g) e W 0=initialPort8 (mask8 g) ∧
      physicalPort8 (mask8 g) e W (S+1)=terminalPort8 (mask8 g) (d 0)
  constructor
  · unfold physicalPort8
    apply eight_initial_of_cells g _ _ _ hg
    · intro t _
      rfl
    · intro t _
      simp only [Nat.sub_zero]
      exact (packed_legal_edge_columns S (M t) _ _ _ _ _ _ _ hS (h t)).1
    · intro t _
      simp
  · change port8 (mask8 g)
      (fun t => carry (q t) (S+1))
      (fun t => carry (q t) (W t-(S+1)))
      (fun t => if S+1=0 then 1 else output (q t) (W t-(S+1))) =
        terminalPort8 (mask8 g) (d 0)
    apply eight_middle_terminal_of_cells (mask8 g) (d 0)
      (fun t => carry (q t) S)
      (fun t => carry (q t) (W t-1-(S+1))) _ _ _ hd0
    · intro t _
      have hm := hM t
      apply hbound
      dsimp [W]
      omega
    · intro t _
      apply hbound
      omega
    · intro t ht
      change (q t S+carry (q t) S)/10=
        (2*phaseDigit (d 0) t+carry (q t) S)/10
      have hm := hM t
      rw [hcol t S ht (Nat.le_refl _) (by omega)]
    · intro t ht
      have hm := hM t
      have hidx : W t-(S+1)=(W t-1-(S+1))+1 := by dsimp [W]; omega
      have hl : S≤W t-1-(S+1) := by dsimp [W]; omega
      have hu : W t-1-(S+1)<S+M t := by dsimp [W]; omega
      calc
        carry (q t) (W t-(S+1)) =
          carry (q t) ((W t-1-(S+1))+1) := congrArg (carry (q t)) hidx
        _ = (q t (W t-1-(S+1))+carry (q t) (W t-1-(S+1)))/10 := rfl
        _ = (2*phaseDigit (d 0) t+carry (q t) (W t-1-(S+1)))/10 := by
          rw [hcol t _ ht hl hu]
    · intro t ht
      have hm := hM t
      have hl : S≤W t-(S+1) := by dsimp [W]; omega
      have hu : W t-(S+1)<S+M t := by dsimp [W]; omega
      simp only [show S+1≠0 by omega,if_false,output,hcol t _ ht hl hu]

#print axioms packed_legal_edge_columns
#print axioms packed_middle_column
#print axioms packed_legal_eight_ports
end P196.OriginalMotifScalarEightPhysicalPorts
