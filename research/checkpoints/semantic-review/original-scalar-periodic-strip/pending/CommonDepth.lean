import P196.OriginalMotifScalarPackedColumns

/-! SOURCE_ONLY_UNCOMPILED.
Exact common-depth boundary for arbitrary legal calendars.
Unlike the existing S+1 terminal-port extraction, carry equality holds
on the whole CLOSED middle interval [S,S+L], including the actual
first cap cut S. The delayed high slot at S is determined on every G.
No homogeneous calendar, return period, or cap-width bound. -/
namespace P196.OriginalMotifScalarCommonDepth
open DecimalDigits FoldedDecimal DecimalQuantitativeMass
open P196.OriginalMotifScalarBoundaryLift
open P196.OriginalMotifScalarPackedColumns
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000

theorem packed_closed_middle_carry
    (S L x y d x' y' d' g : Nat)
    (hS : 0<S) (hL : 0<L)
    (h : LegalScalarBoundary S x y d x' y' d' g) :
    let q := columnSum (scalarPackedDigits S L x y d) (S+L+S)
    let c := if d=6 then 1 else 0
    (∀ j, S≤j → j≤S+L → carry q j=c) ∧
    (g=1 → output q (S+L)=d') := by
  let e := scalarPackedDigits S L x y d
  let W := S+L+S
  let q := columnSum e W
  let c : Nat := if d=6 then 1 else 0
  have edge := packed_legal_edge_columns S L x y d x' y' d' g hS h
  obtain ⟨hx,hyl,hyu,_,_,_,hd,hd',hg,_,_,_⟩ := h
  have hc : Canonical (scalarPacked S L x y d) e W :=
    scalar_packed_canonical S L _ _ _ hS hx hyl hyu (by omega)
  have hbound (j : Nat) (hj : j≤W) : carry q j≤1 :=
    carry_bounded _ _ (columnSum_bounded _ _ hc.2.1) j hj
  have hnext (j : Nat) (hlo : S≤j) (hhi : j<S+L+g) (hw : j<W) :
      output q j=d' := by
    have he := edge.2.1 j hw
    change output q j=scalarPackedDigits S (L+g) x' y' d' j at he
    rw [he]
    change (if j<S then x'/10^j%10 else if j<S+(L+g) then d'
      else y'/10^(j-(S+(L+g)))%10)=d'
    simp only [if_neg (show ¬ j<S by omega),if_pos (show j<S+(L+g) by omega)]
  have hinside (j : Nat) (hlo : S≤j) (hhi : j<S+L) : carry q j=c := by
    have hb := hbound j (by dsimp [W]; omega)
    have he := hnext j hlo (by omega) (by dsimp [W]; omega)
    have hq : q j=2*d := packed_middle_column S L x y d j hlo hhi
    change (q j+carry q j)%10=d' at he
    rw [hq] at he
    rcases hd with h3|h6
    · have hp : d'=6 := by omega
      rw [h3,hp] at he
      change carry q j=(if d=6 then 1 else 0)
      rw [h3,if_neg (by decide : (3:Nat)≠6)]
      omega
    · have hp : d'=3 := by omega
      rw [h6,hp] at he
      change carry q j=(if d=6 then 1 else 0)
      rw [h6,if_pos rfl]
      omega
  change (∀ j, S≤j → j≤S+L → carry q j=c) ∧
    (g=1 → output q (S+L)=d')
  constructor
  · intro j hlo hhi
    by_cases hj : j<S+L
    · exact hinside j hlo hj
    · have hlast : j=S+L := by omega
      have hi : S+L-1+1=S+L := by omega
      have hb := hinside (S+L-1) (by omega) (by omega)
      have hq : q (S+L-1)=2*d :=
        packed_middle_column S L x y d (S+L-1) (by omega) (by omega)
      rw [hlast,←hi]
      change (q (S+L-1)+carry q (S+L-1))/10=c
      rw [hq,hb]
      rcases hd with h3|h6
      · simp [c,h3]
      · simp [c,h6]
  · intro hg1
    exact hnext (S+L) (by omega) (by omega) (by dsimp [W]; omega)

/-- The same cut S supplies BOTH phase-aligned carry bits and the
growth-delayed digit, not independently chosen terminal-component
letters. This holds simultaneously on every clock of any legal path. -/
theorem common_depth_terminal
    (S : Nat) (x y d g : Nat → Nat) (hS : 0<S)
    (h : ∀ t, LegalScalarBoundary S (x t) (y t) (d t)
      (x (t+1)) (y (t+1)) (d (t+1)) (g t)) :
    let M := grownMiddle g 7
    let W := fun t => S+M t+S
    let e := fun t => scalarPackedDigits S (M t) (x t) (y t) (d t)
    ∀ t, let q := columnSum (e t) (W t)
      let c := if d t=6 then 1 else 0
      carry q S=c ∧ carry q (W t-S)=c ∧
        (g t=1 → output q (W t-S)=d (t+1)) := by
  let M := grownMiddle g 7
  let W := fun t => S+M t+S
  let e := fun t => scalarPackedDigits S (M t) (x t) (y t) (d t)
  have hM : ∀ t, 7≤M t := by
    intro t
    induction t with
    | zero => decide
    | succ t ih =>
      change 7≤M t+g t
      omega
  intro t
  let q := columnSum (e t) (W t)
  let c : Nat := if d t=6 then 1 else 0
  have ht := hM t
  have hc := packed_closed_middle_carry S (M t) (x t) (y t) (d t)
    (x (t+1)) (y (t+1)) (d (t+1)) (g t) hS (by omega) (h t)
  change (∀ j, S≤j → j≤S+M t → carry q j=c) ∧
    (g t=1 → output q (S+M t)=d (t+1)) at hc
  change carry q S=c ∧ carry q (W t-S)=c ∧
    (g t=1 → output q (W t-S)=d (t+1))
  have hi : W t-S=S+M t := by dsimp [W]; omega
  rw [hi]
  exact ⟨hc.1 S (by omega) (by omega),hc.1 _ (by omega) (by omega),hc.2⟩

#print axioms packed_closed_middle_carry
#print axioms common_depth_terminal
end P196.OriginalMotifScalarCommonDepth
