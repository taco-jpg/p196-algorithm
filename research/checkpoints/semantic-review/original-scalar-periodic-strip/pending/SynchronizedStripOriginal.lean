import P196.OriginalMotifScalarCommonDepth

/-! SOURCE_ONLY_UNCOMPILED. Common-depth strip on one actual packed
path. Generic cell proof is the literal pre-mask portion of Root's
SpacedThreePhysical 3d62ad7, extracted without block-size assumptions.
All temporal clocks share the same spatial cut and middle endpoint.
No independent block alphabet or cross-edge deletion is assumed. -/
namespace P196.OriginalMotifScalarSynchronizedStrip
open DecimalDigits FoldedDecimal DecimalQuantitativeMass
open P196.OriginalMotifScalarBoundaryLift
open P196.OriginalMotifScalarPackedColumns
open P196.OriginalMotifScalarCommonDepth
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 10000000

theorem packed_strip_cell
    (S : Nat) (x y d g : Nat → Nat) (hS : 0<S)
    (h : ∀ t, LegalScalarBoundary S (x t) (y t) (d t)
      (x (t+1)) (y (t+1)) (d (t+1)) (g t))
    (i : Nat) (hi : i≤S) :
    let M := grownMiddle g 7
    let W := fun t => S+M t+S
    let e := fun t => scalarPackedDigits S (M t) (x t) (y t) (d t)
    let q := fun t => columnSum (e t) (W t)
    let A := fun t => e t i
    let B := fun t => e t (W t-1-i)
    let L := fun t => carry (q t) i
    let H := fun t => carry (q t) (W t-i)
    let Ln := fun t => carry (q t) (i+1)
    let Hn := fun t => carry (q t) (W t-(i+1))
    let D := fun t => if i=0 then 1 else output (q t) (W t-i)
    let Dn := fun t => if i+1=0 then 1 else output (q t) (W t-(i+1))
    (∀ t, A t<10 ∧ B t<10 ∧ L t≤1 ∧ H t≤1 ∧
      Ln t≤1 ∧ Hn t≤1 ∧ D t<10 ∧ Dn t<10) ∧
    (∀ t, Ln t=(A t+B t+L t)/10 ∧
      H t=(A t+B t+Hn t)/10 ∧
      A (t+1)=(A t+B t+L t)%10 ∧
      Dn t=(A t+B t+Hn t)%10 ∧
      B (t+1)=(if g t=1 then D t else Dn t)) := by
  let M := grownMiddle g 7
    let W := fun t => S+M t+S
    let e := fun t => scalarPackedDigits S (M t) (x t) (y t) (d t)
    (physicalSeam e W i T,physicalBlockPort e W i T) ∈
      blockBack (physicalBlockPort e W (i+1) T) (physicalSeam e W i (T+3)) := by
  let M := grownMiddle g 7
  let W := fun t => S+M t+S
  let e := fun t => scalarPackedDigits S (M t) (x t) (y t) (d t)
  let q := fun t => columnSum (e t) (W t)
  let A := fun t => e t i
  let B := fun t => e t (W t-1-i)
  let L := fun t => carry (q t) i
  let H := fun t => carry (q t) (W t-i)
  let Ln := fun t => carry (q t) (i+1)
  let Hn := fun t => carry (q t) (W t-(i+1))
  let D := fun t => if i=0 then 1 else output (q t) (W t-i)
  let Dn := fun t => if i+1=0 then 1 else output (q t) (W t-(i+1))
  have hM : ∀ t, 7≤M t := by
    intro t
    induction t with
    | zero => decide
    | succ t ih =>
      change 7≤M t+g t
      omega
  have hg : ∀ t, g t≤1 := by
    intro t
    obtain ⟨_,_,_,_,_,_,_,_,hg,_,_,_⟩ := h t
    exact hg
  have hcanon : ∀ t,
      Canonical (scalarPacked S (M t) (x t) (y t) (d t)) (e t) (W t) := by
    intro t
    obtain ⟨hxt,hyl,hyu,_,_,_,hdt,_,_,_,_,_⟩ := h t
    exact scalar_packed_canonical S (M t) _ _ _ hS hxt hyl hyu (by omega)
  have hb : ∀ t j, j≤W t → carry (q t) j≤1 := by
    intro t j hj
    exact carry_bounded _ _ (columnSum_bounded _ _ (hcanon t).2.1) j hj
  have hA : ∀ t, A t<10 := by
    intro t
    have ht := hM t
    have he := (hcanon t).2.1 i (by dsimp [W]; omega)
    change e t i<10
    omega
  have hB : ∀ t, B t<10 := by
    intro t
    have ht := hM t
    have he := (hcanon t).2.1 (W t-1-i) (by dsimp [W]; omega)
    change e t (W t-1-i)<10
    omega
  have hL : ∀ t, L t≤1 := by
    intro t
    have ht := hM t
    exact hb t i (by dsimp [W]; omega)
  have hH : ∀ t, H t≤1 := by
    intro t
    exact hb t (W t-i) (by omega)
  have hLn : ∀ t, Ln t≤1 := by
    intro t
    have ht := hM t
    exact hb t (i+1) (by dsimp [W]; omega)
  have hHn : ∀ t, Hn t≤1 := by
    intro t
    exact hb t (W t-(i+1)) (by omega)
  have hD : ∀ t, D t<10 := by
    intro t
    dsimp only [D]
    split
    · decide
    · unfold output
      omega
  have hDn : ∀ t, Dn t<10 := by
    intro t
    dsimp only [Dn]
    split
    · decide
    · unfold output
      omega
  have cells : ∀ t,
      Ln t=(A t+B t+L t)/10 ∧
      H t=(A t+B t+Hn t)/10 ∧
      A (t+1)=(A t+B t+L t)%10 ∧
      Dn t=(A t+B t+Hn t)%10 ∧
      B (t+1)=(if g t=1 then D t else Dn t) := by
    intro t
    have hm := hM t
    have hw : i<W t := by dsimp [W]; omega
    have hq : q t i=A t+B t := rfl
    have hr : q t (W t-1-i)=A t+B t :=
      (columnSum_symmetric (e t) (W t) i hw).symm.trans hq
    have hidx : W t-(i+1)=W t-1-i := by omega
    have hwidth : W (t+1)=W t+g t := by
      change S+(M t+g t)+S=S+M t+S+g t
      omega
    have edge := P196.OriginalMotifScalarPackedColumns.packed_legal_edge_columns S (M t) _ _ _ _ _ _ _ hS (h t)
    have hout : ∀ j, j<W t → output (q t) j=e (t+1) j := edge.2.1
    have hlead : g t=1 → e (t+1) (W t)=1 := edge.2.2
    refine ⟨?_,?_,?_,?_,?_⟩
    · change (q t i+carry (q t) i)/10=_
      rw [hq]
    · change carry (q t) (W t-i)=_
      rw [show W t-i=(W t-1-i)+1 by omega]
      change (q t (W t-1-i)+carry (q t) (W t-1-i))/10=_
      rw [hr,←hidx]
    · change e (t+1) i=_
      rw [←hout i hw]
      change (q t i+carry (q t) i)%10=_
      rw [hq]
    · change (if i+1=0 then 1 else output (q t) (W t-(i+1)))=_
      simp only [show i+1≠0 by omega,if_false,hidx,output,hr]
      rw [←hidx]
    · change e (t+1) (W (t+1)-1-i)=_
      by_cases hg1 : g t=1
      · rw [if_pos hg1]
        by_cases hz : i=0
        · rw [show W (t+1)-1-i=W t by omega,hlead hg1]
          simp [D,hz]
        · rw [show W (t+1)-1-i=W t-i by omega,
            ←hout (W t-i) (by omega)]
          simp [D,hz]
      · have hg0 : g t=0 := by have := hg t; omega
        rw [if_neg hg1,show W (t+1)-1-i=W t-1-i by omega,
          ←hout (W t-1-i) (by omega)]
        simp only [Dn,show i+1≠0 by omega,if_false,hidx]
  exact ⟨fun t => ⟨hA t,hB t,hL t,hH t,hLn t,hHn t,hD t,hDn t⟩,cells⟩

/-- One existential witness family, with all temporal clocks jointly
indexed and one fixed spatial depth. The same family simultaneously
meets the exact middle and outer conditions. -/
theorem packed_synchronized_strip
    (S : Nat) (x y d g : Nat → Nat) (hS : 0<S)
    (h : ∀ t, LegalScalarBoundary S (x t) (y t) (d t)
      (x (t+1)) (y (t+1)) (d (t+1)) (g t)) :
    ∃ A B L H D : Nat → Nat → Nat,
      (∀ t, A S t=d t ∧ B S t=d t ∧
        L S t=(if d t=6 then 1 else 0) ∧
        H S t=(if d t=6 then 1 else 0) ∧
        (g t=1 → D S t=d (t+1))) ∧
      (∀ t, L 0 t=0 ∧ H 0 t=g t ∧ D 0 t=1) ∧
      (∀ i, i<S → ∀ t, A i t<10 ∧ B i t<10 ∧
        L i t≤1 ∧ H i t≤1 ∧ L (i+1) t≤1 ∧
        H (i+1) t≤1 ∧ D i t<10 ∧ D (i+1) t<10 ∧
        L (i+1) t=(A i t+B i t+L i t)/10 ∧
        H i t=(A i t+B i t+H (i+1) t)/10 ∧
        A i (t+1)=(A i t+B i t+L i t)%10 ∧
        D (i+1) t=(A i t+B i t+H (i+1) t)%10 ∧
        B i (t+1)=(if g t=1 then D i t else D (i+1) t)) := by
  let M := grownMiddle g 7
  let W := fun t => S+M t+S
  let e := fun t => scalarPackedDigits S (M t) (x t) (y t) (d t)
  let q := fun t => columnSum (e t) (W t)
  let A := fun i t => e t i
  let B := fun i t => e t (W t-1-i)
  let L := fun i t => carry (q t) i
  let H := fun i t => carry (q t) (W t-i)
  let D := fun i t => if i=0 then 1 else output (q t) (W t-i)
  have hM : ∀ t, 7≤M t := by
    intro t
    induction t with
    | zero => decide
    | succ t ih =>
      change 7≤M t+g t
      omega
  refine ⟨A,B,L,H,D,?_,?_,?_⟩
  · intro t
    have hp := packed_outer_pair S (M t) (x t) (y t) (d t) S
      (hM t) (by omega)
    have hd := common_depth_terminal S x y d g hS h t
    have ha : A S t=d t := by
      simpa only [A,e,Nat.lt_irrefl,if_false] using hp.1
    have hb : B S t=d t := by
      simpa only [B,e,W,Nat.lt_irrefl,if_false] using hp.2
    change L S t=(if d t=6 then 1 else 0) ∧
      H S t=(if d t=6 then 1 else 0) ∧
      (g t=1 → output (q t) (W t-S)=d (t+1)) at hd
    refine ⟨ha,hb,hd.1,hd.2.1,?_⟩
    intro hg
    simpa only [D,if_neg (show S≠0 by omega)] using hd.2.2 hg
  · intro t
    have he := packed_legal_edge_columns S (M t) (x t) (y t) (d t)
      (x (t+1)) (y (t+1)) (d (t+1)) (g t) hS (h t)
    refine ⟨rfl,?_,rfl⟩
    change carry (q t) (W t-0)=g t
    rw [Nat.sub_zero]
    exact he.1
  · intro i hi t
    have hc := packed_strip_cell S x y d g hS h i (by omega)
    obtain ⟨ha,hb,hl,hh,hln,hhn,hD,hDn⟩ := hc.1 t
    obtain ⟨hl',hh',ha',hd',hb'⟩ := hc.2 t
    exact ⟨ha,hb,hl,hh,hln,hhn,hD,hDn,hl',hh',ha',hd',hb'⟩

#print axioms packed_strip_cell
#print axioms packed_synchronized_strip
end P196.OriginalMotifScalarSynchronizedStrip
