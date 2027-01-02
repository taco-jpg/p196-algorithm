import P196.OriginalMotifScalarTenPhysicalPorts
import P196.OriginalMotifScalarTenPortDecode
import P196.OriginalMotifScalarEightMembership

/-! SOURCE_ONLY_UNCOMPILED. Exact original spatial membership in
the ten-clock forward scan. All clocks use true widths, temporal
endpoint equality and the actual growth-delay slots. -/
namespace P196.OriginalMotifScalarTenMembership
open DecimalDigits FoldedDecimal DecimalQuantitativeMass
open P196.OriginalMotifScalarBoundaryLift
open P196.OriginalMotifScalarTenGraph
open P196.OriginalMotifScalarTenCalendar
open P196.OriginalMotifScalarTenPhysicalPorts
open P196.OriginalMotifScalarTenPortDecode
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 10000000

/-- For every common spatial column up to the terminal cut,
the actual port pair belongs to the forward graph, for every selected ten-clock growth calendar. -/
theorem packed_ten_spatial_membership
    (S : Nat) (x y d g : Nat → Nat) (hS : 0<S)
    (h : ∀ t, LegalScalarBoundary S (x t) (y t) (d t)
      (x (t+1)) (y (t+1)) (d (t+1)) (g t))
    (hx : x 10=x 0) (hy : y 10=y 0) (hd : d 10=d 0)
    (hlast : bit10 (mask10 g) 9=1) (i : Nat) (hi : i≤S) :
    let M := grownMiddle g 7
    let W := fun t => S+M t+S
    let e := fun t => scalarPackedDigits S (M t) (x t) (y t) (d t)
    let m := mask10 g
    physicalPort10 m e W (i+1)∈tenForward m (physicalPort10 m e W i) := by
  let M := grownMiddle g 7
  let W := fun t => S+M t+S
  let e := fun t => scalarPackedDigits S (M t) (x t) (y t) (d t)
  let q := fun t => columnSum (e t) (W t)
  let m := mask10 g
  let A := fun t => e t i
  let B := fun t => e t (W t-1-i)
  let L := fun t => carry (q t) i
  let H := fun t => carry (q t) (W t-i)
  let Ln := fun t => carry (q t) (i+1)
  let Hn := fun t => carry (q t) (W t-(i+1))
  let D := fun t => if i=0 then 1 else output (q t) (W t-i)
  let Dn := fun t => if i+1=0 then 1 else output (q t) (W t-(i+1))
  let old := physicalPort10 m e W i
  let new := physicalPort10 m e W (i+1)
  have hM : ∀ t, 7≤M t := by
    intro t
    induction t with
    | zero => decide
    | succ t ih =>
      change 7≤M t+g t
      omega
  have hg : ∀ t, t<10 → g t≤1 := by
    intro t _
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
  have hA : ∀ t, t<10 → A t<10 := by
    intro t _
    have ht := hM t
    have he := (hcanon t).2.1 i (by dsimp [W]; omega)
    change e t i<10
    omega
  have hB : ∀ t, t<10 → B t<10 := by
    intro t _
    have ht := hM t
    have he := (hcanon t).2.1 (W t-1-i) (by dsimp [W]; omega)
    change e t (W t-1-i)<10
    omega
  have hL : ∀ t, t<10 → L t≤1 := by
    intro t _
    have ht := hM t
    exact hb t i (by dsimp [W]; omega)
  have hH : ∀ t, t<10 → H t≤1 := by
    intro t _
    exact hb t (W t-i) (by omega)
  have hLn : ∀ t, t<10 → Ln t≤1 := by
    intro t _
    have ht := hM t
    exact hb t (i+1) (by dsimp [W]; omega)
  have hHn : ∀ t, t<10 → Hn t≤1 := by
    intro t _
    exact hb t (W t-(i+1)) (by omega)
  have hD : ∀ t, t<10 → D t<10 := by
    intro t _
    dsimp only [D]
    split
    · decide
    · unfold output
      omega
  have hDn : ∀ t, t<10 → Dn t<10 := by
    intro t _
    dsimp only [Dn]
    split
    · decide
    · unfold output
      omega
  have hretA : A 10=A 0 := by
    have h10 := (P196.OriginalMotifScalarEightMembership.packed_outer_pair S (M 10) (x 10) (y 10) (d 10) i (hM 10) (by omega)).1
    have h0 := (P196.OriginalMotifScalarEightMembership.packed_outer_pair S (M 0) (x 0) (y 0) (d 0) i (hM 0) (by omega)).1
    change e 10 i=e 0 i
    rw [show e 10 i=_ from h10,show e 0 i=_ from h0,hx,hd]
  have hretB : B 10=B 0 := by
    have h10 := (P196.OriginalMotifScalarEightMembership.packed_outer_pair S (M 10) (x 10) (y 10) (d 10) i (hM 10) (by omega)).2
    have h0 := (P196.OriginalMotifScalarEightMembership.packed_outer_pair S (M 0) (x 0) (y 0) (d 0) i (hM 0) (by omega)).2
    change e 10 (W 10-1-i)=e 0 (W 0-1-i)
    rw [show e 10 (W 10-1-i)=_ from h10,
      show e 0 (W 0-1-i)=_ from h0,hy,hd]
  have cells : ∀ t, t<10 →
      Ln t=(A t+B t+L t)/10 ∧
      H t=(A t+B t+Hn t)/10 ∧
      A (t+1)=(A t+B t+L t)%10 ∧
      Dn t=(A t+B t+Hn t)%10 ∧
      B (t+1)=(if g t=1 then D t else Dn t) := by
    intro t ht
    have hm := hM t
    have hw : i<W t := by dsimp [W]; omega
    have hq : q t i=A t+B t := rfl
    have hr : q t (W t-1-i)=A t+B t :=
      (columnSum_symmetric (e t) (W t) i hw).symm.trans hq
    have hidx : W t-(i+1)=W t-1-i := by omega
    have hwidth : W (t+1)=W t+g t := by
      change S+(M t+g t)+S=S+M t+S+g t
      omega
    have edge := P196.OriginalMotifScalarEightPhysicalPorts.packed_legal_edge_columns S (M t) _ _ _ _ _ _ _ hS (h t)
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
      · have hg0 : g t=0 := by have := hg t ht; omega
        rw [if_neg hg1,show W (t+1)-1-i=W t-1-i by omega,
          ←hout (W t-1-i) (by omega)]
        simp only [Dn,show i+1≠0 by omega,if_false,hidx]
  have oldDef : old=port10 m L H D := rfl
  have newDef : new=port10 m Ln Hn Dn := rfl
  have decOld := port10_decode m L H D hL hH hD
  have decNew := port10_decode m Ln Hn Dn hLn hHn hDn
  change (∀ t, t<10 → (old/graphBase m/1024)/2^t%2=L t ∧
      (old/graphBase m%1024)/2^t%2=H t) ∧
      (∀ t, t<10 → bit10 m t=1 →
        (old%graphBase m)/10^(graphSlots m t)%10=D t) at decOld
  change (∀ t, t<10 → (new/graphBase m/1024)/2^t%2=Ln t ∧
      (new/graphBase m%1024)/2^t%2=Hn t) ∧
      (∀ t, t<10 → bit10 m t=1 →
        (new%graphBase m)/10^(graphSlots m t)%10=Dn t) at decNew
  have hbit : ∀ t, t<10 → bit10 m t=g t :=
    fun t ht => bit10_mask10 g hg t ht
  have hg9 : g 9=1 := (hbit 9 (by decide)).symm.trans hlast
  have hslot : graphSlots m 10-1=graphSlots m 9 := by
    simp only [graphSlots_eq]
    change slots m 9+bit10 m 9-1=slots m 9
    rw [hlast]
    omega
  have hb0 : B 0=(old%graphBase m)/10^(graphSlots m 10-1)%10 := by
    rw [hslot,decOld.2 9 (by decide) hlast,←hretB]
    have he := (cells 9 (by decide)).2.2.2.2
    simpa only [show (9:Nat)+1=10 by decide,hg9,if_pos] using he
  have fw := ten_forward_of_decoded_cells m old A B Ln Hn
    (hA 0 (by decide)) hretA hb0 hHn
    (fun t ht => by rw [(decOld.1 t ht).1]; exact (cells t ht).1)
    (fun t ht => by rw [(decOld.1 t ht).2]; exact (cells t ht).2.1.symm)
    (fun t ht => by rw [(decOld.1 t ht).1]; exact (cells t ht).2.2.1)
    (fun t ht => by
      change B (t+1)=(if bit10 m t=1 then
        (old%graphBase m)/10^(graphSlots m t)%10 else (A t+B t+Hn t)%10)
      by_cases he : bit10 m t=1
      · have hg1 : g t=1 := (hbit t ht).symm.trans he
        rw [if_pos he,decOld.2 t ht he]
        simpa only [hg1,if_pos] using (cells t ht).2.2.2.2
      · have hg0 : g t≠1 := by rw [←hbit t ht]; exact he
        rw [if_neg he]
        have hbnext := (cells t ht).2.2.2.2
        rw [if_neg hg0] at hbnext
        exact hbnext.trans (cells t ht).2.2.2.1)
  have fwCode : graphPort m Ln Hn (fun t => (A t+B t+Hn t)%10)=new := by
    rw [graphPort_eq,newDef]
    unfold port10
    rw [delayCode_growth_congr m _ Dn 10
      (fun t ht _ => (cells t ht).2.2.2.1.symm)]
  rw [fwCode] at fw
  exact fw

#print axioms packed_ten_spatial_membership
end P196.OriginalMotifScalarTenMembership
