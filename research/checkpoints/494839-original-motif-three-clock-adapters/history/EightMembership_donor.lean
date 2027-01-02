import P196.OriginalMotifScalarEightPhysicalPorts
import P196.OriginalMotifScalarEightPortDecode

/-! SOURCE_ONLY_UNCOMPILED. Exact physical membership for both
existing graph scans, including the alternating inverse scan.
The original reverse-and-add operation and canonical digit equations
are used literally. No assumption of cap-width boundedness is used. -/
namespace P196.OriginalMotifScalarEightMembership
open DecimalDigits FoldedDecimal DecimalQuantitativeMass
open P196.OriginalMotifScalarBoundaryLift
open P196.OriginalMotifScalarEightGraph
open P196.OriginalMotifScalarEightCalendar
open P196.OriginalMotifScalarEightPhysicalPorts
open P196.OriginalMotifScalarEightPortDecode
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 10000000

/-- The physical outer digits are independent of the length of a
middle of at least seven digits, throughout the observed cut region. -/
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

private theorem alternating_decode (t : Nat) (ht : t<8) :
    bit8 170 t=t%2 ∧ graphSlots 170 t=t/2 := by
  have hcases : t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 ∨ t=6 ∨ t=7 := by omega
  rcases hcases with r|r|r|r|r|r|r|r <;> subst t <;> decide

/-- For every common spatial column up to the terminal cut,
the actual port pair belongs to the forward graph, and to the
inverse graph when the calendar is alternating. -/
theorem packed_eight_spatial_membership
    (S : Nat) (x y d g : Nat → Nat) (hS : 0<S)
    (h : ∀ t, LegalScalarBoundary S (x t) (y t) (d t)
      (x (t+1)) (y (t+1)) (d (t+1)) (g t))
    (hx : x 8=x 0) (hy : y 8=y 0) (hd : d 8=d 0)
    (hlast : bit8 (mask8 g) 7=1) (i : Nat) (hi : i≤S) :
    let M := grownMiddle g 7
    let W := fun t => S+M t+S
    let e := fun t => scalarPackedDigits S (M t) (x t) (y t) (d t)
    let m := mask8 g
    physicalPort8 m e W (i+1)∈eightForward m (physicalPort8 m e W i) ∧
      (m=170 → physicalPort8 m e W i∈eightBackward (physicalPort8 m e W (i+1))) := by
  let M := grownMiddle g 7
  let W := fun t => S+M t+S
  let e := fun t => scalarPackedDigits S (M t) (x t) (y t) (d t)
  let q := fun t => columnSum (e t) (W t)
  let m := mask8 g
  let A := fun t => e t i
  let B := fun t => e t (W t-1-i)
  let L := fun t => carry (q t) i
  let H := fun t => carry (q t) (W t-i)
  let Ln := fun t => carry (q t) (i+1)
  let Hn := fun t => carry (q t) (W t-(i+1))
  let D := fun t => if i=0 then 1 else output (q t) (W t-i)
  let Dn := fun t => if i+1=0 then 1 else output (q t) (W t-(i+1))
  let old := physicalPort8 m e W i
  let new := physicalPort8 m e W (i+1)
  have hM : ∀ t, 7≤M t := by
    intro t
    induction t with
    | zero => decide
    | succ t ih =>
      change 7≤M t+g t
      omega
  have hg : ∀ t, t<8 → g t≤1 := by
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
  have hA : ∀ t, t<8 → A t<10 := by
    intro t _
    have ht := hM t
    have he := (hcanon t).2.1 i (by dsimp [W]; omega)
    change e t i<10
    omega
  have hB : ∀ t, t<8 → B t<10 := by
    intro t _
    have ht := hM t
    have he := (hcanon t).2.1 (W t-1-i) (by dsimp [W]; omega)
    change e t (W t-1-i)<10
    omega
  have hL : ∀ t, t<8 → L t≤1 := by
    intro t _
    have ht := hM t
    exact hb t i (by dsimp [W]; omega)
  have hH : ∀ t, t<8 → H t≤1 := by
    intro t _
    exact hb t (W t-i) (by omega)
  have hLn : ∀ t, t<8 → Ln t≤1 := by
    intro t _
    have ht := hM t
    exact hb t (i+1) (by dsimp [W]; omega)
  have hHn : ∀ t, t<8 → Hn t≤1 := by
    intro t _
    exact hb t (W t-(i+1)) (by omega)
  have hD : ∀ t, t<8 → D t<10 := by
    intro t _
    dsimp only [D]
    split
    · decide
    · unfold output
      omega
  have hDn : ∀ t, t<8 → Dn t<10 := by
    intro t _
    dsimp only [Dn]
    split
    · decide
    · unfold output
      omega
  have hretA : A 8=A 0 := by
    have h8 := (packed_outer_pair S (M 8) (x 8) (y 8) (d 8) i (hM 8) (by omega)).1
    have h0 := (packed_outer_pair S (M 0) (x 0) (y 0) (d 0) i (hM 0) (by omega)).1
    change e 8 i=e 0 i
    rw [show e 8 i=_ from h8,show e 0 i=_ from h0,hx,hd]
  have hretB : B 8=B 0 := by
    have h8 := (packed_outer_pair S (M 8) (x 8) (y 8) (d 8) i (hM 8) (by omega)).2
    have h0 := (packed_outer_pair S (M 0) (x 0) (y 0) (d 0) i (hM 0) (by omega)).2
    change e 8 (W 8-1-i)=e 0 (W 0-1-i)
    rw [show e 8 (W 8-1-i)=_ from h8,
      show e 0 (W 0-1-i)=_ from h0,hy,hd]
  have cells : ∀ t, t<8 →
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
    have edge := packed_legal_edge_columns S (M t) _ _ _ _ _ _ _ hS (h t)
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
  have oldDef : old=port8 m L H D := rfl
  have newDef : new=port8 m Ln Hn Dn := rfl
  have decOld := port8_decode m L H D hL hH hD
  have decNew := port8_decode m Ln Hn Dn hLn hHn hDn
  change (∀ t, t<8 → (old/graphBase m/256)/2^t%2=L t ∧
      (old/graphBase m%256)/2^t%2=H t) ∧
      (∀ t, t<8 → bit8 m t=1 →
        (old%graphBase m)/10^(graphSlots m t)%10=D t) at decOld
  change (∀ t, t<8 → (new/graphBase m/256)/2^t%2=Ln t ∧
      (new/graphBase m%256)/2^t%2=Hn t) ∧
      (∀ t, t<8 → bit8 m t=1 →
        (new%graphBase m)/10^(graphSlots m t)%10=Dn t) at decNew
  have hbit : ∀ t, t<8 → bit8 m t=g t :=
    fun t ht => bit8_mask8 g hg t ht
  have hg7 : g 7=1 := (hbit 7 (by decide)).symm.trans hlast
  have hslot : graphSlots m 8-1=graphSlots m 7 := by
    simp only [graphSlots_eq]
    change slots m 7+bit8 m 7-1=slots m 7
    rw [hlast]
    omega
  have hb0 : B 0=(old%graphBase m)/10^(graphSlots m 8-1)%10 := by
    rw [hslot,decOld.2 7 (by decide) hlast,←hretB]
    have he := (cells 7 (by decide)).2.2.2.2
    simpa only [show (7:Nat)+1=8 by decide,hg7,if_pos] using he
  have fw := eight_forward_of_decoded_cells m old A B Ln Hn
    (hA 0 (by decide)) hretA hb0 hHn
    (fun t ht => by rw [(decOld.1 t ht).1]; exact (cells t ht).1)
    (fun t ht => by rw [(decOld.1 t ht).2]; exact (cells t ht).2.1.symm)
    (fun t ht => by rw [(decOld.1 t ht).1]; exact (cells t ht).2.2.1)
    (fun t ht => by
      change B (t+1)=(if bit8 m t=1 then
        (old%graphBase m)/10^(graphSlots m t)%10 else (A t+B t+Hn t)%10)
      by_cases he : bit8 m t=1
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
    unfold port8
    rw [delayCode_growth_congr m _ Dn 8
      (fun t ht _ => (cells t ht).2.2.2.1.symm)]
  rw [fwCode] at fw
  change new∈eightForward m old ∧ (m=170 → old∈eightBackward new)
  refine ⟨fw,?_⟩
  intro hm
  have baseEq : graphBase m=10000 := by rw [hm]; decide
  have alt : ∀ t, t<8 → bit8 m t=t%2 ∧ graphSlots m t=t/2 := by
    intro t ht
    rw [hm]
    exact alternating_decode t ht
  have bw := eight_backward_of_decoded_cells new A B L H hA hB hretA hretB hL
    (fun t ht => by
      rw [←baseEq,(decNew.1 t ht).1]
      exact (cells t ht).1.symm)
    (fun t ht => (cells t ht).2.2.1)
    (fun t ht => by
      rw [←baseEq,(decNew.1 t ht).2]
      exact (cells t ht).2.1)
    (fun t ht => by
      rw [←baseEq,(decNew.1 t ht).2]
      by_cases ho : t%2=1
      · have he : bit8 m t=1 := (alt t ht).1.trans ho
        rw [if_pos ho,←(alt t ht).2,decNew.2 t ht he]
        exact (cells t ht).2.2.2.1.symm
      · have hg0 : g t≠1 := by rw [←hbit t ht,(alt t ht).1]; exact ho
        rw [if_neg ho]
        have hbnext := (cells t ht).2.2.2.2
        rw [if_neg hg0] at hbnext
        exact (cells t ht).2.2.2.1.symm.trans hbnext.symm)
  have bwCode : graphPort 170 L H (fun t => B (t+1))=old := by
    rw [←hm,graphPort_eq,oldDef]
    unfold port8
    rw [delayCode_growth_congr m _ D 8 (fun t ht he => by
      have hg1 : g t=1 := (hbit t ht).symm.trans he
      simpa only [hg1,if_pos] using (cells t ht).2.2.2.2)]
  rw [bwCode] at bw
  exact bw

#print axioms packed_outer_pair
#print axioms packed_eight_spatial_membership
end P196.OriginalMotifScalarEightMembership
