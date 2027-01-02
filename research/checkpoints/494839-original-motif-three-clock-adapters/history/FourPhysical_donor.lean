import P196.OriginalMotifScalarSpacedFourLanguage
import P196.OriginalMotifScalarEightMembership
import P196.OriginalMotifScalarEightPhysicalPorts
import P196.OriginalMotifScalarFiniteReturn

/-! SOURCE_ONLY_UNCOMPILED. True-width physical adapter for FFFG
at arbitrary period. No periodicity of physical carry streams is
assumed: only the finite sequence of actual columns is periodically
indexed, and the outer digit pair at the wrap is proved separately. -/
namespace P196.OriginalMotifScalarSpacedFourPhysical
open DecimalDigits FoldedDecimal DecimalQuantitativeMass
open P196.OriginalMotifScalarBoundaryLift
open P196.OriginalMotifScalarSpacedFourLanguage
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000

theorem mask4_bound (f : Nat → Nat) (h : ∀ t, t<4 → f t≤1) :
    mask4 f<16 := by
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  unfold mask4
  omega

theorem mask4_decode (f : Nat → Nat) (h : ∀ t, t<4 → f t≤1)
    (t : Nat) (ht : t<4) : mask4 f/2^t%2=f t := by
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  have hh : t=0 ∨ t=1 ∨ t=2 ∨ t=3 := by omega
  rcases hh with r|r|r|r <;> subst t <;> simp [mask4] <;> omega

theorem blockPort_decode (l h : Nat → Nat) (d : Nat)
    (hl : ∀ t, t<4 → l t≤1) (hh : ∀ t, t<4 → h t≤1)
    (hd : d<10) :
    let s := blockPort l h d
    (∀ t, t<4 → (s/10/16)/2^t%2=l t ∧ (s/10%16)/2^t%2=h t) ∧
      s%10=d := by
  have hmb := mask4_bound h hh
  let s := blockPort l h d
  have hq : s/10=mask4 l*16+mask4 h := by dsimp [s,blockPort]; omega
  have hll : s/10/16=mask4 l := by rw [hq]; omega
  have hhh : s/10%16=mask4 h := by rw [hq]; omega
  refine ⟨?_,?_⟩
  · intro t ht
    change (s/10/16)/2^t%2=l t ∧ (s/10%16)/2^t%2=h t
    rw [hll,hhh]
    exact ⟨mask4_decode l hl t ht,mask4_decode h hh t ht⟩
  · change s%10=d
    dsimp [s,blockPort]
    omega

def physicalBlockPort (e : Nat → Nat → Nat) (W : Nat → Nat)
    (i T : Nat) : Nat :=
  blockPort
    (fun t => carry (columnSum (e (T+t)) (W (T+t))) i)
    (fun t => carry (columnSum (e (T+t)) (W (T+t))) (W (T+t)-i))
    (if i=0 then 1 else output (columnSum (e (T+3)) (W (T+3))) (W (T+3)-i))

def physicalSeam (e : Nat → Nat → Nat) (W : Nat → Nat)
    (i T : Nat) : Nat := seam (e T i) (e T (W T-1-i))

/-- The block membership requires no return assumption. The upper
stored digit of the old spatial port is the actual end digit at
T+4. The inverse scan retains, rather than guesses, both end digits. -/
theorem packed_spaced_four_block
    (S : Nat) (x y d g : Nat → Nat) (hS : 0<S)
    (h : ∀ t, LegalScalarBoundary S (x t) (y t) (d t)
      (x (t+1)) (y (t+1)) (d (t+1)) (g t))
    (T i : Nat) (hi : i≤S)
    (hcal : ∀ t, t<4 → g (T+t)=(if t=3 then 1 else 0)) :
    let M := grownMiddle g 7
    let W := fun t => S+M t+S
    let e := fun t => scalarPackedDigits S (M t) (x t) (y t) (d t)
    (physicalSeam e W i T,physicalBlockPort e W i T) ∈
      blockBack (physicalBlockPort e W (i+1) T) (physicalSeam e W i (T+4)) := by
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
      · have hg0 : g t=0 := by have := hg t; omega
        rw [if_neg hg1,show W (t+1)-1-i=W t-1-i by omega,
          ←hout (W t-1-i) (by omega)]
        simp only [Dn,show i+1≠0 by omega,if_false,hidx]
  let a := fun t => A (T+t)
  let b := fun t => B (T+t)
  let lin := fun t => L (T+t)
  let hout := fun t => H (T+t)
  let s := physicalBlockPort e W (i+1) T
  have hs : s=blockPort (fun t => Ln (T+t)) (fun t => Hn (T+t)) (Dn (T+3)) := rfl
  have dec := blockPort_decode (fun t => Ln (T+t)) (fun t => Hn (T+t))
    (Dn (T+3)) (fun t _ => hLn _) (fun t _ => hHn _) (hDn _)
  change (∀ t, t<4 → (s/10/16)/2^t%2=Ln (T+t) ∧
    (s/10%16)/2^t%2=Hn (T+t)) ∧ s%10=Dn (T+3) at dec
  have hg3 : g (T+3)=1 := by simpa using hcal 3 (by decide)
  have hdelay : B (T+4)=D (T+3) := by
    have hc := (cells (T+3)).2.2.2.2
    rw [hg3] at hc
    simpa only [if_pos rfl,show T+3+1=T+4 by omega] using hc
  have back := blockBack_of_cells s a b lin hout
    (fun t _ => hA _) (fun t _ => hB _) (fun t _ => hL _)
    (fun t ht => by
      rw [(dec.1 t ht).1]
      exact (cells (T+t)).1.symm)
    (fun t ht => by
      change A (T+(t+1))=_
      rw [show T+(t+1)=T+t+1 by omega]
      exact (cells (T+t)).2.2.1)
    (fun t ht => by
      rw [(dec.1 t ht).2]
      exact (cells (T+t)).2.1)
    (fun t ht => by
      rw [(dec.1 t ht).2]
      change (A (T+t)+B (T+t)+Hn (T+t))%10=_
      rw [←(cells (T+t)).2.2.2.1]
      by_cases ht3 : t=3
      · subst t
        rw [if_pos rfl,dec.2]
      · rw [if_neg ht3]
        have hg0 : g (T+t)=0 := by simpa [ht3] using hcal t ht
        have hc := (cells (T+t)).2.2.2.2
        rw [hg0,if_neg (by decide : (0:Nat)≠1)] at hc
        change Dn (T+t)=B (T+(t+1))
        rw [show T+(t+1)=T+t+1 by omega]
        exact hc.symm)
  change (seam (A (T+0)) (B (T+0)),
    blockPort lin hout (B (T+4))) ∈ blockBack s (seam (A (T+4)) (B (T+4))) at back
  rw [Nat.add_zero] at back
  have hp : blockPort lin hout (B (T+4))=physicalBlockPort e W i T := by
    rw [hdelay]
    rfl
  rw [hp] at back
  exact back

#print axioms mask4_bound
#print axioms mask4_decode
#print axioms blockPort_decode
#print axioms packed_spaced_four_block
end P196.OriginalMotifScalarSpacedFourPhysical
