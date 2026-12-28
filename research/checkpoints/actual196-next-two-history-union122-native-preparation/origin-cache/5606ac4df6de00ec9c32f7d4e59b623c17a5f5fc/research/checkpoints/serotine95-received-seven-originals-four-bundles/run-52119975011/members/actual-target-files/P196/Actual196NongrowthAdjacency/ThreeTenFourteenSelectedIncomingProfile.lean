import P196.Actual196NongrowthAdjacency.ThreeTenFourteenAffineIncomingProfile
import P196.Actual196NongrowthAdjacency.TwelveSevenNineAffineIncomingProfile

/-!
A public-theorem composition on the SAME 310 predecessor.
The full original cover is retained. On a=1, accepted TwelveSeven selects v=u
and a nongrowing second predecessor. Its width-five center excludes W=6.
ThreeTenFourteenAffineIncomingProfile is a separately sealed native-pending
provider; its independent review is separate. This consumer is uncompiled. No accepted helper is copied or rerun.
-/

open DecimalDigits FoldedDecimal Lychrel196

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedVariables true

namespace P196.Actual196NongrowthAdjacency.ThreeTenFourteenSelectedIncomingProfile

theorem actual196_three_ten_fourteen_selected_incoming_profile
    (k W a : Nat) (d : Nat → Nat)
    (ha : a ≤ 1)
    (hcanon : Canonical (orbit 196 k) d W)
    (h0 : columnSum d W 0 = 3)
    (h1 : columnSum d W 1 = 10)
    (h2 : columnSum d W 2 = 14+2*a) :
    5 ≤ W ∧ 3 ≤ k ∧
    ∃ (r : Nat → Nat) (L u v t : Nat),
      4 ≤ L ∧ L+1 = W ∧
      Canonical (orbit 196 (k-1)) r L ∧
      Admissible L (columnSum r L) ∧
      nextWidth (columnSum r L) L = W ∧
      (∀ i : Nat, i < W →
        nextColumns (columnSum r L) L i = columnSum d W i) ∧
      carry (columnSum r L) L = 1 ∧
      u ≤ 1 ∧ v ≤ 1 ∧ t ≤ 1 ∧
      [columnSum r L 0,columnSum r L 1,columnSum r L 2] =
        [12,7+9*u,7+2*a+9*v] ∧
      [carry (columnSum r L) 0,carry (columnSum r L) 1,
       carry (columnSum r L) 2,carry (columnSum r L) 3] = [0,1,u,v] ∧
      [carry (columnSum r L) L,carry (columnSum r L) (L-1),
       carry (columnSum r L) (L-2),carry (columnSum r L) (L-3)] = [1,u,v,t] ∧
      a+u ≤ v+1 ∧
      (a = 1 → v = 0 → t = 0) ∧
      (L = 4 → a = 0 ∧ u = v ∧ t = 1) ∧
      (L = 5 → v = 1 ∧ t = u) ∧
      (L = 6 → t = v) ∧
      (a = 1 →
        v = u ∧ 7 ≤ W ∧ 7 ≤ k ∧
        ∃ (s : Nat → Nat) (M e : Nat),
          Canonical (orbit 196 (k-2)) s M ∧
          Admissible M (columnSum s M) ∧ 4 ≤ M ∧
          nextWidth (columnSum s M) M = L ∧
          (∀ i : Nat, i < L →
            nextColumns (columnSum s M) M i = columnSum r L i) ∧
          carry (columnSum s M) M = 0 ∧ M = L ∧
          e ≤ 1 ∧ u+e ≤ 1 ∧
          [columnSum s M 0,columnSum s M 1,columnSum s M 2] =
            [6,3+5*u,9+5*e] ∧
          [carry (columnSum s M) 0,carry (columnSum s M) 1,
           carry (columnSum s M) 2,carry (columnSum s M) 3] = [0,0,0,e] ∧
          [carry (columnSum s M) M,carry (columnSum s M) (M-1),
           carry (columnSum s M) (M-2),carry (columnSum s M) (M-3)] =
            [0,0,1-u,1-u]) := by
  obtain ⟨hW5,hk3,r,L,u,v,t,hL4,hLW,hcanR,hadmR,hnextR,hjoinR,
    hgrowR,hu,hv,ht,hprefixR,hlowR,hhighR,hcorr,hforced,hcorner4,
    hcorner5,hcorner6⟩ :=
    ThreeTenFourteenAffineIncomingProfile.actual196_three_ten_fourteen_affine_incoming_profile
      k W a d ha hcanon h0 h1 h2
  refine ⟨hW5,hk3,r,L,u,v,t,hL4,hLW,hcanR,hadmR,hnextR,hjoinR,
    hgrowR,hu,hv,ht,hprefixR,hlowR,hhighR,hcorr,hforced,hcorner4,
    hcorner5,hcorner6,?_⟩
  intro ha1
  have hprefixR' := hprefixR
  simp only [List.cons.injEq, and_true] at hprefixR'
  rcases hprefixR' with ⟨hp0,hp1,hp2⟩
  have huv : u ≤ v := by omega
  have hp2' : columnSum r L 2 = 9+9*v := by omega
  obtain ⟨hvu,hL5,s,M,e,hcanS,hadmS,hM4,hnextS,hjoinS,
    hngS,hML,he,hue,hprefixS,hlowS,hhighS⟩ :=
    TwelveSevenNineAffineIncomingProfile.actual196_twelve_seven_nine_affine_incoming_profile
      (k-1) L u v r (by omega) hcanR hL4 hu hv huv hp0 hp1 hp2'
  have hW7 : 7 ≤ W := by
    by_cases hW6 : W = 6
    · have hL5eq : L = 5 := by omega
      have hv1 : v = 1 := (hcorner5 hL5eq).1
      have hu1 : u = 1 := by omega
      have he0 : e = 0 := by omega
      have hM5 : M = 5 := by omega
      have hprefixS' := hprefixS
      simp only [List.cons.injEq, and_true] at hprefixS'
      rcases hprefixS' with ⟨_,_,hs2⟩
      have hs2nine : columnSum s M 2 = 9 := by omega
      have hcenter : columnSum s M 2 = 2*s 2 := by
        rw [hM5]
        change s 2 + s 2 = 2*s 2
        omega
      omega
    · omega
  obtain ⟨d',W',hcan',_,hupper⟩ :=
    DecimalWidthGrowth.numeric196_width_bounds k
  have hwidth : W' = W :=
    (DecimalQuantitativeMass.decimalLength_of_canonical
      (orbit 196 k) d' W' hcan').symm.trans
    (DecimalQuantitativeMass.decimalLength_of_canonical
      (orbit 196 k) d W hcanon)
  have hk7 : 7 ≤ k := by omega
  have hclock : (k-1)-1 = k-2 := by omega
  have hcanS' : Canonical (orbit 196 (k-2)) s M := by
    simpa only [hclock] using hcanS
  exact ⟨hvu,hW7,hk7,s,M,e,hcanS',hadmS,hM4,hnextS,hjoinS,
    hngS,hML,he,hue,hprefixS,hlowS,hhighS⟩

end P196.Actual196NongrowthAdjacency.ThreeTenFourteenSelectedIncomingProfile

#print axioms P196.Actual196NongrowthAdjacency.ThreeTenFourteenSelectedIncomingProfile.actual196_three_ten_fourteen_selected_incoming_profile
