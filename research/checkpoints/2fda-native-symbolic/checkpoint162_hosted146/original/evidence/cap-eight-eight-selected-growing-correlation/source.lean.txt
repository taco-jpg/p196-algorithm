import Lean
import P196.CapActualFourFourTwoFiveThirdEleven

/-!
The selected growing arm of the actual [8,8,4,11,U] ancestor forces U=7
and correlates its exact source bits with the preceding actual map.
Both original incoming modes and the full T ancestry are retained.
Existing prefix, carry and predecessor interfaces keep their attribution.
-/
namespace CapActualEightEightSelectedGrowingCorrelation

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open SevenColumn (OverflowTail NoOverflow)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction
open CapActualSixFourteenThirteenFifthIncomingModes
open CapActualFifteenEightFourteenAncestorModes
open CapActualFourFourTwoFiveThirdEleven

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem growing_seven_equal_source
    (D c d r : Nat) (hD : D<19) (hc : c<2) (hd : d<2) (hr : r<2)
    (hy : SevenColumn.carry D r=d)
    (he : 7=SevenColumn.lowDigit D c+SevenColumn.lowDigit (7+9*c) d) :
    D=9*d ∧ SevenColumn.carry D c=d ∧ d≤c ∧ d≤r := by
  have hbase : SevenColumn.lowDigit (7+9*c) d+c=7+d := by
    have hccases : c=0 ∨ c=1 := by omega
    rcases hccases with rfl | rfl
    · unfold SevenColumn.lowDigit
      omega
    · unfold SevenColumn.lowDigit
      omega
  have hres : SevenColumn.lowDigit D c+d=c := by omega
  have hccases : c=0 ∨ c=1 := by omega
  rcases hccases with rfl | rfl
  · have hd0 : d=0 := by omega
    have hsmall : D+r<10 := by
      rw [hd0] at hy
      unfold SevenColumn.carry at hy
      omega
    have hD0 : D=0 := by
      unfold SevenColumn.lowDigit at hres
      omega
    refine ⟨by omega,?_,by omega,by omega⟩
    rw [hD0,hd0]
    all_goals decide +kernel
  · obtain ⟨hshape,hlower⟩ :=
      (capFifteenAncestor% zero_residue_source) D d r hD hd hr hy hres.symm
    have hdr : d≤r := by
      have hreverse := hy
      rw [hshape] at hreverse
      have hdcases : d=0 ∨ d=1 := by omega
      rcases hdcases with rfl | rfl
      · omega
      · unfold SevenColumn.carry at hreverse
        omega
    exact ⟨hshape,hlower,by omega,hdr⟩

private theorem selected_eight_growing_source
    (U : Nat) (hU : U=0 ∨ U=3 ∨ U=5 ∨ U=7) (s : List Nat)
    (h : OverflowTail [8,4,11,U] s 17 1 1) :
    U=7 ∧ ∃ a b c d r, a<2 ∧ b<2 ∧ c<2 ∧ d<2 ∧ r<2 ∧
      a≤b ∧ d≤c ∧ d≤r ∧
      s=[9*a,4+9*b,7+9*c,9*d] ∧ SevenColumn.carry (9*d) r=d := by
  obtain ⟨A,a,_s1,hs0,hA,ha,_hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨B,b,_s2,hs1,hB,hb,hy1,he1,tail1⟩ := overflow_uncons tail0
  have hseventeen : SevenColumn.lowDigit 17 a=7+a := by
    unfold SevenColumn.lowDigit
    omega
  have hres : 1=SevenColumn.lowDigit A 1+a := by omega
  obtain ⟨hAshape,hAlower⟩ :=
    (capFifteenAncestor% zero_residue_source) A a b hA ha hb hy1 hres
  have hab : a≤b := by
    have hreverse := hy1
    rw [hAshape] at hreverse
    have hacases : a=0 ∨ a=1 := by omega
    rcases hacases with rfl | rfl
    · omega
    · unfold SevenColumn.carry at hreverse
      omega
  rw [hAlower] at tail1
  obtain ⟨C,c,_s3,hs2,hC,hc,hy2,he2,tail2⟩ := overflow_uncons tail1
  have heB : 0+4=SevenColumn.lowDigit B a+
      SevenColumn.lowDigit (0+9*a) b := by
    have he := he1
    rw [hAlower,hAshape] at he
    simpa only [Nat.zero_add] using he
  have hyB : SevenColumn.carry (0+9*a) b=a := by
    simpa only [hAshape,Nat.zero_add] using hy1
  obtain ⟨hBshape,hBlower⟩ := growing_source_balance 0 4 a B b c
    (by decide) (by decide) ha hB hb hc hyB heB hy2
  rw [hBlower] at tail2
  obtain ⟨D,d,s4,hs3,hD,hd,hy3,he3,tail3⟩ := overflow_uncons tail2
  have heC : 4+7=SevenColumn.lowDigit C b+
      SevenColumn.lowDigit (4+9*b) c := by
    have he := he2
    rw [hBlower,hBshape] at he
    simpa only [Nat.reduceAdd] using he
  have hyC : SevenColumn.carry (4+9*b) c=b := by
    simpa only [hBshape] using hy2
  obtain ⟨hCshape,hClower⟩ := growing_source_balance 4 7 b C c d
    (by decide) (by decide) hb hC hc hd hyC heC hy3
  rw [hClower] at tail3
  obtain ⟨r,hr,hyD⟩ := tail3.outer_carry
  have heD : U=SevenColumn.lowDigit D c+
      SevenColumn.lowDigit (7+9*c) d := by
    have he := he3
    rw [hClower,hCshape] at he
    exact he
  have hyDbase : SevenColumn.carry (7+9*c) d=c := by
    simpa only [hCshape] using hy3
  have hbound := growing_output_bounds 7 c U D d hc hd hyDbase heD
  have hU7 : U=7 := by rcases hU with h0 | h3 | h5 | h7 <;> omega
  have heD7 : 7=SevenColumn.lowDigit D c+
      SevenColumn.lowDigit (7+9*c) d := by simpa only [hU7] using heD
  obtain ⟨hDshape,_hDlower,hdc,hdr⟩ :=
    growing_seven_equal_source D c d r hD hc hd hr hyD heD7
  have hs4 : s4=[] := by cases tail3 <;> rfl
  have hs : s=[9*a,4+9*b,7+9*c,9*d] := by
    rw [hs0,hs1,hs2,hs3,hs4,hAshape,hBshape,hCshape,hDshape]
  have hlast : SevenColumn.carry (9*d) r=d := by
    simpa only [hDshape] using hyD
  exact ⟨hU7,a,b,c,d,r,ha,hb,hc,hd,hr,hab,hdc,hdr,hs,hlast⟩

private theorem nongrowing_selected_last_bound
    (D : Nat) (h : NoOverflow [16,16,9,2,D] [8,8,4,11,7] 0 0) :
    15≤D := by
  obtain ⟨A,_z0,_s1,hs0,_hA,_hz0,_hy0,_he0,tail0⟩ := nongrowing_uncons h
  obtain ⟨B,_z1,_s2,hs1,_hB,_hz1,_hy1,_he1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨C,_z2,_s3,hs2,_hC,_hz2,_hy2,_he2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨E,_z3,_s4,hs3,_hE,_hz3,_hy3,_he3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨F,z4,s5,hs4,_hF,hz4,_hy4,he4,_tail4⟩ := nongrowing_uncons tail3
  have hlist : [8,8,4,11,7]=A::B::C::E::F::s5 := by
    rw [hs0,hs1,hs2,hs3,hs4]
  have hA8 : 8=A := congrArg (fun xs : List Nat => xs.getD 0 0) hlist
  have hB8 : 8=B := congrArg (fun xs : List Nat => xs.getD 1 0) hlist
  have hC4 : 4=C := congrArg (fun xs : List Nat => xs.getD 2 0) hlist
  have hE11 : 11=E := congrArg (fun xs : List Nat => xs.getD 3 0) hlist
  have hF7 : 7=F := congrArg (fun xs : List Nat => xs.getD 4 0) hlist
  rw [←hA8,←hB8,←hC4,←hE11,←hF7] at he4
  simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.reduceAdd,
    Nat.reduceDiv,Nat.reduceMod] at he4
  omega

def EightEightSelectedGrowingHistory
    (t L U : Nat) (d : Nat → Nat) : Prop :=
  EightEightThirdElevenHistory t L U d ∧
  0<t ∧ ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ t-1<t ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
    ((K+1=L ∧ DecimalDigits.carry (columnSum e K) K=1 ∧
      (columnSum e K) 0=17 ∧
      OverflowTail [8,4,11,U] (segment (columnSum e K) 1 4) 17 1 1 ∧
      U=7 ∧ 5≤K ∧
      ∃ a b c d r, a<2 ∧ b<2 ∧ c<2 ∧ d<2 ∧ r<2 ∧
        a≤b ∧ d≤c ∧ d≤r ∧
        wordPrefix (columnSum e K) 5=[17,9*a,4+9*b,7+9*c,9*d] ∧
        SevenColumn.carry (9*d) r=d) ∨
     (K=L ∧ DecimalDigits.carry (columnSum e K) K=0 ∧
      ∃ V, 10≤V ∧ wordPrefix (columnSum e K) 5=[4,4,2,5,V] ∧
        FourFourThirdElevenHistory (t-1) K V e))

theorem refine_eight_eight_selected_growing
    (t L U : Nat) (d : Nat → Nat)
    (hU : U=0 ∨ U=3 ∨ U=5 ∨ U=7)
    (old : EightEightThirdElevenHistory t L U d) :
    EightEightSelectedGrowingHistory t L U d := by
  obtain ⟨hd,hL,_hUbound,hp,_⟩ := old.1
  obtain ⟨ht,e,K,he,hage,hw,hcols,hmodes⟩ := old.2
  refine ⟨old,ht,e,K,he,hage,hw,hcols,?_⟩
  rcases hmodes with ⟨hKL,hmode,hhead,htail⟩ | hng
  · obtain ⟨hU7,a,b,c,f,r,ha,hb,hc,hf,hr,hab,hfc,hfr,hsource,hlast⟩ :=
      selected_eight_growing_source U hU _ htail
    let v := columnSum d L
    have hv : Admissible L v := canonical_admissible _ _ _ hd
    have hv0 : v 0=8 := congrArg (fun xs : List Nat => xs.getD 0 0) hp
    have hv4 : v 4=U := congrArg (fun xs : List Nat => xs.getD 4 0) hp
    have hL6 : 6≤L := by
      by_cases hL5 : L=5
      · have href := hv.2.2.2.1 0 (by omega)
        rw [hL5] at href
        change v 0=v 4 at href
        omega
      · omega
    let q := columnSum e K
    change q 0=17 at hhead
    have hq1 : q 1=9*a :=
      congrArg (fun xs : List Nat => xs.getD 0 0) hsource
    have hq2 : q 2=4+9*b :=
      congrArg (fun xs : List Nat => xs.getD 1 0) hsource
    have hq3 : q 3=7+9*c :=
      congrArg (fun xs : List Nat => xs.getD 2 0) hsource
    have hq4 : q 4=9*f :=
      congrArg (fun xs : List Nat => xs.getD 3 0) hsource
    have hp5 : wordPrefix q 5=[17,9*a,4+9*b,7+9*c,9*f] := by
      change [q 0,q 1,q 2,q 3,q 4]=[17,9*a,4+9*b,7+9*c,9*f]
      rw [hhead,hq1,hq2,hq3,hq4]
    exact Or.inl ⟨hKL,hmode,hhead,htail,hU7,by omega,
      a,b,c,f,r,ha,hb,hc,hf,hr,hab,hfc,hfr,hp5,hlast⟩
  · exact Or.inr hng

def FifteenEightSelectedGrowingHistory
    (t L : Nat) (d : Nat → Nat) : Prop :=
  FifteenEightThirdElevenHistory t L d ∧
  Canonical (orbit 196 t) d L ∧ 9≤L ∧
  wordPrefix (columnSum d L) 5=[15,8,14,4,9] ∧ 0<t ∧
  ∃ e K f J g M V c U,
    Canonical (orbit 196 (t-1)) e K ∧ t-1<t ∧ 0<t-1 ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
    K=L ∧ DecimalDigits.carry (columnSum e K) K=0 ∧
    (V=4 ∨ V=9) ∧ wordPrefix (columnSum e K) 5=[7,14,6,12,V] ∧
    Canonical (orbit 196 ((t-1)-1)) f J ∧ (t-1)-1<t-1 ∧ 0<(t-1)-1 ∧
    nextWidth (columnSum f J) J=K ∧
    (∀ i, i<K → nextColumns (columnSum f J) J i=columnSum e K i) ∧
    J+1=K ∧ DecimalDigits.carry (columnSum f J) J=1 ∧ c<2 ∧
    wordPrefix (columnSum f J) 5=[16,16,9,2,V-2+9*c] ∧
    Canonical (orbit 196 (((t-1)-1)-1)) g M ∧ ((t-1)-1)-1<(t-1)-1 ∧
    nextWidth (columnSum g M) M=J ∧
    (∀ i, i<J → nextColumns (columnSum g M) M i=columnSum f J i) ∧
    M=J ∧ DecimalDigits.carry (columnSum g M) M=0 ∧
    (U=0 ∨ U=3 ∨ U=5 ∨ U=7) ∧
    wordPrefix (columnSum g M) 5=[8,8,4,11,U] ∧
    EightEightSelectedGrowingHistory (((t-1)-1)-1) M U g ∧
    (U=7 → V=9 ∧ c=1)

theorem refine_fifteen_eight_selected_growing
    (t L : Nat) (d : Nat → Nat)
    (old : FifteenEightThirdElevenHistory t L d) :
    FifteenEightSelectedGrowingHistory t L d := by
  have hcopy : FifteenEightThirdElevenHistory t L d := old
  obtain ⟨_earlier,hd,hL9,hp,ht,e,K,f,J,g,M,V,c,U,
    he,hage1,ht1,hw1,hcols1,hKL,hmode1,hV,hpe,
    hf,hage2,ht2,hw2,hcols2,hJK,hmode2,hc,hpf,
    hg,hage3,hw3,hcols3,hMJ,hmode3,hU,hpg,hnext⟩ := hcopy
  have hnew := refine_eight_eight_selected_growing
    (((t-1)-1)-1) M U g hU hnext
  have hcorrelation : U=7 → V=9 ∧ c=1 := by
    intro hU7
    let q := columnSum g M
    have ha : Admissible M q := canonical_admissible _ _ _ hg
    have hip := ((capSixFourteenAccepted% image_five)
      q M J f (by omega) hcols3).trans hpf
    have hno := nongrowing_prefix q M 5 [16,16,9,2,V-2+9*c]
      ha (by omega) hmode3 hip
    change NoOverflow [16,16,9,2,V-2+9*c]
      (wordPrefix (columnSum g M) 5) 0 0 at hno
    rw [hpg,hU7] at hno
    have hbound := nongrowing_selected_last_bound (V-2+9*c) hno
    rcases hV with hV4 | hV9
    · omega
    · exact ⟨hV9,by omega⟩
  exact ⟨old,hd,hL9,hp,ht,e,K,f,J,g,M,V,c,U,
    he,hage1,ht1,hw1,hcols1,hKL,hmode1,hV,hpe,
    hf,hage2,ht2,hw2,hcols2,hJK,hmode2,hc,hpf,
    hg,hage3,hw3,hcols3,hMJ,hmode3,hU,hpg,hnew,hcorrelation⟩

theorem actual_six_fourteen_thirteen_selected_growing
    (t L : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[6,14,13,9,14]) :
    0<t ∧
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ t-1<t ∧
      nextWidth (columnSum e K) K=L ∧
      (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
      K+1=L ∧ DecimalDigits.carry (columnSum e K) K=1 ∧
      wordPrefix (columnSum e K) 5=[15,8,14,4,9] ∧
      OverflowTail [14,13,9,14] (segment (columnSum e K) 1 4) 15 1 1 ∧
      FifteenEightSelectedGrowingHistory (t-1) K e := by
  obtain ⟨ht,e,K,he,hage,hw,hcols,hKL,hmode,hprefix,htail,hold⟩ :=
    actual_six_fourteen_thirteen_fifth_third_eleven t L d hL hd hp
  have hnew := refine_fifteen_eight_selected_growing (t-1) K e hold
  exact ⟨ht,e,K,he,hage,hw,hcols,hKL,hmode,hprefix,htail,hnew⟩

end CapActualEightEightSelectedGrowingCorrelation

#print axioms CapActualEightEightSelectedGrowingCorrelation.refine_eight_eight_selected_growing
#print axioms CapActualEightEightSelectedGrowingCorrelation.refine_fifteen_eight_selected_growing
#print axioms CapActualEightEightSelectedGrowingCorrelation.actual_six_fourteen_thirteen_selected_growing
