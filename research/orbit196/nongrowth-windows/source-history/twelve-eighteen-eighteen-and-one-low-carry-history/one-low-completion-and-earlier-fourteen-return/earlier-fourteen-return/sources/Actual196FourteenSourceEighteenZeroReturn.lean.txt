import P196.Actual196FourteenSourceEighteenZeroReturnObstructions

/-!
Bounded native preparation of the unchanged actual width-minus-two Return.
All declarations are exact original925ea source slices except recorded scalar proof refinements.
Original private utilities have visibility-only changes for cross-file reuse.
All original public statements and SAME actual witnesses are retained.
Native official replay and endpoint audit remain separate.
-/
namespace Actual196FourteenSourceEighteenZeroReturn

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196BSecondNongrowingRootOneLowFourStepMode
open Actual196FourteenSourceEighteenBranch
open Actual196FourteenSourceEighteenModes
open Actual196FourteenSourceEighteenRestriction
open Actual196FourteenSourceEighteenZeroRestriction
open Actual196FourteenSourceNineReturnSlice
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneLowReturnObstruction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def TwelveOneSeventeenToOneTenHistory
    (t L r z : Nat) (d : Nat → Nat) : Prop :=
  ∃ e K, SameNongrowingFourStep t L d e K
      [12,1,17,2+r+9*z] [6,0,18,10+(1+r+9*z)/2] ∧
    ∃ f H, SameNongrowingFourStep (t-1) K e f H
        [6,0,18,10+(1+r+9*z)/2] [3,0,9,5+2*z] ∧
      ∃ g J, SameNongrowingFourStep ((t-1)-1) H f g J
        [3,0,9,5+2*z] [1,10,9,2+z]

theorem actual_twelve_one_seventeen_to_one_ten
    (t L r z : Nat) (d : Nat → Nat) (hL : 7 ≤ L)
    (hr : r < 2) (hz : z < 2) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [12,1,17,2+r+9*z]) :
    TwelveOneSeventeenToOneTenHistory t L r z d := by
  obtain ⟨e,K,he,hKL,hw,hcols,ho,hno⟩ :=
    actual_nongrowing_four_relation t L 12 1 17 (2+r+9*z) d (by omega) hd hp
      (mode_twelve_four 1 17 (2+r+9*z))
  have hs := twelve_one_seventeen_source r z hr hz _ hno
  obtain ⟨f,H,hf,hHK,hw2,hcols2,ho2,hno2⟩ :=
    actual_nongrowing_four_relation (t-1) K 6 0 18 (10+(1+r+9*z)/2) e
      (by omega) he hs
      (mode_small_zero_four 6 18 (10+(1+r+9*z)/2) (Or.inr rfl))
  have hs2 := six_zero_eighteen_source r z hr hz _ hno2
  obtain ⟨g,J,hg,hJH,hw3,hcols3,ho3,hno3⟩ :=
    actual_nongrowing_four_relation ((t-1)-1) H 3 0 9 (5+2*z) f
      (by omega) hf hs2 (mode_small_zero_four 3 9 (5+2*z) (Or.inl rfl))
  obtain ⟨b,hb,hs3⟩ := three_zero_nine_source z hz _ hno3
  have hb9 : b = 9 := by
    rcases hb with hb4 | hb9
    · have h0 := congrArg (fun s : List Nat => s.getD 0 0) hs3
      have h1 := congrArg (fun s : List Nat => s.getD 1 0) hs3
      have h2 := congrArg (fun s : List Nat => s.getD 2 0) hs3
      change columnSum g J 0 = 1 at h0
      change columnSum g J 1 = 10 at h1
      change columnSum g J 2 = b at h2
      have hsmall : wordPrefix (columnSum g J) 3 = [1,10,4] := by
        rw [prefix_three,h0,h1,h2,hb4]
      exact False.elim (actual_one_ten_small_impossible (((t-1)-1)-1) J 4 g
        (by omega) (by decide) hg hsmall)
    · exact hb9
  have hs3' : wordPrefix (columnSum g J) 4 = [1,10,9,2+z] := by simpa only [hb9] using hs3
  exact ⟨e,K,⟨he,hKL,hw,hcols,ho,hp,hs,hno⟩,
    f,H,⟨hf,hHK,hw2,hcols2,ho2,hs,hs2,hno2⟩,
    g,J,⟨hg,hJH,hw3,hcols3,ho3,hs2,hs3',hno3⟩⟩

def OneTenNineGrowingHistory
    (t L z : Nat) (d : Nat → Nat) : Prop :=
  ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K+1 = L ∧ 7 ≤ K ∧
    nextWidth (columnSum e K) K = L ∧
    (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
    DecimalDigits.carry (columnSum e K) K = 1 ∧
    ∃ u v, u < 2 ∧ v < 2 ∧ u ≤ v ∧
      wordPrefix (columnSum e K) 4 = [10,18,9*u,2+z+9*v] ∧
      OverflowTail [10,9,2+z] (segment (columnSum e K) 1 3) 10 1 1

theorem actual_one_ten_nine_growing_history
    (t L z : Nat) (d : Nat → Nat) (hL : 7 ≤ L) (hz : z < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [1,10,9,2+z]) :
    OneTenNineGrowingHistory t L z d := by
  have ht := actual_width_four_positive t L d (by omega) hd
  have hhead := congrArg (fun s : List Nat => s.headD 0) hp
  change columnSum d L 0 = 1 at hhead
  obtain ⟨e,K,he,hwidth,hcols,ho⟩ :=
    actual_head_one_growing_predecessor t L d ht (by omega) hd hhead
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  change DecimalDigits.carry q K = 1 at ho
  have hKL : K+1 = L := by simpa [nextWidth,ho] using hwidth
  have hip := (image_four q K L d (by omega) hcols).trans hp
  obtain ⟨hzero,htail⟩ := growing_four_frame 1 10 9 (2+z)
    (by decide) (by decide) q K ha (by omega) ho hip
  obtain ⟨u,v,hu,hv,huv,hs⟩ := one_ten_nine_growing_source z hz _ htail
  have h1 := congrArg (fun s : List Nat => s.getD 0 0) hs
  have h2 := congrArg (fun s : List Nat => s.getD 1 0) hs
  have h3 := congrArg (fun s : List Nat => s.getD 2 0) hs
  change q 1 = 18 at h1
  change q 2 = 9*u at h2
  change q 3 = 2+z+9*v at h3
  have hsource : wordPrefix q 4 = [10,18,9*u,2+z+9*v] := by
    rw [prefix_four,hzero,h1,h2,h3]
  have hK7 := ten_eighteen_family_width K z u v q (by omega) hz hu hv ha hsource
  exact ⟨e,K,he,hKL,hK7,hwidth,hcols,ho,u,v,hu,hv,huv,hsource,htail⟩

def TenEighteenToFourteenHistory
    (t L z u v : Nat) (d : Nat → Nat) : Prop :=
  u = 1 ∧ v = 1 ∧ 8 ≤ L ∧
  ∃ e K, SameNongrowingFourStep t L d e K
      [10,18,9*u,2+z+9*v] [5,9,4*u,10*u+(2+z+9*v)/2] ∧
    ∃ f H, SameNongrowingFourStep (t-1) K e f H
      [5,9,4*u,10*u+(2+z+9*v)/2] [2,14,11,17]

theorem actual_ten_eighteen_to_fourteen
    (t L z u v : Nat) (d : Nat → Nat) (hL : 7 ≤ L)
    (hz : z < 2) (hu : u < 2) (hv : v < 2) (huv : u ≤ v)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [10,18,9*u,2+z+9*v]) :
    TenEighteenToFourteenHistory t L z u v d := by
  obtain ⟨e,K,he,hKL,hw,hcols,ho,hno⟩ :=
    actual_nongrowing_four_relation t L 10 18 (9*u) (2+z+9*v) d
      (by omega) hd hp (mode_ten_eighteen_four (9*u) (2+z+9*v))
  have hs := ten_eighteen_family_source z u v hz hu hv huv _ hno
  obtain ⟨f,H,hf,hHK,hw2,hcols2,ho2,hno2⟩ :=
    actual_nongrowing_four_relation (t-1) K 5 9 (4*u) (10*u+(2+z+9*v)/2) e
      (by omega) he hs (mode_five_nine_family z u v hz hu hv huv)
  have hc := five_nine_family_nongrowing_cases z u v hz hu hv huv _ hno2
  have hselected : u = 1 ∧ v = 1 ∧ wordPrefix (columnSum f H) 4 = [2,14,11,17] := by
    rcases hc with hnine | hzero | hfourteen
    · have hu01 : u = 0 ∨ u = 1 := by omega
      rcases hu01 with hu0 | hu1
      · have hv01 : v = 0 ∨ v = 1 := by omega
        rcases hv01 with hv0 | hv1
        · have hs0 : wordPrefix (columnSum f H) 4 = [2,9,10,0] := by
            simpa only [hu0,hv0,Nat.mul_zero,Nat.add_zero] using hnine
          exact False.elim (actual_two_nine_ten_zero_impossible ((t-1)-1) H f
            (by omega) hf hs0)
        · have hs1 : wordPrefix (columnSum f H) 4 = [2,9,10,2] := by
            simpa only [hu0,hv1,Nat.mul_zero,Nat.add_zero,Nat.reduceMul] using hnine
          exact False.elim (Actual196FourteenSourceNineReturnSlice.actual_two_nine_ten_two_impossible
            ((t-1)-1) H f (by omega) hf hs1)
      · have hv1 : v = 1 := by omega
        have hs1 : wordPrefix (columnSum f H) 4 = [2,9,12,7] := by
          simpa only [hu1,hv1,Nat.reduceMul,Nat.reduceAdd] using hnine
        exact False.elim (Actual196FourteenSourceNineReturnSlice.actual_two_nine_twelve_seven_impossible
          ((t-1)-1) H f (by omega) hf hs1)
    · obtain ⟨_hu0,D,hs0⟩ := hzero
      exact False.elim (actual_two_fourteen_nine_impossible ((t-1)-1) H D f
        (by omega) hf hs0)
    · exact hfourteen
  have hH8 := two_fourteen_width_eight H (columnSum f H) (by omega)
    (canonical_admissible _ _ _ hf) hselected.2.2
  exact ⟨hselected.1,hselected.2.1,by omega,
    e,K,⟨he,hKL,hw,hcols,ho,hp,hs,hno⟩,
    f,H,⟨hf,hHK,hw2,hcols2,ho2,hs,hselected.2.2,hno2⟩⟩

def TwelveOneSeventeenReturnHistory
    (t L r z : Nat) (d : Nat → Nat) : Prop :=
  ∃ e K, SameNongrowingFourStep t L d e K
      [12,1,17,2+r+9*z] [6,0,18,10+(1+r+9*z)/2] ∧
    ∃ f H, SameNongrowingFourStep (t-1) K e f H
        [6,0,18,10+(1+r+9*z)/2] [3,0,9,5+2*z] ∧
      ∃ g J, SameNongrowingFourStep ((t-1)-1) H f g J
          [3,0,9,5+2*z] [1,10,9,2+z] ∧
        ∃ q Q, Canonical (orbit 196 ((((t-1)-1)-1)-1)) q Q ∧ Q+1 = J ∧ 7 ≤ Q ∧
          nextWidth (columnSum q Q) Q = J ∧
          (∀ i, i < J → nextColumns (columnSum q Q) Q i = columnSum g J i) ∧
          DecimalDigits.carry (columnSum q Q) Q = 1 ∧
          ∃ u v, u < 2 ∧ v < 2 ∧ u ≤ v ∧
            wordPrefix (columnSum q Q) 4 = [10,18,9*u,2+z+9*v] ∧
            OverflowTail [10,9,2+z] (segment (columnSum q Q) 1 3) 10 1 1 ∧
            TenEighteenToFourteenHistory ((((t-1)-1)-1)-1) Q z u v q

theorem actual_twelve_one_seventeen_return_history
    (t L r z : Nat) (d : Nat → Nat) (hL : 7 ≤ L)
    (hr : r < 2) (hz : z < 2) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [12,1,17,2+r+9*z]) :
    TwelveOneSeventeenReturnHistory t L r z d := by
  obtain ⟨e,K,hstep1,f,H,hstep2,g,J,hstep3⟩ :=
    actual_twelve_one_seventeen_to_one_ten t L r z d hL hr hz hd hp
  obtain ⟨he,hKL,hw,hcols,ho,hout,hs,hno⟩ := hstep1
  obtain ⟨hf,hHK,hw2,hcols2,ho2,hout2,hs2,hno2⟩ := hstep2
  obtain ⟨hg,hJH,hw3,hcols3,ho3,hout3,hs3,hno3⟩ := hstep3
  obtain ⟨q,Q,hq,hQJ,hQ7,hw4,hcols4,ho4,u,v,hu,hv,huv,hs4,htail⟩ :=
    actual_one_ten_nine_growing_history (((t-1)-1)-1) J z g (by omega) hz hg hs3
  have hreturn := actual_ten_eighteen_to_fourteen
    ((((t-1)-1)-1)-1) Q z u v q hQ7 hz hu hv huv hq hs4
  exact ⟨e,K,⟨he,hKL,hw,hcols,ho,hout,hs,hno⟩,
    f,H,⟨hf,hHK,hw2,hcols2,ho2,hout2,hs2,hno2⟩,
    g,J,⟨hg,hJH,hw3,hcols3,ho3,hout3,hs3,hno3⟩,
    q,Q,hq,hQJ,hQ7,hw4,hcols4,ho4,u,v,hu,hv,huv,hs4,htail,hreturn⟩

theorem twelve_one_seventeen_return_endpoint
    (t L r z : Nat) (d : Nat → Nat)
    (history : TwelveOneSeventeenReturnHistory t L r z d) :
    ∃ e K, Canonical (orbit 196 (t-6)) e K ∧ K+1 = L ∧ 8 ≤ K ∧
      t-6 < t ∧ K < L ∧ wordPrefix (columnSum e K) 4 = [2,14,11,17] := by
  obtain ⟨e,K,hstep1,f,H,hstep2,g,J,hstep3,
    q,Q,_hq,hQJ,_hQ7,_hw4,_hcols4,_ho4,u,v,_hu,_hv,_huv,_hs4,_htail,hreturn⟩ := history
  obtain ⟨_he,hKL,_hw,_hcols,_ho,_hout,_hs,_hno⟩ := hstep1
  obtain ⟨_hf,hHK,_hw2,_hcols2,_ho2,_hout2,_hs2,_hno2⟩ := hstep2
  obtain ⟨_hg,hJH,_hw3,_hcols3,_ho3,_hout3,_hs3,_hno3⟩ := hstep3
  obtain ⟨_hu1,_hv1,hQ8,a,A,hstep4,b,B,hstep5⟩ := hreturn
  obtain ⟨_ha,hAQ,_hwa,_hcolsa,_hoa,_houta,_hsa,_hnoa⟩ := hstep4
  obtain ⟨hb,hBA,_hwb,_hcolsb,_hob,_houtb,hsb,_hnob⟩ := hstep5
  have htime : (((((t-1)-1)-1)-1)-1)-1 = t-6 := by omega
  have hb' : Canonical (orbit 196 (t-6)) b B := by simpa only [htime] using hb
  have htpos := actual_width_four_positive (t-6) B b (by omega) hb'
  exact ⟨b,B,hb',by omega,by omega,by omega,by omega,hsb⟩

def TwelveEighteenZeroReturnHistory
    (t L r : Nat) (d : Nat → Nat) : Prop :=
  10 ≤ L ∧
  ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
    nextWidth (columnSum e K) K = L ∧
    (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
    EighteenBranchNongrowingPorts (columnSum e K) K r 0 ∧
    ∃ f H, Canonical (orbit 196 ((t-1)-1)) f H ∧ H = K ∧
      nextWidth (columnSum f H) H = K ∧
      (∀ i, i < K → nextColumns (columnSum f H) H i = columnSum e K i) ∧
      SixNineNineNongrowingPorts (columnSum f H) H (1+r) 0 ∧
      wordPrefix (columnSum f H) 4 = [3,4,9,10+r] ∧
      ∃ g J, Canonical (orbit 196 (((t-1)-1)-1)) g J ∧ J+1 = H ∧
        nextWidth (columnSum g J) J = H ∧
        (∀ i, i < H → nextColumns (columnSum g J) J i = columnSum f H i) ∧
        ∃ a b z n, ThreeFourNineGrowingPorts (columnSum g J) J r 0 a b z n ∧
          a = 0 ∧ b = 1 ∧ 7 ≤ J ∧ (J = 7 → r = z) ∧
          TwelveOneSeventeenReturnHistory (((t-1)-1)-1) J r z g

theorem refine_twelve_eighteen_zero_return
    (t L r : Nat) (d : Nat → Nat) (hr : r < 2)
    (history : TwelveEighteenZeroBitHistory t L r d) :
    TwelveEighteenZeroReturnHistory t L r d := by
  obtain ⟨_hL,e,K,he,hKL,hw,hcols,hports,f,H,hf,hHK,hw2,hcols2,hfports,hs,
    g,J,hg,hJH,hw3,hcols3,a,b,z,n,hgports,ha0,hb1,hJ7,hmid⟩ := history
  have hgportsKeep := hgports
  obtain ⟨_ha,_hb,hz,_hn,_hotop,_hl1,_hl2,_hl3,_hl4,_hu1,_hu2,_hu3,_hu4,hprefix⟩ := hgports
  have hsource : wordPrefix (columnSum g J) 4 = [12,1,17,2+r+9*z] := by
    simpa only [ha0,hb1,Nat.mul_zero,Nat.add_zero,Nat.reduceMul,Nat.reduceAdd] using hprefix
  have hreturn := actual_twelve_one_seventeen_return_history
    (((t-1)-1)-1) J r z g hJ7 hr hz hg hsource
  have hL10 : 10 ≤ L := by
    obtain ⟨x,X,_hx,hXJ,hX8,_ht,_hXL,_hxp⟩ :=
      twelve_one_seventeen_return_endpoint (((t-1)-1)-1) J r z g hreturn
    omega
  exact ⟨hL10,e,K,he,hKL,hw,hcols,hports,f,H,hf,hHK,hw2,hcols2,hfports,hs,
    g,J,hg,hJH,hw3,hcols3,a,b,z,n,hgportsKeep,ha0,hb1,hJ7,hmid,hreturn⟩

theorem twelve_eighteen_zero_return_preserves_bit_history
    (t L r : Nat) (d : Nat → Nat)
    (history : TwelveEighteenZeroReturnHistory t L r d) :
    TwelveEighteenZeroBitHistory t L r d := by
  obtain ⟨hL,e,K,he,hKL,hw,hcols,hports,f,H,hf,hHK,hw2,hcols2,hfports,hs,
    g,J,hg,hJH,hw3,hcols3,a,b,z,n,hgports,ha0,hb1,hJ7,hmid,_hreturn⟩ := history
  exact ⟨by omega,e,K,he,hKL,hw,hcols,hports,f,H,hf,hHK,hw2,hcols2,hfports,hs,
    g,J,hg,hJH,hw3,hcols3,a,b,z,n,hgports,ha0,hb1,hJ7,hmid⟩

theorem twelve_eighteen_zero_return_endpoint
    (t L r : Nat) (d : Nat → Nat)
    (history : TwelveEighteenZeroReturnHistory t L r d) :
    ∃ e K, Canonical (orbit 196 (t-9)) e K ∧ K+2 = L ∧ 8 ≤ K ∧
      t-9 < t ∧ K < L ∧ wordPrefix (columnSum e K) 4 = [2,14,11,17] := by
  obtain ⟨_hL,e,K,_he,hKL,_hw,_hcols,_hports,f,H,_hf,hHK,_hw2,_hcols2,_hfports,_hs,
    g,J,_hg,hJH,_hw3,_hcols3,a,b,z,n,_hgports,_ha0,_hb1,_hJ7,_hmid,hreturn⟩ := history
  obtain ⟨x,X,hx,hXJ,hX8,ht,hXL,hxp⟩ :=
    twelve_one_seventeen_return_endpoint (((t-1)-1)-1) J r z g hreturn
  have htime : (((t-1)-1)-1)-6 = t-9 := by omega
  have hx' : Canonical (orbit 196 (t-9)) x X := by simpa only [htime] using hx
  exact ⟨x,X,hx',by omega,hX8,by omega,by omega,hxp⟩

theorem actual_twelve_eighteen_zero_return_history
    (t L r : Nat) (d : Nat → Nat) (hL : 5 ≤ L) (hr : r < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [12,18,18,2+2*r]) :
    TwelveEighteenZeroReturnHistory t L r d := by
  exact refine_twelve_eighteen_zero_return t L r d hr
    (actual_twelve_eighteen_zero_bit_history t L r d hL hr hd hp)

theorem actual_twelve_eighteen_zero_earlier_fourteen
    (t L r : Nat) (d : Nat → Nat) (hL : 5 ≤ L) (hr : r < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [12,18,18,2+2*r]) :
    ∃ e K, Canonical (orbit 196 (t-9)) e K ∧ K+2 = L ∧ 8 ≤ K ∧
      t-9 < t ∧ K < L ∧ wordPrefix (columnSum e K) 4 = [2,14,11,17] := by
  exact twelve_eighteen_zero_return_endpoint t L r d
    (actual_twelve_eighteen_zero_return_history t L r d hL hr hd hp)

#print axioms actual_twelve_one_seventeen_to_one_ten
#print axioms actual_one_ten_nine_growing_history
#print axioms actual_ten_eighteen_to_fourteen
#print axioms actual_twelve_one_seventeen_return_history
#print axioms twelve_one_seventeen_return_endpoint
#print axioms refine_twelve_eighteen_zero_return
#print axioms twelve_eighteen_zero_return_preserves_bit_history
#print axioms twelve_eighteen_zero_return_endpoint
#print axioms actual_twelve_eighteen_zero_return_history
#print axioms actual_twelve_eighteen_zero_earlier_fourteen

end Actual196FourteenSourceEighteenZeroReturn
