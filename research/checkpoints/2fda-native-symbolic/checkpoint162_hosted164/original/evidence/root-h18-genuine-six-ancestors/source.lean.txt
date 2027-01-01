import P196.Actual196HighFourthEighteenGenuineNineBranch

namespace Actual196HighFourthEighteenGenuineSixAncestors

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open SevenColumn (OverflowTail NoOverflow)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196HighFourthEighteenGenuineNineBranch

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "sixAncestorsNinePrior%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196HighFourthEighteenGenuineNineBranch
    (`Actual196HighFourthEighteenGenuineNineBranch ++ n.getId)))

private theorem actual_three_one_thirteen_six_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[3,1,13,6]) : False := by
  obtain ⟨e,K,he,hKL,_hw,_hmap,_ho,hno⟩ :=
    actual_nongrowing_four_relation t L 3 1 13 6 d hL hd hp (by
      intro q K ha hK hip
      exact (kOneReturnAccepted% forward_small_second_nongrowing)
        3 1 [13,6] (by decide) (by decide) (by decide)
        q K ha (by change 4≤K; exact hK) hip)
  subst K
  obtain ⟨A,a,s1,hs0,hA,ha,hy0,he0,tail0⟩ := nongrowing_uncons hno
  have h0 : A=1 ∧ a=1 ∧ SevenColumn.carry A 0=0 := by
    simpa using nongrowing_inverse_unique 3 A 0 0 a
      (by decide) (by decide) (by decide) hA (by decide) ha hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,b,s2,hs1,hB,hb,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 : B=10 ∧ b=1 ∧ SevenColumn.carry B 0=1 := by
    simpa using nongrowing_inverse_unique 1 B 0 1 b
      (by decide) (by decide) (by decide) hB (by decide) hb hy1 he1
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨C,c,s3,hs2,hC,hc,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have h2 : C=16 ∧ c=0 ∧ SevenColumn.carry C 1=1 := by
    simpa using nongrowing_inverse_unique 13 C 1 1 c
      (by decide) (by decide) (by decide) hC (by decide) hc hy2 he2
  rw [h2.2.2,h2.2.1] at tail2
  obtain ⟨D,z,s4,hs3,hD,hz,hy3,he3,tail3⟩ := nongrowing_uncons tail2
  have h3 : D=2 := by
    have hi := nongrowing_inverse_unique 6 D 1 0 z
      (by decide) (by decide) (by decide) hD (by decide) hz hy3 he3
    omega
  have hnil : s4=[] := by cases tail3 <;> rfl
  have hep : wordPrefix (columnSum e L) 4=[1,10,16,2] := by
    rw [hs0,hs1,hs2,hs3,hnil,h0.1,h1.1,h2.1,h3]
  exact actual_one_ten_sixteen_small_fourth_impossible
    (t-1) L 2 e hL (by decide) he hep

private theorem actual_six_three_six_fourteen_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[6,3,6,14]) : False := by
  obtain ⟨e,K,he,hKL,_hw,_hmap,_ho,hno⟩ :=
    actual_nongrowing_four_relation t L 6 3 6 14 d hL hd hp (by
      intro q K ha hK hip
      exact (kOneReturnAccepted% forward_small_second_nongrowing)
        6 3 [6,14] (by decide) (by decide) (by decide)
        q K ha (by change 4≤K; exact hK) hip)
  subst K
  obtain ⟨A,a,s1,hs0,hA,ha,hy0,he0,tail0⟩ := nongrowing_uncons hno
  have h0 : A=3 ∧ a=0 ∧ SevenColumn.carry A 0=0 := by
    simpa using nongrowing_inverse_unique 6 A 0 0 a
      (by decide) (by decide) (by decide) hA (by decide) ha hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,b,s2,hs1,hB,hb,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 : B=1 ∧ b=1 ∧ SevenColumn.carry B 0=0 := by
    simpa using nongrowing_inverse_unique 3 B 0 0 b
      (by decide) (by decide) (by decide) hB (by decide) hb hy1 he1
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨C,c,s3,hs2,hC,hc,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have h2 : C=13 ∧ c=0 ∧ SevenColumn.carry C 0=1 := by
    simpa using nongrowing_inverse_unique 6 C 0 1 c
      (by decide) (by decide) (by decide) hC (by decide) hc hy2 he2
  rw [h2.2.2,h2.2.1] at tail2
  obtain ⟨D,z,s4,hs3,hD,hz,hy3,he3,tail3⟩ := nongrowing_uncons tail2
  have h3 : D=6 := by
    have hi := nongrowing_inverse_unique 14 D 1 0 z
      (by decide) (by decide) (by decide) hD (by decide) hz hy3 he3
    omega
  have hnil : s4=[] := by cases tail3 <;> rfl
  have hep : wordPrefix (columnSum e L) 4=[3,1,13,6] := by
    rw [hs0,hs1,hs2,hs3,hnil,h0.1,h1.1,h2.1,h3]
  exact actual_three_one_thirteen_six_impossible (t-1) L e hL he hep

private theorem zero_allowed_inverse
    (V A p z : Nat) (hV : V≤17) (hne : V≠9)
    (hA : A<19) (hp : p<2) (hz : z<2)
    (hy : SevenColumn.carry A z=p)
    (he : V=SevenColumn.lowDigit A 0+SevenColumn.lowDigit A z) :
    A=10*p+V/2 ∧ z=V%2 ∧ SevenColumn.carry A 0=p := by
  by_cases hV0 : V=0
  · rcases hV0 with rfl
    by_cases hp0 : p=0
    · rcases hp0 with rfl
      simpa using (kOneReturnAccepted% nongrowing_zero_zero) A z hy he
    · have hp1 : p=1 := by omega
      rcases hp1 with rfl
      simpa using (kOneReturnAccepted% nongrowing_zero_reverse_one)
        A z hA hz hy he
  · simpa using nongrowing_inverse_unique V A 0 p z
      (by omega) hV hne hA (by decide) hz hy he

private theorem actual_twelve_six_thirteen_nine_six_source
    (t L p r v : Nat) (e : Nat → Nat) (hL : 6≤L)
    (hp : p<2) (hr : r<2) (hv : v<2)
    (he : Canonical (orbit 196 t) e L)
    (h : NoOverflow [12,6,13,9,10+2*p,1+3*p+2*r+9*v]
      (wordPrefix (columnSum e L) 6) 0 0) :
    ∃ F n, F≤7 ∧ n<2 ∧ 2*F+n=3*p+2*r+9*v ∧
      wordPrefix (columnSum e L) 6=[6,3,6,9,15+p,F] := by
  obtain ⟨A,a,s1,hs0,hA,ha,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A=6 ∧ a=0 ∧ SevenColumn.carry A 0=0 := by
    simpa using nongrowing_inverse_unique 12 A 0 0 a
      (by decide) (by decide) (by decide) hA (by decide) ha hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,b,s2,hs1,hB,hb,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 : B=3 ∧ b=0 ∧ SevenColumn.carry B 0=0 := by
    simpa using nongrowing_inverse_unique 6 B 0 0 b
      (by decide) (by decide) (by decide) hB (by decide) hb hy1 he1
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨C,c,s3,hs2,hC,hc,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have h2 : C=6 ∧ c=1 ∧ SevenColumn.carry C 0=0 := by
    simpa using nongrowing_inverse_unique 13 C 0 0 c
      (by decide) (by decide) (by decide) hC (by decide) hc hy2 he2
  rw [h2.2.2,h2.2.1] at tail2
  obtain ⟨D,z,s4,hs3,hD,hz,hy3,he3,tail3⟩ := nongrowing_uncons tail2
  have hep4 : wordPrefix (columnSum e L) 4=[6,3,6,D] := by
    have hs := hs0
    rw [hs1,hs2,hs3,h0.1,h1.1,h2.1] at hs
    exact congrArg (fun xs : List Nat => xs.take 4) hs
  rcases (upperThirdPrior% nongrowing_nine_zero_one) D z hD hz hy3 he3
      with hD9 | hD14
  · rw [hD9.2.2,hD9.2.1] at tail3
    obtain ⟨E,w,s5,hs4,hE,hw,hy4,he4,tail4⟩ := nongrowing_uncons tail3
    have h4 : E=15+p ∧ w=0 ∧ SevenColumn.carry E 0=1 := by
      obtain ⟨hval,hres,hcarry⟩ := nongrowing_inverse_unique
        (10+2*p) E 0 1 w (by omega) (by omega) (by omega)
        hE (by decide) hw hy4 he4
      exact ⟨by omega,by omega,hcarry⟩
    rw [h4.2.2,h4.2.1] at tail4
    obtain ⟨F,n,s6,hs5,hF,hn,hy5,he5,tail5⟩ := nongrowing_uncons tail4
    obtain ⟨hval,hres,_hcarry⟩ := nongrowing_inverse_unique
      (1+3*p+2*r+9*v) F 1 0 n (by omega) (by omega) (by omega)
      hF (by decide) hn hy5 he5
    have hpar : 2*F+n=3*p+2*r+9*v := by omega
    have hF7 : F≤7 := by omega
    have hnil : s6=[] := by cases tail5 <;> rfl
    refine ⟨F,n,hF7,hn,hpar,?_⟩
    rw [hs0,hs1,hs2,hs3,hs4,hs5,hnil,h0.1,h1.1,h2.1,hD9.1,h4.1]
  · rw [hD14.1] at hep4
    exact False.elim (actual_six_three_six_fourteen_impossible
      t L e (by omega) he hep4)

private theorem actual_six_three_six_nine_six_source
    (t L p F : Nat) (f : Nat → Nat) (hL : 6≤L)
    (hp : p<2) (hF : F≤7)
    (hf : Canonical (orbit 196 t) f L)
    (h : NoOverflow [6,3,6,9,15+p,F] (wordPrefix (columnSum f L) 6) 0 0) :
    wordPrefix (columnSum f L) 6=[3,1,13,9,7,10*p+F/2] := by
  obtain ⟨A,a,s1,hs0,hA,ha,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A=3 ∧ a=0 ∧ SevenColumn.carry A 0=0 := by
    simpa using nongrowing_inverse_unique 6 A 0 0 a
      (by decide) (by decide) (by decide) hA (by decide) ha hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,b,s2,hs1,hB,hb,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 : B=1 ∧ b=1 ∧ SevenColumn.carry B 0=0 := by
    simpa using nongrowing_inverse_unique 3 B 0 0 b
      (by decide) (by decide) (by decide) hB (by decide) hb hy1 he1
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨C,c,s3,hs2,hC,hc,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have h2 : C=13 ∧ c=0 ∧ SevenColumn.carry C 0=1 := by
    simpa using nongrowing_inverse_unique 6 C 0 1 c
      (by decide) (by decide) (by decide) hC (by decide) hc hy2 he2
  rw [h2.2.2,h2.2.1] at tail2
  obtain ⟨D,z,s4,hs3,_hD,hz,hy3,he3,tail3⟩ := nongrowing_uncons tail2
  have hfp4 : wordPrefix (columnSum f L) 4=[3,1,13,D] := by
    have hs := hs0
    rw [hs1,hs2,hs3,h0.1,h1.1,h2.1] at hs
    exact congrArg (fun xs : List Nat => xs.take 4) hs
  obtain ⟨hz0,hDcases⟩ := (genuineEarlierNine% nongrowing_nine_lower_one)
    D z hz hy3 he3
  rw [hz0] at tail3
  rcases hDcases with ⟨hD4,_hDlow⟩ | ⟨hD9,hDlow⟩
  · rw [hD4] at hfp4
    exact False.elim ((sixAncestorsNinePrior% actual_three_one_thirteen_four_impossible)
      t L f (by omega) hf hfp4)
  · rw [hDlow] at tail3
    obtain ⟨E,w,s5,hs4,hE,hw,hy4,he4,tail4⟩ := nongrowing_uncons tail3
    have h4 : E=7 ∧ w=p ∧ SevenColumn.carry E 1=0 := by
      obtain ⟨hval,hres,hcarry⟩ := nongrowing_inverse_unique
        (15+p) E 1 0 w (by omega) (by omega) (by omega)
        hE (by decide) hw hy4 he4
      exact ⟨by omega,by omega,hcarry⟩
    rw [h4.2.2,h4.2.1] at tail4
    obtain ⟨X,n,s6,hs5,hX,hn,hy5,he5,tail5⟩ := nongrowing_uncons tail4
    have h5 := zero_allowed_inverse F X p n (by omega) (by omega) hX hp hn hy5 he5
    have hnil : s6=[] := by cases tail5 <;> rfl
    rw [hs0,hs1,hs2,hs3,hs4,hs5,hnil,h0.1,h1.1,h2.1,hD9,h4.1,h5.1]

private theorem actual_three_one_thirteen_nine_six_source
    (t L p r v F n : Nat) (g : Nat → Nat) (hL : 6≤L)
    (hp : p<2) (hr : r<2) (hv : v<2) (_hF : F≤7) (hn : n<2)
    (hpar : 2*F+n=3*p+2*r+9*v)
    (hg : Canonical (orbit 196 t) g L)
    (h : NoOverflow [3,1,13,9,7,10*p+F/2] (wordPrefix (columnSum g L) 6) 0 0) :
    wordPrefix (columnSum g L) 6=[1,10,16,9,3,5*p+v] := by
  obtain ⟨A,a,s1,hs0,hA,ha,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A=1 ∧ a=1 ∧ SevenColumn.carry A 0=0 := by
    simpa using nongrowing_inverse_unique 3 A 0 0 a
      (by decide) (by decide) (by decide) hA (by decide) ha hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,b,s2,hs1,hB,hb,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 : B=10 ∧ b=1 ∧ SevenColumn.carry B 0=1 := by
    simpa using nongrowing_inverse_unique 1 B 0 1 b
      (by decide) (by decide) (by decide) hB (by decide) hb hy1 he1
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨C,c,s3,hs2,hC,hc,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have h2 : C=16 ∧ c=0 ∧ SevenColumn.carry C 1=1 := by
    simpa using nongrowing_inverse_unique 13 C 1 1 c
      (by decide) (by decide) (by decide) hC (by decide) hc hy2 he2
  rw [h2.2.2,h2.2.1] at tail2
  obtain ⟨D,z,s4,hs3,_hD,hz,hy3,he3,tail3⟩ := nongrowing_uncons tail2
  have hgp4 : wordPrefix (columnSum g L) 4=[1,10,16,D] := by
    have hs := hs0
    rw [hs1,hs2,hs3,h0.1,h1.1,h2.1] at hs
    exact congrArg (fun xs : List Nat => xs.take 4) hs
  obtain ⟨hz0,hDcases⟩ := (genuineEarlierNine% nongrowing_nine_lower_one)
    D z hz hy3 he3
  rw [hz0] at tail3
  rcases hDcases with ⟨hD4,_hDlow⟩ | ⟨hD9,hDlow⟩
  · rw [hD4] at hgp4
    exact False.elim (actual_one_ten_sixteen_small_fourth_impossible
      t L 4 g (by omega) (by decide) hg hgp4)
  · rw [hDlow] at tail3
    obtain ⟨E,w,s5,hs4,hE,hw,hy4,he4,tail4⟩ := nongrowing_uncons tail3
    have h4 : E=3 ∧ w=0 ∧ SevenColumn.carry E 1=0 := by
      simpa using nongrowing_inverse_unique 7 E 1 0 w
        (by decide) (by decide) (by decide) hE (by decide) hw hy4 he4
    rw [h4.2.2,h4.2.1] at tail4
    obtain ⟨Y,m,s6,hs5,hY,hm,hy5,he5,tail5⟩ := nongrowing_uncons tail4
    have hnotnine : 10*p+F/2≠9 := by
      intro hbad
      have hpcases : p=0 ∨ p=1 := by omega
      rcases hpcases with hpzero | hpone
      · omega
      · omega
    have h5 := zero_allowed_inverse (10*p+F/2) Y 0 m
      (by omega) hnotnine hY (by decide) hm hy5 he5
    have hFdiv : F/4=v := by omega
    have hYval : Y=5*p+v := by omega
    have hnil : s6=[] := by cases tail5 <;> rfl
    rw [hs0,hs1,hs2,hs3,hs4,hs5,hnil,h0.1,h1.1,h2.1,hD9,h4.1,hYval]

theorem actual_twelve_six_thirteen_nine_three_predecessors
    (t L p r v : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hpbit : p<2) (hrbit : r<2) (hvbit : v<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[12,6,13,9,10+2*p,1+3*p+2*r+9*v]) :
    3≤t ∧ ∃ (e f g : Nat → Nat) (F n : Nat),
      Canonical (orbit 196 (t-1)) e L ∧
      Canonical (orbit 196 ((t-1)-1)) f L ∧
      Canonical (orbit 196 (((t-1)-1)-1)) g L ∧
      nextWidth (columnSum e L) L=L ∧
      (∀ j, j<L → nextColumns (columnSum e L) L j=columnSum d L j) ∧
      DecimalDigits.carry (columnSum e L) L=0 ∧
      nextWidth (columnSum f L) L=L ∧
      (∀ j, j<L → nextColumns (columnSum f L) L j=columnSum e L j) ∧
      DecimalDigits.carry (columnSum f L) L=0 ∧
      nextWidth (columnSum g L) L=L ∧
      (∀ j, j<L → nextColumns (columnSum g L) L j=columnSum f L j) ∧
      DecimalDigits.carry (columnSum g L) L=0 ∧
      F≤7 ∧ n<2 ∧ 2*F+n=3*p+2*r+9*v ∧
      wordPrefix (columnSum e L) 6=[6,3,6,9,15+p,F] ∧
      wordPrefix (columnSum f L) 6=[3,1,13,9,7,10*p+F/2] ∧
      wordPrefix (columnSum g L) 6=[1,10,16,9,3,5*p+v] := by
  have hp4 : wordPrefix (columnSum d L) 4=[12,6,13,9] :=
    congrArg (fun xs : List Nat => xs.take 4) hp
  obtain ⟨e,K,he,hKL,hwe,hme,hne,_hno4⟩ :=
    actual_nongrowing_four_relation t L 12 6 13 9 d (by omega) hd hp4 (by
      intro q J ha _hJ hip
      have hh : nextColumns q J 0=12 :=
        congrArg (fun xs : List Nat => xs.headD 0) hip
      exact forward_head_gt_ten_nongrowing q J ha (by omega))
  subst K
  have hae := canonical_admissible _ _ _ he
  have hie := ((upperThirdPrior% image_six) (columnSum e L) L L d hL hme).trans hp
  have hnoe := nongrowing_prefix (columnSum e L) L 6
    [12,6,13,9,10+2*p,1+3*p+2*r+9*v] hae hL hne hie
  obtain ⟨F,n,hF,hn,hpar,hep⟩ :=
    actual_twelve_six_thirteen_nine_six_source
      (t-1) L p r v e hL hpbit hrbit hvbit he hnoe
  have hep4 : wordPrefix (columnSum e L) 4=[6,3,6,9] :=
    congrArg (fun xs : List Nat => xs.take 4) hep
  obtain ⟨f,J,hf,hJL,hwf,hmf,hnf,_hnof4⟩ :=
    actual_nongrowing_four_relation (t-1) L 6 3 6 9 e (by omega) he hep4 (by
      intro q J ha hJ hip
      exact (kOneReturnAccepted% forward_small_second_nongrowing)
        6 3 [6,9] (by decide) (by decide) (by decide)
        q J ha (by change 4≤J; exact hJ) hip)
  subst J
  have haf := canonical_admissible _ _ _ hf
  have hif := ((upperThirdPrior% image_six) (columnSum f L) L L e hL hmf).trans hep
  have hnof := nongrowing_prefix (columnSum f L) L 6
    [6,3,6,9,15+p,F] haf hL hnf hif
  have hfp := actual_six_three_six_nine_six_source
    ((t-1)-1) L p F f hL hpbit hF hf hnof
  have hfp4 : wordPrefix (columnSum f L) 4=[3,1,13,9] :=
    congrArg (fun xs : List Nat => xs.take 4) hfp
  obtain ⟨g,J,hg,hJL,hwg,hmg,hng,_hnog4⟩ :=
    actual_nongrowing_four_relation ((t-1)-1) L 3 1 13 9 f (by omega) hf hfp4 (by
      intro q J ha hJ hip
      exact (kOneReturnAccepted% forward_small_second_nongrowing)
        3 1 [13,9] (by decide) (by decide) (by decide)
        q J ha (by change 4≤J; exact hJ) hip)
  subst J
  have hag := canonical_admissible _ _ _ hg
  have hig := ((upperThirdPrior% image_six) (columnSum g L) L L f hL hmg).trans hfp
  have hnog := nongrowing_prefix (columnSum g L) L 6
    [3,1,13,9,7,10*p+F/2] hag hL hng hig
  have hgp := actual_three_one_thirteen_nine_six_source
    (((t-1)-1)-1) L p r v F n g hL hpbit hrbit hvbit hF hn hpar hg hnog
  have ht := actual_width_four_positive t L d (by omega) hd
  have hte := actual_width_four_positive (t-1) L e (by omega) he
  have htf := actual_width_four_positive ((t-1)-1) L f (by omega) hf
  exact ⟨by omega,e,f,g,F,n,he,hf,hg,hwe,hme,hne,hwf,hmf,hnf,hwg,hmg,hng,
    hF,hn,hpar,hep,hfp,hgp⟩

theorem actual_fourteen_eighteen_genuine_six_predecessors
    (t L p r : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hpbit : p<2) (hrbit : r<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[14,18,0,18,4+9*p,8+9*r]) :
    6≤t ∧ ∃ (e f q : Nat → Nat) (K v : Nat),
      Canonical (orbit 196 (t-1)) e L ∧
      Canonical (orbit 196 ((t-1)-1)) f L ∧
      Canonical (orbit 196 (((t-1)-1)-1)) q K ∧
      nextWidth (columnSum e L) L=L ∧
      (∀ j, j<L → nextColumns (columnSum e L) L j=columnSum d L j) ∧
      DecimalDigits.carry (columnSum e L) L=0 ∧
      nextWidth (columnSum f L) L=L ∧
      (∀ j, j<L → nextColumns (columnSum f L) L j=columnSum e L j) ∧
      DecimalDigits.carry (columnSum f L) L=0 ∧
      K+1=L ∧ nextWidth (columnSum q K) K=L ∧
      (∀ j, j<L → nextColumns (columnSum q K) K j=columnSum f L j) ∧
      DecimalDigits.carry (columnSum q K) K=1 ∧
      wordPrefix (columnSum e L) 6=[7,9,0,9,2+4*p,4+10*p+4*r] ∧
      wordPrefix (columnSum f L) 6=[3,9,10,4,1+2*p,2+5*p+2*r] ∧
      6≤K ∧ v<2 ∧ wordPrefix (columnSum q K) 6=
        [12,6,13,9,10+2*p,1+3*p+2*r+9*v] ∧
      ∃ (w x y : Nat → Nat) (F n : Nat),
        Canonical (orbit 196 ((((t-1)-1)-1)-1)) w K ∧
        Canonical (orbit 196 (((((t-1)-1)-1)-1)-1)) x K ∧
        Canonical (orbit 196 ((((((t-1)-1)-1)-1)-1)-1)) y K ∧
        nextWidth (columnSum w K) K=K ∧
        (∀ j, j<K → nextColumns (columnSum w K) K j=columnSum q K j) ∧
        DecimalDigits.carry (columnSum w K) K=0 ∧
        nextWidth (columnSum x K) K=K ∧
        (∀ j, j<K → nextColumns (columnSum x K) K j=columnSum w K j) ∧
        DecimalDigits.carry (columnSum x K) K=0 ∧
        nextWidth (columnSum y K) K=K ∧
        (∀ j, j<K → nextColumns (columnSum y K) K j=columnSum x K j) ∧
        DecimalDigits.carry (columnSum y K) K=0 ∧
        F≤7 ∧ n<2 ∧ 2*F+n=3*p+2*r+9*v ∧
        wordPrefix (columnSum w K) 6=[6,3,6,9,15+p,F] ∧
        wordPrefix (columnSum x K) 6=[3,1,13,9,7,10*p+F/2] ∧
        wordPrefix (columnSum y K) 6=[1,10,16,9,3,5*p+v] := by
  obtain ⟨ht,e,f,q,K,v,he,hf,hq,hwe,hme,hne,hwf,hmf,hnf,hKL,hwq,hmq,hg,
      hep,hfp,hK6,hv,hqp⟩ :=
    actual_fourteen_eighteen_genuine_nine_predecessor
      t L p r d hL hpbit hrbit hd hp
  obtain ⟨hu,w,x,y,F,n,hw,hx,hy,hww,hmw,hnw,hwx,hmx,hnx,hwy,hmy,hny,
      hF,hn,hpar,hwp,hxp,hyp⟩ :=
    actual_twelve_six_thirteen_nine_three_predecessors
      (((t-1)-1)-1) K p r v q hK6 hpbit hrbit hv hq hqp
  exact ⟨by omega,e,f,q,K,v,he,hf,hq,hwe,hme,hne,hwf,hmf,hnf,hKL,hwq,hmq,hg,
    hep,hfp,hK6,hv,hqp,w,x,y,F,n,hw,hx,hy,hww,hmw,hnw,hwx,hmx,hnx,hwy,hmy,hny,
    hF,hn,hpar,hwp,hxp,hyp⟩

end Actual196HighFourthEighteenGenuineSixAncestors

#print axioms Actual196HighFourthEighteenGenuineSixAncestors.actual_twelve_six_thirteen_nine_three_predecessors
#print axioms Actual196HighFourthEighteenGenuineSixAncestors.actual_fourteen_eighteen_genuine_six_predecessors
