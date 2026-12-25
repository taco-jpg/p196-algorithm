import P196.Direct196Nongrowth.ElevenHighFifthCoupling
import P196.Direct196Nongrowth.ElevenLowFifthCoupling

/-!
The surviving current-fifth-five branch has a constrained sixth coordinate.
All scalar deductions use exact folded carry/emission identities and bounds;
no inverse, orbit, or additional prefix census is introduced.
The actual endpoint keeps the supplied canonical rows and exhibits the same
older h/g/j witnesses. No public age or future-palindrome premise is added.
The HighFifth dependency remains pending until its genuine original acceptance.
-/
namespace P196.Direct196Nongrowth.ElevenFiveSixthRefinement
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction SevenColumnProjection SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem next_agrees
    (n : Nat) (e d : Nat → Nat) (W L : Nat)
    (he : Canonical n e W) (hd : Canonical (step n) d L) :
    nextWidth (columnSum e W) W = L ∧
      ∀ i, i < L → nextColumns (columnSum e W) W i = columnSum d L i := by
  let q := columnSum e W
  obtain ⟨f,hf,hrep⟩ := representation_next n e q W he (fun _ _ => rfl)
  obtain ⟨hw,hcols⟩ := DecimalPrefixObstruction.canonical_columns_agree
    (step n) f d (nextWidth q W) L hf hd
  refine ⟨hw,?_⟩
  intro i hi
  exact (hrep i (by omega)).symm.trans (hcols i (by omega))

private theorem five_coordinates (q : Nat → Nat) (a b c d e : Nat)
    (h : wordPrefix q 5 = [a,b,c,d,e]) :
    q 0 = a ∧ q 1 = b ∧ q 2 = c ∧ q 3 = d ∧ q 4 = e := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · have hx := congrArg (fun w : List Nat => w.getD 0 0) h
    change q 0 = a at hx
    exact hx
  · have hx := congrArg (fun w : List Nat => w.getD 1 0) h
    change q 1 = b at hx
    exact hx
  · have hx := congrArg (fun w : List Nat => w.getD 2 0) h
    change q 2 = c at hx
    exact hx
  · have hx := congrArg (fun w : List Nat => w.getD 3 0) h
    change q 3 = d at hx
    exact hx
  · have hx := congrArg (fun w : List Nat => w.getD 4 0) h
    change q 4 = e at hx
    exact hx

private theorem four_nongrowth_scalar
    (x y z w v bg bj bc bb : Nat)
    (hx : x ≤ 18) (hbg : bg ≤ 1) (hbj : bj ≤ 1)
    (hbc : bc ≤ 1) (hbb : bb ≤ 1)
    (cg : (x+bg)/10 = 1) (cj : (y+bj)/10 = 0)
    (cc : (z+bc)/10 = 0) (cb : (w+bb)/10 = 1)
    (ex : y = (x+1)%10 + (x+bg)%10)
    (ey : z = y%10 + (y+bj)%10)
    (ez : w = z%10 + (z+bc)%10)
    (ew : v = (w+1)%10 + (w+bb)%10) :
    (x = 10 ∨ x = 11) ∧ (y = 2 ∨ y = 3 ∨ y = 4) ∧
    4 ≤ z ∧ z ≤ 9 ∧ (x = 10 → v ≤ 4) := by
  have hxb : 10 ≤ x+bg ∧ x+bg ≤ 19 := by omega
  have hyb : y+bj ≤ 9 := by omega
  have hzb : z+bc ≤ 9 := by omega
  have hwb : 10 ≤ w+bb ∧ w+bb ≤ 19 := by omega
  have hx9 : 9 ≤ x := by omega
  have exLin : y+20 = 2*x+1+bg := by omega
  have eyLin : z = 2*y+bj := by omega
  have ezLin : w = 2*z+bc := by omega
  have hw9 : 9 ≤ w := by omega
  have hz4 : 4 ≤ z := by omega
  have hy2 : 2 ≤ y := by omega
  have hy4 : y ≤ 4 := by omega
  have hxSet : x = 10 ∨ x = 11 := by omega
  have hySet : y = 2 ∨ y = 3 ∨ y = 4 := by omega
  refine ⟨hxSet,hySet,hz4,by omega,?_⟩
  intro hx10
  have hyEq : y = 2 := by omega
  have hz5 : z ≤ 5 := by omega
  have hw11 : w ≤ 11 := by omega
  have ewLin : v+20 = 2*w+1+bb := by omega
  omega

private theorem three_growth_scalar
    (v a e u bf ba be : Nat)
    (hv : v ≤ 18) (hbf : bf ≤ 1) (hba : ba ≤ 1) (hbe : be ≤ 1)
    (efa : a = (v+1)%10 + 6 + (v+bf)/10)
    (eae : e = (a+1)%10 + 2 + (a+ba)/10)
    (eeu : u = e%10 + 3 + (e+be)/10) :
    4 ≤ u ∧ u ≤ 13 ∧ (v ≤ 4 → u ≤ 8) := by
  have hvb : (v+bf)/10 ≤ 1 := by omega
  have haRange : 6 ≤ a ∧ a ≤ 16 := by omega
  have heRange : 2 ≤ e ∧ e ≤ 11 := by
    by_cases hsmall : a ≤ 8
    · have haBit : (a+ba)/10 = 0 := by omega
      have haMod : (a+1)%10 = a+1 := by omega
      rw [haBit,haMod] at eae
      omega
    · have ha9 : 9 ≤ a := by omega
      have haBit : (a+ba)/10 ≤ 1 := by omega
      have eLin : e+7 = a+(a+ba)/10 := by omega
      omega
  have huRange : 4 ≤ u ∧ u ≤ 13 := by
    by_cases hsmall : e ≤ 8
    · have heBit : (e+be)/10 = 0 := by omega
      have heMod : e%10 = e := by omega
      rw [heBit,heMod] at eeu
      omega
    · by_cases he9 : e = 9
      · have heBit : (e+be)/10 ≤ 1 := by omega
        rw [he9] at eeu
        omega
      · have he10 : 10 ≤ e := by omega
        have heBit : (e+be)/10 = 1 := by omega
        have uLin : u+6 = e := by omega
        omega
  refine ⟨huRange.1,huRange.2,?_⟩
  intro hv4
  have haSmall : a = v+7 := by omega
  have haRangeSmall : 7 ≤ a ∧ a ≤ 11 := by omega
  by_cases hsmall : a ≤ 8
  · have heSmall : 10 ≤ e ∧ e ≤ 11 := by omega
    omega
  · have ha9 : 9 ≤ a := by omega
    have heSmall : 2 ≤ e ∧ e ≤ 5 := by omega
    omega

private theorem oldest_growth_scalar
    (s x q low4 back6 : Nat)
    (hs : s ≤ 18) (hlow4 : low4 ≤ 1) (hback6 : back6 ≤ 1)
    (hq : q = 6 ∨ q = 15) (hx : x = 10 ∨ x = 11)
    (hemit : x = (s+(q+low4)/10)%10 + (q+(s+back6)/10)%10) :
    (s = 4 ∨ s = 5 ∨ s = 13 ∨ s = 14) ∧
    (x = 10 → s = 4 ∨ s = 13) ∧
    (x = 11 → s = 5 ∨ s = 14) := by
  have hb : (s+back6)/10 ≤ 1 := by omega
  have hrelation : x = s+6 ∨ x+3 = s := by
    rcases hq with hq6 | hq15
    · rw [hq6] at hemit
      have hl : (6+low4)/10 = 0 := by omega
      have hm : (6+(s+back6)/10)%10 = 6+(s+back6)/10 := by omega
      rw [hl,hm] at hemit
      by_cases hs8 : s ≤ 8
      · omega
      · by_cases hs9 : s = 9
        · omega
        · have hs10 : 10 ≤ s := by omega
          omega
    · rw [hq15] at hemit
      have hl : (15+low4)/10 = 1 := by omega
      have hm : (15+(s+back6)/10)%10 = 5+(s+back6)/10 := by omega
      rw [hl,hm] at hemit
      by_cases hs8 : s ≤ 8
      · omega
      · by_cases hs9 : s = 9
        · omega
        · have hs10 : 10 ≤ s := by omega
          omega
  refine ⟨by omega,?_,?_⟩
  · intro hx10
    omega
  · intro hx11
    omega

private theorem growth_sixth_identity
    (q p : Nat → Nat) (K : Nat)
    (hq : Admissible K q) (hK : 6 ≤ K)
    (hc : carry q K = 1) (hp : nextColumns q K 5 = p 5) :
    p 5 = (q 5 + carry q 5)%10 + (q 4 + carry q (K-5))%10 := by
  have hdelay : extended q K (K-5) =
      (q 4 + carry q (K-5))%10 := by
    simpa only [show K-1-4 = K-5 by omega] using
      (folded_delay_update q K 4 (by omega) hq.2.2.2.1)
  have hemit := folded_emission_overflow q K 5 (by omega) hc
  rw [hp,hdelay] at hemit
  exact hemit

theorem physical_r5_sixth_refinement
    (h g j c b f a e u : Nat → Nat) (H G V W L : Nat)
    (hh : Admissible H h)
    (hg : Admissible G g) (hj : Admissible G j)
    (hc : Admissible G c) (hb : Admissible G b) (hf : Admissible G f)
    (ha : Admissible V a) (he : Admissible W e)
    (hH : 6 ≤ H) (hGH : G = H+1)
    (hVG : V = G+1) (hWV : W = V+1) (hLW : L = W+1)
    (hh1 : carry h H = 1)
    (hg0 : carry g G = 0) (hj0 : carry j G = 0)
    (hc0 : carry c G = 0) (hb0 : carry b G = 0)
    (hf1 : carry f G = 1) (ha1 : carry a V = 1) (he1 : carry e W = 1)
    (hhg : ∀ i, i < G → nextColumns h H i = g i)
    (hgj : ∀ i, i < G → nextColumns g G i = j i)
    (hjc : ∀ i, i < G → nextColumns j G i = c i)
    (hcb : ∀ i, i < G → nextColumns c G i = b i)
    (hbf : ∀ i, i < G → nextColumns b G i = f i)
    (hfa : ∀ i, i < V → nextColumns f G i = a i)
    (hae : ∀ i, i < W → nextColumns a V i = e i)
    (heu : ∀ i, i < L → nextColumns e W i = u i)
    (hh4 : h 4 = 6 ∨ h 4 = 15)
    (hgp : wordPrefix g 5 = [1,3,10,13,11])
    (hjp : wordPrefix j 5 = [2,7,1,8,4])
    (hcp : wordPrefix c 5 = [4,14,2,16,8])
    (hbp : wordPrefix b 5 = [9,8,6,12,17])
    (hfp : wordPrefix f 5 = [18,16,13,5,16])
    (hap : wordPrefix a 5 = [9,16,11,9,12])
    (hep : wordPrefix e 5 = [10,6,9,2,3]) :
    carry g 5 = 1 ∧ carry j 5 = 0 ∧ carry c 5 = 0 ∧ carry b 5 = 1 ∧
    carry g (G-5) = 1 ∧ carry j (G-5) = 0 ∧
    carry c (G-5) = 0 ∧ carry b (G-5) = 1 ∧
    j 5 = (g 5+1)%10 + (g 5+carry g (G-6))%10 ∧
    c 5 = j 5%10 + (j 5+carry j (G-6))%10 ∧
    b 5 = c 5%10 + (c 5+carry c (G-6))%10 ∧
    f 5 = (b 5+1)%10 + (b 5+carry b (G-6))%10 ∧
    a 5 = (f 5+1)%10 + 6 + carry f (G-5) ∧
    e 5 = (a 5+1)%10 + 2 + carry a (V-5) ∧
    u 5 = e 5%10 + 3 + carry e (W-5) ∧
    g 5 = (h 5+carry h 5)%10 + (h 4+carry h (H-5))%10 ∧
    (g 5 = 10 ∨ g 5 = 11) ∧
    (j 5 = 2 ∨ j 5 = 3 ∨ j 5 = 4) ∧
    4 ≤ c 5 ∧ c 5 ≤ 9 ∧
    (h 5 = 4 ∨ h 5 = 5 ∨ h 5 = 13 ∨ h 5 = 14) ∧
    4 ≤ u 5 ∧ u 5 ≤ 13 ∧
    (g 5 = 10 → f 5 ≤ 4) ∧
    (g 5 = 10 → h 5 = 4 ∨ h 5 = 13) ∧
    (g 5 = 11 → h 5 = 5 ∨ h 5 = 14) ∧
    (9 ≤ u 5 → g 5 = 11 ∧ (h 5 = 5 ∨ h 5 = 14)) := by
  obtain ⟨gv0,gv1,gv2,gv3,gv4⟩ :=
    five_coordinates g 1 3 10 13 11 hgp
  have gl4 : carry g 4 = 1 := by
    simp [carry,gv0,gv1,gv2,gv3]
  have gl5 : carry g 5 = 1 := by
    change (g 4 + carry g 4) / 10 = 1
    rw [gv4,gl4]
  have gb5le := carry_bounded g G hg.2.2.1 (G-5) (Nat.sub_le G 5)
  have gb6le := carry_bounded g G hg.2.2.1 (G-6) (Nat.sub_le G 6)
  obtain ⟨jv0,jv1,jv2,jv3,jv4⟩ :=
    five_coordinates j 2 7 1 8 4 hjp
  have jl4 : carry j 4 = 0 := by
    simp [carry,jv0,jv1,jv2,jv3]
  have jl5 : carry j 5 = 0 := by
    change (j 4 + carry j 4) / 10 = 0
    rw [jv4,jl4]
  have jb5le := carry_bounded j G hj.2.2.1 (G-5) (Nat.sub_le G 5)
  have jb6le := carry_bounded j G hj.2.2.1 (G-6) (Nat.sub_le G 6)
  obtain ⟨cv0,cv1,cv2,cv3,cv4⟩ :=
    five_coordinates c 4 14 2 16 8 hcp
  have cl4 : carry c 4 = 1 := by
    simp [carry,cv0,cv1,cv2,cv3]
  have cl5 : carry c 5 = 0 := by
    change (c 4 + carry c 4) / 10 = 0
    rw [cv4,cl4]
  have cb5le := carry_bounded c G hc.2.2.1 (G-5) (Nat.sub_le G 5)
  have cb6le := carry_bounded c G hc.2.2.1 (G-6) (Nat.sub_le G 6)
  obtain ⟨bv0,bv1,bv2,bv3,bv4⟩ :=
    five_coordinates b 9 8 6 12 17 hbp
  have bl4 : carry b 4 = 1 := by
    simp [carry,bv0,bv1,bv2,bv3]
  have bl5 : carry b 5 = 1 := by
    change (b 4 + carry b 4) / 10 = 1
    rw [bv4,bl4]
  have bb5le := carry_bounded b G hb.2.2.1 (G-5) (Nat.sub_le G 5)
  have bb6le := carry_bounded b G hb.2.2.1 (G-6) (Nat.sub_le G 6)
  obtain ⟨fv0,fv1,fv2,fv3,fv4⟩ :=
    five_coordinates f 18 16 13 5 16 hfp
  have fl4 : carry f 4 = 0 := by
    simp [carry,fv0,fv1,fv2,fv3]
  have fl5 : carry f 5 = 1 := by
    change (f 4 + carry f 4) / 10 = 1
    rw [fv4,fl4]
  have fb5le := carry_bounded f G hf.2.2.1 (G-5) (Nat.sub_le G 5)
  have fb6le := carry_bounded f G hf.2.2.1 (G-6) (Nat.sub_le G 6)
  obtain ⟨av0,av1,av2,av3,av4⟩ :=
    five_coordinates a 9 16 11 9 12 hap
  have al4 : carry a 4 = 1 := by
    simp [carry,av0,av1,av2,av3]
  have al5 : carry a 5 = 1 := by
    change (a 4 + carry a 4) / 10 = 1
    rw [av4,al4]
  have ab5le := carry_bounded a V ha.2.2.1 (V-5) (Nat.sub_le V 5)
  have ab6le := carry_bounded a V ha.2.2.1 (V-6) (Nat.sub_le V 6)
  obtain ⟨ev0,ev1,ev2,ev3,ev4⟩ :=
    five_coordinates e 10 6 9 2 3 hep
  have el4 : carry e 4 = 0 := by
    simp [carry,ev0,ev1,ev2,ev3]
  have el5 : carry e 5 = 0 := by
    change (e 4 + carry e 4) / 10 = 0
    rw [ev4,el4]
  have eb5le := carry_bounded e W he.2.2.1 (W-5) (Nat.sub_le W 5)
  have eb6le := carry_bounded e W he.2.2.1 (W-6) (Nat.sub_le W 6)
  have iG4 : G-1-4 = G-5 := by omega
  have iG5 : G-1-5 = G-6 := by omega
  have iV5 : V-1-5 = V-6 := by omega
  have iW5 : W-1-5 = W-6 := by omega
  have gb4eq := (folded_carry_transition g G 4 (by omega) hg.2.2.2.1).2
  rw [iG4,gv4] at gb4eq
  have gb4 : carry g (G-4) = 1 := by omega
  have g4 := next_column_no_overflow g G 4 (by omega) hg.2.2.2.1 hg0
  rw [hgj 4 (by omega),jv4,gv4,gl4,gl5,gb4,iG4] at g4
  have gb5 : carry g (G-5) = 1 := by omega
  have gb5eq := (folded_carry_transition g G 5 (by omega) hg.2.2.2.1).2
  rw [iG5,gb5] at gb5eq
  have gcut : (g 5+carry g (G-6))/10 = 1 := gb5eq.symm
  have gj := folded_emission_no_overflow g G 5 (by omega) hg.2.2.2.1 hg0
  rw [hgj 5 (by omega),gl5,iG5] at gj
  have jb4eq := (folded_carry_transition j G 4 (by omega) hj.2.2.2.1).2
  rw [iG4,jv4] at jb4eq
  have jb4 : carry j (G-4) = 0 := by omega
  have j4 := next_column_no_overflow j G 4 (by omega) hj.2.2.2.1 hj0
  rw [hjc 4 (by omega),cv4,jv4,jl4,jl5,jb4,iG4] at j4
  have jb5 : carry j (G-5) = 0 := by omega
  have jb5eq := (folded_carry_transition j G 5 (by omega) hj.2.2.2.1).2
  rw [iG5,jb5] at jb5eq
  have jcut : (j 5+carry j (G-6))/10 = 0 := jb5eq.symm
  have jc := folded_emission_no_overflow j G 5 (by omega) hj.2.2.2.1 hj0
  rw [hjc 5 (by omega),jl5,iG5,Nat.add_zero] at jc
  have cb4eq := (folded_carry_transition c G 4 (by omega) hc.2.2.2.1).2
  rw [iG4,cv4] at cb4eq
  have cb4 : carry c (G-4) = 0 := by omega
  have c4 := next_column_no_overflow c G 4 (by omega) hc.2.2.2.1 hc0
  rw [hcb 4 (by omega),bv4,cv4,cl4,cl5,cb4,iG4] at c4
  have cb5 : carry c (G-5) = 0 := by omega
  have cb5eq := (folded_carry_transition c G 5 (by omega) hc.2.2.2.1).2
  rw [iG5,cb5] at cb5eq
  have ccut : (c 5+carry c (G-6))/10 = 0 := cb5eq.symm
  have cb := folded_emission_no_overflow c G 5 (by omega) hc.2.2.2.1 hc0
  rw [hcb 5 (by omega),cl5,iG5,Nat.add_zero] at cb
  have bb4eq := (folded_carry_transition b G 4 (by omega) hb.2.2.2.1).2
  rw [iG4,bv4] at bb4eq
  have bb4 : carry b (G-4) = 1 := by omega
  have b4 := next_column_no_overflow b G 4 (by omega) hb.2.2.2.1 hb0
  rw [hbf 4 (by omega),fv4,bv4,bl4,bl5,bb4,iG4] at b4
  have bb5 : carry b (G-5) = 1 := by omega
  have bb5eq := (folded_carry_transition b G 5 (by omega) hb.2.2.2.1).2
  rw [iG5,bb5] at bb5eq
  have bcut : (b 5+carry b (G-6))/10 = 1 := bb5eq.symm
  have bf := folded_emission_no_overflow b G 5 (by omega) hb.2.2.2.1 hb0
  rw [hbf 5 (by omega),bl5,iG5] at bf
  obtain ⟨gSet,jSet,cLower,cUpper,gTenSmall⟩ :=
    four_nongrowth_scalar (g 5) (j 5) (c 5) (b 5) (f 5)
      (carry g (G-6)) (carry j (G-6)) (carry c (G-6)) (carry b (G-6))
      (hg.2.2.1 5 (by omega)) gb6le jb6le cb6le bb6le
      gcut jcut ccut bcut gj jc cb bf
  have faRaw := growth_sixth_identity f a G hf
    (by omega) hf1 (hfa 5 (by omega))
  rw [fl5,fv4] at faRaw
  have fMod : (16+carry f (G-5))%10 =
      6+carry f (G-5) := by omega
  rw [fMod] at faRaw
  have fa : a 5 = (f 5+1)%10 + 6 + carry f (G-5) := by omega
  have fb5eq := (folded_carry_transition f G 5 (by omega) hf.2.2.2.1).2
  rw [iG5] at fb5eq
  have faScalar : a 5 = (f 5+1)%10 + 6 +
      (f 5+carry f (G-6))/10 := by
    simpa only [fb5eq] using fa
  have aeRaw := growth_sixth_identity a e V ha
    (by omega) ha1 (hae 5 (by omega))
  rw [al5,av4] at aeRaw
  have aMod : (12+carry a (V-5))%10 =
      2+carry a (V-5) := by omega
  rw [aMod] at aeRaw
  have ae : e 5 = (a 5+1)%10 + 2 + carry a (V-5) := by omega
  have ab5eq := (folded_carry_transition a V 5 (by omega) ha.2.2.2.1).2
  rw [iV5] at ab5eq
  have aeScalar : e 5 = (a 5+1)%10 + 2 +
      (a 5+carry a (V-6))/10 := by
    simpa only [ab5eq] using ae
  have euRaw := growth_sixth_identity e u W he
    (by omega) he1 (heu 5 (by omega))
  rw [el5,ev4,Nat.add_zero] at euRaw
  have eMod : (3+carry e (W-5))%10 =
      3+carry e (W-5) := by omega
  rw [eMod] at euRaw
  have eu : u 5 = e 5%10 + 3 + carry e (W-5) := by omega
  have eb5eq := (folded_carry_transition e W 5 (by omega) he.2.2.2.1).2
  rw [iW5] at eb5eq
  have euScalar : u 5 = e 5%10 + 3 +
      (e 5+carry e (W-6))/10 := by
    simpa only [eb5eq] using eu
  obtain ⟨uLower,uUpper,fSmallUpper⟩ :=
    three_growth_scalar (f 5) (a 5) (e 5) (u 5)
      (carry f (G-6)) (carry a (V-6)) (carry e (W-6))
      (hf.2.2.1 5 (by omega)) fb6le ab6le eb6le faScalar aeScalar euScalar
  have hlow4le := carry_bounded h H hh.2.2.1 4 (by omega)
  have hb6le := carry_bounded h H hh.2.2.1 (H-6) (Nat.sub_le H 6)
  have hl5eq : carry h 5 = (h 4+carry h 4)/10 := rfl
  have hb5eq := (folded_carry_transition h H 5 (by omega) hh.2.2.2.1).2
  rw [show H-1-5 = H-6 by omega] at hb5eq
  have hgEmit := growth_sixth_identity h g H hh hH hh1 (hhg 5 (by omega))
  have hgScalar : g 5 =
      (h 5+(h 4+carry h 4)/10)%10 +
      (h 4+(h 5+carry h (H-6))/10)%10 := by
    simpa only [hl5eq,hb5eq] using hgEmit
  obtain ⟨hSet,gTenH,gElevenH⟩ :=
    oldest_growth_scalar (h 5) (g 5) (h 4) (carry h 4) (carry h (H-6))
      (hh.2.2.1 5 (by omega)) hlow4le hb6le hh4 gSet hgScalar
  have largeCurrent : 9 ≤ u 5 → g 5 = 11 ∧ (h 5 = 5 ∨ h 5 = 14) := by
    intro hu9
    have hg11 : g 5 = 11 := by
      rcases gSet with hg10 | hg11
      · have hsmall := fSmallUpper (gTenSmall hg10)
        omega
      · exact hg11
    exact ⟨hg11,gElevenH hg11⟩
  exact ⟨gl5,jl5,cl5,bl5,gb5,jb5,cb5,bb5,
    gj,jc,cb,bf,fa,ae,eu,hgEmit,gSet,jSet,cLower,cUpper,hSet,
    uLower,uUpper,gTenSmall,gTenH,gElevenH,largeCurrent⟩

private theorem checked_oldest_fifth :
    OldestFiveIncomingFork.forkSources.all
      (fun w => decide (w.getD 4 0 = 6 ∨ w.getD 4 0 = 15)) = true := by
  decide

private theorem checked_r5_high_quadruple :
    ActualElevenTwoRankRefinedClock00111.retainedQuadruples.all
      (fun p => decide (p.1.getD 4 0 = 12 → p.2.2.2.getD 4 0 = 8 →
        p.2.1 = [18,16,13,5,16] ∧ p.2.2.1 = [9,8,6,12,17])) = true := by
  decide

theorem actual196_r5_sixth_refinement
    (t : Nat) (c b f a e d : Nat → Nat) (C B U V W L : Nat)
    (hc : Canonical (orbit 196 (t-5)) c C)
    (hb : Canonical (orbit 196 (t-4)) b B)
    (hf : Canonical (orbit 196 (t-3)) f U)
    (ha : Canonical (orbit 196 (t-2)) a V)
    (he : Canonical (orbit 196 (t-1)) e W)
    (hd : Canonical (orbit 196 t) d L)
    (hL : 6 ≤ L)
    (hcurrent : [columnSum d L 0,columnSum d L 1,columnSum d L 2,
      columnSum d L 3,columnSum d L 4] = [1,7,15,11,5]) :
    (((ElevenFifthSamePredecessors.FifthHistory a e V W L 5 ∧
      wordPrefix (columnSum a V) 5 = [9,16,11,9,5+7] ∧
      6 ≤ U ∧ columnSum f U 0 = 18 ∧ carry (columnSum f U) U = 1 ∧
      V = U+1 ∧ L = U+3 ∧
      (wordPrefix (columnSum a V) 5,wordPrefix (columnSum f U) 5) ∈
        ElevenGrandparentGrowth.retainedPairs ∧
      6 ≤ B ∧ U = B ∧ columnSum b B 0 = 9 ∧
      carry (columnSum b B) B = 0 ∧ carry (columnSum b B) (B-1) = 0 ∧
      [carry (columnSum b B) B,carry (columnSum f U) U,
        carry (columnSum a V) V,carry (columnSum e W) W] = [0,1,1,1]) ∧
    (6 ≤ C ∧ 6 ≤ B ∧ U = B ∧ B = C ∧
      carry (columnSum c C) C = 0 ∧ carry (columnSum b B) B = 0 ∧
      columnSum f U 0 = 18 ∧ columnSum b B 0 = 9 ∧ columnSum c C 0 = 4 ∧
      (wordPrefix (columnSum f U) 5,wordPrefix (columnSum b B) 5,
        wordPrefix (columnSum c C) 5) ∈ ActualElevenRefinedClock00111.retainedTriples) ∧
    L = C+3 ∧
    [carry (columnSum c C) C,carry (columnSum b B) B,carry (columnSum f U) U,
      carry (columnSum a V) V,carry (columnSum e W) W] = [0,0,1,1,1] ∧
    (wordPrefix (columnSum a V) 5,wordPrefix (columnSum f U) 5,
      wordPrefix (columnSum b B) 5,wordPrefix (columnSum c C) 5) ∈ ActualElevenRefinedClock00111.retainedQuadruples) ∧
    (wordPrefix (columnSum f U) 5,wordPrefix (columnSum b B) 5,
      wordPrefix (columnSum c C) 5) ∈ ActualElevenTwoRankRefinedClock00111.retainedTriples ∧
    (wordPrefix (columnSum a V) 5,wordPrefix (columnSum f U) 5,
      wordPrefix (columnSum b B) 5,wordPrefix (columnSum c C) 5) ∈ ActualElevenTwoRankRefinedClock00111.retainedQuadruples ∧
    columnSum f U 3 = 5 ∧
    ((columnSum f U 1 = 7 ∧ columnSum f U 2 = 4) ∨
      (columnSum f U 1 = 16 ∧ columnSum f U 2 = 13))) ∧
    (4 ≤ columnSum d L 5 ∧ columnSum d L 5 ≤ 13) ∧
    ∃ (j g h : Nat → Nat) (J G H : Nat),
      Canonical (orbit 196 (t-6)) j J ∧
      Canonical (orbit 196 (t-7)) g G ∧
      Canonical (orbit 196 (t-8)) h H ∧
      9 ≤ H ∧ J = C ∧ G = J ∧ U = G ∧
      G = H+1 ∧ V = G+1 ∧ W = V+1 ∧ L = W+1 ∧
      wordPrefix (columnSum h H) 5 ∈ OldestFiveIncomingFork.forkSources ∧
      wordPrefix (columnSum g G) 5 = [1,3,10,13,11] ∧
      wordPrefix (columnSum j J) 5 = [2,7,1,8,4] ∧
      wordPrefix (columnSum c C) 5 = [4,14,2,16,8] ∧
      wordPrefix (columnSum b B) 5 = [9,8,6,12,17] ∧
      wordPrefix (columnSum f U) 5 = [18,16,13,5,16] ∧
      wordPrefix (columnSum a V) 5 = [9,16,11,9,12] ∧
      wordPrefix (columnSum e W) 5 = [10,6,9,2,3] ∧
      carry (columnSum h H) H = 1 ∧ carry (columnSum g G) G = 0 ∧
      carry (columnSum j J) J = 0 ∧ carry (columnSum c C) C = 0 ∧
      carry (columnSum b B) B = 0 ∧ carry (columnSum f U) U = 1 ∧
      carry (columnSum a V) V = 1 ∧ carry (columnSum e W) W = 1 ∧
      [carry (columnSum h H) H,carry (columnSum g G) G,carry (columnSum j J) J,
        carry (columnSum c C) C,carry (columnSum b B) B,carry (columnSum f U) U,
        carry (columnSum a V) V,carry (columnSum e W) W] = [1,0,0,0,0,1,1,1] ∧
      carry (columnSum g G) 5 = 1 ∧ carry (columnSum j J) 5 = 0 ∧ carry (columnSum c C) 5 = 0 ∧ carry (columnSum b B) 5 = 1 ∧
      carry (columnSum g G) (G-5) = 1 ∧ carry (columnSum j J) (J-5) = 0 ∧
      carry (columnSum c C) (C-5) = 0 ∧ carry (columnSum b B) (B-5) = 1 ∧
      (columnSum j J) 5 = ((columnSum g G) 5+1)%10 + ((columnSum g G) 5+carry (columnSum g G) (G-6))%10 ∧
      (columnSum c C) 5 = (columnSum j J) 5%10 + ((columnSum j J) 5+carry (columnSum j J) (J-6))%10 ∧
      (columnSum b B) 5 = (columnSum c C) 5%10 + ((columnSum c C) 5+carry (columnSum c C) (C-6))%10 ∧
      (columnSum f U) 5 = ((columnSum b B) 5+1)%10 + ((columnSum b B) 5+carry (columnSum b B) (B-6))%10 ∧
      (columnSum a V) 5 = ((columnSum f U) 5+1)%10 + 6 + carry (columnSum f U) (U-5) ∧
      (columnSum e W) 5 = ((columnSum a V) 5+1)%10 + 2 + carry (columnSum a V) (V-5) ∧
      (columnSum d L) 5 = (columnSum e W) 5%10 + 3 + carry (columnSum e W) (W-5) ∧
      (columnSum g G) 5 = ((columnSum h H) 5+carry (columnSum h H) 5)%10 + ((columnSum h H) 4+carry (columnSum h H) (H-5))%10 ∧
      ((columnSum g G) 5 = 10 ∨ (columnSum g G) 5 = 11) ∧
      ((columnSum j J) 5 = 2 ∨ (columnSum j J) 5 = 3 ∨ (columnSum j J) 5 = 4) ∧
      4 ≤ (columnSum c C) 5 ∧ (columnSum c C) 5 ≤ 9 ∧
      ((columnSum h H) 5 = 4 ∨ (columnSum h H) 5 = 5 ∨ (columnSum h H) 5 = 13 ∨ (columnSum h H) 5 = 14) ∧
      4 ≤ (columnSum d L) 5 ∧ (columnSum d L) 5 ≤ 13 ∧
      ((columnSum g G) 5 = 10 → (columnSum f U) 5 ≤ 4) ∧
      ((columnSum g G) 5 = 10 → (columnSum h H) 5 = 4 ∨ (columnSum h H) 5 = 13) ∧
      ((columnSum g G) 5 = 11 → (columnSum h H) 5 = 5 ∨ (columnSum h H) 5 = 14) ∧
      (9 ≤ (columnSum d L) 5 → (columnSum g G) 5 = 11 ∧ ((columnSum h H) 5 = 5 ∨ (columnSum h H) 5 = 14)) := by
  have hhigh := ElevenHighFifthCoupling.actual196_high_fifth_restriction
    t c b f a e d C B U V W L 5 hc hb hf ha he hd hL
      (by decide) (by decide) hcurrent
  have hlow := ElevenLowFifthCoupling.actual196_low_fifth_coupling
    t c b f a e d C B U V W L 5 hc hb hf ha he hd hL
      (by decide) (by decide) hcurrent
  have hfHigh := hlow.2 rfl
  have hc8 := (hhigh.2.1 hfHigh.1).1
  have hparent := hhigh.1
  have ⟨hfirst,holder,_hLC,_hclock5,_hquadOld⟩ := hparent.1
  have ⟨_hC6,_hB6,hUB,hBC,hc0,hb0,_hf18,_hb9,_hc4,_htripleOld⟩ := holder
  have hfirstCopy := hfirst
  obtain ⟨hF,hap,_hU6,_hf18a,hf1,hVU,_hLU,_hpair,
    _hB6a,_hUBa,_hb9a,_hb0a,_hbCut,_hclock4⟩ := hfirstCopy
  unfold ElevenFifthSamePredecessors.FifthHistory at hF
  obtain ⟨_hV5,_hW6,hWV,hLW,hIncoming,hep,ha1,_hel5,_heb4,_haChoices⟩ := hF
  have he1 : carry (columnSum e W) W = 1 := hIncoming.2.2.1
  change wordPrefix (columnSum e W) 5 = [10,6,9,2,3] at hep
  have ha4 : columnSum a V 4 = 12 :=
    (five_coordinates (columnSum a V) 9 16 11 9 12 hap).2.2.2.2
  have hquad := hparent.2.2.1
  have hfixed := of_decide_eq_true
    ((List.all_eq_true.mp checked_r5_high_quadruple)
      (wordPrefix (columnSum a V) 5,wordPrefix (columnSum f U) 5,
        wordPrefix (columnSum b B) 5,wordPrefix (columnSum c C) 5) hquad)
  change columnSum a V 4 = 12 → columnSum c C 4 = 8 →
    wordPrefix (columnSum f U) 5 = [18,16,13,5,16] ∧
      wordPrefix (columnSum b B) 5 = [9,8,6,12,17] at hfixed
  obtain ⟨hfp,hbp⟩ := hfixed ha4 hc8
  have hfork := ActualElevenOlderIncomingForks.actual196_older_incoming_forks
    t c b f a e d C B U V W L 5 hc hb hf ha he hd hL
      (by decide) (by decide) hcurrent
  have hL13 := hfork.2.1
  obtain ⟨z,N,hz,_hlo,hhi⟩ := DecimalWidthGrowth.numeric196_width_bounds t
  have hLN : L = N := (DecimalPrefixObstruction.canonical_columns_agree
    (orbit 196 t) d z L N hd hz).1
  have ht19 : 19 ≤ t := by omega
  obtain ⟨j,J,hj,hforkCases⟩ := hfork.2.2
  rcases hforkCases with hlowFork | hhighFork
  · have hf7 := hlowFork.1
    have hf16 := hfHigh.1
    exact False.elim (by omega)
  · obtain ⟨g,h,G,H,hg,hh,_hf16,_hf13,_hJ6,_hG6,hH9,
      hJC,hGJ,hGH,_hLH,hCJ,hgp,hhp,hh1,hg0,hj0,hclock8⟩ := hhighFork
    have hJG : J = G := hGJ.symm
    have hCG : C = G := by omega
    have hBG : B = G := by omega
    have hUG : U = G := by omega
    have hVG : V = G+1 := by omega
    have hfixedCJ :
        wordPrefix (columnSum c C) 5 = [4,14,2,16,8] ∧
        wordPrefix (columnSum j J) 5 = [2,7,1,8,4] := by
      rcases hCJ with ⟨hcp,_hjp⟩ | hgood
      · have hc6 := (five_coordinates (columnSum c C) 4 14 2 16 6 hcp).2.2.2.2
        exact False.elim (by omega)
      · exact hgood
    obtain ⟨hcp,hjp⟩ := hfixedCJ
    have hh4 := of_decide_eq_true
      ((List.all_eq_true.mp checked_oldest_fifth)
        (wordPrefix (columnSum h H) 5) hhp)
    change columnSum h H 4 = 6 ∨ columnSum h H 4 = 15 at hh4
    have hjG : Canonical (orbit 196 (t-6)) j G := by
      simpa only [hJG] using hj
    have hcG : Canonical (orbit 196 (t-5)) c G := by
      simpa only [hCG] using hc
    have hbG : Canonical (orbit 196 (t-4)) b G := by
      simpa only [hBG] using hb
    have hfG : Canonical (orbit 196 (t-3)) f G := by
      simpa only [hUG] using hf
    have hgStep : Canonical (step (orbit 196 (t-8))) g G := by
      change Canonical (orbit 196 (t-8+1)) g G
      simpa only [show t-8+1 = t-7 by omega] using hg
    have hjStep : Canonical (step (orbit 196 (t-7))) j G := by
      change Canonical (orbit 196 (t-7+1)) j G
      simpa only [show t-7+1 = t-6 by omega] using hjG
    have hcStep : Canonical (step (orbit 196 (t-6))) c G := by
      change Canonical (orbit 196 (t-6+1)) c G
      simpa only [show t-6+1 = t-5 by omega] using hcG
    have hbStep : Canonical (step (orbit 196 (t-5))) b G := by
      change Canonical (orbit 196 (t-5+1)) b G
      simpa only [show t-5+1 = t-4 by omega] using hbG
    have hfStep : Canonical (step (orbit 196 (t-4))) f G := by
      change Canonical (orbit 196 (t-4+1)) f G
      simpa only [show t-4+1 = t-3 by omega] using hfG
    have haStep : Canonical (step (orbit 196 (t-3))) a V := by
      change Canonical (orbit 196 (t-3+1)) a V
      simpa only [show t-3+1 = t-2 by omega] using ha
    have heStep : Canonical (step (orbit 196 (t-2))) e W := by
      change Canonical (orbit 196 (t-2+1)) e W
      simpa only [show t-2+1 = t-1 by omega] using he
    have hdStep : Canonical (step (orbit 196 (t-1))) d L := by
      change Canonical (orbit 196 (t-1+1)) d L
      simpa only [show t-1+1 = t by omega] using hd
    have hhg := (next_agrees (orbit 196 (t-8)) h g H G hh hgStep).2
    have hgj := (next_agrees (orbit 196 (t-7)) g j G G hg hjStep).2
    have hjc := (next_agrees (orbit 196 (t-6)) j c G G hjG hcStep).2
    have hcb := (next_agrees (orbit 196 (t-5)) c b G G hcG hbStep).2
    have hbf := (next_agrees (orbit 196 (t-4)) b f G G hbG hfStep).2
    have hfa := (next_agrees (orbit 196 (t-3)) f a G V hfG haStep).2
    have hae := (next_agrees (orbit 196 (t-2)) a e V W ha heStep).2
    have hed := (next_agrees (orbit 196 (t-1)) e d W L he hdStep).2
    have hj0G : carry (columnSum j G) G = 0 := by
      simpa only [hJG] using hj0
    have hc0G : carry (columnSum c G) G = 0 := by
      simpa only [hCG] using hc0
    have hb0G : carry (columnSum b G) G = 0 := by
      simpa only [hBG] using hb0
    have hf1G : carry (columnSum f G) G = 1 := by
      simpa only [hUG] using hf1
    have hjpG : wordPrefix (columnSum j G) 5 = [2,7,1,8,4] := by
      simpa only [hJG] using hjp
    have hcpG : wordPrefix (columnSum c G) 5 = [4,14,2,16,8] := by
      simpa only [hCG] using hcp
    have hbpG : wordPrefix (columnSum b G) 5 = [9,8,6,12,17] := by
      simpa only [hBG] using hbp
    have hfpG : wordPrefix (columnSum f G) 5 = [18,16,13,5,16] := by
      simpa only [hUG] using hfp
    have hphysical := physical_r5_sixth_refinement
      (columnSum h H) (columnSum g G) (columnSum j G)
      (columnSum c G) (columnSum b G) (columnSum f G)
      (columnSum a V) (columnSum e W) (columnSum d L) H G V W L
      (NormalizationBridge.canonical_admissible (orbit 196 (t-8)) h H hh)
      (NormalizationBridge.canonical_admissible (orbit 196 (t-7)) g G hg)
      (NormalizationBridge.canonical_admissible (orbit 196 (t-6)) j G hjG)
      (NormalizationBridge.canonical_admissible (orbit 196 (t-5)) c G hcG)
      (NormalizationBridge.canonical_admissible (orbit 196 (t-4)) b G hbG)
      (NormalizationBridge.canonical_admissible (orbit 196 (t-3)) f G hfG)
      (NormalizationBridge.canonical_admissible (orbit 196 (t-2)) a V ha)
      (NormalizationBridge.canonical_admissible (orbit 196 (t-1)) e W he)
      (by omega) hGH hVG hWV hLW
      hh1 hg0 hj0G hc0G hb0G hf1G ha1 he1
      hhg hgj hjc hcb hbf hfa hae hed hh4
      hgp hjpG hcpG hbpG hfpG hap hep
    have ⟨_gl5,_jl5,_cl5,_bl5,_gb5,_jb5,_cb5,_bb5,
      _gj,_jc,_cb,_bf,_fa,_ae,_eu,_hgEmit,_gSet,_jSet,_cLower,_cUpper,_hSet,
      uLower,uUpper,_gTenSmall,_gTenH,_gElevenH,_largeCurrent⟩ := hphysical
    refine ⟨hparent,⟨uLower,uUpper⟩,j,g,h,J,G,H,hj,hg,hh,
      hH9,hJC,hGJ,hUG,hGH,hVG,hWV,hLW,hhp,hgp,hjp,hcp,hbp,hfp,hap,hep,
      hh1,hg0,hj0,hc0,hb0,hf1,ha1,he1,hclock8,?_⟩
    simpa only [hJG,hCG,hBG,hUG] using hphysical

#print axioms physical_r5_sixth_refinement
#print axioms actual196_r5_sixth_refinement

end P196.Direct196Nongrowth.ElevenFiveSixthRefinement
