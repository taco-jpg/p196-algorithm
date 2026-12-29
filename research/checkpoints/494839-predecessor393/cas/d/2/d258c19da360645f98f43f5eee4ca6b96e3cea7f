import P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoTwelveClosedAlgebra
import P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoEighthActual
import P196.W20ScalarT240.MovingColumnTrap

namespace W20ScalarT240.Terminal56SixSixteenSixteenTwoTwelveClosed
open ExceptionalPrefix ColumnNormalization Terminal76Boundary ActualPrefixForward
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem phase_lt (base s : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s≤69) : base+s<240 := by
  omega

private theorem phase_facts (base s : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s≤68) :
    base+s<240 ∧ (base+s+1)%240=base+(s+1) ∧ (base+s)%4=s%4 := by
  omega

private theorem getD_bound (q : List Nat) (i : Nat)
    (hq : ∀ x∈q, x≤18) : q.getD i 0≤18 := by
  induction q generalizing i with
  | nil => simp
  | cons x xs ih =>
    cases i with
    | zero => exact hq x (by simp)
    | succ i =>
      exact ih i (by
        intro y hy
        exact hq y (by simp only [List.mem_cons]; exact Or.inr hy))

private theorem drop_one_getD (q : List Nat) (i : Nat) :
    (q.drop 1).getD i 0=q.getD (i+1) 0 := by cases q <;> rfl

private theorem moving_cell (width t : Nat) (src dst : List Nat)
    (he : edgeB width t src dst=true) (hg : clock t=1) (ha : advance t=1)
    (i : Nat) (hi : i+1<width) :
    dst.getD i 0=lowDigitAt src (leftLow t (cut t)) (i+1)+
      highDigitAt src (scalarCarry t) i := by
  have h := he
  simp only [edgeB,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,hout⟩
  simp only [ha,↓reduceIte,Bool.and_eq_true,decide_eq_true_eq] at hout
  have ht : ((rawWindow width t src).drop 1).getD i 0=dst.getD i 0 :=
    congrArg (fun q : List Nat => q.getD i 0) hout.2
  rw [drop_one_getD] at ht
  have hr := rawWindow_getD width t (i+1) src hi
  simp only [hg,Nat.one_ne_zero,show i+1≠0 by omega,
    ↓reduceIte,Nat.add_sub_cancel] at hr
  exact ht.symm.trans hr

theorem profile_middle_twelve_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw9 : 9≤width)
    (incoming : Terminal53FiveSixSevenIncoming.ActualProfile rows base)
    (hSix : (rows.getD (base+53) []).getD 5 0=6)
    (hSeven : (rows.getD (base+53) []).getD 6 0=4)
    (hEight : (rows.getD (base+53) []).getD 7 0=12)
    (hCut : highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 8=1) :
    False := by
  obtain ⟨s,t,u,v,w,z,f,prior⟩ := incoming.prior
  have facts51 := phase_facts base 51 hb (by decide)
  have facts52 := phase_facts base 52 hb (by decide)
  have edge52 : edgeB width (base+52) (rows.getD (base+52) [])
      (rows.getD (base+53) [])=true := by
    simpa only [facts52.2.1] using
      actual_edge width rows hc (base+52) facts52.1
  have ports52 := edge_ports width (base+52) _ _ edge52
  have index8 : 8<(rows.getD (base+52) []).length := by rw [ports52.1]; omega
  have index7 : 7<(rows.getD (base+52) []).length := by omega
  have index6 : 6<(rows.getD (base+52) []).length := by omega
  have index5 : 5<(rows.getD (base+52) []).length := by omega
  have clock52 : clock (base+52)=1 := by rcases hb with rfl | rfl | rfl <;> decide
  have advance52 : advance (base+52)=1 := by rcases hb with rfl | rfl | rfl <;> decide
  have cell5 := moving_cell width (base+52) _ _ edge52 clock52 advance52 5 (by omega)
  have image6 := cell5.symm.trans hSix
  rw [lowDigitAt_eq _ _ 6 index6,highDigitAt_eq _ _ 5 index5,
    lowCarryAt_succ _ _ 5 index5,highCarryAt_eq _ _ 6 index6,
    ←prior.wval,←prior.zval,←prior.fcut] at image6
  have choicesW : w.val=4 ∨ w.val=13 := by
    simpa only [prior.wval] using incoming.sixth52
  have choicesZ := Terminal56SixSixteenSixteenSeventh.middle_preimage w.val z.val f.val
    (lowCarryAt (rows.getD (base+52) []) (leftLow (base+52) (cut (base+52))) 5)
    choicesW (Nat.le_of_lt_succ z.isLt) (Nat.le_of_lt_succ f.isLt)
    (ports52.2.2.2.1 5) image6
  let r := (rows.getD (base+52) []).getD 7 0
  let n := (rows.getD (base+52) []).getD 8 0
  let d := highCarryAt (rows.getD (base+52) []) (scalarCarry (base+52)) 8
  let e := highCarryAt (rows.getD (base+52) []) (scalarCarry (base+52)) 9
  let L6 := lowCarryAt (rows.getD (base+52) []) (leftLow (base+52) (cut (base+52))) 6
  let L7 := lowCarryAt (rows.getD (base+52) []) (leftLow (base+52) (cut (base+52))) 7
  have cell6 := moving_cell width (base+52) _ _ edge52 clock52 advance52 6 (by omega)
  have image7 := cell6.symm.trans hSeven
  rw [lowDigitAt_eq _ _ 7 index7,highDigitAt_eq _ _ 6 index6,
    lowCarryAt_succ _ _ 6 index6,highCarryAt_eq _ _ 7 index7,
    ←prior.zval] at image7
  change (r+(z.val+L6)/10)%10+(z.val+(r+d)/10)%10=4 at image7
  have choicesR := middle_r z.val r d L6 choicesZ
    (getD_bound _ 7 ports52.2.2.1) (ports52.2.2.2.2.1 8)
    (ports52.2.2.2.1 6) image7
  have link : d=(n+e)/10 := highCarryAt_eq _ _ 8 index8
  have cell7 := moving_cell width (base+52) _ _ edge52 clock52 advance52 7 (by omega)
  have image8 := cell7.symm.trans hEight
  rw [lowDigitAt_eq _ _ 8 index8,highDigitAt_eq _ _ 7 index7,
    lowCarryAt_succ _ _ 7 index7] at image8
  change (n+(r+L7)/10)%10+(r+d)%10=12 at image8
  obtain ⟨rTwo,nNine,dOne,eOne⟩ := twelve_preimage r n d e L7 choicesR
    (getD_bound _ 8 ports52.2.2.1) (ports52.2.2.2.2.1 8)
    (ports52.2.2.2.2.1 9) (ports52.2.2.2.1 7) link image8
  have low8 : lowCarryAt (rows.getD (base+52) [])
      (leftLow (base+52) (cut (base+52))) 8=0 := by
    rw [lowCarryAt_succ _ _ 7 index7]
    change (r+L7)/10=0
    rw [rTwo]
    have bound := ports52.2.2.2.1 7
    change L7≤1 at bound
    omega
  have low9 : lowCarryAt (rows.getD (base+52) [])
      (leftLow (base+52) (cut (base+52))) 9=0 := by
    rw [lowCarryAt_succ _ _ 8 index8,low8]
    change (n+0)/10=0
    rw [nNine]
  have previous : highDigitAt (rows.getD (base+52) []) (scalarCarry (base+52)) 8=0 := by
    rw [highDigitAt_eq _ _ 8 index8]
    change (n+e)%10=0
    rw [nNine,eOne]
  have edge51 : edgeB width (base+52-1) (rows.getD (base+51) [])
      (rows.getD (base+52) [])=true := by
    have time : base+52-1=base+51 := by omega
    rw [time]
    simpa only [facts51.2.1] using
      actual_edge width rows hc (base+51) facts51.1
  have clock51 : clock (base+52-1)=0 := by rcases hb with rfl | rfl | rfl <;> decide
  have advance51 : advance (base+52-1)≠1 := by rcases hb with rfl | rfl | rfl <;> decide
  exact MovingColumnTrap.moving_no_trap width (base+52)
    (rows.getD (base+51) []) (rows.getD (base+52) []) (rows.getD (base+53) [])
    edge51 edge52 clock51 advance51 clock52 advance52 9 (by decide) hw9
    low9 eOne (by simpa only [facts52.2.1] using hCut) previous

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat) : Prop where
  prior : ∃ (j : Fin 3) (x y u t p s k r T l m n z R : Fin 19)
      (a b c A B C D E F G H aa bb cc dd ee mu nu : Fin 2),
    Terminal56SixSixteenSixteenTwoEighth.ActualProfile
      width rows base j x y u t p s k r T l m n z R
      a b c A B C D E F G H aa bb cc dd ee mu nu
  incoming : Terminal53FiveSixSevenIncoming.ActualProfile rows base
  width_nine : 9≤width
  q53 : (rows.getD (base+53) []).take 8=[12,10,5,6,7,6,4,10]
  cut53_eight : highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 8=0

theorem caps_phase56_six_sixteen_sixteen_two_twelve_closed_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (hSixteen : (rows.getD (base+56) []).getD 5 0=16)
    (hTwo : (rows.getD (base+55) []).getD 6 0=2) :
    ActualProfile width rows base := by
  obtain ⟨j,x,y,u,t,p,s,k,r,T,l,m,n,z,R,
    a,b,c,A,B,C,D,E,F,G,H,aa,bb,cc,dd,ee,mu,nu,profile⟩ :=
    Terminal56SixSixteenSixteenTwoEighth.caps_phase56_six_sixteen_sixteen_two_eighth_profile
      width rows hc base hb h56 h16 hSixteen hTwo
  obtain ⟨jOne,xSix,yFour,_⟩ := profile.middle
  have incoming : Terminal53FiveSixSevenIncoming.ActualProfile rows base := by
    rcases profile.prior.prior.selected with ⟨outside,_⟩ | ⟨_,_,_,middle⟩
    · omega
    · exact middle
  have hSix : (rows.getD (base+53) []).getD 5 0=6 :=
    profile.prior.prior.columns.source.xval.symm.trans xSix
  have hSeven : (rows.getD (base+53) []).getD 6 0=4 :=
    profile.prior.prior.columns.yval.symm.trans yFour
  have chosen : z.val=10 ∧ mu.val=0 := by
    rcases profile.eighth with ⟨hz,hmu,_⟩ | ⟨hz,hmu,_⟩
    · exact ⟨hz,hmu⟩
    · exact False.elim (profile_middle_twelve_excluded width rows hc base hb
        profile.width_nine incoming hSix hSeven
        (profile.earlier.zval.symm.trans hz)
        (profile.earlier.mucut.symm.trans hmu))
  have eqj : j=(1 : Fin 3) := Fin.ext jOne
  have q53 : (rows.getD (base+53) []).take 8=[12,10,5,6,7,6,4,10] := by
    simpa only [eqj,Terminal56SixSixteenSixthSource.source53,xSix,yFour,chosen.1]
      using profile.earlier.q53
  exact {
    prior := ⟨j,x,y,u,t,p,s,k,r,T,l,m,n,z,R,
      a,b,c,A,B,C,D,E,F,G,H,aa,bb,cc,dd,ee,mu,nu,profile⟩
    incoming := incoming
    width_nine := profile.width_nine
    q53 := q53
    cut53_eight := profile.earlier.mucut.symm.trans chosen.2 }

theorem caps_phase56_six_sixteen_sixteen_two_eighth_ten
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (hSixteen : (rows.getD (base+56) []).getD 5 0=16)
    (hTwo : (rows.getD (base+55) []).getD 6 0=2) :
    (rows.getD (base+53) []).take 8=[12,10,5,6,7,6,4,10] ∧
      highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 8=0 := by
  have profile := caps_phase56_six_sixteen_sixteen_two_twelve_closed_profile
    width rows hc base hb h56 h16 hSixteen hTwo
  exact ⟨profile.q53,profile.cut53_eight⟩

#print axioms profile_middle_twelve_excluded
#print axioms caps_phase56_six_sixteen_sixteen_two_twelve_closed_profile
#print axioms caps_phase56_six_sixteen_sixteen_two_eighth_ten
end W20ScalarT240.Terminal56SixSixteenSixteenTwoTwelveClosed
