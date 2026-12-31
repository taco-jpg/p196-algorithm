import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! Complete phase38/40/42/44 maps narrow the original D source.
The earlier phase30-to36 argument must supply the phase37 head range.
This file retains every map used; no finite-word enumeration is a premise.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse PhaseThirtyNinePrefixFilters
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581DPhaseThirtyEightFortyFourSourcePartition

private theorem nonempty_cons (L : List Nat) (hL : L≠[]) :
    ∃ x X, L=x::X := by
  cases L with
  | nil => exact False.elim (hL rfl)
  | cons x X => exact ⟨x,X,rfl⟩

private theorem aligned_head_ports
    (x l h j : Nat) (X : List Nat)
    (hSource : bounded (x::X)) (hImage : bounded (aligned (x::X) l h))
    (hh : h≤1) (hj : j≤1) :
    ∃ s q g G, s≤1 ∧ q≤1 ∧
      g=(x+l)%10+(x+s)%10 ∧
      exitCarry (x::X).reverse h=(x+s)/10 ∧
      aligned (x::X) l h=g::G ∧
      exitCarry (aligned (x::X) l h).reverse j=(g+q)/10 := by
  have hX : bounded X := fun y hy => hSource y (List.mem_cons_of_mem x hy)
  let s := exitCarry X.reverse h
  have hs : s≤1 := exit_bound X.reverse h hh
    (fun y hy => hX y (List.mem_reverse.mp hy))
  let g := (x+l)%10+(x+s)%10
  let G := aligned X ((x+l)/10) h
  have hWord : aligned (x::X) l h=g::G := by
    simp only [aligned_cons,g,G,s]
  have hG : bounded G := fun y hy => hImage y
    (by rw [hWord]; exact List.mem_cons_of_mem g hy)
  let q := exitCarry G.reverse j
  have hq : q≤1 := exit_bound G.reverse j hj
    (fun y hy => hG y (List.mem_reverse.mp hy))
  refine ⟨s,q,g,G,hs,hq,rfl,?_,hWord,?_⟩
  · simp only [List.reverse_cons,exit_append,exitCarry,s]
  · simp only [hWord,List.reverse_cons,exit_append,exitCarry,q]

private theorem eleven_twelve_sum_bounds
    (u r : Nat) (hu : 11≤u ∧ u≤12) (hr : r≤1) :
    3≤(u+1)%10+(u+r)%10 ∧ (u+1)%10+(u+r)%10≤6 := by
  have huCases : u=11 ∨ u=12 := by omega
  have hrCases : r=0 ∨ r=1 := by omega
  rcases huCases with rfl|rfl <;>
    rcases hrCases with rfl|rfl <;> decide

private theorem positive_nine_twelve_sum_bound
    (z r : Nat) (hLow : 9≤z) (hHigh : z≤12) (hr : r≤1)
    (hPositive : (z+r)/10=1) :
    (z+1)%10+(z+r)%10≤6 := by
  have hzCases : z=9 ∨ z=10 ∨ z=11 ∨ z=12 := by omega
  have hrCases : r=0 ∨ r=1 := by omega
  rcases hzCases with rfl|rfl|rfl|rfl <;>
    rcases hrCases with rfl|rfl
  · have hFalse : (0 : Nat)=1 := by
      simpa only [Nat.reduceAdd,Nat.reduceDiv] using hPositive
    omega
  all_goals decide

private theorem small_image_positive_output_bounds
    (g c : Nat) (hg : g≤6) (hc : c≤1) :
    3≤g%10+2+1+(g+c)/10 ∧ g%10+2+1+(g+c)/10≤9 := by
  have hMod : g%10=g := Nat.mod_eq_of_lt (by omega)
  have hDiv : (g+c)/10=0 := by omega
  rw [hMod,hDiv]
  omega

private theorem coefficient_three_source_cases
    (v c : Nat) (hv : v≤1) (hc : c≤1) :
    (2*(3+3)+v)%10+8+(2*(3+3)+v+c)/10=11 ∨
      (2*(3+3)+v)%10+8+(2*(3+3)+v+c)/10=12 := by
  have hvCases : v=0 ∨ v=1 := by omega
  have hcCases : c=0 ∨ c=1 := by omega
  rcases hvCases with rfl|rfl <;>
    rcases hcCases with rfl|rfl <;> decide

private theorem scalar_partition
    (z u t s p zeta mu a v rz ru rt rs rp cz cu ck cs g h j : Nat)
    (hzLower : 9≤z) (hzUpper : z≤12)
    (hrz : rz≤1) (hru : ru≤1) (hrt : rt≤1) (hrs : rs≤1) (hrp : rp≤1)
    (hcz : cz≤1) (hcu : cu≤1) (hck : ck≤1) (hcs : cs≤1)
    (hmuBit : mu≤1) (hvBit : v≤1)
    (hZeta : zeta=(z+rz)/10)
    (hg : g=(z+1)%10+(z+rz)%10)
    (hu : u=g%10+2+zeta+(g+cz)/10)
    (hMu : mu=(u+ru)/10) (hA : a=1+2*zeta+mu)
    (hh : h=(u+1)%10+(u+ru)%10)
    (ht : t=h%10+a+(h+cu)/10) (hV : v=(t+rt)/10)
    (hs : s=(2*(a+3)+v)%10+8+(2*(a+3)+v+ck)/10)
    (hSourceReverse : (s+rs)/10=1)
    (hj : j=(s+1)%10+(s+rs)%10)
    (hp : p=j%10+3+(j+cs)/10) (hTargetReverse : (p+rp)/10=0) :
    (zeta=0 ∧ mu=1 ∧ a=2 ∧ s=9) ∨
      (zeta=1 ∧ mu=0 ∧ a=3 ∧ (s=11 ∨ s=12)) := by
  have hzetaBit : zeta≤1 := by omega
  by_cases hzetaZero : zeta=0
  · have hzNine : z=9 ∧ rz=0 := by omega
    have hgNine : g=9 := by omega
    have huRange : 11≤u ∧ u≤12 := by omega
    have hmuOne : mu=1 := by omega
    have haTwo : a=2 := by omega
    have hhRange : 3≤h ∧ h≤6 := by
      rw [hh]
      exact eleven_twelve_sum_bounds u ru huRange hru
    have htRange : 5≤t ∧ t≤8 := by omega
    have hvZero : v=0 := by omega
    have hsNine : s=9 := by omega
    exact Or.inl ⟨hzetaZero,hmuOne,haTwo,hsNine⟩
  · have hzetaOne : zeta=1 := by omega
    have hgRange : g≤6 := by
      rw [hg]
      exact positive_nine_twelve_sum_bound z rz hzLower hzUpper hrz
        (hZeta.symm.trans hzetaOne)
    have huRange : 3≤u ∧ u≤9 := by
      rw [hu,hzetaOne]
      exact small_image_positive_output_bounds g cz hgRange hcz
    have hmuZero : mu=0 := by
      by_cases hZero : mu=0
      · exact hZero
      · have hmuOne : mu=1 := by omega
        have huNine : u=9 ∧ ru=1 := by omega
        have hhZero : h=0 := by omega
        have haFour : a=4 := by omega
        have htFour : t=4 := by omega
        have hvZero : v=0 := by omega
        have hsThirteen : s=13 := by omega
        have hjRange : 7≤j ∧ j≤8 := by omega
        have hpLower : 10≤p := by omega
        omega
    have haThree : a=3 := by omega
    have hsCases : s=11 ∨ s=12 := by
      rw [hs,haThree]
      exact coefficient_three_source_cases v ck hvBit hck
    exact Or.inr ⟨hzetaOne,hmuZero,haThree,hsCases⟩

structure CompleteWordData (Z U T S P : List Nat) (a : Nat) : Prop where
  bounded37 : bounded Z
  bounded39 : bounded U
  bounded41 : bounded T
  bounded43 : bounded S
  bounded45 : bounded P
  image38_bounded : bounded (aligned Z 1 0)
  image40_bounded : bounded (aligned U 1 1)
  image42_bounded : bounded (aligned T 0 1)
  image44_bounded : bounded (aligned S 1 0)
  nonempty37 : Z≠[]
  nonempty39 : U≠[]
  nonempty41 : T≠[]
  nonempty43 : S≠[]
  nonempty45 : P≠[]
  head37_lower : 9≤Z.headD 0
  head37_upper : Z.headD 0≤12
  coefficient40 : a=1+2*exitCarry Z.reverse 0+exitCarry U.reverse 1
  source43_reverse : exitCarry S.reverse 0=1
  target45_reverse : exitCarry P.reverse 1=0
  map38 : phase38Scan (aligned Z 1 0) 0
    (2+exitCarry Z.reverse 0+exitCarry (aligned Z 1 0).reverse 0)=U
  map40 : paddedScan (aligned U 1 1) 0 1
    (a+exitCarry (aligned U 1 1).reverse 1) 4=T++[10]
  map42 : paddedScan
    ((2*(a+3)+exitCarry T.reverse 1)::aligned T 0 1) 0 0
    (8+exitCarry ((2*(a+3)+exitCarry T.reverse 1)::aligned T 0 1).reverse 0)
    2=S++[4]
  map44 : paddedScan (aligned S 1 0) 0 0
    (3+exitCarry (aligned S 1 0).reverse 0) 8=P++[16]

theorem phase38_phase44_source_partition
    (Z U T S P : List Nat) (a : Nat)
    (hData : CompleteWordData Z U T S P a) :
    (exitCarry Z.reverse 0=0 ∧ exitCarry U.reverse 1=1 ∧
      a=2 ∧ S.headD 0=9) ∨
    (exitCarry Z.reverse 0=1 ∧ exitCarry U.reverse 1=0 ∧
      a=3 ∧ (S.headD 0=11 ∨ S.headD 0=12)) := by
  obtain ⟨z,Z0,rfl⟩ := nonempty_cons Z hData.nonempty37
  obtain ⟨u,U0,rfl⟩ := nonempty_cons U hData.nonempty39
  obtain ⟨t,T0,rfl⟩ := nonempty_cons T hData.nonempty41
  obtain ⟨s,S0,rfl⟩ := nonempty_cons S hData.nonempty43
  obtain ⟨p,P0,rfl⟩ := nonempty_cons P hData.nonempty45
  obtain ⟨rz,cz,g,G,hrz,hcz,hg,hZeta,hWord38,hRev38⟩ :=
    aligned_head_ports z 1 0 0 Z0 hData.bounded37 hData.image38_bounded
      (by decide) (by decide)
  obtain ⟨ru,cu,h,H,hru,hcu,hh,hMu,hWord40,hRev40⟩ :=
    aligned_head_ports u 1 1 1 U0 hData.bounded39 hData.image40_bounded
      (by decide) (by decide)
  obtain ⟨rs,cs,j,J,hrs,hcs,hj,hSr,hWord44,hRev44⟩ :=
    aligned_head_ports s 1 0 0 S0 hData.bounded43 hData.image44_bounded
      (by decide) (by decide)
  let zeta := exitCarry (z::Z0).reverse 0
  let mu := exitCarry (u::U0).reverse 1
  let v := exitCarry (t::T0).reverse 1
  let rt := exitCarry T0.reverse 1
  let rp := exitCarry P0.reverse 1
  let ck := exitCarry (aligned (t::T0) 0 1).reverse 0
  have hT0 : bounded T0 := fun x hx =>
    hData.bounded41 x (List.mem_cons_of_mem t hx)
  have hP0 : bounded P0 := fun x hx =>
    hData.bounded45 x (List.mem_cons_of_mem p hx)
  have hrt : rt≤1 := exit_bound T0.reverse 1 (by decide)
    (fun x hx => hT0 x (List.mem_reverse.mp hx))
  have hrp : rp≤1 := exit_bound P0.reverse 1 (by decide)
    (fun x hx => hP0 x (List.mem_reverse.mp hx))
  have hck : ck≤1 := exit_bound (aligned (t::T0) 0 1).reverse 0 (by decide)
    (fun x hx => hData.image42_bounded x (List.mem_reverse.mp hx))
  have hmuBit : mu≤1 := exit_bound (u::U0).reverse 1 (by decide)
    (fun x hx => hData.bounded39 x (List.mem_reverse.mp hx))
  have hvBit : v≤1 := exit_bound (t::T0).reverse 1 (by decide)
    (fun x hx => hData.bounded41 x (List.mem_reverse.mp hx))
  have hV : v=(t+rt)/10 := by
    simp only [v,rt,List.reverse_cons,exit_append,exitCarry]
  have hPReverse : (p+rp)/10=0 := by
    simpa only [rp,List.reverse_cons,exit_append,exitCarry]
      using hData.target45_reverse
  have hSourceReverse : (s+rs)/10=1 :=
    hSr.symm.trans hData.source43_reverse
  have h38Head : g%10+(2+zeta+(g+cz)/10)=u := by
    have hx := congrArg (fun L : List Nat => L.headD 0) hData.map38
    rw [hRev38,hWord38,phase38_scan_cons] at hx
    simpa only [List.headD_cons,Nat.add_zero,zeta] using hx
  have h40Head : h%10+(a+(h+cu)/10)=t := by
    have hx := congrArg (fun L : List Nat => L.headD 0) hData.map40
    rw [hRev40,hWord40,padded_scan_cons] at hx
    simpa only [List.cons_append,List.headD_cons,Nat.add_zero] using hx
  have h42Head :
      (2*(a+3)+v)%10+(8+(2*(a+3)+v+ck)/10)=s := by
    have hx := congrArg (fun L : List Nat => L.headD 0) hData.map42
    simpa only [padded_scan_cons,List.cons_append,List.headD_cons,
      List.reverse_cons,exit_append,exitCarry,Nat.add_zero,v,ck] using hx
  have h44Head : j%10+(3+(j+cs)/10)=p := by
    have hx := congrArg (fun L : List Nat => L.headD 0) hData.map44
    rw [hRev44,hWord44,padded_scan_cons] at hx
    simpa only [List.cons_append,List.headD_cons,Nat.add_zero] using hx
  have hULinear : u=g%10+2+zeta+(g+cz)/10 := by omega
  have hTLinear : t=h%10+a+(h+cu)/10 := by omega
  have hSLinear : s=(2*(a+3)+v)%10+8+(2*(a+3)+v+ck)/10 := by omega
  have hPLinear : p=j%10+3+(j+cs)/10 := by omega
  have hResult := scalar_partition z u t s p zeta mu a v
    rz ru rt rs rp cz cu ck cs g h j
    hData.head37_lower hData.head37_upper
    hrz hru hrt hrs hrp hcz hcu hck hcs hmuBit hvBit
    hZeta hg hULinear hMu hData.coefficient40 hh hTLinear hV hSLinear
    hSourceReverse hj hPLinear hPReverse
  simpa only [zeta,mu,List.headD_cons] using hResult

theorem phase38_phase44_source_nine_excluded_partition
    (Z U T S P : List Nat) (a : Nat)
    (hData : CompleteWordData Z U T S P a) (hNine : S.headD 0≠9) :
    exitCarry Z.reverse 0=1 ∧ exitCarry U.reverse 1=0 ∧
      a=3 ∧ (S.headD 0=11 ∨ S.headD 0=12) := by
  rcases phase38_phase44_source_partition Z U T S P a hData with h|h
  · exact False.elim (hNine h.2.2.2)
  · exact h

end B581DPhaseThirtyEightFortyFourSourcePartition
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.B581DPhaseThirtyEightFortyFourSourcePartition.phase38_phase44_source_partition
#print axioms UniformCapLeftTailDynamics.B581DPhaseThirtyEightFortyFourSourcePartition.phase38_phase44_source_nine_excluded_partition
