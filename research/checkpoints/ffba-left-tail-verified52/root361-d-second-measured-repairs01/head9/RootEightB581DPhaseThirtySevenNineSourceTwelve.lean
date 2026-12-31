import P196.UniformCapLeftTailDynamics.RootEightB581DPhaseThirtyEightFortyFourSourcePartition

/-! Complete-map head9 to source12 bridge.
The full earlier record and the terminal10 nonempty guard are retained.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse PhaseThirtyNinePrefixFilters
open B581DPhaseThirtyEightFortyFourSourcePartition
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581DPhaseThirtySevenNineSourceTwelve

private theorem bit_decimal (c : Nat) (hc : c≤1) :
    c/10=0 ∧ c%10=c := by
  constructor <;> omega

private theorem nine_positive_tail (r : Nat) (hr : r≤1)
    (h : (9+r)/10=1) : r=1 := by
  omega

private theorem three_head_scalars (r q : Nat) (hr : r≤1) (hq : q≤1) :
    (3+1)%10+(3+r)%10=7+r ∧
    (7+r)%10+3=10+r ∧
    (7+r)/10=0 ∧
    (7+r+q)/10=0 ∧
    (7+r+q)%10=7+r+q := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> omega

private theorem ten_positive_reverse (r b : Nat) (hr : r≤1) (hb : b≤1) :
    (10+r+b)/10=1 := by
  omega

private theorem thirteen_border (k : Nat) (hk : k≤1) :
    (13+k)/10=1 ∧ (13+k)%10=3+k := by
  constructor <;> omega

structure HeadNineSourceTwelveData
    (Z U T S P : List Nat) (a : Nat) : Prop where
  earlier : CompleteWordData Z U T S P a
  head37 : Z.headD 0=9
  head43_not_nine : S.headD 0≠9
  reverse37 : exitCarry Z.reverse 0=1
  reverse39 : exitCarry U.reverse 1=0
  coefficient40_three : a=3
  word37 : Z=9::Z.tail
  tail37_reverse : exitCarry Z.tail.reverse 0=1
  image38_word : aligned Z 1 0=0::aligned Z.tail 1 0
  image38_reverse : exitCarry (aligned Z 1 0).reverse 0=0
  image38_tail_bounded : bounded (aligned Z.tail 1 0)
  image38_tail_bit : exitCarry (aligned Z.tail 1 0).reverse 0≤1
  word39 : U=3::U.tail
  tail39_bounded : bounded U.tail
  tail39_bit : exitCarry U.tail.reverse 1≤1
  image40_word : aligned U 1 1=(7+exitCarry U.tail.reverse 1)::aligned U.tail 0 1
  image40_reverse : exitCarry (aligned U 1 1).reverse 1=0
  image40_tail_bounded : bounded (aligned U.tail 0 1)
  image40_tail_bit : exitCarry (aligned U.tail 0 1).reverse 1≤1
  word41 : T=(10+exitCarry U.tail.reverse 1)::T.tail
  reverse41 : exitCarry T.reverse 1=1
  image42_bit : exitCarry (aligned T 0 1).reverse 0≤1
  prefix42_word : (2*(a+3)+exitCarry T.reverse 1)::aligned T 0 1=
    13::aligned T 0 1
  prefix42_reverse :
    exitCarry ((2*(a+3)+exitCarry T.reverse 1)::aligned T 0 1).reverse 0=1
  word43 : S=12::S.tail
  head43 : S.headD 0=12
  map38_tail : phase38Scan (aligned Z.tail 1 0) 0
    (exitCarry (aligned Z.tail 1 0).reverse 0)=U.tail
  map40_tail : paddedScan (aligned U.tail 0 1) 0 1
    (7+exitCarry U.tail.reverse 1+exitCarry (aligned U.tail 0 1).reverse 1)
    4=T.tail++[10]
  map42_tail : paddedScan (aligned T 0 1) 1 0
    (3+exitCarry (aligned T 0 1).reverse 0) 2=S.tail++[4]

theorem phase37_head_nine_source_twelve
    (Z U T S P : List Nat) (a : Nat)
    (hData : CompleteWordData Z U T S P a)
    (hHead : Z.headD 0=9) (hNine : S.headD 0≠9) :
    HeadNineSourceTwelveData Z U T S P a := by
  obtain ⟨z,Z0,rfl⟩ := List.exists_cons_of_ne_nil hData.nonempty37
  obtain ⟨u,U0,rfl⟩ := List.exists_cons_of_ne_nil hData.nonempty39
  obtain ⟨t,T0,rfl⟩ := List.exists_cons_of_ne_nil hData.nonempty41
  obtain ⟨s,S0,rfl⟩ := List.exists_cons_of_ne_nil hData.nonempty43
  have hz : z=9 := by simpa only [List.headD_cons] using hHead
  subst z
  obtain ⟨hZReverse,hUReverse,ha,_⟩ :=
    phase38_phase44_source_nine_excluded_partition
      (9::Z0) (u::U0) (t::T0) (s::S0) P a hData hNine
  subst a
  have hZ0 : bounded Z0 := fun n hn =>
    hData.bounded37 n (List.mem_cons_of_mem 9 hn)
  let rz := exitCarry Z0.reverse 0
  have hrz : rz≤1 := exit_bound Z0.reverse 0 (by decide)
    (fun n hn => hZ0 n (List.mem_reverse.mp hn))
  have hSource : (9+rz)/10=1 := by
    simpa only [List.reverse_cons,exit_append,exitCarry,rz] using hZReverse
  have hrzOne : rz=1 := nine_positive_tail rz hrz hSource
  let G := aligned Z0 1 0
  have hImage38 : aligned (9::Z0) 1 0=0::G := by
    rw [aligned_cons]
    change ((9+1)%10+(9+rz)%10)::aligned Z0 ((9+1)/10) 0=0::G
    simp only [hrzOne,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,G]
  have hG : bounded G := fun n hn => hData.image38_bounded n
    (by rw [hImage38]; exact List.mem_cons_of_mem 0 hn)
  let k38 := exitCarry G.reverse 0
  have hk38 : k38≤1 := exit_bound G.reverse 0 (by decide)
    (fun n hn => hG n (List.mem_reverse.mp hn))
  have hK38 := bit_decimal k38 hk38
  have hImage38Zero : exitCarry (aligned (9::Z0) 1 0).reverse 0=0 := by
    simpa only [hImage38,List.reverse_cons,exit_append,exitCarry,Nat.zero_add,k38]
      using hK38.1
  have hFull38 : 3::phase38Scan G 0 k38=u::U0 := by
    have hh := hData.map38
    rw [hZReverse,hImage38Zero,hImage38,phase38_scan_cons] at hh
    simp only [Nat.zero_add,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hh
    change 3::phase38Scan G 0 (k38%10)=u::U0 at hh
    simpa only [hK38.2] using hh
  have hu : u=3 := by
    simpa only [List.headD_cons] using
      (congrArg (fun L : List Nat => L.headD 0) hFull38).symm
  subst u
  have hTail38 : phase38Scan G 0 k38=U0 := congrArg List.tail hFull38
  have hU0 : bounded U0 := fun n hn =>
    hData.bounded39 n (List.mem_cons_of_mem 3 hn)
  let r := exitCarry U0.reverse 1
  have hr : r≤1 := exit_bound U0.reverse 1 (by decide)
    (fun n hn => hU0 n (List.mem_reverse.mp hn))
  let H := aligned U0 0 1
  have hHeadImage := (three_head_scalars r 0 hr (by decide)).1
  have hImage40 : aligned (3::U0) 1 1=(7+r)::H := by
    rw [aligned_cons]
    change ((3+1)%10+(3+r)%10)::aligned U0 ((3+1)/10) 1=(7+r)::H
    simpa only [hHeadImage,Nat.reduceAdd,Nat.reduceDiv,H]
  have hH : bounded H := fun n hn => hData.image40_bounded n
    (by rw [hImage40]; exact List.mem_cons_of_mem (7+r) hn)
  let q := exitCarry H.reverse 1
  have hq : q≤1 := exit_bound H.reverse 1 (by decide)
    (fun n hn => hH n (List.mem_reverse.mp hn))
  obtain ⟨_,hHead40,hDiv40,hOwn40,hMod40⟩ := three_head_scalars r q hr hq
  have hImage40Zero : exitCarry (aligned (3::U0) 1 1).reverse 1=0 := by
    simpa only [hImage40,List.reverse_cons,exit_append,exitCarry,q] using hOwn40
  have hFull40 : (10+r)::paddedScan H 0 1 (7+r+q) 4=t::(T0++[10]) := by
    have hh := hData.map40
    rw [hImage40Zero,hImage40,padded_scan_cons] at hh
    simp only [Nat.add_zero,List.cons_append] at hh
    change ((7+r)%10+3)::paddedScan H ((7+r)/10) 1
      ((7+r+q)%10) 4=t::(T0++[10]) at hh
    simpa only [hHead40,hDiv40,hMod40] using hh
  have ht : t=10+r := by
    simpa only [List.headD_cons] using
      (congrArg (fun L : List Nat => L.headD 0) hFull40).symm
  subst t
  have hTail40 : paddedScan H 0 1 (7+r+q) 4=T0++[10] :=
    congrArg List.tail hFull40
  have hT0 : bounded T0 := fun n hn =>
    hData.bounded41 n (List.mem_cons_of_mem (10+r) hn)
  let b := exitCarry T0.reverse 1
  have hb : b≤1 := exit_bound T0.reverse 1 (by decide)
    (fun n hn => hT0 n (List.mem_reverse.mp hn))
  have hTQuotient : (10+r+b)/10=1 := ten_positive_reverse r b hr hb
  have hTReverse : exitCarry ((10+r)::T0).reverse 1=1 := by
    simpa only [List.reverse_cons,exit_append,exitCarry,b] using hTQuotient
  let J := aligned ((10+r)::T0) 0 1
  let k42 := exitCarry J.reverse 0
  have hk42 : k42≤1 := exit_bound J.reverse 0 (by decide)
    (fun n hn => hData.image42_bounded n (List.mem_reverse.mp hn))
  have hThirteen := thirteen_border k42 hk42
  have hPrefix42 :
      (2*(3+3)+exitCarry ((10+r)::T0).reverse 1)::aligned ((10+r)::T0) 0 1=
        13::J := by
    simp only [hTReverse,Nat.reduceAdd,Nat.reduceMul,J]
  have hPrefix42Reverse :
      exitCarry ((2*(3+3)+exitCarry ((10+r)::T0).reverse 1)::
        aligned ((10+r)::T0) 0 1).reverse 0=1 := by
    rw [hPrefix42,List.reverse_cons,exit_append]
    change (13+k42)/10=1
    exact hThirteen.1
  have hFull42 : 12::paddedScan J 1 0 (3+k42) 2=s::(S0++[4]) := by
    have hh := hData.map42
    rw [hPrefix42Reverse,hPrefix42,padded_scan_cons] at hh
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,List.cons_append] at hh
    change 12::paddedScan J 1 0 ((13+k42)%10) 2=s::(S0++[4]) at hh
    simpa only [hThirteen.2] using hh
  have hs : s=12 := by
    simpa only [List.headD_cons] using
      (congrArg (fun L : List Nat => L.headD 0) hFull42).symm
  subst s
  have hTail42 : paddedScan J 1 0 (3+k42) 2=S0++[4] :=
    congrArg List.tail hFull42
  exact
    { earlier := hData
      head37 := rfl
      head43_not_nine := hNine
      reverse37 := hZReverse
      reverse39 := hUReverse
      coefficient40_three := rfl
      word37 := rfl
      tail37_reverse := by simpa only [List.tail_cons,rz] using hrzOne
      image38_word := by simpa only [List.tail_cons,G] using hImage38
      image38_reverse := hImage38Zero
      image38_tail_bounded := by simpa only [List.tail_cons,G] using hG
      image38_tail_bit := by simpa only [List.tail_cons,G,k38] using hk38
      word39 := rfl
      tail39_bounded := hU0
      tail39_bit := hr
      image40_word := by simpa only [List.tail_cons,H,r] using hImage40
      image40_reverse := hImage40Zero
      image40_tail_bounded := by simpa only [List.tail_cons,H] using hH
      image40_tail_bit := by simpa only [List.tail_cons,H,q] using hq
      word41 := rfl
      reverse41 := hTReverse
      image42_bit := hk42
      prefix42_word := by simpa only [J] using hPrefix42
      prefix42_reverse := hPrefix42Reverse
      word43 := rfl
      head43 := rfl
      map38_tail := by simpa only [List.tail_cons,G,k38] using hTail38
      map40_tail := by simpa only [List.tail_cons,H,r,q] using hTail40
      map42_tail := by simpa only [List.tail_cons,J,k42] using hTail42 }

end B581DPhaseThirtySevenNineSourceTwelve
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.B581DPhaseThirtySevenNineSourceTwelve.phase37_head_nine_source_twelve
