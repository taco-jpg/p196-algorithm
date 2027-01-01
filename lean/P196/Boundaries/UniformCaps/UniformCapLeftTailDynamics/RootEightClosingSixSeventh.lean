import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightClosingSixCoupling
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightClosingSixSeventhEdges

/-! A shared closing/opening restriction on the next inward coefficient.
Every prefix carry is taken from the same original returning family. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformLeftTemporal N76UniformLeftTailTemporal
open UniformCapLeftTailTriples OpeningSixthInternal OpeningThirdInternal
open ClosingSixCoupling

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

private theorem twelve_predecessor (v n a c : Nat)
    (hv : v=3 ∨ v=12) (hn : n≤18) (ha : a≤1) (hc : c≤1)
    (hout : 12=(v+(n+a)/10)%10+(n+(v+c)/10)%10) :
    (n=9 ∧ v=3 ∧ a=0) ∨ n=18 := by
  have hncase : n≤8 ∨ n=9 ∨ 10≤n := by omega
  rcases hv with rfl|rfl
  · have hq : (3+c)/10=0 := by omega
    rw [hq,Nat.add_zero] at hout
    rcases hncase with hn8|hn9|hn10
    · have hl : (n+a)/10=0 := by omega
      have hm : n%10=n := Nat.mod_eq_of_lt (by omega)
      rw [hl,hm] at hout
      change 12=3+n at hout
      omega
    · subst n
      have hl : (9+a)/10=a := by omega
      have hm : (3+a)%10=3+a := Nat.mod_eq_of_lt (by omega)
      rw [hl,hm] at hout
      change 12=3+a+9 at hout
      exact Or.inl ⟨rfl,rfl,by omega⟩
    · have hl : (n+a)/10=1 := by omega
      have hm : n%10=n-10 := by omega
      rw [hl,hm] at hout
      change 12=4+(n-10) at hout
      exact Or.inr (by omega)
  · have hq : (12+c)/10=1 := by omega
    rw [hq] at hout
    rcases hncase with hn8|hn9|hn10
    · have hl : (n+a)/10=0 := by omega
      have hm : (n+1)%10=n+1 := Nat.mod_eq_of_lt (by omega)
      rw [hl,hm] at hout
      change 12=2+(n+1) at hout
      omega
    · subst n
      have hl : (9+a)/10=a := by omega
      have hm : (12+a)%10=2+a := by omega
      rw [hl,hm] at hout
      change 12=2+a+0 at hout
      omega
    · have hl : (n+a)/10=1 := by omega
      have hm : (n+1)%10=n-9 := by omega
      rw [hl,hm] at hout
      change 12=3+(n-9) at hout
      exact Or.inr (by omega)


private theorem sixth_low_digit_bound (v n p b c : Nat)
    (hv : v=3 ∨ v=12) (hn : n≤18) (hp : p≤18)
    (hb : b≤1) (hc : c≤1)
    (hfour : 12=(v+(n+(p+b)/10)/10)%10+(n+(v+c)/10)%10)
    (hfifth : 15=(n+(p+b)/10)%10+(p+(n+(v+c)/10)/10)%10) :
    (p+b)%10≤7 := by
  have ha : (p+b)/10≤1 := by omega
  have hcase := twelve_predecessor v n ((p+b)/10) c hv hn ha hc hfour
  rcases hcase with ⟨rfl,rfl,ha0⟩ | hn18
  · have hc0 : (3+c)/10=0 := by omega
    rw [ha0,hc0] at hfifth
    change 15=9+p%10 at hfifth
    have hplt : p<10 := by omega
    rw [Nat.mod_eq_of_lt hplt] at hfifth
    have hp6 : p=6 := by omega
    subst p
    have hm : (6+b)%10=6+b := Nat.mod_eq_of_lt (by omega)
    rw [hm]
    omega
  · subst n
    have hvbound : v≤12 := by rcases hv with rfl|rfl <;> omega
    have hvq : (v+c)/10≤1 := by omega
    have hd : (18+(v+c)/10)/10=1 := by omega
    rw [hd] at hfifth
    by_cases ha0 : (p+b)/10=0
    · rw [ha0] at hfifth
      change 15=8+(p+1)%10 at hfifth
      have hp9 : p≤9 := by omega
      have hp8 : p≤8 := by
        by_cases hpEq : p=9
        · subst p
          change 15=8 at hfifth
          omega
        · omega
      have hm : (p+1)%10=p+1 := Nat.mod_eq_of_lt (by omega)
      rw [hm] at hfifth
      have hp6 : p=6 := by omega
      subst p
      have hm' : (6+b)%10=6+b := Nat.mod_eq_of_lt (by omega)
      rw [hm']
      omega
    · have ha1 : (p+b)/10=1 := by omega
      rw [ha1] at hfifth
      change 15=9+(p+1)%10 at hfifth
      have hp9 : 9≤p := by omega
      have hp10 : 10≤p := by
        by_cases hpEq : p=9
        · subst p
          change 15=9 at hfifth
          omega
        · omega
      have hm : (p+1)%10=p-9 := by omega
      rw [hm] at hfifth
      have hp15 : p=15 := by omega
      subst p
      have hm' : (15+b)%10=5+b := by omega
      rw [hm']
      omega

private theorem root_seventh_bound (t b : Nat)
    (ht : t≤16) (hb : b≤1) (hin : (t+b)/10=1) :
    (t+b)%10+(t+1)%10≤14 := by
  have ht9 : 9≤t := by omega
  by_cases he : t=9
  · subst t
    have hb1 : b=1 := by omega
    simp [hb1]
  · have ht10 : 10≤t := by omega
    have hl : (t+b)%10=t+b-10 := by omega
    have hh : (t+1)%10=t-9 := by omega
    rw [hl,hh]
    omega

private theorem high_opening_seventh_mask (r a b : Nat)
    (hr : r≤14) (ha : a≤1) (hb : b≤1)
    (hin : (2+(r+a)/10+(r+1)%10+b)/10=1) :
    r∈[6,7,8] := by
  by_cases hsmall : r≤8
  · have hq : (r+a)/10=0 := by omega
    have hm : (r+1)%10=r+1 := Nat.mod_eq_of_lt (by omega)
    rw [hq,hm] at hin
    simp only [List.mem_cons,List.mem_nil_iff,or_false]
    omega
  · by_cases he : r=9
    · subst r
      have hq : (9+a)/10≤1 := by omega
      change (2+(9+a)/10+0+b)/10=1 at hin
      omega
    · have hr10 : 10≤r := by omega
      have hq : (r+a)/10=1 := by omega
      have hm : (r+1)%10=r-9 := by omega
      rw [hq,hm] at hin
      omega

private theorem opening_prefix_last (P : List Nat) (hne : P≠[]) :
    (openingPrefix P).getLastD 0 =
      2+exitCarry P 1+(P.getLastD 0+1)%10 := by
  have hs := opening_split_last P hne
  have hr : (openingPrefix P).getLastD 0 =
      (openingPrefix P).reverse.headD 0 := by
    simp only [List.getLastD_eq_getLast?,List.headD_eq_head?_getD,List.head?_reverse]
  rw [hr]
  unfold openingPrefix
  rw [List.reverse_zipWith (by simp [digits_length])]
  simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
    List.reverse_reverse,List.nil_append,List.singleton_append]
  have hhigh : digits P.reverse 1 =
      (P.getLastD 0+1)%10::
        digits P.dropLast.reverse ((P.getLastD 0+1)/10) := by
    simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.singleton_append,digits] using
      congrArg (fun L => digits L.reverse 1) hs
  rw [hhigh]
  simp only [List.cons_append,List.zipWith_cons_cons,List.headD_cons]

private theorem actual_closing_sixth_bound
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P0 : List Nat) (hroot : Q 0=P0++[12,6,0,8,6,2])
    (S : List Nat) (hSne : S≠[])
    (hrow : Q 227=(6::S)++[15,12,9,13,12]) :
    S.getLastD 0≤16 := by
  have hroot8 : Q 0=(P0++[12,6,0])++[8,6,2] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hroot
  have hwidth : 6≤(Q 0).length := by
    rw [hroot]
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have hw226 : 6≤(Q 226).length := by
    rw [returning_left_constant_width 0 Q h 226 (by decide)]
    exact hwidth
  have hpne : prefix5 (Q 226)≠[] := by
    intro he
    have hh := congrArg List.length he
    simp only [prefix5,prefix4,prefix3,List.length_dropLast,List.length_nil] at hh
    omega
  let A := (prefix5 (Q 226)).dropLast
  let p := (prefix5 (Q 226)).getLastD 0
  let n := tail4 (Q 226)
  let v := tail3 (Q 226)
  let w := tail2 (Q 226)
  let z := tail1 (Q 226)
  let x := tail0 (Q 226)
  let b := exitCarry A 0
  let c := (w+(z+(x+1)/10)/10)/10
  have hs5 := opening_split_last (prefix5 (Q 226)) hpne
  have hsource : Q 226=A++[p,n,v,w,z,x] := by
    have he := split_five (Q 226) (by omega)
    rw [hs5] at he
    simpa only [A,p,n,v,w,z,x,List.append_assoc,List.cons_append,List.nil_append] using he
  have hSsplit := opening_split_last S hSne
  have htarget : Q 227=(6::S.dropLast)++[S.getLastD 0,15,12,9,13,12] := by
    rw [hSsplit] at hrow
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hrow
  have he := h 226 (by decide)
  change Accept (leftFrame (tableFrame 74) 1 5 10)
    (Q 226++[14,14]) (Q 227++[10,10]) at he
  rw [hsource,htarget] at he
  have hA : bounded A := by
    intro y hy
    exact he.1 y (List.mem_append_left _ (List.mem_append_left _ hy))
  have hp : p≤18 := he.1 _ (by simp)
  have hn : n≤18 := he.1 _ (by simp)
  have hx : x≤18 := he.1 _ (by simp)
  have hz : z≤18 := he.1 _ (by simp)
  have hw : w≤18 := he.1 _ (by simp)
  have hb : b≤1 := exit_bound A 0 (by decide) hA
  have hlist : ∀ y∈[x,z,w],y≤18 := by
    intro y hy
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hy
    rcases hy with rfl|rfl|rfl
    · exact hx
    · exact hz
    · exact hw
  have hc : c≤1 := by
    have hec := exit_bound [x,z,w] 1 (by decide) hlist
    simpa only [c,exitCarry] using hec
  have hpre := returning_left_root_eight_preclosing_data Q h (P0++[12,6,0]) hroot8
  have hv : v=3 ∨ v=12 := hpre.2.2.2.1
  have hf := returning_four_tail 0 Q h (by omega) 226 (by decide)
  change FourTailStep true false 14 n v w z x
    (exitCarry (prefix5 (Q 226)) 0)
    (tail3 (Q 227)) (tail2 (Q 227)) (tail1 (Q 227)) (tail0 (Q 227)) at hf
  have ht3 : tail3 (Q 227)=12 := by
    rw [htarget]
    simpa only [tail3,prefix3,List.dropLast_append_cons,List.dropLast_cons₂,
      List.dropLast_single,List.append_nil,List.append_assoc] using
      (List.getLastD_concat (l := (6::S.dropLast)++[S.getLastD 0,15])
        (a := 0) (b := 12))
  have hfour := hf.2.2.2.2
  change tail3 (Q 227)=
    (v+(n+exitCarry (prefix5 (Q 226)) 0)/10)%10+(n+(v+c)/10)%10 at hfour
  have ha : exitCarry (prefix5 (Q 226)) 0=(p+b)/10 := by
    rw [hs5]
    simp only [exit_append,exitCarry,A,p,b]
  rw [ht3,ha] at hfour
  have hr := phase226_two_inward_operands A (6::S.dropLast)
    p n v w z x (S.getLastD 0) 15 12
    (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using he)
  have h5 := hr.1
  change 15=(n+(p+b)/10)%10+(p+(n+(v+c)/10)/10)%10 at h5
  have hlow := sixth_low_digit_bound v n p b c hv hn hp hb hc hfour h5
  obtain ⟨q,hq,ht⟩ := hr.2
  change S.getLastD 0=(p+b)%10+q at ht
  rw [ht]
  exact Nat.add_le_add hlow hq


/-- The actual closing sixth cell bounds the root seventh cell. A high
opening prefix-five exit further restricts that same seventh cell. No
head17 premise or independently replaced returning cap is used. -/
theorem returning_left_root_eight_fifth_six_twelve_seventh
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P0 : List Nat) (hroot : Q 0=P0++[12,6,0,8,6,2]) :
    P0≠[] ∧ (prefix5 (Q 227)).getLastD 0≤16 ∧
      P0.getLastD 0≤14 ∧
      (exitCarry (prefix5 (Q 1)) (tableFrame 1).lowIn=1 →
        P0.getLastD 0∈[6,7,8]) := by
  obtain ⟨S,hrow,hS,hSL,_,hP,hrow1,hPB,hRB⟩ :=
    returning_left_root_eight_fifth_six_twelve_prefix_coupling Q h P0 hroot
  have hSne : S≠[] := by
    intro he
    rw [he] at hSL
    change 0=1 at hSL
    omega
  have htbound := actual_closing_sixth_bound Q h P0 hroot S hSne hrow
  let B := S.dropLast
  let t := S.getLastD 0
  let beta := exitCarry B 0
  have hs := opening_split_last S hSne
  have hB : bounded B := by
    intro y hy
    apply hS y
    rw [hs]
    exact List.mem_append_left _ hy
  have hbeta : beta≤1 := exit_bound B 0 (by decide) hB
  have htport : (t+beta)/10=1 := by
    rw [hs,exit_append] at hSL
    exact hSL
  have hPform : P0=aligned B 0 ((t+1)/10)++
      [(t+beta)%10+(t+1)%10] := by
    rw [hP,hs,aligned_append]
    simp [N152CarrySeparation.NeutralRunInverse.aligned,digits,exitCarry,B,t,beta]
  have hPne : P0≠[] := by
    intro he
    rw [he] at hPform
    have hl := congrArg List.length hPform
    simp only [List.length_nil,List.length_append,List.length_cons] at hl
    omega
  have hlast : P0.getLastD 0=(t+beta)%10+(t+1)%10 := by
    rw [hPform]
    exact List.getLastD_concat
  have hseventh : P0.getLastD 0≤14 := by
    rw [hlast]
    exact root_seventh_bound t beta htbound hbeta htport
  have hactualt : (prefix5 (Q 227)).getLastD 0=t := by
    rw [hrow,hs]
    simpa only [prefix5,prefix4,prefix3,List.dropLast_append_cons,
      List.dropLast_cons₂,List.dropLast_single,List.append_nil,t] using
      (List.getLastD_concat (l := 6::S.dropLast) (a := 0) (b := S.getLastD 0))
  refine ⟨hPne,?_,hseventh,?_⟩
  · rw [hactualt]
    exact htbound
  · intro hopening
    let R := openingPrefix P0
    have hRne : R≠[] := by
      intro he
      have hl := congrArg List.length he
      simp [R,openingPrefix,digits_length] at hl
    have hRsplit := opening_split_last R hRne
    have hPsplit := opening_split_last P0 hPne
    let a := exitCarry P0.dropLast 1
    let b := exitCarry R.dropLast 1
    have hPdrop : bounded P0.dropLast := by
      intro y hy
      apply hPB y
      rw [hPsplit]
      exact List.mem_append_left _ hy
    have hRdrop : bounded R.dropLast := by
      intro y hy
      apply hRB y
      change y∈R
      rw [hRsplit]
      exact List.mem_append_left _ hy
    have ha : a≤1 := exit_bound _ 1 (by decide) hPdrop
    have hb : b≤1 := exit_bound _ 1 (by decide) hRdrop
    have hprefix : prefix5 (Q 1)=openingPrefix P0 := by
      rw [hrow1]
      simp [prefix5,prefix4,prefix3,List.dropLast_append_cons]
    have hRport : exitCarry R 1=1 := by
      rw [hprefix] at hopening
      exact hopening
    have hPport : exitCarry P0 1=(P0.getLastD 0+a)/10 := by
      simpa only [exit_append,exitCarry,a] using
        congrArg (fun L => exitCarry L 1) hPsplit
    rw [hRsplit,exit_append] at hRport
    change ((openingPrefix P0).getLastD 0+b)/10=1 at hRport
    rw [opening_prefix_last P0 hPne,hPport] at hRport
    exact high_opening_seventh_mask (P0.getLastD 0) a b
      hseventh ha hb hRport

theorem checked_left_root_eight_fifth_six_twelve_seventh
    (rows : List (List Nat)) (h : leftRowsB 0 rows=true)
    (P0 : List Nat) (hroot : rowFn rows 0=P0++[12,6,0,8,6,2]) :
    P0≠[] ∧ (prefix5 (rowFn rows 227)).getLastD 0≤16 ∧
      P0.getLastD 0≤14 ∧
      (exitCarry (prefix5 (rowFn rows 1)) (tableFrame 1).lowIn=1 →
        P0.getLastD 0∈[6,7,8]) :=
  returning_left_root_eight_fifth_six_twelve_seventh (rowFn rows)
    (returning_left_of_checked 0 rows h) P0 hroot

#print axioms returning_left_root_eight_fifth_six_twelve_seventh
#print axioms checked_left_root_eight_fifth_six_twelve_seventh
end UniformCapLeftTailDynamics
