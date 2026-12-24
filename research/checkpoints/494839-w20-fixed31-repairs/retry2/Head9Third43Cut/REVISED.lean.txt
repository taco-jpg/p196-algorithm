import P196.W20ScalarT240.JointPhysical
import P196.W20ScalarT240.PrefixWindowCaps
import P196.W20ScalarT240.WidthFive

/-! A three-edge obstruction eliminates the entire phase43 prefix
[11,12,10,2] when the actual phase45 prefix is [9,7,7,12].
Every omitted suffix and scalar inlet retains its original row/time.
Only accepted foundations are imported; no new domain census is used.
SOURCE ONLY: actual compilation, official replay and axiom audit pending. -/
namespace W20ScalarT240.Head9Third43Cut
open ExceptionalPrefix PrefixWindow45 JointChargeSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

private theorem stationary_output (t : Nat) (Q Z : List Nat) (c : Nat)
    (ha : advance t≠1) (he : partialEdgeB t Q Z c=true) :
    partialRaw t Q c=Z := by
  simp only [partialEdgeB,if_neg ha,Bool.and_eq_true,decide_eq_true_eq] at he
  exact he.2

private theorem moving_output (t : Nat) (Q Z : List Nat) (c : Nat)
    (ha : advance t=1) (he : partialEdgeB t Q Z c=true) :
    (partialRaw t Q c).drop 1=Z := by
  simp only [partialEdgeB,ha,if_pos,Bool.and_eq_true,decide_eq_true_eq] at he
  exact he.2.2

private theorem coordinates42 (a b d e c : Nat) (dst : List Nat)
    (he : partialEdgeB 42 [4,a,b,d,e] dst c=true) :
    dst.getD 1 0=a%10+(4+(a+(b+(d+(e+c)/10)/10)/10)/10)%10 ∧
    dst.getD 2 0=(b+a/10)%10+(a+(b+(d+(e+c)/10)/10)/10)%10 ∧
    dst.getD 3 0=(d+(b+a/10)/10)%10+(b+(d+(e+c)/10)/10)%10 ∧
    dst.getD 4 0=(e+(d+(b+a/10)/10)/10)%10+(d+(e+c)/10)%10 := by
  have h := stationary_output 42 [4,a,b,d,e] dst c (by decide) he
  rw [←h]
  exact ⟨rfl,rfl,rfl,rfl⟩

/-- Original42 can emit [11,12,10,2,Y] only with Y at most10. -/
theorem phase42_ten_two_fifth_bound (a b d e c y : Nat)
    (ha : a≤18) (hb : b≤18) (hd : d≤18) (he : e≤18) (hc : c≤1)
    (hedge : partialEdgeB 42 [4,a,b,d,e] [11,12,10,2,y] c=true) :
    y≤10 := by
  have h4 : (e+c)/10≤1 := by omega
  have h3 : (d+(e+c)/10)/10≤1 := by omega
  have h2 : (b+(d+(e+c)/10)/10)/10≤1 := by omega
  have h1 : (a+(b+(d+(e+c)/10)/10)/10)/10≤1 := by omega
  obtain ⟨e1,e2,e3,e4⟩ := coordinates42 a b d e c [11,12,10,2,y] hedge
  change 12=a%10+(4+(a+(b+(d+(e+c)/10)/10)/10)/10)%10 at e1
  change 10=(b+a/10)%10+(a+(b+(d+(e+c)/10)/10)/10)%10 at e2
  change 2=(d+(b+a/10)/10)%10+(b+(d+(e+c)/10)/10)%10 at e3
  change y=(e+(d+(b+a/10)/10)/10)%10+(d+(e+c)/10)%10 at e4
  have ha' : a=8 ∨ a=17 := by
    rw [Nat.mod_eq_of_lt
      (show 4+(a+(b+(d+(e+c)/10)/10)/10)/10<10 by omega)] at e1
    have hnonnegative : 0≤(a+(b+(d+(e+c)/10)/10)/10)/10 := Nat.zero_le _
    have hinner_nonnegative : 0≤(b+(d+(e+c)/10)/10)/10 := Nat.zero_le _
    have bits : (a+(b+(d+(e+c)/10)/10)/10)/10=0 ∨
        (a+(b+(d+(e+c)/10)/10)/10)/10=1 := by omega
    rcases bits with hz | ho
    · rw [hz] at e1
      have ha10 : a<10 := by omega
      rw [Nat.mod_eq_of_lt ha10] at e1
      exact Or.inl (by omega)
    · rw [ho] at e1
      have ha10 : 10≤a := by
        by_cases hsmall : a<10
        · rw [Nat.mod_eq_of_lt hsmall] at e1
          omega
        · omega
      have hquot : a/10=1 := by omega
      have hrem : a%10+10=a := by omega
      exact Or.inr (by omega)
  have hb' : b=2 ∨ b=11 := by
    have hbit : (b+(d+(e+c)/10)/10)/10=0 ∨
        (b+(d+(e+c)/10)/10)/10=1 := by omega
    rcases ha' with rfl | rfl <;>
      rcases hbit with hbit | hbit <;> simp [hbit] at e2 <;> omega
  have hd' : d=0 ∨ (d=9 ∧ (e+c)/10=1) := by
    have hbit : (d+(e+c)/10)/10=0 ∨ (d+(e+c)/10)/10=1 := by omega
    rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;>
      rcases hbit with hbit | hbit <;> simp [hbit] at e3 <;> omega
  have hlo : (e+(d+(b+a/10)/10)/10)%10<10 := Nat.mod_lt _ (by decide)
  rcases hd' with rfl | ⟨rfl,hcarry⟩
  · simp only [Nat.zero_add,
      Nat.mod_eq_of_lt (show (e+c)/10<10 by omega)] at e4 hlo
    omega
  · rw [hcarry] at e4
    omega

/-- The following two original edges force the same omitted fifth cell
to be at least13. The two suffix carries remain separate variables. -/
theorem phase43_c_fifth_lower (y a b d e c43 c44 : Nat)
    (hy : y≤18) (he : e≤18) (hc43 : c43≤1) (hc44 : c44≤1)
    (hedge43 : partialEdgeB 43 [11,12,10,2,y] [3,a,b,d,e] c43=true)
    (hedge44 : partialEdgeB 44 [3,a,b,d,e] [9,7,7,12] c44=true) :
    13≤y := by
  have hq : (y+c43)/10≤1 := by omega
  have hnear : (2+(y+c43)/10)/10=0 := by omega
  have hout43 := stationary_output 43 [11,12,10,2,y]
    [3,a,b,d,e] c43 (by decide) hedge43
  have ea := congrArg (fun A : List Nat => A.getD 1 0) hout43
  have eb := congrArg (fun A : List Nat => A.getD 2 0) hout43
  have ed := congrArg (fun A : List Nat => A.getD 3 0) hout43
  have ee := congrArg (fun A : List Nat => A.getD 4 0) hout43
  change (12+1)%10+(12+(10+(2+(y+c43)/10)/10)/10)%10=a at ea
  change (10+(12+1)/10)%10+(10+(2+(y+c43)/10)/10)%10=b at eb
  change (2+(10+(12+1)/10)/10)%10+(2+(y+c43)/10)%10=d at ed
  change (y+(2+(10+(12+1)/10)/10)/10)%10+(y+c43)%10=e at ee
  have ha : a=6 := by simpa only [hnear] using ea.symm
  have hb : b=1 := by simpa only [hnear] using eb.symm
  have hd : d=5+(y+c43)/10 := by omega
  have heq : e=y%10+(y+c43)%10 := by simpa using ee.symm
  have hq44 : (e+c44)/10≤1 := by omega
  have hsmall : (d+(e+c44)/10)/10=0 := by omega
  have hout44 := moving_output 44 [3,a,b,d,e] [9,7,7,12] c44 (by decide) hedge44
  have e2 := congrArg (fun A : List Nat => A.getD 2 0) hout44
  have e3 := congrArg (fun A : List Nat => A.getD 3 0) hout44
  change (d+(b+a/10)/10)%10+(b+(d+(e+c44)/10)/10)%10=7 at e2
  change (e+(d+(b+a/10)/10)/10)%10+(d+(e+c44)/10)%10=12 at e3
  rw [ha,hb] at e2 e3
  have hd6 : d=6 := by
    rw [hsmall] at e2
    omega
  have hone : (y+c43)/10=1 := by omega
  have hechoices : e=6 ∨ e=15 := by
    rw [hd6] at e3
    have hbit : (e+c44)/10=0 ∨ (e+c44)/10=1 := by omega
    rcases hbit with hbit | hbit <;> simp [hbit] at e3 <;> omega
  rcases hechoices with rfl | rfl <;> omega

private theorem partial_bounds (t : Nat) (Q Z : List Nat) (c : Nat)
    (he : partialEdgeB t Q Z c=true) :
    (∀ x∈Q,x≤18) ∧ c≤1 := by
  simp only [partialEdgeB,Bool.and_eq_true,decide_eq_true_eq] at he
  refine ⟨?_,he.1.1.2⟩
  intro x hx
  exact of_decide_eq_true (List.all_eq_true.mp he.1.1.1.1.2 x hx)

private theorem take_succ_getD (Q : List Nat) (n : Nat) (hn : n<Q.length) :
    Q.take (n+1)=Q.take n ++ [Q.getD n 0] := by
  have hg : Q.getD n 0=Q[n]'hn := by
    simp only [List.getD_eq_getElem?_getD,List.getD_getElem?,dif_pos hn]
  simpa only [hg] using List.take_succ_eq_append_getElem hn

private theorem five_prefix (Q : List Nat) (hQ : 5≤Q.length) :
    Q.take 5=[Q.getD 0 0,Q.getD 1 0,Q.getD 2 0,Q.getD 3 0,Q.getD 4 0] := by
  have h1 := take_succ_getD Q 0 (by omega)
  have h2 := take_succ_getD Q 1 (by omega)
  have h3 := take_succ_getD Q 2 (by omega)
  have h4 := take_succ_getD Q 3 (by omega)
  have h5 := take_succ_getD Q 4 (by omega)
  rw [h5,h4,h3,h2,h1] <;> rfl

/-- The original42 edge conflicts with the actual43/44 edges for this
entire arbitrary-tail prefix. No row equality or periodic cap is assumed. -/
theorem caps_phase45_c_excludes_phase43_ten_two
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h45 : (rows.getD (b+45) []).take 4=[9,7,7,12]) :
    (rows.getD (b+43) []).take 4≠[11,12,10,2] := by
  intro h43
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s : Nat) := highCarry (b+s) (Q s) 5
  have hw5 := caps_width_five width rows hc
  have hlen (s : Nat) (hs : s≤44) : 5≤(Q s).length := by
    have hl := (caps_head_data width rows hc (b+s) (by omega)).source_length
    change (Q s).length=width at hl
    omega
  have hhead (s : Nat) (hs0 : 42≤s) (hs1 : s≤44) :
      a s 0=(leftRow (b+s)).getD (cut (b+s)%20) 0 :=
    caps_head_bulk_except45 width rows hc (b+s) (by omega) (by omega)
  have ports :
      (leftRow (b+42)).getD (cut (b+42)%20) 0=4 ∧
      (leftRow (b+44)).getD (cut (b+44)%20) 0=3 := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  have h42 : a 42 0=4 := (hhead 42 (by decide) (by decide)).trans ports.1
  have h44 : a 44 0=3 := (hhead 44 (by decide) (by decide)).trans ports.2
  have p42 : (Q 42).take 5=[4,a 42 1,a 42 2,a 42 3,a 42 4] := by
    have hp := five_prefix (Q 42) (hlen 42 (by decide))
    change (Q 42).take 5=[a 42 0,a 42 1,a 42 2,a 42 3,a 42 4] at hp
    rw [h42] at hp
    exact hp
  have p43 : (Q 43).take 5=[11,12,10,2,a 43 4] := by
    have hp := take_succ_getD (Q 43) 4 (by have := hlen 43 (by decide); omega)
    change (Q 43).take 4=[11,12,10,2] at h43
    simpa only [h43] using hp
  have p44 : (Q 44).take 5=[3,a 44 1,a 44 2,a 44 3,a 44 4] := by
    have hp := five_prefix (Q 44) (hlen 44 (by decide))
    change (Q 44).take 5=[a 44 0,a 44 1,a 44 2,a 44 3,a 44 4] at hp
    rw [h44] at hp
    exact hp
  have e42 := caps_window_partial_edge width rows hc b hb
    42 (by decide) 5 (by decide) hw5
  change partialEdgeB 42 ((Q 42).take 5) ((Q 43).take 5) (c 42)=true at e42
  rw [p42,p43] at e42
  have b42 := partial_bounds 42 _ _ _ e42
  have upper := phase42_ten_two_fifth_bound
    (a 42 1) (a 42 2) (a 42 3) (a 42 4) (c 42) (a 43 4)
    (b42.1 _ (by simp)) (b42.1 _ (by simp))
    (b42.1 _ (by simp)) (b42.1 _ (by simp)) b42.2 e42
  have e43 := caps_window_partial_edge width rows hc b hb
    43 (by decide) 5 (by decide) hw5
  change partialEdgeB 43 ((Q 43).take 5) ((Q 44).take 5) (c 43)=true at e43
  rw [p43,p44] at e43
  have b43 := partial_bounds 43 _ _ _ e43
  have e44 := caps_window_partial_edge width rows hc b hb
    44 (by decide) 5 (by decide) hw5
  change partialEdgeB 44 ((Q 44).take 5) ((Q 45).take 4) (c 44)=true at e44
  change (Q 45).take 4=[9,7,7,12] at h45
  rw [p44,h45] at e44
  have b44 := partial_bounds 44 _ _ _ e44
  have lower := phase43_c_fifth_lower
    (a 43 4) (a 44 1) (a 44 2) (a 44 3) (a 44 4) (c 43) (c 44)
    (b43.1 _ (by simp)) (b44.1 _ (by simp)) b43.2 b44.2 e43 e44
  omega

#print axioms phase42_ten_two_fifth_bound
#print axioms phase43_c_fifth_lower
#print axioms caps_phase45_c_excludes_phase43_ten_two
end W20ScalarT240.Head9Third43Cut
