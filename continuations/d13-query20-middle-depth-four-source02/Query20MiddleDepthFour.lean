import P196.UniformSixRelaxationProbe.Query20PrefixDepthFour

/-! A further symbolic restriction on the same original Query20 phase-four
twelve-row word. Imports the pending SOURCE02 prefix, not an accepted object.
Every equality below refers to the SAME A/L/H fields. All twelve observed
values and eleven source inlets are retained; no final inlet is fixed.
No hidden period, selected witness, or graph search is used.
SOURCE ONLY: native verification pending. -/
namespace UniformSixRelaxationProbe.Query20MiddleDepthFour
open EvenSeventeenTwelveLowOneTurn (Rules)
open Query20PrefixDepthFour (PrefixValues PrefixInlets prefix_data)

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

def SuffixValues (A : Nat → Nat → Nat) : Prop :=
  A 8 1=0 ∧ A 9 1=0 ∧ A 10 1=0 ∧ A 11 1=8

def SuffixInlets (L : Nat → Nat → Nat) : Prop :=
  L 7 1=1 ∧ L 8 1=0 ∧ L 9 1=0 ∧ L 10 1=0

private theorem high_small (v b h : Nat) (hv : v≤8) (hb : b≤1)
    (e : h=(v+b)/10) : h=0 := by omega

private theorem high_large (v b h : Nat) (hv : 10≤v) (hu : v≤18)
    (hb : b≤1) (e : h=(v+b)/10) : h=1 := by omega

private theorem even_lower (v k n h out : Nat)
    (e : out=(v+k)%10+(n+h)%10) : (v+k)%10≤out := by omega

private theorem even_upper (v k n h out : Nat)
    (e : out=(v+k)%10+(n+h)%10) : out≤(v+k)%10+9 := by omega

private theorem head_lower (k n h out : Nat) (hk : k≤1)
    (e : out=(15+k)%10+(n+h)%10) : 5≤out := by omega

private theorem early_middle (p1 r1 p2 r2 j2 n3 : Nat)
    (hp1 : 5≤p1) (hp2 : p2≤18) (hr1 : r1≤1) (hr2 : r2≤1) (hj2 : j2≤1)
    (l1 : 0=(p1+r1)/10) (o1 : p2=(p1+r1)%10+p1%10)
    (l2 : j2=(p2+r2)/10) (e2 : n3=(11+j2)%10+(p2+1)%10)
    (n3c : n3=1 ∨ n3=5) :
    p1=6 ∧ r1=0 ∧ p2=12 ∧ j2=1 ∧ n3=5 := by
  have hp : p2=2*p1+r1 := by omega
  have hj : j2=1 := by omega
  rw [hj] at e2
  have hn : n3=5 := by rcases n3c with hn | hn <;> omega
  omega

private theorem third_middle (j3 n4 : Nat) (hj3 : j3≤1)
    (e : n4=(5+j3)%10+5%10) (hc : n4=2 ∨ n4=11) :
    j3=1 ∧ n4=11 := by rcases hc with h | h <;> omega

private theorem middle_bound (k n h out : Nat) (hk : k≤1)
    (e : out=(12+k)%10+(n+h)%10) : out≤12 := by omega

private theorem middle_odd_bound (p r out : Nat) (hp : p≤12) (hr : r≤1)
    (l : 1=(p+r)/10) (o : out=(p+r)%10+p%10) : out≤9 := by
  by_cases h : p=9 <;> omega

private theorem observed_zero (v k out : Nat)
    (l : 0=(v+k)/10) (e : out=v%10) : v=out := by omega

private theorem observed_odd_eight (v k : Nat) (hk : k≤1)
    (l : 0=(v+k)/10) (e : 8=(v+k)%10+v%10) : v=4 ∧ k=0 := by omega

private theorem ninth_high (h : Nat) (hh : h≤1)
    (e : 0=(9+1)%10+(9+h)%10) : h=1 := by omega

private theorem odd_high_zero (v k : Nat) (hv : v≤18) (hk : k≤1)
    (l : 1=(v+k)/10) (e : 0=(v+k)%10+(v+1)%10) :
    v=9 ∧ k=1 := by
  by_cases h : v=9 <;> omega

private theorem sixth_cases (n k j : Nat) (hn : n≤18) (hk : k≤1) (hj : j≤1)
    (l : k=(n+j)/10) (e : 9=(13+k)%10+(n+1)%10) :
    (n=5 ∧ k=0) ∨ (n=14 ∧ k=1) := by
  have hc : k=0 ∨ k=1 := by omega
  rcases hc with h | h <;> omega

private theorem fifth_cases (n j out : Nat) (hj : j≤1)
    (l : 0=(n+j)/10) (o : out=(n+j)%10+n%10)
    (hc : out=5 ∨ out=14) :
    (n=2 ∧ j=1 ∧ out=5) ∨ (n=7 ∧ j=0 ∧ out=14) := by
  rcases hc with h | h <;> omega

private theorem eighth_cases (n k j : Nat) (hn : n≤18) (hk : k≤1) (hj : j≤1)
    (l : k=(n+j)/10) (e : 4=k%10+n%10) :
    (n=4 ∧ k=0) ∨ (n=13 ∧ k=1) := by
  have hc : k=0 ∨ k=1 := by omega
  rcases hc with h | h <;> omega

private theorem seventh_cases (n j out : Nat) (hn : n≤18) (hj : j≤1)
    (l : 1=(n+j)/10) (o : out=(n+j)%10+(n+1)%10)
    (hc : out=4 ∨ out=13) :
    (n=11 ∧ j=1 ∧ out=4) ∨ (n=16 ∧ j=0 ∧ out=13) := by
  rcases hc with h | h <;> omega

private theorem seventh_bound (n j p h out : Nat) (hj : j≤1)
    (nc : n=5 ∨ n=14) (e : out=(n+j)%10+(p+h)%10) :
    out≤15 := by rcases nc with h5 | h14 <;> omega

private theorem sixth_depth_four (n j p r h : Nat) (hp : p≤18)
    (hj : j≤1) (hr : r≤1) (nc : n=5 ∨ n=14)
    (hEq : h=(n+1)/10) (l : j=(p+r)/10)
    (e : 11=(n+j)%10+(p+h)%10) :
    (p=6 ∧ j=0) ∨ (p=15 ∧ j=1) := by
  rcases nc with n5 | n14
  · have hh : h=0 := by omega
    rw [n5,hh] at e
    have hjc : j=0 ∨ j=1 := by omega
    rcases hjc with j0 | j1 <;> omega
  · have hh : h=1 := by omega
    rw [n14,hh] at e
    have hjc : j=0 ∨ j=1 := by omega
    rcases hjc with j0 | j1 <;> omega

private theorem fifth_depth_four_high (p r out : Nat) (hp : p≤18) (hr : r≤1)
    (l : 1=(p+r)/10) (o : out=(p+r)%10+p%10)
    (oc : out=6 ∨ out=15) : 13≤p := by
  rcases oc with h | h <;> omega

private theorem fifth_depth_four_low (p r out : Nat) (hr : r≤1)
    (l : 0=(p+r)/10) (o : out=(p+r)%10+p%10)
    (oc : out=6 ∨ out=15) :
    (p=3 ∧ r=0 ∧ out=6) ∨ (p=7 ∧ r=1 ∧ out=15) := by
  rcases oc with h | h <;> omega

private theorem fourth_if_two (p j r : Nat) (hp : p≤9) (hj : j≤1) (hr : r≤1)
    (l : j=(p+r)/10) (e : 2=(11+j)%10+(p+1)%10) :
    (p=0 ∧ j=0) ∨ (p=9 ∧ j=1 ∧ r=1) := by
  have jc : j=0 ∨ j=1 := by omega
  rcases jc with h | h <;> omega

private theorem fourth_if_seven (p j r : Nat) (hp : p≤9) (hj : j≤1) (hr : r≤1)
    (l : j=(p+r)/10) (e : 7=(11+j)%10+(p+1)%10) :
    p=5 ∧ j=0 := by
  have jc : j=0 ∨ j=1 := by omega
  rcases jc with h | h <;> omega

private theorem third_if_five (p r : Nat) (hp : p≤12) (hr : r≤1)
    (l : 1=(p+r)/10) (o : 5=(p+r)%10+p%10) :
    p=12 ∧ r=1 := by omega

private theorem impossible_zero_or_nine (p r n h out : Nat)
    (hr : r≤1) (hc : p=0 ∨ (p=9 ∧ r=1))
    (e : out=(p+r)%10+(n+h)%10) (hout : 13≤out) : False := by
  rcases hc with z | z <;> omega

/-- A further forced depth-four middle, still only a necessary condition. -/
theorem forced_middle_depth_four (A L H : Nat → Nat → Nat)
    (r : Rules A L H) (vp : PrefixValues A) (lp : PrefixInlets L)
    (vs : SuffixValues A) (ls : SuffixInlets L) :
    A 1 4=6 ∧ L 1 4=0 ∧ A 2 4=12 ∧ L 2 3=1 ∧
    A 3 3=5 ∧ L 3 3=1 ∧ A 4 3=11 ∧
    A 3 4=12 ∧ L 3 4=1 ∧ A 4 4=5 ∧ L 4 3=0 ∧
    A 5 3=7 ∧ L 5 3=0 ∧ A 6 3=14 ∧ L 6 2=1 ∧
    A 5 4=7 ∧ L 5 4=1 ∧ A 6 4=15 ∧ L 6 3=1 ∧
    A 7 3=11 ∧ L 7 3=1 ∧ A 8 3=4 ∧ L 8 2=0 := by
  rcases prefix_data A L H r vp lp with
    ⟨⟨_c0,_j0,d0,c1,j1,c2,_k2⟩,⟨_b0,b1,b2,b3,b4,b5,b6,k1,k3,k5,c3c,c4c⟩⟩
  rcases vp with ⟨_a0,_a1,_a2,_a3,_a4,_a5,_a6,a7⟩
  rcases vs with ⟨a8,a9,a10,a11⟩
  rcases ls with ⟨l7,l8,l9,l10⟩
  have h1_3 : H 1 3=0 :=
    high_small 5 (H 1 2) (H 1 3) (by decide) (r.bounds 1 (by decide) 2).2.2
      (by simpa only [c1,Nat.add_zero,Nat.zero_add] using (show H 1 3=(A 1 3+H 1 2)/10 from r.high 1 (by decide) 3 (by decide) (by decide)))
  have h2_3 : H 2 3=1 :=
    high_large 11 (H 2 2) (H 2 3) (by decide) (by decide) (r.bounds 2 (by decide) 2).2.2
      (by simpa only [c2,Nat.add_zero,Nat.zero_add] using (show H 2 3=(A 2 3+H 2 2)/10 from r.high 2 (by decide) 3 (by decide) (by decide)))
  have d1l := head_lower (L 0 4) (A 0 5) (H 0 4) (A 1 4)
    (r.bounds 0 (by decide) 4).2.1 (by simpa only [d0,Nat.add_zero,Nat.zero_add] using (show A 1 4=(A 0 4+L 0 4)%10+(A 0 5+H 0 4)%10 from r.even 0 (by decide) (by decide) 4 (by decide) (by decide)))
  obtain ⟨d1,r1,d2,j2,c3⟩ := early_middle (A 1 4) (L 1 4) (A 2 4) (L 2 4) (L 2 3) (A 3 3)
    d1l (r.bounds 2 (by decide) 4).1 (r.bounds 1 (by decide) 4).2.1 (r.bounds 2 (by decide) 4).2.1 (r.bounds 2 (by decide) 3).2.1
    (by simpa only [j1,Nat.add_zero,Nat.zero_add] using (show L 1 3=(A 1 4+L 1 4)/10 from r.low 1 (by decide) 3 (by decide) (by decide))) (by simpa only [h1_3,Nat.add_zero,Nat.zero_add] using (show A 2 4=(A 1 4+L 1 4)%10+(A 1 4+H 1 3)%10 from r.odd 1 (by decide) (by decide) 4 (by decide) (by decide)))
    (show L 2 3=(A 2 4+L 2 4)/10 from r.low 2 (by decide) 3 (by decide) (by decide)) (by simpa only [c2,h2_3,Nat.add_zero,Nat.zero_add] using (show A 3 3=(A 2 3+L 2 3)%10+(A 2 4+H 2 3)%10 from r.even 2 (by decide) (by decide) 3 (by decide) (by decide))) c3c
  have h3_2 : H 3 2=0 :=
    high_small 2 (H 3 1) (H 3 2) (by decide) (r.bounds 3 (by decide) 1).2.2
      (by simpa only [b3,Nat.add_zero,Nat.zero_add] using (show H 3 2=(A 3 2+H 3 1)/10 from r.high 3 (by decide) 2 (by decide) (by decide)))
  obtain ⟨j3,c4⟩ := third_middle (L 3 3) (A 4 3) (r.bounds 3 (by decide) 3).2.1
    (by simpa only [c3,h3_2,Nat.add_zero,Nat.zero_add] using (show A 4 3=(A 3 3+L 3 3)%10+(A 3 3+H 3 2)%10 from r.odd 3 (by decide) (by decide) 3 (by decide) (by decide))) c4c
  have d3u := middle_bound (L 2 4) (A 2 5) (H 2 4) (A 3 4) (r.bounds 2 (by decide) 4).2.1
    (by simpa only [d2,Nat.add_zero,Nat.zero_add] using (show A 3 4=(A 2 4+L 2 4)%10+(A 2 5+H 2 4)%10 from r.even 2 (by decide) (by decide) 4 (by decide) (by decide)))
  have h3_3 : H 3 3=0 :=
    high_small 5 (H 3 2) (H 3 3) (by decide) (r.bounds 3 (by decide) 2).2.2
      (by simpa only [c3,Nat.add_zero,Nat.zero_add] using (show H 3 3=(A 3 3+H 3 2)/10 from r.high 3 (by decide) 3 (by decide) (by decide)))
  have d4u := middle_odd_bound (A 3 4) (L 3 4) (A 4 4)
    d3u (r.bounds 3 (by decide) 4).2.1 (by simpa only [j3,Nat.add_zero,Nat.zero_add] using (show L 3 3=(A 3 4+L 3 4)/10 from r.low 3 (by decide) 3 (by decide) (by decide))) (by simpa only [h3_3,Nat.add_zero,Nat.zero_add] using (show A 4 4=(A 3 4+L 3 4)%10+(A 3 4+H 3 3)%10 from r.odd 3 (by decide) (by decide) 4 (by decide) (by decide)))
  have h8_1 : H 8 1=0 :=
    high_small 0 (H 8 0) (H 8 1) (by decide) (r.bounds 8 (by decide) 0).2.2
      (by simpa only [a8,Nat.add_zero,Nat.zero_add] using (show H 8 1=(A 8 1+H 8 0)/10 from r.high 8 (by decide) 1 (by decide) (by decide)))
  have h10_1 : H 10 1=0 :=
    high_small 0 (H 10 0) (H 10 1) (by decide) (r.bounds 10 (by decide) 0).2.2
      (by simpa only [a10,Nat.add_zero,Nat.zero_add] using (show H 10 1=(A 10 1+H 10 0)/10 from r.high 10 (by decide) 1 (by decide) (by decide)))
  have h9_1 : H 9 1=0 :=
    high_small 0 (H 9 0) (H 9 1) (by decide) (r.bounds 9 (by decide) 0).2.2
      (by simpa only [a9,Nat.add_zero,Nat.zero_add] using (show H 9 1=(A 9 1+H 9 0)/10 from r.high 9 (by decide) 1 (by decide) (by decide)))
  have b8 : A 8 2=0 :=
    observed_zero (A 8 2) (L 8 2) 0
      (by simpa only [l8,Nat.add_zero,Nat.zero_add] using (show L 8 1=(A 8 2+L 8 2)/10 from r.low 8 (by decide) 1 (by decide) (by decide))) (by simpa only [a8,a9,l8,h8_1,Nat.add_zero,Nat.zero_add] using (show A 9 1=(A 8 1+L 8 1)%10+(A 8 2+H 8 1)%10 from r.even 8 (by decide) (by decide) 1 (by decide) (by decide)))
  have b10 : A 10 2=8 :=
    observed_zero (A 10 2) (L 10 2) 8
      (by simpa only [l10,Nat.add_zero,Nat.zero_add] using (show L 10 1=(A 10 2+L 10 2)/10 from r.low 10 (by decide) 1 (by decide) (by decide))) (by simpa only [a10,a11,l10,h10_1,Nat.add_zero,Nat.zero_add] using (show A 11 1=(A 10 1+L 10 1)%10+(A 10 2+H 10 1)%10 from r.even 10 (by decide) (by decide) 1 (by decide) (by decide)))
  obtain ⟨b9,_k9⟩ := observed_odd_eight (A 9 2) (L 9 2) (r.bounds 9 (by decide) 2).2.1
    (by simpa only [l9,Nat.add_zero,Nat.zero_add] using (show L 9 1=(A 9 2+L 9 2)/10 from r.low 9 (by decide) 1 (by decide) (by decide))) (by simpa only [b10,h9_1,Nat.add_zero,Nat.zero_add] using (show A 10 2=(A 9 2+L 9 2)%10+(A 9 2+H 9 1)%10 from r.odd 9 (by decide) (by decide) 2 (by decide) (by decide)))
  have h7_0 : H 7 0=1 := ninth_high (H 7 0) (r.bounds 7 (by decide) 0).2.2
    (by simpa only [a7,a8,l7,Nat.add_zero,Nat.zero_add] using (show A 8 1=(A 7 1+L 7 1)%10+(A 7 1+H 7 0)%10 from r.odd 7 (by decide) (by decide) 1 (by decide) (by decide)))
  have h7_1 : H 7 1=1 := by
    have eq := (show H 7 1=(A 7 1+H 7 0)/10 from r.high 7 (by decide) 1 (by decide) (by decide))
    rw [a7,h7_0] at eq
    exact eq
  obtain ⟨b7,k7⟩ := odd_high_zero (A 7 2) (L 7 2) (r.bounds 7 (by decide) 2).1 (r.bounds 7 (by decide) 2).2.1
    (by simpa only [l7,Nat.add_zero,Nat.zero_add] using (show L 7 1=(A 7 2+L 7 2)/10 from r.low 7 (by decide) 1 (by decide) (by decide))) (by simpa only [b8,h7_1,Nat.add_zero,Nat.zero_add] using (show A 8 2=(A 7 2+L 7 2)%10+(A 7 2+H 7 1)%10 from r.odd 7 (by decide) (by decide) 2 (by decide) (by decide)))
  have h6_2 : H 6 2=1 :=
    high_large 13 (H 6 1) (H 6 2) (by decide) (by decide) (r.bounds 6 (by decide) 1).2.2
      (by simpa only [b6,Nat.add_zero,Nat.zero_add] using (show H 6 2=(A 6 2+H 6 1)/10 from r.high 6 (by decide) 2 (by decide) (by decide)))
  have h5_2 : H 5 2=0 :=
    high_small 6 (H 5 1) (H 5 2) (by decide) (r.bounds 5 (by decide) 1).2.2
      (by simpa only [b5,Nat.add_zero,Nat.zero_add] using (show H 5 2=(A 5 2+H 5 1)/10 from r.high 5 (by decide) 2 (by decide) (by decide)))
  have h8_2 : H 8 2=0 :=
    high_small 0 (H 8 1) (H 8 2) (by decide) (r.bounds 8 (by decide) 1).2.2
      (by simpa only [b8,Nat.add_zero,Nat.zero_add] using (show H 8 2=(A 8 2+H 8 1)/10 from r.high 8 (by decide) 2 (by decide) (by decide)))
  have h7_2 : H 7 2=1 := by
    have eq := (show H 7 2=(A 7 2+H 7 1)/10 from r.high 7 (by decide) 2 (by decide) (by decide))
    rw [b7,h7_1] at eq
    exact eq
  have c6pair := sixth_cases (A 6 3) (L 6 2) (L 6 3)
    (r.bounds 6 (by decide) 3).1 (r.bounds 6 (by decide) 2).2.1 (r.bounds 6 (by decide) 3).2.1 (show L 6 2=(A 6 3+L 6 3)/10 from r.low 6 (by decide) 2 (by decide) (by decide))
    (by simpa only [b6,b7,h6_2,Nat.add_zero,Nat.zero_add] using (show A 7 2=(A 6 2+L 6 2)%10+(A 6 3+H 6 2)%10 from r.even 6 (by decide) (by decide) 2 (by decide) (by decide)))
  have c6c : A 6 3=5 ∨ A 6 3=14 :=
    c6pair.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  have c5pair := fifth_cases (A 5 3) (L 5 3) (A 6 3)
    (r.bounds 5 (by decide) 3).2.1 (by simpa only [k5,Nat.add_zero,Nat.zero_add] using (show L 5 2=(A 5 3+L 5 3)/10 from r.low 5 (by decide) 2 (by decide) (by decide))) (by simpa only [h5_2,Nat.add_zero,Nat.zero_add] using (show A 6 3=(A 5 3+L 5 3)%10+(A 5 3+H 5 2)%10 from r.odd 5 (by decide) (by decide) 3 (by decide) (by decide))) c6c
  have c8pair := eighth_cases (A 8 3) (L 8 2) (L 8 3)
    (r.bounds 8 (by decide) 3).1 (r.bounds 8 (by decide) 2).2.1 (r.bounds 8 (by decide) 3).2.1 (show L 8 2=(A 8 3+L 8 3)/10 from r.low 8 (by decide) 2 (by decide) (by decide))
    (by simpa only [b8,b9,h8_2,Nat.add_zero,Nat.zero_add] using (show A 9 2=(A 8 2+L 8 2)%10+(A 8 3+H 8 2)%10 from r.even 8 (by decide) (by decide) 2 (by decide) (by decide)))
  have c8c : A 8 3=4 ∨ A 8 3=13 :=
    c8pair.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  have c7pair := seventh_cases (A 7 3) (L 7 3) (A 8 3)
    (r.bounds 7 (by decide) 3).1 (r.bounds 7 (by decide) 3).2.1 (by simpa only [k7,Nat.add_zero,Nat.zero_add] using (show L 7 2=(A 7 3+L 7 3)/10 from r.low 7 (by decide) 2 (by decide) (by decide)))
    (by simpa only [h7_2,Nat.add_zero,Nat.zero_add] using (show A 8 3=(A 7 3+L 7 3)%10+(A 7 3+H 7 2)%10 from r.odd 7 (by decide) (by decide) 3 (by decide) (by decide))) c8c
  have c7u := seventh_bound (A 6 3) (L 6 3) (A 6 4) (H 6 3) (A 7 3)
    (r.bounds 6 (by decide) 3).2.1 c6c (show A 7 3=(A 6 3+L 6 3)%10+(A 6 4+H 6 3)%10 from r.even 6 (by decide) (by decide) 3 (by decide) (by decide))
  have c7actual : A 7 3=11 ∧ L 7 3=1 ∧ A 8 3=4 := by
    rcases c7pair with h | h
    · exact h
    · omega
  rcases c7actual with ⟨c7,j7,c8⟩
  have k8 : L 8 2=0 := by
    rcases c8pair with h | h
    · exact h.2
    · omega
  have d6pair := sixth_depth_four (A 6 3) (L 6 3) (A 6 4) (L 6 4) (H 6 3)
    (r.bounds 6 (by decide) 4).1 (r.bounds 6 (by decide) 3).2.1 (r.bounds 6 (by decide) 4).2.1 c6c
    (by simpa only [h6_2,Nat.add_zero,Nat.zero_add] using (show H 6 3=(A 6 3+H 6 2)/10 from r.high 6 (by decide) 3 (by decide) (by decide))) (show L 6 3=(A 6 4+L 6 4)/10 from r.low 6 (by decide) 3 (by decide) (by decide)) (by simpa only [c7,Nat.add_zero,Nat.zero_add] using (show A 7 3=(A 6 3+L 6 3)%10+(A 6 4+H 6 3)%10 from r.even 6 (by decide) (by decide) 3 (by decide) (by decide)))
  have d6c : A 6 4=6 ∨ A 6 4=15 :=
    d6pair.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  have h4_3 : H 4 3=1 :=
    high_large 11 (H 4 2) (H 4 3) (by decide) (by decide) (r.bounds 4 (by decide) 2).2.2
      (by simpa only [c4,Nat.add_zero,Nat.zero_add] using (show H 4 3=(A 4 3+H 4 2)/10 from r.high 4 (by decide) 3 (by decide) (by decide)))
  have c5actual : A 5 3=7 ∧ L 5 3=0 ∧ A 6 3=14 := by
    rcases c5pair with ⟨c5,j5,c6⟩ | h
    · exfalso
      have h5_3 : H 5 3=0 :=
        high_small 2 (H 5 2) (H 5 3) (by decide) (r.bounds 5 (by decide) 2).2.2
          (by simpa only [c5,Nat.add_zero,Nat.zero_add] using (show H 5 3=(A 5 3+H 5 2)/10 from r.high 5 (by decide) 3 (by decide) (by decide)))
      have d5l := fifth_depth_four_high (A 5 4) (L 5 4) (A 6 4)
        (r.bounds 5 (by decide) 4).1 (r.bounds 5 (by decide) 4).2.1 (by simpa only [j5,Nat.add_zero,Nat.zero_add] using (show L 5 3=(A 5 4+L 5 4)/10 from r.low 5 (by decide) 3 (by decide) (by decide)))
        (by simpa only [h5_3,Nat.add_zero,Nat.zero_add] using (show A 6 4=(A 5 4+L 5 4)%10+(A 5 4+H 5 3)%10 from r.odd 5 (by decide) (by decide) 4 (by decide) (by decide))) d6c
      have d4cases := fourth_if_two (A 4 4) (L 4 3) (L 4 4)
        d4u (r.bounds 4 (by decide) 3).2.1 (r.bounds 4 (by decide) 4).2.1 (show L 4 3=(A 4 4+L 4 4)/10 from r.low 4 (by decide) 3 (by decide) (by decide))
        (by simpa only [c4,c5,h4_3,Nat.add_zero,Nat.zero_add] using (show A 5 3=(A 4 3+L 4 3)%10+(A 4 4+H 4 3)%10 from r.even 4 (by decide) (by decide) 3 (by decide) (by decide)))
      have d4cases' : A 4 4=0 ∨ (A 4 4=9 ∧ L 4 4=1) :=
        d4cases.elim (fun h => Or.inl h.1) (fun h => Or.inr ⟨h.1,h.2.2⟩)
      exact impossible_zero_or_nine (A 4 4) (L 4 4) (A 4 5) (H 4 4) (A 5 4)
        (r.bounds 4 (by decide) 4).2.1 d4cases' (show A 5 4=(A 4 4+L 4 4)%10+(A 4 5+H 4 4)%10 from r.even 4 (by decide) (by decide) 4 (by decide) (by decide)) d5l
    · exact h
  rcases c5actual with ⟨c5,j5,c6⟩
  have k6 : L 6 2=1 := by
    rcases c6pair with h | h
    · omega
    · exact h.2
  obtain ⟨d4,j4⟩ := fourth_if_seven (A 4 4) (L 4 3) (L 4 4)
    d4u (r.bounds 4 (by decide) 3).2.1 (r.bounds 4 (by decide) 4).2.1 (show L 4 3=(A 4 4+L 4 4)/10 from r.low 4 (by decide) 3 (by decide) (by decide))
    (by simpa only [c4,c5,h4_3,Nat.add_zero,Nat.zero_add] using (show A 5 3=(A 4 3+L 4 3)%10+(A 4 4+H 4 3)%10 from r.even 4 (by decide) (by decide) 3 (by decide) (by decide)))
  obtain ⟨d3,r3⟩ := third_if_five (A 3 4) (L 3 4)
    d3u (r.bounds 3 (by decide) 4).2.1 (by simpa only [j3,Nat.add_zero,Nat.zero_add] using (show L 3 3=(A 3 4+L 3 4)/10 from r.low 3 (by decide) 3 (by decide) (by decide))) (by simpa only [d4,h3_3,Nat.add_zero,Nat.zero_add] using (show A 4 4=(A 3 4+L 3 4)%10+(A 3 4+H 3 3)%10 from r.odd 3 (by decide) (by decide) 4 (by decide) (by decide)))
  have h5_3 : H 5 3=0 :=
    high_small 7 (H 5 2) (H 5 3) (by decide) (r.bounds 5 (by decide) 2).2.2
      (by simpa only [c5,Nat.add_zero,Nat.zero_add] using (show H 5 3=(A 5 3+H 5 2)/10 from r.high 5 (by decide) 3 (by decide) (by decide)))
  have d5pair := fifth_depth_four_low (A 5 4) (L 5 4) (A 6 4)
    (r.bounds 5 (by decide) 4).2.1 (by simpa only [j5,Nat.add_zero,Nat.zero_add] using (show L 5 3=(A 5 4+L 5 4)/10 from r.low 5 (by decide) 3 (by decide) (by decide))) (by simpa only [h5_3,Nat.add_zero,Nat.zero_add] using (show A 6 4=(A 5 4+L 5 4)%10+(A 5 4+H 5 3)%10 from r.odd 5 (by decide) (by decide) 4 (by decide) (by decide))) d6c
  have d5lower := even_lower 5 (L 4 4) (A 4 5) (H 4 4) (A 5 4)
    (by simpa only [d4,Nat.add_zero,Nat.zero_add] using (show A 5 4=(A 4 4+L 4 4)%10+(A 4 5+H 4 4)%10 from r.even 4 (by decide) (by decide) 4 (by decide) (by decide)))
  have r4b := (r.bounds 4 (by decide) 4).2.1
  have d5actual : A 5 4=7 ∧ L 5 4=1 ∧ A 6 4=15 := by
    rcases d5pair with h | h
    · omega
    · exact h
  rcases d5actual with ⟨d5,r5,d6⟩
  have j6 : L 6 3=1 := by
    rcases d6pair with h | h
    · omega
    · exact h.2
  exact ⟨d1,r1,d2,j2,c3,j3,c4,d3,r3,d4,j4,c5,j5,c6,k6,d5,r5,d6,j6,c7,j7,c8,k8⟩

end UniformSixRelaxationProbe.Query20MiddleDepthFour
