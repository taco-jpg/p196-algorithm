import P196.UniformSixRelaxationProbe.Query20MiddleDepthFour

/-! Further same-stencil restrictions for the original Query20 cycle.
The prior two SOURCE02 modules are proposed dependencies, not accepted
objects. Depth six uses its actual update with depth-seven remainder free.
No low equation at depth six is added, no terminal inlet is fixed, and no
hidden period or selected witness is assumed.
SOURCE ONLY: no native verification yet. -/
namespace UniformSixRelaxationProbe.Query20DepthSix
open EvenSeventeenTwelveLowOneTurn (Rules)
open Query20PrefixDepthFour (PrefixValues PrefixInlets prefix_data)
open Query20MiddleDepthFour (SuffixValues SuffixInlets forced_middle_depth_four)

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

private theorem high_small (v b h : Nat) (hv : v≤8) (hb : b≤1)
    (e : h=(v+b)/10) : h=0 := by omega

private theorem high_large (v b h : Nat) (hv : 10≤v) (hu : v≤18)
    (hb : b≤1) (e : h=(v+b)/10) : h=1 := by omega

private theorem head_five (q r s : Nat) (hq : q≤18) (hr : r≤1) (hs : s≤1)
    (l : r=(q+s)/10) (e : 6=(15+r)%10+(q+1)%10) :
    (q=0 ∧ r=0) ∨ (q=9 ∧ r=1 ∧ s=1) := by
  have rc : r=0 ∨ r=1 := by omega
  rcases rc with h | h <;> omega

private theorem second_five (q r s : Nat) (hq : q≤18) (hr : r≤1) (hs : s≤1)
    (l : r=(q+s)/10) (e : 12=(12+r)%10+(q+1)%10) :
    (q=9 ∧ r=0 ∧ s=0) ∨ (q=18 ∧ r=1) := by
  have rc : r=0 ∨ r=1 := by omega
  rcases rc with h | h <;> omega

private theorem first_five (q s out : Nat) (hs : s≤1)
    (l : 0=(q+s)/10) (o : out=(q+s)%10+q%10) (hc : out=9 ∨ out=18) :
    (q=4 ∧ s=1 ∧ out=9) ∨ (q=9 ∧ s=0 ∧ out=18) := by
  rcases hc with h | h <;> omega

private theorem fourth_five (q r s : Nat) (hq : q≤18) (hr : r≤1) (hs : s≤1)
    (l : r=(q+s)/10) (e : 7=(5+r)%10+q%10) :
    (q=2 ∧ r=0) ∨ (q=11 ∧ r=1) := by
  have rc : r=0 ∨ r=1 := by omega
  rcases rc with h | h <;> omega

private theorem third_five (q s out : Nat) (hq : q≤18) (hs : s≤1)
    (l : 1=(q+s)/10) (o : out=(q+s)%10+(q+1)%10) (hc : out=2 ∨ out=11) :
    (q=10 ∧ s=1 ∧ out=2) ∨ (q=15 ∧ s=0 ∧ out=11) := by
  rcases hc with h | h <;> omega

private theorem second_six_large (t u s q3 : Nat) (ht : t≤18)
    (hu : u≤1) (hs : s≤1) (l : s=(t+u)/10)
    (e : q3=(18+s)%10+(t+1)%10) (hc : q3=10 ∨ q3=15) :
    t≤15 := by
  rcases hc with h | h <;> omega

private theorem first_six_small (t u out : Nat) (hu : u≤1)
    (l : 0=(t+u)/10) (o : out=(t+u)%10+t%10)
    (hout : out≤15) : t≤7 := by omega

private theorem head_six_large (q s t u h : Nat) (ht : t≤18)
    (hs : s≤1) (hu : u≤1)
    (hc : q=0 ∨ (q=9 ∧ s=1))
    (hEq : h=(q+1)/10) (l : s=(t+u)/10)
    (e : 9=(q+s)%10+(t+h)%10) :
    8≤(t+u)%10 := by
  rcases hc with h0 | ⟨h9,hs1⟩
  · have hh : h=0 := by omega
    rw [h0,hh] at e
    have sc : s=0 ∨ s=1 := by omega
    rcases sc with s0 | s1 <;> omega
  · have hh : h=1 := by omega
    rw [h9,hs1,hh] at e
    omega

private theorem even_lower (a l n h out : Nat)
    (e : out=(a+l)%10+(n+h)%10) : (a+l)%10≤out := by omega

private theorem fifth_five_upper (q s t h out : Nat) (hs : s≤1)
    (qc : q=2 ∨ q=11) (e : out=(q+s)%10+(t+h)%10) :
    out≤12 := by rcases qc with h2 | h11 <;> omega

private theorem fifth_sixth_five (q s n r j p u : Nat)
    (hq : q≤12) (hs : s≤1) (hj : j≤1) (hr : r≤1) (hu : u≤1)
    (l5 : 1=(q+s)/10) (o5 : n=(q+s)%10+q%10)
    (l6 : r=(n+j)/10) (e6 : p=(15+r)%10+(n+1)%10)
    (l7 : 1=(p+u)/10) :
    (q=11 ∧ s=1 ∧ n=3) ∨ (q=12 ∧ s=0 ∧ n=4) ∨
    (q=12 ∧ s=1 ∧ n=5) := by
  have qc : q=9 ∨ q=10 ∨ q=11 ∨ q=12 := by omega
  rcases qc with h9 | h10 | h11 | h12 <;> omega

private theorem second_six_nine (t u q3 : Nat) (ht : t≤18) (hu : u≤1)
    (l : 0=(t+u)/10) (e : q3=(9+0)%10+(t+1)%10)
    (hc : q3=10 ∨ q3=15) :
    (q3=10 ∧ t=0) ∨ (q3=15 ∧ t=5) := by
  rcases hc with h | h <;> omega

private theorem third_six_upper (u n h out : Nat) (hu : u≤1)
    (e : out=(0+u)%10+(n+h)%10) : out≤10 := by omega

private theorem fourth_six_lower (s t q5 : Nat) (hs : s≤1)
    (hq : 11≤q5) (e : q5=(2+s)%10+t%10) : 8≤t := by omega

private theorem odd_six_conflict (t u out : Nat) (ht : t≤10) (hu : u≤1)
    (l : 1=(t+u)/10) (o : out=(t+u)%10+(t+1)%10)
    (hout : 8≤out) : False := by
  have tc : t=9 ∨ t=10 := by omega
  rcases tc with h | h <;> omega

private theorem fifth_five_upper_eleven (s t h out : Nat) (hs : s≤1)
    (e : out=(11+s)%10+(t+h)%10) : out≤11 := by omega

private theorem fourth_six_eighteen (s t u : Nat) (hs : s≤1) (ht : t≤18)
    (hu : u≤1) (l : s=(t+u)/10) (e : 11=(11+s)%10+(t+1)%10) :
    t=18 ∧ s=1 := by omega

private theorem third_six_eight (t u : Nat) (hu : u≤1)
    (l : 0=(t+u)/10) (o : 18=(t+u)%10+(t+1)%10) :
    t=8 ∧ u=1 := by omega

private theorem first_six_twelve (t u : Nat) (ht : t≤18) (hu : u≤1)
    (l : 1=(t+u)/10) (o : 5=(t+u)%10+t%10) :
    t=12 ∧ u=1 := by omega

/-- Under the full saved twelve-row observations, depth six has further
forced interior values. This endpoint is not a full-word exclusion. -/
theorem forced_depth_six (A L H : Nat → Nat → Nat)
    (r : Rules A L H) (vp : PrefixValues A) (lp : PrefixInlets L)
    (vs : SuffixValues A) (ls : SuffixInlets L) :
    A 1 5=4 ∧ L 1 5=1 ∧ A 2 5=9 ∧ L 2 4=0 ∧ L 2 5=0 ∧
    A 3 5=15 ∧ L 3 5=0 ∧ A 4 5=11 ∧ L 4 4=1 ∧
    A 5 5=11 ∧ L 5 5=1 ∧ A 6 5=3 ∧
    A 1 6=12 ∧ L 1 6=1 ∧ A 2 6=5 ∧ A 3 6=8 ∧ L 3 6=1 ∧
    A 4 6=18 ∧ L 4 5=1 ∧ A 7 4=9 ∧ L 7 4=1 ∧ A 8 4=0 := by
  rcases (prefix_data A L H r vp lp).1 with ⟨_c0,_j0,d0,c1,_j1,c2,_k2⟩
  rcases forced_middle_depth_four A L H r vp lp vs ls with
    ⟨d1,r1,d2,_j2,c3,_j3,c4,d3,r3,d4,_j4,c5,_j5,c6,_k6,d5,r5,d6,_j6,c7,j7,c8,_k8⟩
  have h0_4 : H 0 4=1 :=
    high_large 15 (H 0 3) (H 0 4) (by decide) (by decide) (r.bounds 0 (by decide) 3).2.2
      (by simpa only [d0,Nat.add_zero,Nat.zero_add] using (show H 0 4=(A 0 4+H 0 3)/10 from r.high 0 (by decide) 4 (by decide) (by decide)))
  have h1_4 : H 1 4=0 :=
    high_small 6 (H 1 3) (H 1 4) (by decide) (r.bounds 1 (by decide) 3).2.2
      (by simpa only [d1,Nat.add_zero,Nat.zero_add] using (show H 1 4=(A 1 4+H 1 3)/10 from r.high 1 (by decide) 4 (by decide) (by decide)))
  have h2_4 : H 2 4=1 :=
    high_large 12 (H 2 3) (H 2 4) (by decide) (by decide) (r.bounds 2 (by decide) 3).2.2
      (by simpa only [d2,Nat.add_zero,Nat.zero_add] using (show H 2 4=(A 2 4+H 2 3)/10 from r.high 2 (by decide) 4 (by decide) (by decide)))
  have h3_4 : H 3 4=1 :=
    high_large 12 (H 3 3) (H 3 4) (by decide) (by decide) (r.bounds 3 (by decide) 3).2.2
      (by simpa only [d3,Nat.add_zero,Nat.zero_add] using (show H 3 4=(A 3 4+H 3 3)/10 from r.high 3 (by decide) 4 (by decide) (by decide)))
  have h4_4 : H 4 4=0 :=
    high_small 5 (H 4 3) (H 4 4) (by decide) (r.bounds 4 (by decide) 3).2.2
      (by simpa only [d4,Nat.add_zero,Nat.zero_add] using (show H 4 4=(A 4 4+H 4 3)/10 from r.high 4 (by decide) 4 (by decide) (by decide)))
  have h5_4 : H 5 4=0 :=
    high_small 7 (H 5 3) (H 5 4) (by decide) (r.bounds 5 (by decide) 3).2.2
      (by simpa only [d5,Nat.add_zero,Nat.zero_add] using (show H 5 4=(A 5 4+H 5 3)/10 from r.high 5 (by decide) 4 (by decide) (by decide)))
  have h6_4 : H 6 4=1 :=
    high_large 15 (H 6 3) (H 6 4) (by decide) (by decide) (r.bounds 6 (by decide) 3).2.2
      (by simpa only [d6,Nat.add_zero,Nat.zero_add] using (show H 6 4=(A 6 4+H 6 3)/10 from r.high 6 (by decide) 4 (by decide) (by decide)))
  have q0pair := head_five (A 0 5) (L 0 4) (L 0 5)
    (r.bounds 0 (by decide) 5).1 (r.bounds 0 (by decide) 4).2.1 (r.bounds 0 (by decide) 5).2.1 (show L 0 4=(A 0 5+L 0 5)/10 from r.low 0 (by decide) 4 (by decide) (by decide))
    (by simpa only [d0,d1,h0_4,Nat.add_zero,Nat.zero_add] using (show A 1 4=(A 0 4+L 0 4)%10+(A 0 5+H 0 4)%10 from r.even 0 (by decide) (by decide) 4 (by decide) (by decide)))
  have q2pair := second_five (A 2 5) (L 2 4) (L 2 5)
    (r.bounds 2 (by decide) 5).1 (r.bounds 2 (by decide) 4).2.1 (r.bounds 2 (by decide) 5).2.1 (show L 2 4=(A 2 5+L 2 5)/10 from r.low 2 (by decide) 4 (by decide) (by decide))
    (by simpa only [d2,d3,h2_4,Nat.add_zero,Nat.zero_add] using (show A 3 4=(A 2 4+L 2 4)%10+(A 2 5+H 2 4)%10 from r.even 2 (by decide) (by decide) 4 (by decide) (by decide)))
  have q2c : A 2 5=9 ∨ A 2 5=18 :=
    q2pair.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  have q1pair := first_five (A 1 5) (L 1 5) (A 2 5)
    (r.bounds 1 (by decide) 5).2.1 (by simpa only [r1,Nat.add_zero,Nat.zero_add] using (show L 1 4=(A 1 5+L 1 5)/10 from r.low 1 (by decide) 4 (by decide) (by decide))) (by simpa only [h1_4,Nat.add_zero,Nat.zero_add] using (show A 2 5=(A 1 5+L 1 5)%10+(A 1 5+H 1 4)%10 from r.odd 1 (by decide) (by decide) 5 (by decide) (by decide))) q2c
  have q4pair := fourth_five (A 4 5) (L 4 4) (L 4 5)
    (r.bounds 4 (by decide) 5).1 (r.bounds 4 (by decide) 4).2.1 (r.bounds 4 (by decide) 5).2.1 (show L 4 4=(A 4 5+L 4 5)/10 from r.low 4 (by decide) 4 (by decide) (by decide))
    (by simpa only [d4,d5,h4_4,Nat.add_zero,Nat.zero_add] using (show A 5 4=(A 4 4+L 4 4)%10+(A 4 5+H 4 4)%10 from r.even 4 (by decide) (by decide) 4 (by decide) (by decide)))
  have q4c : A 4 5=2 ∨ A 4 5=11 :=
    q4pair.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  have q3pair := third_five (A 3 5) (L 3 5) (A 4 5)
    (r.bounds 3 (by decide) 5).1 (r.bounds 3 (by decide) 5).2.1 (by simpa only [r3,Nat.add_zero,Nat.zero_add] using (show L 3 4=(A 3 5+L 3 5)/10 from r.low 3 (by decide) 4 (by decide) (by decide)))
    (by simpa only [h3_4,Nat.add_zero,Nat.zero_add] using (show A 4 5=(A 3 5+L 3 5)%10+(A 3 5+H 3 4)%10 from r.odd 3 (by decide) (by decide) 5 (by decide) (by decide))) q4c
  have q3c : A 3 5=10 ∨ A 3 5=15 :=
    q3pair.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  have q1actual : A 1 5=4 ∧ L 1 5=1 ∧ A 2 5=9 := by
    rcases q1pair with h | ⟨q1,s1,q2⟩
    · exact h
    · exfalso
      have h2_5 : H 2 5=1 :=
        high_large 18 (H 2 4) (H 2 5) (by decide) (by decide) (r.bounds 2 (by decide) 4).2.2
          (by simpa only [q2,Nat.add_zero,Nat.zero_add] using (show H 2 5=(A 2 5+H 2 4)/10 from r.high 2 (by decide) 5 (by decide) (by decide)))
      have t2u := second_six_large (A 2 6) (L 2 6) (L 2 5) (A 3 5)
        (r.bounds 2 (by decide) 6).1 (r.bounds 2 (by decide) 6).2.1 (r.bounds 2 (by decide) 5).2.1 (show L 2 5=(A 2 6+L 2 6)/10 from r.low 2 (by decide) 5 (by decide) (by decide))
        (by simpa only [q2,h2_5,Nat.add_zero,Nat.zero_add] using (show A 3 5=(A 2 5+L 2 5)%10+(A 2 6+H 2 5)%10 from r.even 2 (by decide) (by decide) 5 (by decide) (by decide))) q3c
      have h1_5 : H 1 5=0 := by
        have eq := (show H 1 5=(A 1 5+H 1 4)/10 from r.high 1 (by decide) 5 (by decide) (by decide))
        rw [q1,h1_4] at eq
        exact eq
      have t1u := first_six_small (A 1 6) (L 1 6) (A 2 6)
        (r.bounds 1 (by decide) 6).2.1 (by simpa only [s1,Nat.add_zero,Nat.zero_add] using (show L 1 5=(A 1 6+L 1 6)/10 from r.low 1 (by decide) 5 (by decide) (by decide))) (by simpa only [h1_5,Nat.add_zero,Nat.zero_add] using (show A 2 6=(A 1 6+L 1 6)%10+(A 1 6+H 1 5)%10 from r.odd 1 (by decide) (by decide) 6 (by decide) (by decide))) t2u
      have q0c : A 0 5=0 ∨ (A 0 5=9 ∧ L 0 5=1) :=
        q0pair.elim (fun h => Or.inl h.1) (fun h => Or.inr ⟨h.1,h.2.2⟩)
      have t0l := head_six_large (A 0 5) (L 0 5) (A 0 6) (L 0 6) (H 0 5)
        (r.bounds 0 (by decide) 6).1 (r.bounds 0 (by decide) 5).2.1 (r.bounds 0 (by decide) 6).2.1 q0c
        (by simpa only [h0_4,Nat.add_zero,Nat.zero_add] using (show H 0 5=(A 0 5+H 0 4)/10 from r.high 0 (by decide) 5 (by decide) (by decide))) (show L 0 5=(A 0 6+L 0 6)/10 from r.low 0 (by decide) 5 (by decide) (by decide)) (by simpa only [q1,Nat.add_zero,Nat.zero_add] using (show A 1 5=(A 0 5+L 0 5)%10+(A 0 6+H 0 5)%10 from r.even 0 (by decide) (by decide) 5 (by decide) (by decide)))
      have t1l := even_lower (A 0 6) (L 0 6) (A 0 7) (H 0 6) (A 1 6) (show A 1 6=(A 0 6+L 0 6)%10+(A 0 7+H 0 6)%10 from r.even 0 (by decide) (by decide) 6 (by decide) (by decide))
      omega
  rcases q1actual with ⟨q1,s1,q2⟩
  have r2s2 : L 2 4=0 ∧ L 2 5=0 := by
    rcases q2pair with h | h
    · exact h.2
    · omega
  rcases r2s2 with ⟨r2,s2⟩
  have h2_5 : H 2 5=1 := by
    have eq := (show H 2 5=(A 2 5+H 2 4)/10 from r.high 2 (by decide) 5 (by decide) (by decide))
    rw [q2,h2_4] at eq
    exact eq
  have t2pair := second_six_nine (A 2 6) (L 2 6) (A 3 5)
    (r.bounds 2 (by decide) 6).1 (r.bounds 2 (by decide) 6).2.1 (by simpa only [s2,Nat.add_zero,Nat.zero_add] using (show L 2 5=(A 2 6+L 2 6)/10 from r.low 2 (by decide) 5 (by decide) (by decide)))
    (by simpa only [q2,s2,h2_5,Nat.add_zero,Nat.zero_add] using (show A 3 5=(A 2 5+L 2 5)%10+(A 2 6+H 2 5)%10 from r.even 2 (by decide) (by decide) 5 (by decide) (by decide))) q3c
  have q5u := fifth_five_upper (A 4 5) (L 4 5) (A 4 6) (H 4 5) (A 5 5)
    (r.bounds 4 (by decide) 5).2.1 q4c (show A 5 5=(A 4 5+L 4 5)%10+(A 4 6+H 4 5)%10 from r.even 4 (by decide) (by decide) 5 (by decide) (by decide))
  have q5pair := fifth_sixth_five (A 5 5) (L 5 5) (A 6 5) (L 6 4) (L 6 5) (A 7 4) (L 7 4)
    q5u (r.bounds 5 (by decide) 5).2.1 (r.bounds 6 (by decide) 5).2.1 (r.bounds 6 (by decide) 4).2.1 (r.bounds 7 (by decide) 4).2.1
    (by simpa only [r5,Nat.add_zero,Nat.zero_add] using (show L 5 4=(A 5 5+L 5 5)/10 from r.low 5 (by decide) 4 (by decide) (by decide))) (by simpa only [h5_4,Nat.add_zero,Nat.zero_add] using (show A 6 5=(A 5 5+L 5 5)%10+(A 5 5+H 5 4)%10 from r.odd 5 (by decide) (by decide) 5 (by decide) (by decide)))
    (show L 6 4=(A 6 5+L 6 5)/10 from r.low 6 (by decide) 4 (by decide) (by decide)) (by simpa only [d6,h6_4,Nat.add_zero,Nat.zero_add] using (show A 7 4=(A 6 4+L 6 4)%10+(A 6 5+H 6 4)%10 from r.even 6 (by decide) (by decide) 4 (by decide) (by decide))) (by simpa only [j7,Nat.add_zero,Nat.zero_add] using (show L 7 3=(A 7 4+L 7 4)/10 from r.low 7 (by decide) 3 (by decide) (by decide)))
  have q5l : 11≤A 5 5 := by
    rcases q5pair with h | h | h <;> omega
  have q3actual : A 3 5=15 ∧ L 3 5=0 ∧ A 4 5=11 := by
    rcases q3pair with ⟨q3,s3,q4⟩ | h
    · exfalso
      have t2 : A 2 6=0 := by
        rcases t2pair with h | h
        · exact h.2
        · omega
      have t3u := third_six_upper (L 2 6) (A 2 7) (H 2 6) (A 3 6)
        (r.bounds 2 (by decide) 6).2.1 (by simpa only [t2,Nat.add_zero,Nat.zero_add] using (show A 3 6=(A 2 6+L 2 6)%10+(A 2 7+H 2 6)%10 from r.even 2 (by decide) (by decide) 6 (by decide) (by decide)))
      have h4_5 : H 4 5=0 :=
        high_small 2 (H 4 4) (H 4 5) (by decide) (r.bounds 4 (by decide) 4).2.2
          (by simpa only [q4,Nat.add_zero,Nat.zero_add] using (show H 4 5=(A 4 5+H 4 4)/10 from r.high 4 (by decide) 5 (by decide) (by decide)))
      have t4l := fourth_six_lower (L 4 5) (A 4 6) (A 5 5)
        (r.bounds 4 (by decide) 5).2.1 q5l (by simpa only [q4,h4_5,Nat.add_zero,Nat.zero_add] using (show A 5 5=(A 4 5+L 4 5)%10+(A 4 6+H 4 5)%10 from r.even 4 (by decide) (by decide) 5 (by decide) (by decide)))
      have h3_5 : H 3 5=1 :=
        high_large 10 (H 3 4) (H 3 5) (by decide) (by decide) (r.bounds 3 (by decide) 4).2.2
          (by simpa only [q3,Nat.add_zero,Nat.zero_add] using (show H 3 5=(A 3 5+H 3 4)/10 from r.high 3 (by decide) 5 (by decide) (by decide)))
      exact odd_six_conflict (A 3 6) (L 3 6) (A 4 6)
        t3u (r.bounds 3 (by decide) 6).2.1 (by simpa only [s3,Nat.add_zero,Nat.zero_add] using (show L 3 5=(A 3 6+L 3 6)/10 from r.low 3 (by decide) 5 (by decide) (by decide)))
        (by simpa only [h3_5,Nat.add_zero,Nat.zero_add] using (show A 4 6=(A 3 6+L 3 6)%10+(A 3 6+H 3 5)%10 from r.odd 3 (by decide) (by decide) 6 (by decide) (by decide))) t4l
    · exact h
  rcases q3actual with ⟨q3,s3,q4⟩
  have r4 : L 4 4=1 := by
    rcases q4pair with h | h
    · omega
    · exact h.2
  have q5u' := fifth_five_upper_eleven (L 4 5) (A 4 6) (H 4 5) (A 5 5)
    (r.bounds 4 (by decide) 5).2.1 (by simpa only [q4,Nat.add_zero,Nat.zero_add] using (show A 5 5=(A 4 5+L 4 5)%10+(A 4 6+H 4 5)%10 from r.even 4 (by decide) (by decide) 5 (by decide) (by decide)))
  have q5actual : A 5 5=11 ∧ L 5 5=1 ∧ A 6 5=3 := by
    rcases q5pair with h | h | h
    · exact h
    · omega
    · omega
  rcases q5actual with ⟨q5,s5,q6⟩
  have h4_5 : H 4 5=1 :=
    high_large 11 (H 4 4) (H 4 5) (by decide) (by decide) (r.bounds 4 (by decide) 4).2.2
      (by simpa only [q4,Nat.add_zero,Nat.zero_add] using (show H 4 5=(A 4 5+H 4 4)/10 from r.high 4 (by decide) 5 (by decide) (by decide)))
  have h3_5 : H 3 5=1 :=
    high_large 15 (H 3 4) (H 3 5) (by decide) (by decide) (r.bounds 3 (by decide) 4).2.2
      (by simpa only [q3,Nat.add_zero,Nat.zero_add] using (show H 3 5=(A 3 5+H 3 4)/10 from r.high 3 (by decide) 5 (by decide) (by decide)))
  obtain ⟨t4,s4⟩ := fourth_six_eighteen (L 4 5) (A 4 6) (L 4 6)
    (r.bounds 4 (by decide) 5).2.1 (r.bounds 4 (by decide) 6).1 (r.bounds 4 (by decide) 6).2.1 (show L 4 5=(A 4 6+L 4 6)/10 from r.low 4 (by decide) 5 (by decide) (by decide))
    (by simpa only [q4,q5,h4_5,Nat.add_zero,Nat.zero_add] using (show A 5 5=(A 4 5+L 4 5)%10+(A 4 6+H 4 5)%10 from r.even 4 (by decide) (by decide) 5 (by decide) (by decide)))
  obtain ⟨t3,u3⟩ := third_six_eight (A 3 6) (L 3 6)
    (r.bounds 3 (by decide) 6).2.1 (by simpa only [s3,Nat.add_zero,Nat.zero_add] using (show L 3 5=(A 3 6+L 3 6)/10 from r.low 3 (by decide) 5 (by decide) (by decide)))
    (by simpa only [t4,h3_5,Nat.add_zero,Nat.zero_add] using (show A 4 6=(A 3 6+L 3 6)%10+(A 3 6+H 3 5)%10 from r.odd 3 (by decide) (by decide) 6 (by decide) (by decide)))
  have t2 : A 2 6=5 := by
    rcases t2pair with h | h
    · omega
    · exact h.2
  have h1_5 : H 1 5=0 :=
    high_small 4 (H 1 4) (H 1 5) (by decide) (r.bounds 1 (by decide) 4).2.2
      (by simpa only [q1,Nat.add_zero,Nat.zero_add] using (show H 1 5=(A 1 5+H 1 4)/10 from r.high 1 (by decide) 5 (by decide) (by decide)))
  obtain ⟨t1,u1⟩ := first_six_twelve (A 1 6) (L 1 6)
    (r.bounds 1 (by decide) 6).1 (r.bounds 1 (by decide) 6).2.1 (by simpa only [s1,Nat.add_zero,Nat.zero_add] using (show L 1 5=(A 1 6+L 1 6)/10 from r.low 1 (by decide) 5 (by decide) (by decide)))
    (by simpa only [t2,h1_5,Nat.add_zero,Nat.zero_add] using (show A 2 6=(A 1 6+L 1 6)%10+(A 1 6+H 1 5)%10 from r.odd 1 (by decide) (by decide) 6 (by decide) (by decide)))
  have r6 : L 6 4=0 := by
    have eq := (show L 6 4=(A 6 5+L 6 5)/10 from r.low 6 (by decide) 4 (by decide) (by decide))
    rw [q6] at eq
    have h := (r.bounds 6 (by decide) 5).2.1
    omega
  have d7 : A 7 4=9 := by
    have eq := (show A 7 4=(A 6 4+L 6 4)%10+(A 6 5+H 6 4)%10 from r.even 6 (by decide) (by decide) 4 (by decide) (by decide))
    rw [d6,r6,q6,h6_4] at eq
    exact eq
  have r7 : L 7 4=1 := by
    have eq := (show L 7 3=(A 7 4+L 7 4)/10 from r.low 7 (by decide) 3 (by decide) (by decide))
    rw [j7,d7] at eq
    have h := (r.bounds 7 (by decide) 4).2.1
    omega
  have h7_3 : H 7 3=1 :=
    high_large 11 (H 7 2) (H 7 3) (by decide) (by decide) (r.bounds 7 (by decide) 2).2.2
      (by simpa only [c7,Nat.add_zero,Nat.zero_add] using (show H 7 3=(A 7 3+H 7 2)/10 from r.high 7 (by decide) 3 (by decide) (by decide)))
  have d8 : A 8 4=0 := by
    have eq := (show A 8 4=(A 7 4+L 7 4)%10+(A 7 4+H 7 3)%10 from r.odd 7 (by decide) (by decide) 4 (by decide) (by decide))
    rw [d7,r7,h7_3] at eq
    exact eq
  exact ⟨q1,s1,q2,r2,s2,q3,s3,q4,r4,q5,s5,q6,t1,u1,t2,t3,u3,t4,s4,d7,r7,d8⟩

end UniformSixRelaxationProbe.Query20DepthSix
