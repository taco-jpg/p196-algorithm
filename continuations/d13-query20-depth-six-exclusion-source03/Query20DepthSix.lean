import P196.UniformSixRelaxationProbe.Query20MiddleDepthFour

/-! Exact same-stencil exclusion for the original Query20 twelve-row word.
The prior two SOURCE02 modules are proposed dependencies, not accepted
objects. Depth six uses its actual update with depth-seven remainder free.
No low equation at depth six is added, no terminal inlet is fixed, and no
hidden period or selected witness is assumed.
SOURCE03: the earlier weak q2=9-or-18 case is sharpened using
12=(12+r2)%10+(q2+1)%10; r2=0 would require remainder10.
The surviving q2=18 forces q1=9, s1=0, giving contradictory depth-six
bounds on A(1,6). SOURCE ONLY: no native verification yet. -/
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
    q=18 ∧ r=1 := by
  have rc : r=0 ∨ r=1 := by omega
  rcases rc with h | h
  · have hm : (q+1)%10<10 := Nat.mod_lt _ (by decide)
    omega
  · omega

private theorem first_five (q s : Nat) (hs : s≤1)
    (l : 0=(q+s)/10) (o : 18=(q+s)%10+q%10) :
    q=9 ∧ s=0 := by omega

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

/-- No full shared depth-six stencil has the recorded Query20 observations.
This is a symbolic exclusion of one word, not a physical realization or
a global P196 decision. -/
theorem stencil_excluded (A L H : Nat → Nat → Nat)
    (r : Rules A L H) (vp : PrefixValues A) (lp : PrefixInlets L)
    (vs : SuffixValues A) (ls : SuffixInlets L) : False := by
  rcases (prefix_data A L H r vp lp).1 with ⟨_c0,_j0,d0,_c1,_j1,_c2,_k2⟩
  rcases forced_middle_depth_four A L H r vp lp vs ls with
    ⟨d1,r1,d2,_j2,_c3,_j3,_c4,d3,r3,d4,_j4,_c5,_j5,_c6,_k6,d5,_r5,_d6,_j6,_c7,_j7,_c8,_k8⟩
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
  have q0pair := head_five (A 0 5) (L 0 4) (L 0 5)
    (r.bounds 0 (by decide) 5).1 (r.bounds 0 (by decide) 4).2.1 (r.bounds 0 (by decide) 5).2.1 (show L 0 4=(A 0 5+L 0 5)/10 from r.low 0 (by decide) 4 (by decide) (by decide))
    (by simpa only [d0,d1,h0_4,Nat.add_zero,Nat.zero_add] using (show A 1 4=(A 0 4+L 0 4)%10+(A 0 5+H 0 4)%10 from r.even 0 (by decide) (by decide) 4 (by decide) (by decide)))
  obtain ⟨q2,_r2⟩ := second_five (A 2 5) (L 2 4) (L 2 5)
    (r.bounds 2 (by decide) 5).1 (r.bounds 2 (by decide) 4).2.1 (r.bounds 2 (by decide) 5).2.1 (show L 2 4=(A 2 5+L 2 5)/10 from r.low 2 (by decide) 4 (by decide) (by decide))
    (by simpa only [d2,d3,h2_4,Nat.add_zero,Nat.zero_add] using (show A 3 4=(A 2 4+L 2 4)%10+(A 2 5+H 2 4)%10 from r.even 2 (by decide) (by decide) 4 (by decide) (by decide)))
  obtain ⟨q1,s1⟩ := first_five (A 1 5) (L 1 5)
    (r.bounds 1 (by decide) 5).2.1 (by simpa only [r1,Nat.add_zero,Nat.zero_add] using (show L 1 4=(A 1 5+L 1 5)/10 from r.low 1 (by decide) 4 (by decide) (by decide))) (by simpa only [q2,h1_4,Nat.add_zero,Nat.zero_add] using (show A 2 5=(A 1 5+L 1 5)%10+(A 1 5+H 1 4)%10 from r.odd 1 (by decide) (by decide) 5 (by decide) (by decide)))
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

end UniformSixRelaxationProbe.Query20DepthSix
