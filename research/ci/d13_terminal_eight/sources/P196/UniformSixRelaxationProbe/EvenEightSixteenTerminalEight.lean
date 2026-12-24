import P196.UniformSixRelaxationProbe.EvenEightSixteenFreeInlets

/-! Source-only terminal-eight continuation for the SAME actual field.
For the even prefix [8,16,14,9,0,0,0,8] with actual low6=1,
the preceding row7 coefficient is exactly10. Actual low7 is therefore1;
actual low8 is0 when row8 is a source, and the next observed coefficient
lies in17..18. The two early depth margins are explicit. No hidden witness
is replaced, no periodic hidden stream is assumed, and no realization
or original196 verdict is asserted. All new endpoints require their own gate.

The reviewed common-prefix/gap block is reused from LastInlet04; its
independent arithmetic helpers isolate the original finite residue facts.
The new depth6 argument uses only the SAME actual columns. -/
namespace UniformSixRelaxationProbe.EvenEightSixteenTerminalEight
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open SpatialFourRigidity.PeriodFree
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/-! Small scalar interfaces isolate arithmetic from unrelated quotients. -/
private theorem last_prefix_middle_cases
    (n j u : Nat) (hn : n≤18) (hj : j≤1)
    (hu : u=5 ∨ u=14) (hl : 1=(n+j)/10)
    (hs : u=(n+j)%10+(n+1)%10) :
    (n=12 ∧ j=0 ∧ u=5) ∨ (n=16 ∧ j=1 ∧ u=14) := by
  have hq : (n+1)/10=1 := by omega
  have hm0 := Nat.mod_add_div (n+j) 10
  have hm1 := Nat.mod_add_div (n+1) 10
  rw [← hl] at hm0
  rw [hq] at hm1
  have hf : u+19=2*n+j := by omega
  rcases hu with h5 | h14
  · left
    omega
  · right
    omega

private theorem last_prefix_first_upper
    (n j v r : Nat) (hn : n=3 ∨ n=12)
    (hj : j≤1) (hr : r<10) (hs : v=(n+j)%10+r) :
    v≤13 := by
  rcases hn with h3 | h12
  · rw [h3] at hs
    have hm : (3+j)%10=3+j := by omega
    rw [hm] at hs
    omega
  · rw [h12] at hs
    have hm : (12+j)%10=2+j := by omega
    rw [hm] at hs
    omega

private structure CommonPrefix (A L : Nat → Nat → Nat) : Prop where
  v3 : A 3 2=9
  k3 : L 3 2=1
  v4 : A 4 2=0
  n0 : A 0 3=3 ∨ A 0 3=12
  n1 : A 1 3=12
  j1 : L 1 3=0
  n2 : A 2 3=5

private theorem depth_common_prefix
    (A L H : Nat → Nat → Nat)
    (bounds : ∀ i, i≤6 → ∀ d, A i d≤18 ∧ L i d≤1 ∧ H i d≤1)
    (low : ∀ i, i≤6 → ∀ d, 1≤d → d≤3 →
      L i d=(A i (d+1)+L i (d+1))/10)
    (high : ∀ i, i≤6 → ∀ d, 1≤d → d≤3 →
      H i d=(A i d+H i (d-1))/10)
    (even : ∀ i, i≤6 → i%2=0 → ∀ d, 1≤d → d≤4 →
      A (i+1) d=(A i d+L i d)%10+(A i (d+1)+H i d)%10)
    (odd : ∀ i, i≤5 → i%2=1 → ∀ d, 1≤d → d≤4 →
      A (i+1) d=(A i d+L i d)%10+(A i d+H i (d-1))%10)
    (values : A 0 1=8 ∧ A 1 1=16 ∧ A 2 1=14 ∧ A 3 1=9 ∧
      A 4 1=0 ∧ A 5 1=0 ∧ A 6 1=0)
    (inlets : L 1 1=1 ∧ L 2 1=0 ∧ L 3 1=1 ∧ L 4 1=0) :
    CommonPrefix A L := by
  rcases values with ⟨w0,w1,w2,w3,w4,w5,_w6⟩
  rcases inlets with ⟨b1,b2,b3,b4⟩
  have hw0 : H 0 1=0 := by
    have hs : H 0 1=(A 0 1+H 0 0)/10 :=
      high 0 (by decide) 1 (by decide) (by decide)
    have hb := bounds 0 (by decide) 0
    rw [w0] at hs
    omega
  have hw1 : H 1 1=1 := by
    have hs : H 1 1=(A 1 1+H 1 0)/10 :=
      high 1 (by decide) 1 (by decide) (by decide)
    have hb := bounds 1 (by decide) 0
    rw [w1] at hs
    omega
  have hw2 : H 2 1=1 := by
    have hs : H 2 1=(A 2 1+H 2 0)/10 :=
      high 2 (by decide) 1 (by decide) (by decide)
    have hb := bounds 2 (by decide) 0
    rw [w2] at hs
    omega
  have hw4 : H 4 1=0 := by
    have hs : H 4 1=(A 4 1+H 4 0)/10 :=
      high 4 (by decide) 1 (by decide) (by decide)
    have hb := bounds 4 (by decide) 0
    rw [w4] at hs
    omega
  have hw3 : H 3 1=1 := by
    have he : A 4 1=(A 3 1+L 3 1)%10+(A 3 1+H 3 0)%10 :=
      odd 3 (by decide) (by decide) 1 (by decide) (by decide)
    have hs : H 3 1=(A 3 1+H 3 0)/10 :=
      high 3 (by decide) 1 (by decide) (by decide)
    have hb := bounds 3 (by decide) 0
    rw [w4,w3,b3] at he
    rw [w3] at hs
    omega
  have v0 : (A 0 2=8 ∧ H 0 2=0) ∨ (A 0 2=17 ∧ H 0 2=1) := by
    have he : A 1 1=(A 0 1+L 0 1)%10+(A 0 2+H 0 1)%10 :=
      even 0 (by decide) (by decide) 1 (by decide) (by decide)
    have hl : L 0 1=(A 0 2+L 0 2)/10 :=
      low 0 (by decide) 1 (by decide) (by decide)
    have hh : H 0 2=(A 0 2+H 0 1)/10 :=
      high 0 (by decide) 2 (by decide) (by decide)
    have hb := bounds 0 (by decide) 1
    have hv := bounds 0 (by decide) 2
    rw [w1,w0,hw0,Nat.add_zero] at he
    rw [hw0,Nat.add_zero] at hh
    have hbin : L 0 1=0 ∨ L 0 1=1 := by omega
    rcases hbin with hz | ho
    · left
      rw [hz] at he hl
      have hval : A 0 2=8 := by omega
      exact ⟨hval,by rw [hval] at hh; omega⟩
    · right
      rw [ho] at he hl
      have hval : A 0 2=17 := by omega
      exact ⟨hval,by rw [hval] at hh; omega⟩
  have v2 : A 2 2=4 := by
    have he : A 3 1=(A 2 1+L 2 1)%10+(A 2 2+H 2 1)%10 :=
      even 2 (by decide) (by decide) 1 (by decide) (by decide)
    have hl : L 2 1=(A 2 2+L 2 2)/10 :=
      low 2 (by decide) 1 (by decide) (by decide)
    have hb := bounds 2 (by decide) 2
    rw [w3,w2,b2,hw2] at he
    rw [b2] at hl
    omega
  have v4 : A 4 2=0 := by
    have he : A 5 1=(A 4 1+L 4 1)%10+(A 4 2+H 4 1)%10 :=
      even 4 (by decide) (by decide) 1 (by decide) (by decide)
    have hl : L 4 1=(A 4 2+L 4 2)/10 :=
      low 4 (by decide) 1 (by decide) (by decide)
    have hb := bounds 4 (by decide) 2
    rw [w5,w4,b4,hw4] at he
    rw [b4] at hl
    omega
  have vk1 : A 1 2=11 ∧ L 1 2=1 := by
    have he : A 2 2=(A 1 2+L 1 2)%10+(A 1 2+H 1 1)%10 :=
      odd 1 (by decide) (by decide) 2 (by decide) (by decide)
    have hl : L 1 1=(A 1 2+L 1 2)/10 :=
      low 1 (by decide) 1 (by decide) (by decide)
    have hb := bounds 1 (by decide) 2
    rw [v2,hw1] at he
    rw [b1] at hl
    have hq : (A 1 2+1)/10=1 := by omega
    have hm0 := Nat.mod_add_div (A 1 2+L 1 2) 10
    have hm1 := Nat.mod_add_div (A 1 2+1) 10
    rw [← hl] at hm0
    rw [hq] at hm1
    omega
  have vk3 : A 3 2=9 ∧ L 3 2=1 := by
    have he : A 4 2=(A 3 2+L 3 2)%10+(A 3 2+H 3 1)%10 :=
      odd 3 (by decide) (by decide) 2 (by decide) (by decide)
    have hl : L 3 1=(A 3 2+L 3 2)/10 :=
      low 3 (by decide) 1 (by decide) (by decide)
    have hb := bounds 3 (by decide) 2
    rw [v4,hw3] at he
    rw [b3] at hl
    have hq : (A 3 2+1)/10=1 := by omega
    have hm0 := Nat.mod_add_div (A 3 2+L 3 2) 10
    have hm1 := Nat.mod_add_div (A 3 2+1) 10
    rw [← hl] at hm0
    rw [hq] at hm1
    omega
  have hv1 : H 1 2=1 := by
    have hs : H 1 2=(A 1 2+H 1 1)/10 :=
      high 1 (by decide) 2 (by decide) (by decide)
    rw [vk1.1,hw1] at hs
    omega
  have hv2 : H 2 2=0 := by
    have hs : H 2 2=(A 2 2+H 2 1)/10 :=
      high 2 (by decide) 2 (by decide) (by decide)
    rw [v2,hw2] at hs
    omega
  have n0 : A 0 3=3 ∨ A 0 3=12 := by
    have he : A 1 2=(A 0 2+L 0 2)%10+(A 0 3+H 0 2)%10 :=
      even 0 (by decide) (by decide) 2 (by decide) (by decide)
    have hl : L 0 2=(A 0 3+L 0 3)/10 :=
      low 0 (by decide) 2 (by decide) (by decide)
    have hb := bounds 0 (by decide) 2
    have hn := bounds 0 (by decide) 3
    rw [vk1.1] at he
    have hk : L 0 2=0 ∨ L 0 2=1 := by omega
    rcases v0 with hv | hv
    · rw [hv.1,hv.2,Nat.add_zero] at he
      have hm : (8+L 0 2)%10=8+L 0 2 := by omega
      rw [hm] at he
      rcases hk with hk | hk
      · left
        rw [hk] at he hl
        omega
      · right
        rw [hk] at he hl
        omega
    · rw [hv.1,hv.2] at he
      have hm : (17+L 0 2)%10=7+L 0 2 := by omega
      rw [hm] at he
      rcases hk with hk | hk
      · left
        rw [hk] at he hl
        omega
      · right
        rw [hk] at he hl
        omega
  have n2 : A 2 3=5 ∨ A 2 3=14 := by
    have he : A 3 2=(A 2 2+L 2 2)%10+(A 2 3+H 2 2)%10 :=
      even 2 (by decide) (by decide) 2 (by decide) (by decide)
    have hl : L 2 2=(A 2 3+L 2 3)/10 :=
      low 2 (by decide) 2 (by decide) (by decide)
    have hb := bounds 2 (by decide) 2
    have hn := bounds 2 (by decide) 3
    rw [vk3.1,v2,hv2] at he
    have hm : (4+L 2 2)%10=4+L 2 2 := by omega
    rw [hm] at he
    have hk : L 2 2=0 ∨ L 2 2=1 := by omega
    rcases hk with hk | hk
    · left
      rw [hk] at he hl
      omega
    · right
      rw [hk] at he hl
      omega
  have n12 :
      (A 1 3=12 ∧ L 1 3=0 ∧ A 2 3=5) ∨
      (A 1 3=16 ∧ L 1 3=1 ∧ A 2 3=14) := by
    have he : A 2 3=(A 1 3+L 1 3)%10+(A 1 3+H 1 2)%10 :=
      odd 1 (by decide) (by decide) 3 (by decide) (by decide)
    have hl : L 1 2=(A 1 3+L 1 3)/10 :=
      low 1 (by decide) 2 (by decide) (by decide)
    have hb := bounds 1 (by decide) 3
    rw [hv1] at he
    rw [vk1.2] at hl
    exact last_prefix_middle_cases (A 1 3) (L 1 3) (A 2 3)
      hb.1 hb.2.1 n2 hl he
  have n1upper : A 1 3≤13 := by
    have he : A 1 3=(A 0 3+L 0 3)%10+(A 0 4+H 0 3)%10 :=
      even 0 (by decide) (by decide) 3 (by decide) (by decide)
    have hb := bounds 0 (by decide) 3
    have hr : (A 0 4+H 0 3)%10<10 := Nat.mod_lt _ (by decide)
    exact last_prefix_first_upper (A 0 3) (L 0 3) (A 1 3)
      ((A 0 4+H 0 3)%10) n0 hb.2.1 hr he
  have nk12 : A 1 3=12 ∧ L 1 3=0 ∧ A 2 3=5 := by
    rcases n12 with hn | hn
    · exact hn
    · omega
  exact ⟨vk3.1,vk3.2,v4,n0,nk12.1,nk12.2.1,nk12.2.2⟩

private theorem depth_common_gap
    (A L H : Nat → Nat → Nat)
    (bounds : ∀ i, i≤6 → ∀ d, A i d≤18 ∧ L i d≤1 ∧ H i d≤1)
    (low : ∀ i, i≤6 → ∀ d, 1≤d → d≤3 →
      L i d=(A i (d+1)+L i (d+1))/10)
    (high : ∀ i, i≤6 → ∀ d, 1≤d → d≤3 →
      H i d=(A i d+H i (d-1))/10)
    (even : ∀ i, i≤6 → i%2=0 → ∀ d, 1≤d → d≤4 →
      A (i+1) d=(A i d+L i d)%10+(A i (d+1)+H i d)%10)
    (odd : ∀ i, i≤5 → i%2=1 → ∀ d, 1≤d → d≤4 →
      A (i+1) d=(A i d+L i d)%10+(A i d+H i (d-1))%10)
    (hp : CommonPrefix A L) :
    A 2 3+8≤A 3 3 ∧ A 3 3≤A 2 3+10 := by
  have hx0 : (A 0 3=3 ∧ H 0 3=0) ∨ (A 0 3=3+9 ∧ H 0 3=1) := by
    have hh : H 0 3=(A 0 3+H 0 2)/10 :=
      high 0 (by decide) 3 (by decide) (by decide)
    have hb := bounds 0 (by decide) 2
    rcases hp.n0 with hn | hn
    · left
      constructor
      · exact hn
      · rw [hn] at hh
        omega
    · right
      constructor
      · omega
      · rw [hn] at hh
        omega
  have hn1 : H 1 3=1 := by
    have hh : H 1 3=(A 1 3+H 1 2)/10 :=
      high 1 (by decide) 3 (by decide) (by decide)
    have hb := bounds 1 (by decide) 2
    rw [hp.n1] at hh
    omega
  have hn2 : H 2 3=0 := by
    have hh : H 2 3=(A 2 3+H 2 2)/10 :=
      high 2 (by decide) 3 (by decide) (by decide)
    have hb := bounds 2 (by decide) 2
    rw [hp.n2] at hh
    omega
  have hb0 := bounds 0 (by decide) 4
  have hb1 := bounds 1 (by decide) 4
  have hb2 := bounds 2 (by decide) 4
  have hg := EvenLargeGapTurn.scalar_gap_bounds
    3 9 (A 0 3) (A 2 3) (A 3 3) (L 0 3) (L 2 3) (H 0 3)
    (A 0 4) (L 0 4) (A 1 4) (L 1 4) (A 2 4) (L 2 4)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    hx0 (by have h := hp.n2; omega)
    ⟨hb0.1,hb0.2.1,hb1.1,hb1.2.1,hb2.1,hb2.2.1⟩
    (low 0 (by decide) 3 (by decide) (by decide))
    (by
      have hl := low 1 (by decide) 3 (by decide) (by decide)
      rw [hp.j1] at hl
      exact hl.symm)
    (low 2 (by decide) 3 (by decide) (by decide))
    (by
      have he := even 0 (by decide) (by decide) 3 (by decide) (by decide)
      simpa only [hp.n1] using he)
    (by
      have he := even 2 (by decide) (by decide) 3 (by decide) (by decide)
      simpa only [hn2,Nat.add_zero] using he)
    (by
      have he : A 1 4=(A 0 4+L 0 4)%10+(A 0 5+H 0 4)%10 :=
        even 0 (by decide) (by decide) 4 (by decide) (by decide)
      omega)
    (by
      have he := odd 1 (by decide) (by decide) 4 (by decide) (by decide)
      simpa only [hn1] using he)
  exact hg

/- Arithmetic interfaces keep unrelated field identities out of Omega. -/
private theorem eight_small_high (a r q : Nat)
    (ha : a≤8) (hr : r≤1) (hq : q=(a+r)/10) : q=0 := by
  omega

private theorem eight_large_high (a r q : Nat)
    (ha : 10≤a) (hA : a≤18) (hr : r≤1)
    (hq : q=(a+r)/10) : q=1 := by
  omega

private theorem eight_zero_quotient (a k : Nat)
    (hq : 0=(a+k)/10) : a+k<10 := by
  omega

private theorem eight_odd_low (a k u : Nat)
    (hs : a+k<10) (hu : u=(a+k)%10+a%10) :
    u=2*a+k := by
  have ha : a<10 := by omega
  rw [Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt ha] at hu
  omega

private theorem eight_last_frame (v k u j : Nat)
    (hv : v≤18) (hk : k≤1) (hj : j≤1)
    (hq : 1=(v+k)/10) (hout : 8=1+v%10)
    (hu : v=2*u+j) : v=17 ∧ u=8 ∧ j=1 := by
  have hlo : 9≤v := by omega
  have v17 : v=17 := by omega
  omega

private theorem eight_middle_frame (n j u l b : Nat)
    (hn : 13≤n ∧ n≤15) (hj : j≤1) (hl : l≤1) (hb : b≤1)
    (hu : u+19=2*n+j) (hout : 8=b+u%10)
    (hq : b=(u+l)/10) :
    n=13 ∧ j=1 ∧ u=8 ∧ b=0 := by
  have ub : 7≤u ∧ u≤12 := by omega
  have ult : u<10 := by
    apply Decidable.byContradiction
    intro hnot
    have hquot : u/10=1 := by omega
    have hrem : u%10≤2 := by omega
    omega
  rw [Nat.mod_eq_of_lt ult] at hout
  have b0 : b=0 := by omega
  omega

private theorem eight_initial_predecessor (n j h p e : Nat)
    (hx : (n=3 ∧ h=0) ∨ (n=12 ∧ h=1))
    (hj : j≤1) (hp : p≤18) (he : e≤1)
    (hl : j=(p+e)/10)
    (hs : 12=(n+j)%10+(p+h)%10) :
    (p=9 ∧ e=0) ∨ p=18 := by
  have jb : j=0 ∨ j=1 := by omega
  rcases hx with hx | hx
  · rw [hx.1,hx.2,Nat.add_zero] at hs
    rcases jb with j0 | j1
    · rw [j0] at hs hl
      left
      omega
    · rw [j1] at hs hl
      right
      omega
  · rw [hx.1,hx.2] at hs
    rcases jb with j0 | j1
    · rw [j0] at hs hl
      omega
    · rw [j1] at hs hl
      right
      omega

private theorem eight_saturated_predecessor
    (p0 e0 p1 e1 p2 e2 j2 r : Nat)
    (hp0 : (p0=9 ∧ e0=0) ∨ p0=18)
    (he0 : e0≤1) (_he1 : e1≤1) (_hp2 : p2≤18)
    (he2 : e2≤1) (_hj2 : j2≤1)
    (hs0 : p1=(p0+e0)%10+r)
    (hl1 : p1+e1<10)
    (hs1 : p2=(p1+e1)%10+(p1+1)%10)
    (hout : 13=5+j2+p2%10)
    (hl2 : j2=(p2+e2)/10) :
    p0=18 ∧ p1=8 ∧ e1=0 ∧ p2=17 := by
  have p1lo : 8≤p1 := by
    rcases hp0 with h9 | h18
    · rw [h9.1,h9.2] at hs0
      omega
    · rw [h18] at hs0
      omega
  have pcases : p1=8 ∨ p1=9 := by omega
  rw [Nat.mod_eq_of_lt hl1] at hs1
  rcases pcases with p8 | p9
  · rw [p8] at hs1
    have ecase : e1=0 ∨ e1=1 := by omega
    rcases ecase with e0case | e1case
    · have p17 : p2=17 := by omega
      have p18 : p0=18 := by
        rcases hp0 with h9 | h18
        · rw [h9.1,h9.2,p8] at hs0
          omega
        · exact h18
      exact ⟨p18,p8,e0case,p17⟩
    · have p18 : p2=18 := by omega
      rw [p18] at hout hl2
      omega
  · rw [p9] at hs1 hl1
    have e10 : e1=0 := by omega
    have p29 : p2=9 := by omega
    rw [p29] at hout
    omega

private theorem eight_reset_eighteen (e r f : Nat)
    (he : e≤1) (_hr : r≤18) (_hf : f≤1)
    (hs : 8=(18+e)%10+(r+1)%10)
    (hl : e=(r+f)/10) : e=0 ∧ r=9 ∧ f=0 := by
  have hfirst : (18+e)%10=8+e := by omega
  rw [hfirst] at hs
  have e0 : e=0 := by omega
  rw [e0] at hl
  have rsmall : r+f<10 := by omega
  omega

private theorem eight_nine_and_zero (u k r : Nat)
    (hu : u=9+r) (hl : 0=(u+k)/10) :
    u=9 ∧ k=0 ∧ r=0 := by
  omega

private theorem eight_nine_residue (s k : Nat)
    (hl : 0=(s+k)/10) (hr : (s+1)%10=0) :
    s=9 ∧ k=0 := by
  omega

private theorem eight_r4_bounds (k r : Nat)
    (hk : k≤1) (hr : r=(18+k)%10+9) :
    17≤r ∧ r≤18 := by
  omega

private theorem eight_p5_bounds (r p : Nat)
    (hr : 17≤r ∧ r≤18) (hp : p=7+(r+1)%10) :
    15≤p ∧ p≤16 := by
  omega

private theorem last_odd_high_form
    (n j m : Nat) (hn : 13≤n ∧ n≤15) (hj : j≤1)
    (hs : m=(n+j)%10+(n+1)%10) : m+19=2*n+j := by
  have q0 : (n+j)/10=1 := by omega
  have q1 : (n+1)/10=1 := by omega
  have hm0 := Nat.mod_add_div (n+j) 10
  have hm1 := Nat.mod_add_div (n+1) 10
  rw [q0] at hm0
  rw [q1] at hm1
  omega

private theorem eight_small_mod (a k : Nat)
    (ha : a≤8) (hk : k≤1) : (a+k)%10=a+k := by
  omega

private theorem eight_nine_zero_high (h : Nat)
    (hh : h≤1) (he : 0=(9+1)%10+(9+h)%10) : h=1 := by
  omega

private structure EightRules (A L H : Nat → Nat → Nat) : Prop where
  bounds : ∀ i, i≤6 → ∀ d, A i d≤18 ∧ L i d≤1 ∧ H i d≤1
  low : ∀ i, i≤6 → ∀ d, 1≤d → (d≤3 ∨ i+2*d≤12) →
    L i d=(A i (d+1)+L i (d+1))/10
  high : ∀ i, i≤6 → ∀ d, 1≤d → (d≤3 ∨ i+2*d≤12) →
    H i d=(A i d+H i (d-1))/10
  even : ∀ i, i≤6 → i%2=0 → ∀ d, 1≤d → (d≤4 ∨ i+2*d≤12) →
    A (i+1) d=(A i d+L i d)%10+(A i (d+1)+H i d)%10
  odd : ∀ i, i≤5 → i%2=1 → ∀ d, 1≤d → (d≤4 ∨ i+2*d≤13) →
    A (i+1) d=(A i d+L i d)%10+(A i d+H i (d-1))%10

private structure EightSaturation (A L : Nat → Nat → Nat) : Prop where
  v6 : A 6 2=17
  v5 : A 5 2=8
  n3 : A 3 3=13
  n4 : A 4 3=8
  p0 : A 0 4=18
  p1 : A 1 4=8
  e1 : L 1 4=0
  p2 : A 2 4=17

private theorem depth_eight_saturation
    (A L H : Nat → Nat → Nat) (R : EightRules A L H)
    (hp : CommonPrefix A L)
    (gap : A 2 3+8≤A 3 3 ∧ A 3 3≤A 2 3+10)
    (w5 : A 5 1=0) (w6 : A 6 1=0) (w7 : A 7 1=8)
    (b5 : L 5 1=0) (b6 : L 6 1=1) :
    EightSaturation A L := by
  have hw5 : H 5 1=0 :=
    eight_small_high 0 (H 5 0) (H 5 1) (by decide)
      (R.bounds 5 (by decide) 0).2.2
      (by simpa only [w5] using R.high 5 (by decide) 1 (by decide) (by decide))
  have hw6 : H 6 1=0 :=
    eight_small_high 0 (H 6 0) (H 6 1) (by decide)
      (R.bounds 6 (by decide) 0).2.2
      (by simpa only [w6] using R.high 6 (by decide) 1 (by decide) (by decide))
  have out6 : 8=1+A 6 2%10 := by
    have he : A 7 1=(A 6 1+L 6 1)%10+(A 6 2+H 6 1)%10 :=
      R.even 6 (by decide) (by decide) 1 (by decide) (by decide)
    simpa only [w7,w6,b6,hw6,Nat.zero_add,Nat.add_zero] using he
  have sum5 : A 5 2+L 5 2<10 :=
    eight_zero_quotient (A 5 2) (L 5 2)
      (by simpa only [b5] using R.low 5 (by decide) 1 (by decide) (by decide))
  have out5 : A 6 2=2*A 5 2+L 5 2 :=
    eight_odd_low (A 5 2) (L 5 2) (A 6 2) sum5
      (by
        have he : A 6 2=(A 5 2+L 5 2)%10+(A 5 2+H 5 1)%10 :=
          R.odd 5 (by decide) (by decide) 2 (by decide) (by decide)
        simpa only [hw5,Nat.add_zero] using he)
  have vframe : A 6 2=17 ∧ A 5 2=8 ∧ L 5 2=1 :=
    eight_last_frame (A 6 2) (L 6 2) (A 5 2) (L 5 2)
      (R.bounds 6 (by decide) 2).1
      (R.bounds 6 (by decide) 2).2.1
      (R.bounds 5 (by decide) 2).2.1
      (by simpa only [b6] using R.low 6 (by decide) 1 (by decide) (by decide))
      out6 out5
  have n3bounds : 13≤A 3 3 ∧ A 3 3≤15 := by
    simpa only [hp.n2] using gap
  have hw3 : H 3 1=1 :=
    eight_nine_zero_high (H 3 1) (R.bounds 3 (by decide) 1).2.2
      (by
        have he : A 4 2=(A 3 2+L 3 2)%10+(A 3 2+H 3 1)%10 :=
          R.odd 3 (by decide) (by decide) 2 (by decide) (by decide)
        simpa only [hp.v4,hp.v3,hp.k3] using he)
  have hv3 : H 3 2=1 := by
    have hh : H 3 2=(A 3 2+H 3 1)/10 :=
      R.high 3 (by decide) 2 (by decide) (by decide)
    rw [hp.v3,hw3] at hh
    exact hh
  have hv4 : H 4 2=0 :=
    eight_small_high 0 (H 4 1) (H 4 2) (by decide)
      (R.bounds 4 (by decide) 1).2.2
      (by simpa only [hp.v4] using R.high 4 (by decide) 2 (by decide) (by decide))
  have n4form : A 4 3+19=2*A 3 3+L 3 3 :=
    last_odd_high_form (A 3 3) (L 3 3) (A 4 3) n3bounds
      (R.bounds 3 (by decide) 3).2.1
      (by
        have he : A 4 3=(A 3 3+L 3 3)%10+(A 3 3+H 3 2)%10 :=
          R.odd 3 (by decide) (by decide) 3 (by decide) (by decide)
        simpa only [hv3] using he)
  have v5eq : 8=L 4 2+A 4 3%10 := by
    have he : A 5 2=(A 4 2+L 4 2)%10+(A 4 3+H 4 2)%10 :=
      R.even 4 (by decide) (by decide) 2 (by decide) (by decide)
    have hkmod : L 4 2%10=L 4 2 :=
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (R.bounds 4 (by decide) 2).2.1 (by decide))
    simpa only [vframe.2.1,hp.v4,hv4,Nat.zero_add,Nat.add_zero,hkmod] using he
  have nf : A 3 3=13 ∧ L 3 3=1 ∧ A 4 3=8 ∧ L 4 2=0 :=
    eight_middle_frame (A 3 3) (L 3 3) (A 4 3) (L 4 3) (L 4 2)
      n3bounds (R.bounds 3 (by decide) 3).2.1
      (R.bounds 4 (by decide) 3).2.1 (R.bounds 4 (by decide) 2).2.1
      n4form v5eq (R.low 4 (by decide) 2 (by decide) (by decide))
  have hn1 : H 1 3=1 :=
    eight_large_high 12 (H 1 2) (H 1 3) (by decide) (by decide)
      (R.bounds 1 (by decide) 2).2.2
      (by simpa only [hp.n1] using R.high 1 (by decide) 3 (by decide) (by decide))
  have hn2 : H 2 3=0 :=
    eight_small_high 5 (H 2 2) (H 2 3) (by decide)
      (R.bounds 2 (by decide) 2).2.2
      (by simpa only [hp.n2] using R.high 2 (by decide) 3 (by decide) (by decide))
  have hx0 : (A 0 3=3 ∧ H 0 3=0) ∨ (A 0 3=12 ∧ H 0 3=1) := by
    have hh : H 0 3=(A 0 3+H 0 2)/10 :=
      R.high 0 (by decide) 3 (by decide) (by decide)
    rcases hp.n0 with h3 | h12
    · exact Or.inl ⟨h3,
        eight_small_high 3 (H 0 2) (H 0 3) (by decide)
          (R.bounds 0 (by decide) 2).2.2 (by simpa only [h3] using hh)⟩
    · exact Or.inr ⟨h12,
        eight_large_high 12 (H 0 2) (H 0 3) (by decide) (by decide)
          (R.bounds 0 (by decide) 2).2.2 (by simpa only [h12] using hh)⟩
  have p0cases : (A 0 4=9 ∧ L 0 4=0) ∨ A 0 4=18 :=
    eight_initial_predecessor (A 0 3) (L 0 3) (H 0 3) (A 0 4) (L 0 4)
      hx0 (R.bounds 0 (by decide) 3).2.1
      (R.bounds 0 (by decide) 4).1 (R.bounds 0 (by decide) 4).2.1
      (R.low 0 (by decide) 3 (by decide) (by decide))
      (by
        have he : A 1 3=(A 0 3+L 0 3)%10+(A 0 4+H 0 3)%10 :=
          R.even 0 (by decide) (by decide) 3 (by decide) (by decide)
        simpa only [hp.n1] using he)
  have p1sum : A 1 4+L 1 4<10 :=
    eight_zero_quotient (A 1 4) (L 1 4)
      (by simpa only [hp.j1] using R.low 1 (by decide) 3 (by decide) (by decide))
  have p2form : 13=5+L 2 3+A 2 4%10 := by
    have he : A 3 3=(A 2 3+L 2 3)%10+(A 2 4+H 2 3)%10 :=
      R.even 2 (by decide) (by decide) 3 (by decide) (by decide)
    have hm := eight_small_mod 5 (L 2 3) (by decide) (R.bounds 2 (by decide) 3).2.1
    simpa only [nf.1,hp.n2,hn2,Nat.add_zero,hm] using he
  have ps : A 0 4=18 ∧ A 1 4=8 ∧ L 1 4=0 ∧ A 2 4=17 :=
    eight_saturated_predecessor
      (A 0 4) (L 0 4) (A 1 4) (L 1 4) (A 2 4) (L 2 4)
      (L 2 3) ((A 0 5+H 0 4)%10)
      p0cases (R.bounds 0 (by decide) 4).2.1
      (R.bounds 1 (by decide) 4).2.1 (R.bounds 2 (by decide) 4).1
      (R.bounds 2 (by decide) 4).2.1 (R.bounds 2 (by decide) 3).2.1
      (R.even 0 (by decide) (by decide) 4 (by decide) (by decide))
      p1sum
      (by
        have he : A 2 4=(A 1 4+L 1 4)%10+(A 1 4+H 1 3)%10 :=
          R.odd 1 (by decide) (by decide) 4 (by decide) (by decide)
        simpa only [hn1] using he)
      p2form (R.low 2 (by decide) 3 (by decide) (by decide))
  exact ⟨vframe.1,vframe.2.1,nf.1,nf.2.2.1,ps.1,ps.2.1,ps.2.2.1,ps.2.2.2⟩

private theorem depth_eight_tail
    (A L H : Nat → Nat → Nat) (R : EightRules A L H)
    (sat : EightSaturation A L) : A 7 2=10 := by
  have hp0 : H 0 4=1 :=
    eight_large_high 18 (H 0 3) (H 0 4) (by decide) (by decide)
      (R.bounds 0 (by decide) 3).2.2
      (by simpa only [sat.p0] using R.high 0 (by decide) 4 (by decide) (by decide))
  have hp1 : H 1 4=0 :=
    eight_small_high 8 (H 1 3) (H 1 4) (by decide)
      (R.bounds 1 (by decide) 3).2.2
      (by simpa only [sat.p1] using R.high 1 (by decide) 4 (by decide) (by decide))
  have rs : L 0 4=0 ∧ A 0 5=9 ∧ L 0 5=0 :=
    eight_reset_eighteen (L 0 4) (A 0 5) (L 0 5)
      (R.bounds 0 (by decide) 4).2.1 (R.bounds 0 (by decide) 5).1
      (R.bounds 0 (by decide) 5).2.1
      (by
        have he : A 1 4=(A 0 4+L 0 4)%10+(A 0 5+H 0 4)%10 :=
          R.even 0 (by decide) (by decide) 4 (by decide) (by decide)
        simpa only [sat.p1,sat.p0,hp0] using he)
      (R.low 0 (by decide) 4 (by decide) (by decide))
  have hr0 : H 0 5=1 := by
    have hh : H 0 5=(A 0 5+H 0 4)/10 :=
      R.high 0 (by decide) 5 (by decide) (by decide)
    rw [rs.2.1,hp0] at hh
    exact hh
  have r1 : A 1 5=9 ∧ L 1 5=0 ∧ (A 0 6+1)%10=0 :=
    eight_nine_and_zero (A 1 5) (L 1 5) ((A 0 6+1)%10)
      (by
        have he : A 1 5=(A 0 5+L 0 5)%10+(A 0 6+H 0 5)%10 :=
          R.even 0 (by decide) (by decide) 5 (by decide) (by decide)
        simpa only [rs.2.1,rs.2.2,hr0] using he)
      (by simpa only [sat.e1] using R.low 1 (by decide) 4 (by decide) (by decide))
  have s0 : A 0 6=9 ∧ L 0 6=0 :=
    eight_nine_residue (A 0 6) (L 0 6)
      (by simpa only [rs.2.2] using R.low 0 (by decide) 5 (by decide) (by decide))
      r1.2.2
  have hs0 : H 0 6=1 := by
    have hh : H 0 6=(A 0 6+H 0 5)/10 :=
      R.high 0 (by decide) 6 (by decide) (by decide)
    rw [s0.1,hr0] at hh
    exact hh
  have s1 : A 1 6=9 ∧ L 1 6=0 ∧ (A 0 7+1)%10=0 :=
    eight_nine_and_zero (A 1 6) (L 1 6) ((A 0 7+1)%10)
      (by
        have he : A 1 6=(A 0 6+L 0 6)%10+(A 0 7+H 0 6)%10 :=
          R.even 0 (by decide) (by decide) 6 (by decide) (by decide)
        simpa only [s0.1,s0.2,hs0] using he)
      (by simpa only [r1.2.1] using R.low 1 (by decide) 5 (by decide) (by decide))
  have hr1 : H 1 5=0 := by
    have hh : H 1 5=(A 1 5+H 1 4)/10 :=
      R.high 1 (by decide) 5 (by decide) (by decide)
    rw [r1.1,hp1] at hh
    exact hh
  have s2 : A 2 6=18 := by
    have he : A 2 6=(A 1 6+L 1 6)%10+(A 1 6+H 1 5)%10 :=
      R.odd 1 (by decide) (by decide) 6 (by decide) (by decide)
    rw [s1.1,s1.2.1,hr1] at he
    exact he
  have r2 : A 2 5=18 := by
    have he : A 2 5=(A 1 5+L 1 5)%10+(A 1 5+H 1 4)%10 :=
      R.odd 1 (by decide) (by decide) 5 (by decide) (by decide)
    rw [r1.1,r1.2.1,hp1] at he
    exact he
  have f2 : L 2 5=1 :=
    eight_large_high 18 (L 2 6) (L 2 5) (by decide) (by decide)
      (R.bounds 2 (by decide) 6).2.1
      (by simpa only [s2] using R.low 2 (by decide) 5 (by decide) (by decide))
  have hp2 : H 2 4=1 :=
    eight_large_high 17 (H 2 3) (H 2 4) (by decide) (by decide)
      (R.bounds 2 (by decide) 3).2.2
      (by simpa only [sat.p2] using R.high 2 (by decide) 4 (by decide) (by decide))
  have hr2 : H 2 5=1 := by
    have hh : H 2 5=(A 2 5+H 2 4)/10 :=
      R.high 2 (by decide) 5 (by decide) (by decide)
    rw [r2,hp2] at hh
    exact hh
  have r3 : A 3 5=18 := by
    have he : A 3 5=(A 2 5+L 2 5)%10+(A 2 6+H 2 5)%10 :=
      R.even 2 (by decide) (by decide) 5 (by decide) (by decide)
    rw [r2,f2,s2,hr2] at he
    exact he
  have e2 : L 2 4=1 := by
    have hl : L 2 4=(A 2 5+L 2 5)/10 :=
      R.low 2 (by decide) 4 (by decide) (by decide)
    rw [r2,f2] at hl
    exact hl
  have p3 : A 3 4=17 := by
    have he : A 3 4=(A 2 4+L 2 4)%10+(A 2 5+H 2 4)%10 :=
      R.even 2 (by decide) (by decide) 4 (by decide) (by decide)
    rw [sat.p2,e2,r2,hp2] at he
    exact he
  have e3 : L 3 4=1 :=
    eight_large_high 18 (L 3 5) (L 3 4) (by decide) (by decide)
      (R.bounds 3 (by decide) 5).2.1
      (by simpa only [r3] using R.low 3 (by decide) 4 (by decide) (by decide))
  have hn3 : H 3 3=1 :=
    eight_large_high 13 (H 3 2) (H 3 3) (by decide) (by decide)
      (R.bounds 3 (by decide) 2).2.2
      (by simpa only [sat.n3] using R.high 3 (by decide) 3 (by decide) (by decide))
  have p4 : A 4 4=16 := by
    have he : A 4 4=(A 3 4+L 3 4)%10+(A 3 4+H 3 3)%10 :=
      R.odd 3 (by decide) (by decide) 4 (by decide) (by decide)
    rw [p3,e3,hn3] at he
    exact he
  have hp3 : H 3 4=1 := by
    have hh : H 3 4=(A 3 4+H 3 3)/10 :=
      R.high 3 (by decide) 4 (by decide) (by decide)
    rw [p3,hn3] at hh
    exact hh
  have r4b : 17≤A 4 5 ∧ A 4 5≤18 :=
    eight_r4_bounds (L 3 5) (A 4 5) (R.bounds 3 (by decide) 5).2.1
      (by
        have he : A 4 5=(A 3 5+L 3 5)%10+(A 3 5+H 3 4)%10 :=
          R.odd 3 (by decide) (by decide) 5 (by decide) (by decide)
        simpa only [r3,hp3] using he)
  have e4 : L 4 4=1 :=
    eight_large_high (A 4 5) (L 4 5) (L 4 4)
      (Nat.le_trans (by decide : 10≤17) r4b.1) r4b.2
      (R.bounds 4 (by decide) 5).2.1
      (R.low 4 (by decide) 4 (by decide) (by decide))
  have hp4 : H 4 4=1 :=
    eight_large_high 16 (H 4 3) (H 4 4) (by decide) (by decide)
      (R.bounds 4 (by decide) 3).2.2
      (by simpa only [p4] using R.high 4 (by decide) 4 (by decide) (by decide))
  have p5b : 15≤A 5 4 ∧ A 5 4≤16 :=
    eight_p5_bounds (A 4 5) (A 5 4) r4b
      (by
        have he : A 5 4=(A 4 4+L 4 4)%10+(A 4 5+H 4 4)%10 :=
          R.even 4 (by decide) (by decide) 4 (by decide) (by decide)
        simpa only [p4,e4,hp4] using he)
  have j4 : L 4 3=1 := by
    have hl : L 4 3=(A 4 4+L 4 4)/10 :=
      R.low 4 (by decide) 3 (by decide) (by decide)
    rw [p4,e4] at hl
    exact hl
  have hn4 : H 4 3=0 :=
    eight_small_high 8 (H 4 2) (H 4 3) (by decide)
      (R.bounds 4 (by decide) 2).2.2
      (by simpa only [sat.n4] using R.high 4 (by decide) 3 (by decide) (by decide))
  have n5 : A 5 3=15 := by
    have he : A 5 3=(A 4 3+L 4 3)%10+(A 4 4+H 4 3)%10 :=
      R.even 4 (by decide) (by decide) 3 (by decide) (by decide)
    rw [sat.n4,j4,p4,hn4] at he
    exact he
  have j5 : L 5 3=1 :=
    eight_large_high (A 5 4) (L 5 4) (L 5 3)
      (Nat.le_trans (by decide : 10≤15) p5b.1)
      (Nat.le_trans p5b.2 (by decide : 16≤18))
      (R.bounds 5 (by decide) 4).2.1
      (R.low 5 (by decide) 3 (by decide) (by decide))
  have hv5 : H 5 2=0 :=
    eight_small_high 8 (H 5 1) (H 5 2) (by decide)
      (R.bounds 5 (by decide) 1).2.2
      (by simpa only [sat.v5] using R.high 5 (by decide) 2 (by decide) (by decide))
  have n6 : A 6 3=11 := by
    have he : A 6 3=(A 5 3+L 5 3)%10+(A 5 3+H 5 2)%10 :=
      R.odd 5 (by decide) (by decide) 3 (by decide) (by decide)
    rw [n5,j5,hv5] at he
    exact he
  have k6 : L 6 2=1 :=
    eight_large_high 11 (L 6 3) (L 6 2) (by decide) (by decide)
      (R.bounds 6 (by decide) 3).2.1
      (by simpa only [n6] using R.low 6 (by decide) 2 (by decide) (by decide))
  have hv6 : H 6 2=1 :=
    eight_large_high 17 (H 6 1) (H 6 2) (by decide) (by decide)
      (R.bounds 6 (by decide) 1).2.2
      (by simpa only [sat.v6] using R.high 6 (by decide) 2 (by decide) (by decide))
  have he : A 7 2=(A 6 2+L 6 2)%10+(A 6 3+H 6 2)%10 :=
    R.even 6 (by decide) (by decide) 2 (by decide) (by decide)
  rw [sat.v6,k6,n6,hv6] at he
  exact he

private theorem depth_eight_predecessor
    (A L H : Nat → Nat → Nat) (R : EightRules A L H)
    (values : A 0 1=8 ∧ A 1 1=16 ∧ A 2 1=14 ∧ A 3 1=9 ∧
      A 4 1=0 ∧ A 5 1=0 ∧ A 6 1=0 ∧ A 7 1=8)
    (inlets : L 1 1=1 ∧ L 2 1=0 ∧ L 3 1=1 ∧
      L 4 1=0 ∧ L 5 1=0 ∧ L 6 1=1) : A 7 2=10 := by
  rcases values with ⟨w0,w1,w2,w3,w4,w5,w6,w7⟩
  rcases inlets with ⟨b1,b2,b3,b4,b5,b6⟩
  have low0 := fun i hi d hd1 hd3 => R.low i hi d hd1 (Or.inl hd3)
  have high0 := fun i hi d hd1 hd3 => R.high i hi d hd1 (Or.inl hd3)
  have even0 := fun i hi he d hd1 hd4 => R.even i hi he d hd1 (Or.inl hd4)
  have odd0 := fun i hi he d hd1 hd4 => R.odd i hi he d hd1 (Or.inl hd4)
  have hp := depth_common_prefix A L H R.bounds low0 high0 even0 odd0
    ⟨w0,w1,w2,w3,w4,w5,w6⟩ ⟨b1,b2,b3,b4⟩
  have gap := depth_common_gap A L H R.bounds low0 high0 even0 odd0 hp
  exact depth_eight_tail A L H R
    (depth_eight_saturation A L H R hp gap w5 w6 w7 b5 b6)

/-- Early depth6 and depth5 operations retain their stronger source margins.
The blockwise origin is used only through the accepted monotonicity lemma. -/
private theorem eight_source_margin (t c i d : Nat)
    (ho : ∀ u, t≤u → u≤t+7 → origin u+5≤c)
    (hdeep0 : origin (t+1)+7≤c) (hdeep2 : origin (t+3)+6≤c)
    (hi : i≤6) (hd : d≤4 ∨ i+2*d≤13) :
    origin (t+i)+d+1≤c := by
  rcases hd with hd4 | hdeep
  · have hou := ho (t+i) (by omega) (by omega)
    omega
  · by_cases hd4 : d≤4
    · have hou := ho (t+i) (by omega) (by omega)
      omega
    · by_cases hd6 : d=6
      · have hi1 : i≤1 := by omega
        have hm : origin (t+i)≤origin (t+1) := origin_mono (by omega)
        omega
      · have hi3 : i≤3 := by omega
        have hm : origin (t+i)≤origin (t+3) := origin_mono (by omega)
        omega

private theorem eight_target_margin (t c i d : Nat)
    (ho : ∀ u, t≤u → u≤t+7 → origin u+5≤c)
    (hdeep2 : origin (t+3)+6≤c)
    (hi : i≤6) (hd : d≤4 ∨ i+2*d≤13) :
    origin (t+i+1)+d≤c := by
  by_cases hd5 : d≤5
  · have hov := ho (t+i+1) (by omega) (by omega)
    omega
  · have hi1 : i≤1 := by rcases hd with h | h <;> omega
    have hd6 : d≤6 := by rcases hd with h | h <;> omega
    have hm : origin (t+i+1)≤origin (t+3) := origin_mono (by omega)
    omega

private theorem eight_ten_odd (k u : Nat)
    (hk : k≤1) (hu : u=(10+k)%10+10%10) : u=k := by
  omega

private theorem eight_observed_next (r u : Nat)
    (hr : r≤1) (hu : u=(8+1)%10+(8+r)%10) :
    17≤u ∧ u≤18 := by
  omega

/-- The row7 coefficient is a final-target observation; no row7 carry bound
is used here. The early deeper-column margins are additional hypotheses. -/
theorem coefficient_prefix_eight_predecessor_value {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (t c : Nat)
    (ht : t+7≤T) (hc : c+2<M) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+7 → origin u+5≤c)
    (hdeep0 : origin (t+1)+7≤c) (hdeep2 : origin (t+3)+6≤c)
    (hz0 : Fields.column E t (c-1)=8)
    (hz1 : Fields.column E (t+1) (c-1)=16)
    (hz2 : Fields.column E (t+2) (c-1)=14)
    (hz3 : Fields.column E (t+3) (c-1)=9)
    (hz4 : Fields.column E (t+4) (c-1)=0)
    (hz5 : Fields.column E (t+5) (c-1)=0)
    (hz6 : Fields.column E (t+6) (c-1)=0)
    (hz7 : Fields.column E (t+7) (c-1)=8)
    (hlow6 : Fields.inlet E (t+6) (c-1)=1) :
    Fields.column E (t+7) (c-2)=10 := by
  have hcol : c-1+1=c := by
    have hh := ho t (by omega) (by omega)
    omega
  have odd_step (i : Nat) (hi : i≤5) (hp : i%2=1) :
      Fields.column E (t+i+1) (c-1)=
        (Fields.column E (t+i) (c-1)+Fields.inlet E (t+i) (c-1))%10+
        (Fields.column E (t+i) (c-1)+Fields.high E (t+i) c)%10 := by
    have hou := ho (t+i) (by omega) (by omega)
    have hov := ho (t+i+1) (by omega) (by omega)
    have hg : growth (t+i)=0 := by unfold growth; omega
    have hs := Physical.column_step E h (t+i) (c-1)
      (by omega) (by omega) (by omega) (by omega)
    simpa only [hg,Nat.sub_zero,hcol] using hs
  have hlow1 : Fields.inlet E (t+1) (c-1)=1 := by
    have he : Fields.column E (t+2) (c-1)=
        (Fields.column E (t+1) (c-1)+Fields.inlet E (t+1) (c-1))%10+
        (Fields.column E (t+1) (c-1)+Fields.high E (t+1) c)%10 := by
      simpa only [show t+1+1=t+2 by omega] using odd_step 1 (by decide) (by decide)
    have hb := Physical.inlet_bound E h (t+1) (c-1) (by omega)
    have hh := Physical.high_bound E h (t+1) c (by omega)
    rw [hz2,hz1] at he
    omega
  have hlow3 : Fields.inlet E (t+3) (c-1)=1 := by
    have he : Fields.column E (t+4) (c-1)=
        (Fields.column E (t+3) (c-1)+Fields.inlet E (t+3) (c-1))%10+
        (Fields.column E (t+3) (c-1)+Fields.high E (t+3) c)%10 := by
      simpa only [show t+3+1=t+4 by omega] using odd_step 3 (by decide) (by decide)
    have hb := Physical.inlet_bound E h (t+3) (c-1) (by omega)
    have hh := Physical.high_bound E h (t+3) c (by omega)
    rw [hz4,hz3] at he
    omega
  have hlow5 : Fields.inlet E (t+5) (c-1)=0 := by
    have he : Fields.column E (t+6) (c-1)=
        (Fields.column E (t+5) (c-1)+Fields.inlet E (t+5) (c-1))%10+
        (Fields.column E (t+5) (c-1)+Fields.high E (t+5) c)%10 := by
      simpa only [show t+5+1=t+6 by omega] using odd_step 5 (by decide) (by decide)
    have hb := Physical.inlet_bound E h (t+5) (c-1) (by omega)
    have hh := Physical.high_bound E h (t+5) c (by omega)
    rw [hz6,hz5] at he
    omega
  have hlow4 : Fields.inlet E (t+4) (c-1)=0 := by
    have hou := ho (t+4) (by omega) (by omega)
    have hov := ho (t+4+1) (by omega) (by omega)
    have hg : growth (t+4)=1 := by unfold growth; omega
    have hs := Physical.column_step E h (t+4) (c-1)
      (by omega) (by omega) (by omega) (by omega)
    have he : Fields.column E (t+5) (c-1)=
        (Fields.column E (t+4) (c-1)+Fields.inlet E (t+4) (c-1))%10+
        (Fields.column E (t+4) (c-1-1)+Fields.high E (t+4) (c-1-1+1))%10 := by
      simpa only [hg,show t+4+1=t+5 by omega] using hs
    have hb := Physical.inlet_bound E h (t+4) (c-1) (by omega)
    rw [hz5,hz4] at he
    omega
  have hlow2 : Fields.inlet E (t+2) (c-1)=0 := by
    apply Decidable.byContradiction
    intro hn
    have hb := Physical.inlet_bound E h (t+2) (c-1) (by omega)
    have hone : Fields.inlet E (t+2) (c-1)=1 := by omega
    exact EvenEightSixteenFreeInlets.no_high_third_any_first E h t c
      (by omega) hc heven
      (by intro u hu hU; have hou := ho u hu (by omega); omega)
      hz0 hz1 hz2 hz3 hz4 hz5 hlow1 hone hlow3 hlow4
  apply depth_eight_predecessor
    (fun i d => Fields.column E (t+i) (c-d))
    (fun i d => Fields.inlet E (t+i) (c-d))
    (fun i d => Fields.high E (t+i) (c-d))
  · constructor
    · intro i hi d
      exact ⟨Physical.column_bound E h (t+i) (c-d) (by omega),
        Physical.inlet_bound E h (t+i) (c-d) (by omega),
        Physical.high_bound E h (t+i) (c-d) (by omega)⟩
    · intro i hi d hd1 hd
      have hD : d≤4 ∨ i+2*d≤13 := by rcases hd with hd | hd <;> omega
      have hou := eight_source_margin t c i d ho hdeep0 hdeep2 hi hD
      have hs := Physical.inlet_step E h (t+i) (c-(d+1))
        (by omega) (by omega) (by omega)
      have hp : c-(d+1)+1=c-d := by omega
      simpa only [hp] using hs
    · intro i hi d hd1 hd
      have hD : d≤4 ∨ i+2*d≤13 := by rcases hd with hd | hd <;> omega
      have hou := eight_source_margin t c i d ho hdeep0 hdeep2 hi hD
      have hs := Physical.high_step E h (t+i) (c-d)
        (by omega) (by omega) (by omega)
      have hp : c-d+1=c-(d-1) := by omega
      simpa only [hp] using hs
    · intro i hi he d hd1 hd
      have hD : d≤4 ∨ i+2*d≤13 := by rcases hd with hd | hd <;> omega
      have hou := eight_source_margin t c i d ho hdeep0 hdeep2 hi hD
      have hov := eight_target_margin t c i d ho hdeep2 hi hD
      have hg : growth (t+i)=1 := by unfold growth; omega
      have hs := Physical.column_step E h (t+i) (c-d)
        (by omega) (by omega) (by omega) (by omega)
      have hsub : c-d-1=c-(d+1) := by omega
      have hp : c-(d+1)+1=c-d := by omega
      simpa only [hg,hsub,hp,Nat.add_assoc] using hs
    · intro i hi he d hd1 hd
      have hi6 : i≤6 := Nat.le_trans hi (by decide : 5≤6)
      have hou := eight_source_margin t c i d ho hdeep0 hdeep2 hi6 hd
      have hov := eight_target_margin t c i d ho hdeep2 hi6 hd
      have hg : growth (t+i)=0 := by unfold growth; omega
      have hs := Physical.column_step E h (t+i) (c-d)
        (by omega) (by omega) (by omega) (by omega)
      have hp : c-d+1=c-(d-1) := by omega
      simpa only [hg,Nat.sub_zero,hp,Nat.add_assoc] using hs
  · exact ⟨hz0,hz1,hz2,hz3,hz4,hz5,hz6,hz7⟩
  · exact ⟨hlow1,hlow2,hlow3,hlow4,hlow5,hlow6⟩

/-- Row7 is a source here; its carry is not inferred from a terminal-only contract. -/
theorem coefficient_prefix_eight_forces_next_inlet {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (t c : Nat)
    (ht : t+7<T) (hc : c+2<M) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+7 → origin u+5≤c)
    (hdeep0 : origin (t+1)+7≤c) (hdeep2 : origin (t+3)+6≤c)
    (hz0 : Fields.column E t (c-1)=8)
    (hz1 : Fields.column E (t+1) (c-1)=16)
    (hz2 : Fields.column E (t+2) (c-1)=14)
    (hz3 : Fields.column E (t+3) (c-1)=9)
    (hz4 : Fields.column E (t+4) (c-1)=0)
    (hz5 : Fields.column E (t+5) (c-1)=0)
    (hz6 : Fields.column E (t+6) (c-1)=0)
    (hz7 : Fields.column E (t+7) (c-1)=8)
    (hlow6 : Fields.inlet E (t+6) (c-1)=1) :
    Fields.inlet E (t+7) (c-1)=1 := by
  have hv7 := coefficient_prefix_eight_predecessor_value E h t c
    (by omega) hc heven ho hdeep0 hdeep2
    hz0 hz1 hz2 hz3 hz4 hz5 hz6 hz7 hlow6
  have hou := ho (t+7) (by omega) (by omega)
  have hcol : c-2+1=c-1 := by omega
  have hl := Physical.inlet_step E h (t+7) (c-2)
    ht (by omega) (by omega)
  have hb := Physical.inlet_bound E h (t+7) (c-2) ht
  rw [hcol,hv7] at hl
  exact eight_large_high 10 (Fields.inlet E (t+7) (c-2))
    (Fields.inlet E (t+7) (c-1)) (by decide) (by decide) hb hl

/-- The genuine First228 wrapper requests Laws through source row7. -/
theorem first228_coefficient_prefix_eight_forces_next_inlet
    (Q : Nat → List Nat) (h : First228 Q) (t c : Nat)
    (hc : c+2<(Q 0).length) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+7 → origin u+5≤c)
    (hdeep0 : origin (t+1)+7≤c) (hdeep2 : origin (t+3)+6≤c)
    (hz0 : SpatialFourRigidity.column Q t (c-1)=8)
    (hz1 : SpatialFourRigidity.column Q (t+1) (c-1)=16)
    (hz2 : SpatialFourRigidity.column Q (t+2) (c-1)=14)
    (hz3 : SpatialFourRigidity.column Q (t+3) (c-1)=9)
    (hz4 : SpatialFourRigidity.column Q (t+4) (c-1)=0)
    (hz5 : SpatialFourRigidity.column Q (t+5) (c-1)=0)
    (hz6 : SpatialFourRigidity.column Q (t+6) (c-1)=0)
    (hz7 : SpatialFourRigidity.column Q (t+7) (c-1)=8)
    (hlow6 : Fields.inlet (edge228 Q) (t+6) (c-1)=1) :
    Fields.inlet (edge228 Q) (t+7) (c-1)=1 := by
  exact coefficient_prefix_eight_forces_next_inlet (edge228 Q)
    (First228Fields.first228_column_laws Q h (t+8)) t c
    (by omega) hc heven ho hdeep0 hdeep2
    hz0 hz1 hz2 hz3 hz4 hz5 hz6 hz7 hlow6

/-- The same predecessor has row8 value equal to its actual row7 inlet. Row8 remains a source. -/
theorem coefficient_prefix_eight_forces_second_inlet_zero {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (t c : Nat)
    (ht : t+8<T) (hc : c+2<M) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+8 → origin u+5≤c)
    (hdeep0 : origin (t+1)+7≤c) (hdeep2 : origin (t+3)+6≤c)
    (hz0 : Fields.column E t (c-1)=8)
    (hz1 : Fields.column E (t+1) (c-1)=16)
    (hz2 : Fields.column E (t+2) (c-1)=14)
    (hz3 : Fields.column E (t+3) (c-1)=9)
    (hz4 : Fields.column E (t+4) (c-1)=0)
    (hz5 : Fields.column E (t+5) (c-1)=0)
    (hz6 : Fields.column E (t+6) (c-1)=0)
    (hz7 : Fields.column E (t+7) (c-1)=8)
    (hlow6 : Fields.inlet E (t+6) (c-1)=1) :
    Fields.inlet E (t+8) (c-1)=0 := by
  have hv7 := coefficient_prefix_eight_predecessor_value E h t c
    (by omega) hc heven
    (by intro u hu hU; exact ho u hu (by omega))
    hdeep0 hdeep2 hz0 hz1 hz2 hz3 hz4 hz5 hz6 hz7 hlow6
  have hou := ho (t+7) (by omega) (by omega)
  have hov := ho (t+7+1) (by omega) (by omega)
  have hcol1 : c-1+1=c := by omega
  have hcol2 : c-2+1=c-1 := by omega
  have hw7 : Fields.high E (t+7) (c-1)=0 :=
    eight_small_high 8 (Fields.high E (t+7) c)
      (Fields.high E (t+7) (c-1)) (by decide)
      (Physical.high_bound E h (t+7) c (by omega))
      (by
        have hs := Physical.high_step E h (t+7) (c-1)
          (by omega) (by omega) (by omega)
        simpa only [hcol1,hz7] using hs)
  have hk7 := Physical.inlet_bound E h (t+7) (c-2) (by omega)
  have hv8 : Fields.column E (t+8) (c-2)=Fields.inlet E (t+7) (c-2) := by
    have hg : growth (t+7)=0 := by unfold growth; omega
    have hs := Physical.column_step E h (t+7) (c-2)
      (by omega) (by omega) (by omega) (by omega)
    have he : Fields.column E (t+8) (c-2)=
        (10+Fields.inlet E (t+7) (c-2))%10+10%10 := by
      simpa only [hg,Nat.sub_zero,hcol2,hw7,Nat.add_zero,hv7,
        show t+7+1=t+8 by omega] using hs
    exact eight_ten_odd (Fields.inlet E (t+7) (c-2))
      (Fields.column E (t+8) (c-2)) hk7 he
  have hou8 := ho (t+8) (by omega) (by omega)
  have hl := Physical.inlet_step E h (t+8) (c-2)
    ht (by omega) (by omega)
  have hk8 := Physical.inlet_bound E h (t+8) (c-2) ht
  rw [hcol2,hv8] at hl
  exact eight_small_high (Fields.inlet E (t+7) (c-2))
    (Fields.inlet E (t+8) (c-2)) (Fields.inlet E (t+8) (c-1))
    (Nat.le_trans hk7 (by decide : 1≤8)) hk8 hl

/-- The original First228 field supplies the row8 source contract at horizon t+9. -/
theorem first228_coefficient_prefix_eight_forces_second_inlet_zero
    (Q : Nat → List Nat) (h : First228 Q) (t c : Nat)
    (hc : c+2<(Q 0).length) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+8 → origin u+5≤c)
    (hdeep0 : origin (t+1)+7≤c) (hdeep2 : origin (t+3)+6≤c)
    (hz0 : SpatialFourRigidity.column Q t (c-1)=8)
    (hz1 : SpatialFourRigidity.column Q (t+1) (c-1)=16)
    (hz2 : SpatialFourRigidity.column Q (t+2) (c-1)=14)
    (hz3 : SpatialFourRigidity.column Q (t+3) (c-1)=9)
    (hz4 : SpatialFourRigidity.column Q (t+4) (c-1)=0)
    (hz5 : SpatialFourRigidity.column Q (t+5) (c-1)=0)
    (hz6 : SpatialFourRigidity.column Q (t+6) (c-1)=0)
    (hz7 : SpatialFourRigidity.column Q (t+7) (c-1)=8)
    (hlow6 : Fields.inlet (edge228 Q) (t+6) (c-1)=1) :
    Fields.inlet (edge228 Q) (t+8) (c-1)=0 := by
  exact coefficient_prefix_eight_forces_second_inlet_zero (edge228 Q)
    (First228Fields.first228_column_laws Q h (t+9)) t c
    (by omega) hc heven ho hdeep0 hdeep2
    hz0 hz1 hz2 hz3 hz4 hz5 hz6 hz7 hlow6

/-- The forced source inlet excludes the generic odd successor16. -/
theorem coefficient_prefix_eight_next_bounds {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (t c : Nat)
    (ht : t+8≤T) (hc : c+2<M) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+8 → origin u+5≤c)
    (hdeep0 : origin (t+1)+7≤c) (hdeep2 : origin (t+3)+6≤c)
    (hz0 : Fields.column E t (c-1)=8)
    (hz1 : Fields.column E (t+1) (c-1)=16)
    (hz2 : Fields.column E (t+2) (c-1)=14)
    (hz3 : Fields.column E (t+3) (c-1)=9)
    (hz4 : Fields.column E (t+4) (c-1)=0)
    (hz5 : Fields.column E (t+5) (c-1)=0)
    (hz6 : Fields.column E (t+6) (c-1)=0)
    (hz7 : Fields.column E (t+7) (c-1)=8)
    (hlow6 : Fields.inlet E (t+6) (c-1)=1) :
    17≤Fields.column E (t+8) (c-1) ∧ Fields.column E (t+8) (c-1)≤18 := by
  have hlow7 := coefficient_prefix_eight_forces_next_inlet E h t c
    (by omega) hc heven
    (by intro u hu hU; exact ho u hu (by omega))
    hdeep0 hdeep2 hz0 hz1 hz2 hz3 hz4 hz5 hz6 hz7 hlow6
  have hou := ho (t+7) (by omega) (by omega)
  have hov := ho (t+7+1) (by omega) (by omega)
  have hcol : c-1+1=c := by omega
  have hg : growth (t+7)=0 := by unfold growth; omega
  have hs := Physical.column_step E h (t+7) (c-1)
    (by omega) (by omega) (by omega) (by omega)
  have he : Fields.column E (t+8) (c-1)=
      (8+1)%10+(8+Fields.high E (t+7) c)%10 := by
    simpa only [hg,Nat.sub_zero,hcol,show t+7+1=t+8 by omega,hz7,hlow7] using hs
  exact eight_observed_next (Fields.high E (t+7) c)
    (Fields.column E (t+8) (c-1))
    (Physical.high_bound E h (t+7) c (by omega)) he

/-- The genuine First228 consequence retains the exact early depth margins. -/
theorem first228_coefficient_prefix_eight_next_bounds
    (Q : Nat → List Nat) (h : First228 Q) (t c : Nat)
    (hc : c+2<(Q 0).length) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+8 → origin u+5≤c)
    (hdeep0 : origin (t+1)+7≤c) (hdeep2 : origin (t+3)+6≤c)
    (hz0 : SpatialFourRigidity.column Q t (c-1)=8)
    (hz1 : SpatialFourRigidity.column Q (t+1) (c-1)=16)
    (hz2 : SpatialFourRigidity.column Q (t+2) (c-1)=14)
    (hz3 : SpatialFourRigidity.column Q (t+3) (c-1)=9)
    (hz4 : SpatialFourRigidity.column Q (t+4) (c-1)=0)
    (hz5 : SpatialFourRigidity.column Q (t+5) (c-1)=0)
    (hz6 : SpatialFourRigidity.column Q (t+6) (c-1)=0)
    (hz7 : SpatialFourRigidity.column Q (t+7) (c-1)=8)
    (hlow6 : Fields.inlet (edge228 Q) (t+6) (c-1)=1) :
    17≤SpatialFourRigidity.column Q (t+8) (c-1) ∧
      SpatialFourRigidity.column Q (t+8) (c-1)≤18 := by
  exact coefficient_prefix_eight_next_bounds (edge228 Q)
    (First228Fields.first228_column_laws Q h (t+8)) t c
    (Nat.le_refl _) hc heven ho hdeep0 hdeep2
    hz0 hz1 hz2 hz3 hz4 hz5 hz6 hz7 hlow6

#print axioms coefficient_prefix_eight_predecessor_value
#print axioms coefficient_prefix_eight_forces_next_inlet
#print axioms first228_coefficient_prefix_eight_forces_next_inlet
#print axioms coefficient_prefix_eight_forces_second_inlet_zero
#print axioms first228_coefficient_prefix_eight_forces_second_inlet_zero
#print axioms coefficient_prefix_eight_next_bounds
#print axioms first228_coefficient_prefix_eight_next_bounds
end UniformSixRelaxationProbe.EvenEightSixteenTerminalEight
