import P196.Boundaries.V3Junctions.RefillCompatibility.ProducerGate
import P196.Boundaries.V3Junctions.RefillCompatibility.PostRefill

/-! Matching the actual post-refill width-nine source against the entire
phase-five inverse. The input and target refill parameters may differ.
No old mirror inlet, mask search, or independently chosen carry is used. -/
namespace V3RefillCompatibility.SourceMatch
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel V3NineRefill V3RefillFibre V3RefillSources
open V3RefillCompatibility.PostRefill
open V3RefillDomain.GaugeInverse V3RefillCompatibility.ProducerGate
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

def postSource (a : Nat) : List Nat := second a++[4,10,10]

private theorem sum_remainders (x y : Nat) : x%10+y%10≤18 := by omega

private theorem post_bounded (a : Nat) (ha : a≤7) :
    ∀ w ∈ postSource a, w≤18 := by
  have hu : u a≤1 := by dsimp [u]; omega
  intro w hw
  simp only [postSource,second,List.cons_append,List.nil_append,List.mem_cons,
    List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact sum_remainders _ _
  · exact sum_remainders _ _
  · exact sum_remainders _ _
  all_goals omega

private theorem image_tail (t A D E U : Nat)
    (ht : t%6=4) (hP : ∀ w ∈ [A,D,E], w≤18) (hU : U≤1) :
    (capNext t [A,D,E,4+U,5,1,4,10,10]).drop 4=[9+U,6,5,5,2] := by
  have heven : t%2=0 := by omega
  have hd : rightCarry t=0 := by simp [rightCarry,ht]
  let e := capIn t [A,D,E,4+U,5,1,4,10,10]
  have he : e≤1 := by dsimp [e,capIn]; omega
  let c := (norm 10 [A,D,E] e).2
  have hc : c≤1 := norm_carry_le_one 10 (by decide) [A,D,E] e hP he
  have q : (4+U+c)/10=0 := by omega
  have rh : (4+U)%10=4+U := by omega
  dsimp only [c] at q
  simp only [norm_cons,norm_nil] at q
  rw [even_cap_whole t _ heven]
  change (List.zipWith (·+·) (norm 10 [A,D,E,4+U,5,1,4,10,10] e).1
    (9*(1-highCarry t [A,D,E,4+U,5,1,4,10,10]) ::
      (norm 10 [A,D,E,4+U,5,1,4,10,10].reverse (rightCarry t)).1.reverse)).drop 4=_
  simp [norm_cons,hd,q,rh]
  omega

private theorem preimage_tail_forces (m : RefillGauge) (r U : Nat)
    (hU : U≤1) (h : (oddPreimage m r).drop 4=[9+U,6,5,5,2]) :
    U=1 ∧ m.k4.val=0 ∧ m.k5.val=1 ∧ m.k6.val=1 ∧ m.k7.val=1 ∧ m.k8.val=0 := by
  have hk4 : m.k4.val≤1 := Nat.le_of_lt_succ m.k4.isLt
  have hk5 : m.k5.val≤1 := Nat.le_of_lt_succ m.k5.isLt
  have hk6 : m.k6.val≤1 := Nat.le_of_lt_succ m.k6.isLt
  have hk7 : m.k7.val≤1 := Nat.le_of_lt_succ m.k7.isLt
  have hk8 : m.k8.val≤1 := Nat.le_of_lt_succ m.k8.isLt
  have h8 := congrArg (fun L : List Nat => L.getD 4 0) h
  change (4+9*m.k8.val-g7 m-0)/2+10*0=2 at h8
  have hm8 : m.k8.val=0 := by dsimp [g7] at h8; omega
  have hg7 : g7 m=0 := by simp [g7,hm8]
  have h7 := congrArg (fun L : List Nat => L.getD 3 0) h
  change (1+9*m.k7.val-g6 m-0)/2+10*g7 m=5 at h7
  have hm7 : m.k7.val=1 := by rw [hg7] at h7; dsimp [g6] at h7; omega
  have hg6 : g6 m=0 := by simp [g6,hm7]
  have h6 := congrArg (fun L : List Nat => L.getD 2 0) h
  change (1+9*m.k6.val-g5 m-g7 m)/2+10*g6 m=5 at h6
  have hm6 : m.k6.val=1 := by rw [hg6,hg7] at h6; dsimp [g5] at h6; rw [hg7] at h6; omega
  have hg5 : g5 m=0 := by simp [g5,hm6,hg7]
  have h5 := congrArg (fun L : List Nat => L.getD 1 0) h
  change (4+9*m.k5.val-g4 m-g6 m)/2+10*g5 m=6 at h5
  have hm5 : m.k5.val=1 := by rw [hg5,hg6] at h5; dsimp [g4] at h5; rw [hg6] at h5; omega
  have hg4 : g4 m=1 := by simp [g4,hm5,hg6]
  have h4 := congrArg (fun L : List Nat => L.getD 0 0) h
  change (1+9*m.k4.val-g3 m-g5 m)/2+10*g4 m=9+U at h4
  have hm4 : m.k4.val=0 ∧ U=1 := by
    rw [hg4,hg5] at h4
    dsimp [g3] at h4
    rw [hg5] at h4
    omega
  exact ⟨hm4.2,hm4.1,hm5,hm6,hm7,hm8⟩

/-- The actual post-refill source fixes five terminal gauge bits of any
possible direct phase-four image. Interior neutral coefficients are retained. -/
theorem post_refill_tail_match (t a r : Nat) (m : RefillGauge)
    (ht : t%6=4) (ha : a≤7) (hn : capNext t (postSource a)=oddPreimage m r) :
    u a=1 ∧ m.k4.val=0 ∧ m.k5.val=1 ∧ m.k6.val=1 ∧ m.k7.val=1 ∧ m.k8.val=0 := by
  have hu : u a≤1 := by dsimp [u]; omega
  have hP : ∀ w ∈ [(x a+h a)%10+(x a+v a)%10,
      (y a+(1-h a))%10+(y a+(1-u a))%10,
      (z a+v a)%10+(z a+1)%10], w≤18 := by
    intro w hw
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl | rfl | rfl <;> exact sum_remainders _ _
  have hh := image_tail t _ _ _ (u a) ht hP hu
  change (capNext t (postSource a)).drop 4=[9+u a,6,5,5,2] at hh
  rw [hn] at hh
  exact preimage_tail_forces m r (u a) hu hh

private theorem inverse_even_head (x c r g : Nat)
    (hx : x≤18) (hc : c≤1) (hr : r≤3) (hg : g≤1)
    (hout : (x+(1-(x+c)/10))%10+9*(1-(x+c)/10)=r+10*g) :
    x=r+10*(1-g) := by omega

private theorem even_head_options (t x r : Nat) (S : List Nat) (m : RefillGauge)
    (ht : t%6=4) (hb : ∀ w ∈ x::S, w≤18) (hr : r=0 ∨ r=2)
    (hn : capNext t (x::S)=oddPreimage m r) :
    x=0 ∨ x=2 ∨ x=10 ∨ x=12 := by
  have heven : t%2=0 := by omega
  have hx : x≤18 := hb x (by simp)
  have hS : ∀ w ∈ S, w≤18 := by intro w hw; exact hb w (by simp [hw])
  have hd : rightCarry t≤1 := by simp [rightCarry,ht]
  let c := (norm 10 S.reverse (rightCarry t)).2
  have hc : c≤1 := norm_carry_le_one 10 (by decide) S.reverse (rightCarry t)
    (by simpa using hS) hd
  have hhigh : highCarry t (x::S)=(x+c)/10 := by
    simp [highCarry,List.reverse_cons,norm_append,norm_cons,c]
  have hh := congrArg (fun L : List Nat => L.headD 0) hn
  rw [even_cap_whole t _ heven] at hh
  change (x+capIn t (x::S))%10+9*(1-highCarry t (x::S))=r+10*g0 m at hh
  simp only [capIn,hhigh] at hh
  have hg : g0 m≤1 := by dsimp [g0]; omega
  have hxx := inverse_even_head x c r (g0 m) hx hc (by omega) hg hh
  omega

private theorem post_head_force (a : Nat) (ha : a≤7) (hu : u a=1)
    (hA : (postSource a).headD 0=0 ∨ (postSource a).headD 0=2 ∨
      (postSource a).headD 0=10 ∨ (postSource a).headD 0=12) :
    a=3 ∨ a=7 := by
  have ha3 : 3≤a := by dsimp [u] at hu; omega
  have hh : h a≤1 := by dsimp [h]; rw [hu]; omega
  rcases (show h a=0 ∨ h a=1 by omega) with hh0 | hh1
  · have ha4 : a≤4 := by dsimp [h] at hh0; rw [hu] at hh0; omega
    have hx : x a=2*a+10 := by simp only [x,hh0]; omega
    have hy : y a=4*a-5 := by simp only [y,hh0,hu]; omega
    have hv : v a=(4*a-5)/10 := by simp [v,hy,hu]
    have hvb : v a≤1 := by rw [hv]; omega
    have hhead : (postSource a).headD 0=4*a+v a := by
      simp only [postSource,second,List.cons_append,List.nil_append,List.headD_cons,hx,hh0]
      omega
    rw [hhead] at hA
    omega
  · have ha5 : 5≤a := by dsimp [h] at hh1; rw [hu] at hh1; omega
    have hx : x a=2*a-10 := by simp only [x,hh1]; omega
    have hy : y a=4*a-14 := by simp only [y,hh1,hu]; omega
    have hv : v a=(4*a-14)/10 := by simp [v,hy,hu]
    have hvb : v a≤1 := by rw [hv]; omega
    have hxb : x a≤4 := by rw [hx]; omega
    have hx1 : (x a+h a)%10=x a+1 := by
      rw [hh1]
      exact Nat.mod_eq_of_lt (by omega)
    have hxv : (x a+v a)%10=x a+v a := Nat.mod_eq_of_lt (by omega)
    have hhead : (postSource a).headD 0+19=4*a+v a := by
      simp only [postSource,second,List.cons_append,List.nil_append,List.headD_cons,hx1,hxv]
      rw [hx]
      omega
    omega

private theorem target_third (m : RefillGauge) (r : Nat)
    (h4 : m.k4.val=0) (h5 : m.k5.val=1) (h6 : m.k6.val=1)
    (h7 : m.k7.val=1) (h8 : m.k8.val=0) :
    (oddPreimage m r).getD 3 0=11+4*m.k3.val := by
  have hg7 : g7 m=0 := by simp [g7,h8]
  have hg6 : g6 m=0 := by simp [g6,h7]
  have hg5 : g5 m=0 := by simp [g5,h6,hg7]
  have hg4 : g4 m=1 := by simp [g4,h5,hg6]
  have hg3 : g3 m=1 := by simp [g3,h4,hg5]
  have hk3 : m.k3.val≤1 := Nat.le_of_lt_succ m.k3.isLt
  have hg2 : g2 m=m.k3.val := by dsimp [g2]; rw [hg4]; omega
  change (3+9*m.k3.val-g2 m-g4 m)/2+10*g3 m=11+4*m.k3.val
  rw [hg2,hg4,hg3]
  omega

/-- The width-nine source forced by the preceding two post-refill moving
cuts cannot produce any member of the entire refill fibre in the next two
DIRECT cap steps with both actual RIGHT ports. This does not exclude a
change of cut or cap width during these final two steps. -/
theorem no_direct_post_refill_producer (t a b : Nat) (m : RefillGauge)
    (ht : t%6=4) (ha : a≤7) (hb : b≤7)
    (h0 : capPort t (postSource a)=V (t+1))
    (h1 : capPort (t+1) (capNext t (postSource a))=V (t+2))
    (hret : capNext (t+1) (capNext t (postSource a))=gaugeRefillSource b m) : False := by
  have heven : t%2=0 := by omega
  obtain ⟨_,r,hr,_,hpre⟩ := two_step_parameter_gate t b (postSource a) m
    ht hb (post_bounded a ha) h0 h1 hret
  obtain ⟨hu,hm4,hm5,hm6,hm7,hm8⟩ := post_refill_tail_match t a r m ht ha hpre
  have hh := even_head_options t _ r _ m ht (post_bounded a ha) hr hpre
  change (postSource a).headD 0=0 ∨ (postSource a).headD 0=2 ∨
      (postSource a).headD 0=10 ∨ (postSource a).headD 0=12 at hh
  have htarg := target_third m r hm4 hm5 hm6 hm7 hm8
  have hc := congrArg (fun L : List Nat => L.getD 3 0) hpre
  dsimp only at hc
  rw [htarg] at hc
  have hk3 : m.k3.val≤1 := Nat.le_of_lt_succ m.k3.isLt
  rcases post_head_force a ha hu hh with ha3 | ha7
  · subst a
    have hs : (capNext t (postSource 3)).getD 3 0=6 := by
      rw [even_cap_whole t _ heven]
      simp [postSource,second,x,y,z,u,v,h,capIn,highCarry,rightCarry,ht,norm_cons]
    rw [hs] at hc
    omega
  · subst a
    have hs : (capNext t (postSource 7)).getD 3 0=14 := by
      rw [even_cap_whole t _ heven]
      simp [postSource,second,x,y,z,u,v,h,capIn,highCarry,rightCarry,ht,norm_cons]
    rw [hs] at hc
    omega

#print axioms post_refill_tail_match
#print axioms no_direct_post_refill_producer
end V3RefillCompatibility.SourceMatch
