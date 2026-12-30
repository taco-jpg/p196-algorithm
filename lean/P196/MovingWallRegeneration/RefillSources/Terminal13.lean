import P196.MovingWallRegeneration.CoefficientNineRefill.Refill

/-! Exact phase-five source production for the nine-refill target.
This is a derived cap relation, not an orbit search or a closed seam. -/
namespace V3RefillSources
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel V3NineRefill
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

def refillPredecessor (r : Nat) : List Nat := [r,0,14,1,0,12,4,15,6]

theorem refill_predecessor_cap (t r : Nat) (ht : t%6=5) (hr : r≤3) :
    highCarry t (refillPredecessor r)=0 ∧
    capIn t (refillPredecessor r)=1 ∧
    capNext t (refillPredecessor r)=nineRefillSource (2*r+1) ∧
    capPort t (refillPredecessor r)=V (t+1) := by
  have hc : rightCarry t=0 := by simp [rightCarry,ht]
  have ho : t%2=1 := by omega
  have hr0 : r/10=0 := by omega
  have hr1 : r%10=r := by omega
  have hr2 : (r+1)/10=0 := by omega
  have hr3 : (r+1)%10=r+1 := by omega
  have hh : highCarry t (refillPredecessor r)=0 := by
    simp [highCarry,refillPredecessor,norm_cons,hc,hr0]
  have hi : capIn t (refillPredecessor r)=1 := by simp [capIn,hh]
  change highCarry t [r,0,14,1,0,12,4,15,6]=0 at hh
  change capIn t [r,0,14,1,0,12,4,15,6]=1 at hi
  refine ⟨hh,hi,?_,?_⟩
  · simp [capNext,ho,capOdd,refillPredecessor,hi,nineRefillSource,
      nineEntrySource,norm_cons,hc,hr0,hr1,hr2,hr3,Nat.two_mul,Nat.add_assoc]
    omega
  · have hp := (odd_port_arithmetic t 0 0 ho (by decide) (by decide)).2.mpr rfl
    simpa [capPort,ho,refillPredecessor,hi,norm_cons,hr2] using hp

/-- The producer is an original one-tile splice when the actual LEFT port
and the actual opposed inlet are satisfied. -/
theorem refill_predecessor_complete_splice (t r q : Nat) (A : List Nat)
    (ht : t%6=5) (hr : r≤3)
    (hJ : ∀ v ∈ word A q (refillPredecessor r), v≤18)
    (hin : lowCarry t A=1)
    (hleft : leftPort t (norm 10 A.reverse 0).2=U (t+1)) :
    mwNextJ 10 (B t) (U t) (word A q (refillPredecessor r)) (V t) (C t)=
      U (t+1) ++ (word (leftOdd t A 0) q (nineRefillSource (2*r+1)) ++ V (t+1)) := by
  obtain ⟨hh,hi,hn,hp⟩ := refill_predecessor_cap t r ht hr
  have hop : lowCarry t A+highCarry t (refillPredecessor r)=1 := by rw [hin,hh]
  have h := cap_odd_transport t A (refillPredecessor r) q (by omega) hJ hop
  rw [hh,hleft,hn,hp] at h
  simpa only [word,List.append_assoc] using h

theorem digit_carry_bound (x e : Nat) (hx : x≤18) (he : e≤1) :
    (x+e)/10≤1 := by omega

private theorem inverse13 (x e : Nat) (hx : x≤18) (he : e≤1)
    (ho : (x+e)/10=0) (hc : (x+e)%10+x%10=13) : x=6 ∧ e=1 := by omega
private theorem inverse10high (x e : Nat) (hx : x≤18) (he : e≤1)
    (ho : (x+e)/10=1) (hc : (x+e)%10+x%10=10) : x=15 ∧ e=0 := by omega
private theorem inverse10low (x e : Nat) (hx : x≤18) (he : e≤1)
    (ho : (x+e)/10=0) (hc : (x+e)%10+(x+1)%10=10) : x=4 ∧ e=1 := by omega
private theorem inverse4 (x e : Nat) (hx : x≤18) (he : e≤1)
    (ho : (x+e)/10=1) (hc : (x+e)%10+x%10=4) : x=12 ∧ e=0 := by omega
private theorem inverse1 (x e : Nat) (hx : x≤18) (he : e≤1)
    (ho : (x+e)/10=0) (hc : (x+e)%10+(x+1)%10=1) : x=0 ∧ e=0 := by omega
private theorem inverse3 (x e : Nat) (hx : x≤18) (he : e≤1)
    (ho : (x+e)/10=0) (hc : (x+e)%10+x%10=3) : x=1 ∧ e=1 := by omega
private theorem inverse8 (x e : Nat) (hx : x≤18) (he : e≤1)
    (ho : (x+e)/10=1) (hc : (x+e)%10+x%10=8) : x=14 ∧ e=0 := by omega
private theorem head_div_zero (x e : Nat) (h : (x+e)/10=0) : x/10=0 := by omega
private theorem inverse_head (x e a : Nat) (ha : a≤7) (he : e=1)
    (ho : (x+e)/10=0) (hc : (x+e)%10+x%10=a) : x≤3 ∧ a=2*x+1 := by omega

private theorem inverse_cap9 (t a b0 b1 b2 b3 b4 b5 b6 b7 b8 : Nat)
    (ht : t%6=5) (ha : a≤7)
    (hb : ∀ v ∈ [b0,b1,b2,b3,b4,b5,b6,b7,b8], v≤18)
    (hn : capNext t [b0,b1,b2,b3,b4,b5,b6,b7,b8]=nineRefillSource a)
    (hp : capPort t [b0,b1,b2,b3,b4,b5,b6,b7,b8]=V (t+1)) :
    b0≤3 ∧ a=2*b0+1 ∧
      [b0,b1,b2,b3,b4,b5,b6,b7,b8]=refillPredecessor b0 := by
  have hb0 := hb b0 (by simp)
  have hb1 := hb b1 (by simp)
  have hb2 := hb b2 (by simp)
  have hb3 := hb b3 (by simp)
  have hb4 := hb b4 (by simp)
  have hb5 := hb b5 (by simp)
  have hb6 := hb b6 (by simp)
  have hb7 := hb b7 (by simp)
  have hb8 := hb b8 (by simp)
  have ho : t%2=1 := by omega
  have hd : rightCarry t=0 := by simp [rightCarry,ht]
  let e := capIn t [b0,b1,b2,b3,b4,b5,b6,b7,b8]
  have he : e≤1 := (actual_opposed_inlet t _ hb).2.1
  let c1 := (b0+e)/10
  let c2 := (b1+c1)/10
  let c3 := (b2+c2)/10
  let c4 := (b3+c3)/10
  let c5 := (b4+c4)/10
  let c6 := (b5+c5)/10
  let c7 := (b6+c6)/10
  let c8 := (b7+c7)/10
  have hc1 : c1≤1 := digit_carry_bound b0 e hb0 he
  have hc2 : c2≤1 := digit_carry_bound b1 c1 hb1 hc1
  have hc3 : c3≤1 := digit_carry_bound b2 c2 hb2 hc2
  have hc4 : c4≤1 := digit_carry_bound b3 c3 hb3 hc3
  have hc5 : c5≤1 := digit_carry_bound b4 c4 hb4 hc4
  have hc6 : c6≤1 := digit_carry_bound b5 c5 hb5 hc5
  have hc7 : c7≤1 := digit_carry_bound b6 c6 hb6 hc6
  have hc8 : c8≤1 := digit_carry_bound b7 c7 hb7 hc7
  have hlo1 := norm_carry_le_one 10 (by decide)
    [b0,b1,b2,b3,b4,b5,b6,b7,b8] e hb he
  have hp' : rightPort t
      (norm 10 [b0,b1,b2,b3,b4,b5,b6,b7,b8] e).2=V (t+1) := by
    simpa only [capPort,ho,if_pos rfl] using hp
  have hout := (odd_port_arithmetic t _ 0 ho hlo1 (by decide)).2.mp hp'
  change (b8+c8)/10=0 at hout
  have hn' : capOdd t [b0,b1,b2,b3,b4,b5,b6,b7,b8] e=
      [a,1,8,3,1,4,10,10,13] := by
    simpa only [capNext,ho,if_pos rfl,nineRefillSource,nineEntrySource,
      List.cons_append,List.nil_append] using hn
  have h8 : (b8+c8)%10+b8%10=13 := by
    simpa [capOdd,norm_cons,hd,c1,c2,c3,c4,c5,c6,c7,c8] using
      congrArg (fun L : List Nat => L.getD 8 0) hn'
  have hx8 : b8=6 ∧ c8=1 := inverse13 b8 c8 hb8 hc8 hout h8
  have ho7 : (b7+c7)/10=1 := hx8.2
  have h7 : (b7+c7)%10+b7%10=10 := by
    simpa [capOdd,norm_cons,hd,hx8.1,c1,c2,c3,c4,c5,c6,c7] using
      congrArg (fun L : List Nat => L.getD 7 0) hn'
  have hx7 : b7=15 ∧ c7=0 := inverse10high b7 c7 hb7 hc7 ho7 h7
  have ho6 : (b6+c6)/10=0 := hx7.2
  have h6 : (b6+c6)%10+(b6+1)%10=10 := by
    simpa [capOdd,norm_cons,hd,hx8.1,hx7.1,c1,c2,c3,c4,c5,c6] using
      congrArg (fun L : List Nat => L.getD 6 0) hn'
  have hx6 : b6=4 ∧ c6=1 := inverse10low b6 c6 hb6 hc6 ho6 h6
  have ho5 : (b5+c5)/10=1 := hx6.2
  have h5 : (b5+c5)%10+b5%10=4 := by
    simpa [capOdd,norm_cons,hd,hx8.1,hx7.1,hx6.1,c1,c2,c3,c4,c5] using
      congrArg (fun L : List Nat => L.getD 5 0) hn'
  have hx5 : b5=12 ∧ c5=0 := inverse4 b5 c5 hb5 hc5 ho5 h5
  have ho4 : (b4+c4)/10=0 := hx5.2
  have h4 : (b4+c4)%10+(b4+1)%10=1 := by
    simpa [capOdd,norm_cons,hd,hx8.1,hx7.1,hx6.1,hx5.1,c1,c2,c3,c4] using
      congrArg (fun L : List Nat => L.getD 4 0) hn'
  have hx4 : b4=0 ∧ c4=0 := inverse1 b4 c4 hb4 hc4 ho4 h4
  have ho3 : (b3+c3)/10=0 := hx4.2
  have h3 : (b3+c3)%10+b3%10=3 := by
    simpa [capOdd,norm_cons,hd,hx8.1,hx7.1,hx6.1,hx5.1,hx4.1,c1,c2,c3] using
      congrArg (fun L : List Nat => L.getD 3 0) hn'
  have hx3 : b3=1 ∧ c3=1 := inverse3 b3 c3 hb3 hc3 ho3 h3
  have ho2 : (b2+c2)/10=1 := hx3.2
  have h2 : (b2+c2)%10+b2%10=8 := by
    simpa [capOdd,norm_cons,hd,hx8.1,hx7.1,hx6.1,hx5.1,hx4.1,hx3.1,c1,c2] using
      congrArg (fun L : List Nat => L.getD 2 0) hn'
  have hx2 : b2=14 ∧ c2=0 := inverse8 b2 c2 hb2 hc2 ho2 h2
  have ho1 : (b1+c1)/10=0 := hx2.2
  have h1 : (b1+c1)%10+(b1+1)%10=1 := by
    simpa [capOdd,norm_cons,hd,hx8.1,hx7.1,hx6.1,hx5.1,hx4.1,hx3.1,hx2.1,c1] using
      congrArg (fun L : List Nat => L.getD 1 0) hn'
  have hx1 : b1=0 ∧ c1=0 := inverse1 b1 c1 hb1 hc1 ho1 h1
  have ho0 : (b0+e)/10=0 := hx1.2
  have hb0div : b0/10=0 := head_div_zero b0 e ho0
  have hh : highCarry t [b0,b1,b2,b3,b4,b5,b6,b7,b8]=0 := by
    simp [highCarry,norm_cons,hd,hx8.1,hx7.1,hx6.1,hx5.1,hx4.1,hx3.1,hx2.1,hx1.1,hb0div]
  have he1 : e=1 := by simp [e,capIn,hh]
  have h0 : (b0+e)%10+b0%10=a := by
    simpa [capOdd,norm_cons,hd,hx8.1,hx7.1,hx6.1,hx5.1,hx4.1,hx3.1,hx2.1,hx1.1] using
      congrArg (fun L : List Nat => L.getD 0 0) hn'
  have hhead := inverse_head b0 e a ha he1 ho0 h0
  refine ⟨hhead.1,hhead.2,?_⟩
  simp [refillPredecessor,hx8.1,hx7.1,hx6.1,hx5.1,hx4.1,hx3.1,hx2.1,hx1.1]

/-- Every bounded nine-coefficient cap producing this exact refill target
with the original right port has the displayed predecessor form. Its
opposed inlet is therefore one and the entry parameter is odd. -/
theorem refill_predecessor_classification (t a : Nat) (R : List Nat)
    (ht : t%6=5) (ha : a≤7) (hR : ∀ v ∈ R, v≤18) (hlen : R.length=9)
    (hn : capNext t R=nineRefillSource a) (hp : capPort t R=V (t+1)) :
    ∃ r, r≤3 ∧ a=2*r+1 ∧ R=refillPredecessor r := by
  rcases R with _ | ⟨b0,R⟩
  · simp at hlen
  rcases R with _ | ⟨b1,R⟩
  · simp at hlen
  rcases R with _ | ⟨b2,R⟩
  · simp at hlen
  rcases R with _ | ⟨b3,R⟩
  · simp at hlen
  rcases R with _ | ⟨b4,R⟩
  · simp at hlen
  rcases R with _ | ⟨b5,R⟩
  · simp at hlen
  rcases R with _ | ⟨b6,R⟩
  · simp at hlen
  rcases R with _ | ⟨b7,R⟩
  · simp at hlen
  rcases R with _ | ⟨b8,R⟩
  · simp at hlen
  have hnil : R=[] := by apply List.eq_nil_of_length_eq_zero; simpa using hlen
  subst R
  exact ⟨b0,inverse_cap9 t a b0 b1 b2 b3 b4 b5 b6 b7 b8 ht ha hR hn hp⟩

#print axioms refill_predecessor_cap
#print axioms refill_predecessor_complete_splice
#print axioms refill_predecessor_classification
end V3RefillSources
