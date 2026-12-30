import P196.MovingWallRegeneration.CoefficientNineRefill.Refill

/-! Exact refill fibre over the published W14/N28 carry-gauge mechanism.
This is symbolic normalization algebra, not a mask search or a new mechanism.
No returning source, invariant seam, or decimal witness is assumed. -/
namespace V3RefillFibre
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel V3NineRefill
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

structure RefillGauge where
  k1 : Fin 2
  k2 : Fin 2
  k3 : Fin 2
  k4 : Fin 2
  k5 : Fin 2
  k6 : Fin 2
  k7 : Fin 2
  k8 : Fin 2

def gaugeRefillSource (a : Nat) (m : RefillGauge) : List Nat :=
  [a,1+9*m.k1.val,8+9*m.k2.val,3+9*m.k3.val,1+9*m.k4.val,4+9*m.k5.val,1+9*m.k6.val,1+9*m.k7.val,4+9*m.k8.val]

private theorem gauge_quot (s k c : Nat) (hs1 : 1≤s) (hs8 : s≤8)
    (hk : k≤1) (hc : c≤1) : (s+9*k+c)/10=k := by omega
private theorem gauge_rem (s k c : Nat) (hs1 : 1≤s) (hs8 : s≤8)
    (hk : k≤1) (hc : c≤1) : (s+9*k+c)%10=s+c-k := by omega
private theorem gauge_pair (s u k l : Nat) (hs : 1≤s) (hu : 1≤u)
    (hk : k≤1) (hl : l≤1) : (s+k-l)+(u+l-k)=s+u := by omega
private theorem gauge_first (a k : Nat) (hk : k≤1) :
    (1+0-k)+(a+k)=a+1 := by omega
private theorem gauge_head (a : Nat) : a+1+9=a+10 := by omega
private theorem gauge_tail_bound (k : Nat) (hk : k≤1) : 4+9*k≤18 := by omega
private theorem bit_cases (k : Nat) (hk : k≤1) : k=0 ∨ k=1 := by omega

/-- Every symbolic internal mask has the same exact refund cap and right
port. The source already contains nine coefficients; no source attainment
or uncharged tile regeneration follows from this identity. -/
theorem gauge_refill_cap (t a : Nat) (m : RefillGauge)
    (ht : t%6=0) (ha : a≤7) :
    highCarry t (gaugeRefillSource a m)=0 ∧
    capIn t (gaugeRefillSource a m)=1 ∧
    capNext t (gaugeRefillSource a m)=nineEntryTarget a++V (t+1) ∧
    capPort t (gaugeRefillSource a m)=V (t+1) := by
  have hd : rightCarry t=1 := by simp [rightCarry,ht]
  have he : t%2=0 := by omega
  have ho : ¬t%2=1 := by omega
  have ht1 : (t+1)%6=1 := by omega
  have hv : V (t+1)=[5,2,5] := by simp [V,ht1,N76AssemblyMod11.innerBands]
  let k1 := m.k1.val
  have hk1 : k1≤1 := Nat.le_of_lt_succ m.k1.isLt
  let k2 := m.k2.val
  have hk2 : k2≤1 := Nat.le_of_lt_succ m.k2.isLt
  let k3 := m.k3.val
  have hk3 : k3≤1 := Nat.le_of_lt_succ m.k3.isLt
  let k4 := m.k4.val
  have hk4 : k4≤1 := Nat.le_of_lt_succ m.k4.isLt
  let k5 := m.k5.val
  have hk5 : k5≤1 := Nat.le_of_lt_succ m.k5.isLt
  let k6 := m.k6.val
  have hk6 : k6≤1 := Nat.le_of_lt_succ m.k6.isLt
  let k7 := m.k7.val
  have hk7 : k7≤1 := Nat.le_of_lt_succ m.k7.isLt
  let k8 := m.k8.val
  have hk8 : k8≤1 := Nat.le_of_lt_succ m.k8.isLt
  have qa : (a+1)/10=0 := by omega
  have ra : (a+1)%10=a+1 := by omega
  have qab : (a+k1)/10=0 := by omega
  have rab : (a+k1)%10=a+k1 := by omega
  have ql1 : (1+9*k1+0)/10=k1 := gauge_quot 1 k1 0 (by decide) (by decide) hk1 (by decide)
  have qh1 : (1+9*k1+k2)/10=k1 := gauge_quot 1 k1 k2 (by decide) (by decide) hk1 hk2
  have rl1 : (1+9*k1+0)%10=1+0-k1 := gauge_rem 1 k1 0 (by decide) (by decide) hk1 (by decide)
  have rh1 : (1+9*k1+k2)%10=1+k2-k1 := gauge_rem 1 k1 k2 (by decide) (by decide) hk1 hk2
  have ql2 : (8+9*k2+k1)/10=k2 := gauge_quot 8 k2 k1 (by decide) (by decide) hk2 hk1
  have qh2 : (8+9*k2+k3)/10=k2 := gauge_quot 8 k2 k3 (by decide) (by decide) hk2 hk3
  have rl2 : (8+9*k2+k1)%10=8+k1-k2 := gauge_rem 8 k2 k1 (by decide) (by decide) hk2 hk1
  have rh2 : (8+9*k2+k3)%10=8+k3-k2 := gauge_rem 8 k2 k3 (by decide) (by decide) hk2 hk3
  have ql3 : (3+9*k3+k2)/10=k3 := gauge_quot 3 k3 k2 (by decide) (by decide) hk3 hk2
  have qh3 : (3+9*k3+k4)/10=k3 := gauge_quot 3 k3 k4 (by decide) (by decide) hk3 hk4
  have rl3 : (3+9*k3+k2)%10=3+k2-k3 := gauge_rem 3 k3 k2 (by decide) (by decide) hk3 hk2
  have rh3 : (3+9*k3+k4)%10=3+k4-k3 := gauge_rem 3 k3 k4 (by decide) (by decide) hk3 hk4
  have ql4 : (1+9*k4+k3)/10=k4 := gauge_quot 1 k4 k3 (by decide) (by decide) hk4 hk3
  have qh4 : (1+9*k4+k5)/10=k4 := gauge_quot 1 k4 k5 (by decide) (by decide) hk4 hk5
  have rl4 : (1+9*k4+k3)%10=1+k3-k4 := gauge_rem 1 k4 k3 (by decide) (by decide) hk4 hk3
  have rh4 : (1+9*k4+k5)%10=1+k5-k4 := gauge_rem 1 k4 k5 (by decide) (by decide) hk4 hk5
  have ql5 : (4+9*k5+k4)/10=k5 := gauge_quot 4 k5 k4 (by decide) (by decide) hk5 hk4
  have qh5 : (4+9*k5+k6)/10=k5 := gauge_quot 4 k5 k6 (by decide) (by decide) hk5 hk6
  have rl5 : (4+9*k5+k4)%10=4+k4-k5 := gauge_rem 4 k5 k4 (by decide) (by decide) hk5 hk4
  have rh5 : (4+9*k5+k6)%10=4+k6-k5 := gauge_rem 4 k5 k6 (by decide) (by decide) hk5 hk6
  have ql6 : (1+9*k6+k5)/10=k6 := gauge_quot 1 k6 k5 (by decide) (by decide) hk6 hk5
  have qh6 : (1+9*k6+k7)/10=k6 := gauge_quot 1 k6 k7 (by decide) (by decide) hk6 hk7
  have rl6 : (1+9*k6+k5)%10=1+k5-k6 := gauge_rem 1 k6 k5 (by decide) (by decide) hk6 hk5
  have rh6 : (1+9*k6+k7)%10=1+k7-k6 := gauge_rem 1 k6 k7 (by decide) (by decide) hk6 hk7
  have ql7 : (1+9*k7+k6)/10=k7 := gauge_quot 1 k7 k6 (by decide) (by decide) hk7 hk6
  have qh7 : (1+9*k7+k8)/10=k7 := gauge_quot 1 k7 k8 (by decide) (by decide) hk7 hk8
  have rl7 : (1+9*k7+k6)%10=1+k6-k7 := gauge_rem 1 k7 k6 (by decide) (by decide) hk7 hk6
  have rh7 : (1+9*k7+k8)%10=1+k8-k7 := gauge_rem 1 k7 k8 (by decide) (by decide) hk7 hk8
  have ql8 : (4+9*k8+k7)/10=k8 := gauge_quot 4 k8 k7 (by decide) (by decide) hk8 hk7
  have qh8 : (4+9*k8+1)/10=k8 := gauge_quot 4 k8 1 (by decide) (by decide) hk8 (by decide)
  have rl8 : (4+9*k8+k7)%10=4+k7-k8 := gauge_rem 4 k8 k7 (by decide) (by decide) hk8 hk7
  have rh8 : (4+9*k8+1)%10=4+1-k8 := gauge_rem 4 k8 1 (by decide) (by decide) hk8 (by decide)
  simp only [Nat.add_zero] at ql1 rl1
  have hh : highCarry t (gaugeRefillSource a m)=0 := by
    change highCarry t [a,1+9*k1,8+9*k2,3+9*k3,1+9*k4,4+9*k5,1+9*k6,1+9*k7,4+9*k8]=0
    simp [highCarry,norm_cons,hd,qab,qh1,qh2,qh3,qh4,qh5,qh6,qh7,qh8]
  have hi : capIn t (gaugeRefillSource a m)=1 := by simp [capIn,hh]
  change highCarry t [a,1+9*k1,8+9*k2,3+9*k3,1+9*k4,4+9*k5,1+9*k6,1+9*k7,4+9*k8]=0 at hh
  change capIn t [a,1+9*k1,8+9*k2,3+9*k3,1+9*k4,4+9*k5,1+9*k6,1+9*k7,4+9*k8]=1 at hi
  refine ⟨hh,hi,?_,?_⟩
  · have hfirst := gauge_first a k1 hk1
    have hp2 := gauge_pair 8 1 k1 k2 (by decide) (by decide) hk1 hk2
    have hp3 := gauge_pair 3 8 k2 k3 (by decide) (by decide) hk2 hk3
    have hp4 := gauge_pair 1 3 k3 k4 (by decide) (by decide) hk3 hk4
    have hp5 := gauge_pair 4 1 k4 k5 (by decide) (by decide) hk4 hk5
    have hp6 := gauge_pair 1 4 k5 k6 (by decide) (by decide) hk5 hk6
    have hp7 := gauge_pair 1 1 k6 k7 (by decide) (by decide) hk6 hk7
    have hp8 := gauge_pair 4 1 k7 k8 (by decide) (by decide) hk7 hk8
    change capNext t [a,1+9*k1,8+9*k2,3+9*k3,1+9*k4,4+9*k5,1+9*k6,1+9*k7,4+9*k8]=nineEntryTarget a++V (t+1)
    simp [capNext,ho,capEven,hi,hh,norm_cons,hd,qa,qab,ra,rab,nineEntryTarget,hv,
      ql1,qh1,ql2,qh2,ql3,qh3,ql4,qh4,ql5,qh5,ql6,qh6,ql7,qh7,ql8,qh8,rl1,rh1,rl2,rh2,rl3,rh3,rl4,rh4,rl5,rh5,rl6,rh6,rl7,rh7,rl8,rh8,hfirst,hp2,hp3,hp4,hp5,hp6,hp7,hp8]
    all_goals simp only [Nat.add_assoc,Nat.reduceAdd]
  · have hx : 4+9*k8≤18 := gauge_tail_bound k8 hk8
    have htail : tailAllowed t (4+9*k8) k7 := by
      rcases bit_cases k8 hk8 with h | h
      all_goals simp [tailAllowed,ht,h]
    have hp := (even_right_port t (4+9*k8) k7 he hx hk7).mpr htail
    change capPort t [a,1+9*k1,8+9*k2,3+9*k3,1+9*k4,4+9*k5,1+9*k6,1+9*k7,4+9*k8]=V (t+1)
    simpa [capPort,ho,hi,norm_cons,qa,ql1,ql2,ql3,ql4,ql5,ql6,ql7,ql8] using hp

private theorem carry_bound (x c : Nat) (hx : x≤18) (hc : c≤1) :
    (x+c)/10≤1 := by omega
private theorem small_head_quot (a : Nat) (ha : a≤7) : (a+1)/10=0 := by omega
private theorem inverse_head (x c d e a : Nat) (hx : x≤18) (hc : c≤1)
    (hd : d≤1) (he : e=1-d) (hdx : d=(x+c)/10) (ha : a≤7)
    (hout : (x+e)%10+9*(1-d)=a+10) : x=a ∧ d=0 ∧ e=1 := by omega
private theorem inverse_first (a x d : Nat) (ha : a≤7) (hx : x≤18) (hd : d≤1)
    (h : x%10+(a+(x+d)/10)%10=a+1) : x=1+9*((x+d)/10) := by omega
private theorem inverse_next (s u k x d : Nat)
    (hs1 : 1≤s) (hs8 : s≤8) (hu1 : 1≤u) (hu8 : u≤8)
    (hk : k≤1) (hx : x≤18) (hd : d≤1)
    (h : (x+k)%10+(u+9*k+(x+d)/10)%10=u+s) :
    x=s+9*((x+d)/10) := by
  have hq : (x+d)/10≤1 := carry_bound x d hx hd
  have hr := gauge_rem u k ((x+d)/10) hu1 hu8 hk hq
  rw [hr] at h
  rcases bit_cases k hk with hk0 | hk1
  · subst k; omega
  · subst k; omega

private theorem classify9 (t a b0 b1 b2 b3 b4 b5 b6 b7 b8 : Nat)
    (ht : t%6=0) (ha : a≤7)
    (hb : ∀ v ∈ [b0,b1,b2,b3,b4,b5,b6,b7,b8], v≤18)
    (hn : capNext t [b0,b1,b2,b3,b4,b5,b6,b7,b8]=nineEntryTarget a++V (t+1)) :
    ∃ m : RefillGauge, [b0,b1,b2,b3,b4,b5,b6,b7,b8]=gaugeRefillSource a m := by
  have hd : rightCarry t=1 := by simp [rightCarry,ht]
  have ho : ¬t%2=1 := by omega
  have ht1 : (t+1)%6=1 := by omega
  have hv : V (t+1)=[5,2,5] := by simp [V,ht1,N76AssemblyMod11.innerBands]
  have hb0 := hb b0 (by simp)
  have hb1 := hb b1 (by simp)
  have hb2 := hb b2 (by simp)
  have hb3 := hb b3 (by simp)
  have hb4 := hb b4 (by simp)
  have hb5 := hb b5 (by simp)
  have hb6 := hb b6 (by simp)
  have hb7 := hb b7 (by simp)
  have hb8 := hb b8 (by simp)
  let k8 := (b8+1)/10
  have hk8 : k8≤1 := carry_bound b8 1 hb8 (by decide)
  have qh8 : (b8+1)/10=k8 := rfl
  let k7 := (b7+k8)/10
  have hk7 : k7≤1 := carry_bound b7 k8 hb7 hk8
  have qh7 : (b7+k8)/10=k7 := rfl
  let k6 := (b6+k7)/10
  have hk6 : k6≤1 := carry_bound b6 k7 hb6 hk7
  have qh6 : (b6+k7)/10=k6 := rfl
  let k5 := (b5+k6)/10
  have hk5 : k5≤1 := carry_bound b5 k6 hb5 hk6
  have qh5 : (b5+k6)/10=k5 := rfl
  let k4 := (b4+k5)/10
  have hk4 : k4≤1 := carry_bound b4 k5 hb4 hk5
  have qh4 : (b4+k5)/10=k4 := rfl
  let k3 := (b3+k4)/10
  have hk3 : k3≤1 := carry_bound b3 k4 hb3 hk4
  have qh3 : (b3+k4)/10=k3 := rfl
  let k2 := (b2+k3)/10
  have hk2 : k2≤1 := carry_bound b2 k3 hb2 hk3
  have qh2 : (b2+k3)/10=k2 := rfl
  let k1 := (b1+k2)/10
  have hk1 : k1≤1 := carry_bound b1 k2 hb1 hk2
  have qh1 : (b1+k2)/10=k1 := rfl
  let d0 := (b0+k1)/10
  let e := capIn t [b0,b1,b2,b3,b4,b5,b6,b7,b8]
  have hd0 : d0≤1 := carry_bound b0 k1 hb0 hk1
  have hh : highCarry t [b0,b1,b2,b3,b4,b5,b6,b7,b8]=d0 := by
    simp [highCarry,norm_cons,hd,qh1,qh2,qh3,qh4,qh5,qh6,qh7,qh8,d0]
  have he : e=1-d0 := by simp [e,capIn,hh]
  have h0 : (b0+e)%10+9*(1-d0)=a+10 := by
    simpa [capNext,ho,capEven,norm_cons,hh,nineEntryTarget,e] using
      congrArg (fun L : List Nat => L.getD 0 0) hn
  have head := inverse_head b0 k1 d0 e a hb0 hk1 hd0 he rfl ha h0
  have hb0eq := head.1
  have hin : capIn t [b0,b1,b2,b3,b4,b5,b6,b7,b8]=1 := head.2.2
  have hin' : capIn t [a,b1,b2,b3,b4,b5,b6,b7,b8]=1 := by
    simpa only [hb0eq] using hin
  have qa := small_head_quot a ha
  have h1 : b1%10+(a+k1)%10=a+1 := by
    simpa [capNext,ho,capEven,hin',norm_cons,hd,nineEntryTarget,hv,hb0eq,qa,qh1,qh2,qh3,qh4,qh5,qh6,qh7,qh8] using
      congrArg (fun L : List Nat => L.getD 1 0) hn
  have hb1eq : b1=1+9*k1 := inverse_first a b1 k2 ha hb1 hk2 h1
  have ql1 : b1/10=k1 := by
    simpa only [hb1eq,Nat.add_zero] using
      gauge_quot 1 k1 0 (by decide) (by decide) hk1 (by decide)
  have h2 : (b2+k1)%10+(b1+k2)%10=9 := by
    simpa [capNext,ho,capEven,hin',norm_cons,hd,nineEntryTarget,hv,hb0eq,qa,qh1,qh2,qh3,qh4,qh5,qh6,qh7,qh8,ql1] using
      congrArg (fun L : List Nat => L.getD 2 0) hn
  have hb2eq : b2=8+9*k2 := inverse_next 8 1 k1 b2 k3
    (by decide) (by decide) (by decide) (by decide) hk1 hb2 hk3
    (by simpa only [hb1eq,qh2,Nat.reduceAdd] using h2)
  have ql2 : (b2+k1)/10=k2 := by
    simpa only [hb2eq,Nat.add_zero] using
      gauge_quot 8 k2 k1 (by decide) (by decide) hk2 hk1
  have h3 : (b3+k2)%10+(b2+k3)%10=11 := by
    simpa [capNext,ho,capEven,hin',norm_cons,hd,nineEntryTarget,hv,hb0eq,qa,qh1,qh2,qh3,qh4,qh5,qh6,qh7,qh8,ql1,ql2] using
      congrArg (fun L : List Nat => L.getD 3 0) hn
  have hb3eq : b3=3+9*k3 := inverse_next 3 8 k2 b3 k4
    (by decide) (by decide) (by decide) (by decide) hk2 hb3 hk4
    (by simpa only [hb2eq,qh3,Nat.reduceAdd] using h3)
  have ql3 : (b3+k2)/10=k3 := by
    simpa only [hb3eq,Nat.add_zero] using
      gauge_quot 3 k3 k2 (by decide) (by decide) hk3 hk2
  have h4 : (b4+k3)%10+(b3+k4)%10=4 := by
    simpa [capNext,ho,capEven,hin',norm_cons,hd,nineEntryTarget,hv,hb0eq,qa,qh1,qh2,qh3,qh4,qh5,qh6,qh7,qh8,ql1,ql2,ql3] using
      congrArg (fun L : List Nat => L.getD 4 0) hn
  have hb4eq : b4=1+9*k4 := inverse_next 1 3 k3 b4 k5
    (by decide) (by decide) (by decide) (by decide) hk3 hb4 hk5
    (by simpa only [hb3eq,qh4,Nat.reduceAdd] using h4)
  have ql4 : (b4+k3)/10=k4 := by
    simpa only [hb4eq,Nat.add_zero] using
      gauge_quot 1 k4 k3 (by decide) (by decide) hk4 hk3
  have h5 : (b5+k4)%10+(b4+k5)%10=5 := by
    simpa [capNext,ho,capEven,hin',norm_cons,hd,nineEntryTarget,hv,hb0eq,qa,qh1,qh2,qh3,qh4,qh5,qh6,qh7,qh8,ql1,ql2,ql3,ql4] using
      congrArg (fun L : List Nat => L.getD 5 0) hn
  have hb5eq : b5=4+9*k5 := inverse_next 4 1 k4 b5 k6
    (by decide) (by decide) (by decide) (by decide) hk4 hb5 hk6
    (by simpa only [hb4eq,qh5,Nat.reduceAdd] using h5)
  have ql5 : (b5+k4)/10=k5 := by
    simpa only [hb5eq,Nat.add_zero] using
      gauge_quot 4 k5 k4 (by decide) (by decide) hk5 hk4
  have h6 : (b6+k5)%10+(b5+k6)%10=5 := by
    simpa [capNext,ho,capEven,hin',norm_cons,hd,nineEntryTarget,hv,hb0eq,qa,qh1,qh2,qh3,qh4,qh5,qh6,qh7,qh8,ql1,ql2,ql3,ql4,ql5] using
      congrArg (fun L : List Nat => L.getD 6 0) hn
  have hb6eq : b6=1+9*k6 := inverse_next 1 4 k5 b6 k7
    (by decide) (by decide) (by decide) (by decide) hk5 hb6 hk7
    (by simpa only [hb5eq,qh6,Nat.reduceAdd] using h6)
  have ql6 : (b6+k5)/10=k6 := by
    simpa only [hb6eq,Nat.add_zero] using
      gauge_quot 1 k6 k5 (by decide) (by decide) hk6 hk5
  have h7 : (b7+k6)%10+(b6+k7)%10=2 := by
    simpa [capNext,ho,capEven,hin',norm_cons,hd,nineEntryTarget,hv,hb0eq,qa,qh1,qh2,qh3,qh4,qh5,qh6,qh7,qh8,ql1,ql2,ql3,ql4,ql5,ql6] using
      congrArg (fun L : List Nat => L.getD 7 0) hn
  have hb7eq : b7=1+9*k7 := inverse_next 1 1 k6 b7 k8
    (by decide) (by decide) (by decide) (by decide) hk6 hb7 hk8
    (by simpa only [hb6eq,qh7,Nat.reduceAdd] using h7)
  have ql7 : (b7+k6)/10=k7 := by
    simpa only [hb7eq,Nat.add_zero] using
      gauge_quot 1 k7 k6 (by decide) (by decide) hk7 hk6
  have h8 : (b8+k7)%10+(b7+k8)%10=5 := by
    simpa [capNext,ho,capEven,hin',norm_cons,hd,nineEntryTarget,hv,hb0eq,qa,qh1,qh2,qh3,qh4,qh5,qh6,qh7,qh8,ql1,ql2,ql3,ql4,ql5,ql6,ql7] using
      congrArg (fun L : List Nat => L.getD 8 0) hn
  have hb8eq : b8=4+9*k8 := inverse_next 4 1 k7 b8 1
    (by decide) (by decide) (by decide) (by decide) hk7 hb8 (by decide)
    (by simpa only [hb7eq,qh8,Nat.reduceAdd] using h8)
  let m : RefillGauge := {
    k1 := ⟨k1,Nat.lt_succ_of_le hk1⟩,
    k2 := ⟨k2,Nat.lt_succ_of_le hk2⟩,
    k3 := ⟨k3,Nat.lt_succ_of_le hk3⟩,
    k4 := ⟨k4,Nat.lt_succ_of_le hk4⟩,
    k5 := ⟨k5,Nat.lt_succ_of_le hk5⟩,
    k6 := ⟨k6,Nat.lt_succ_of_le hk6⟩,
    k7 := ⟨k7,Nat.lt_succ_of_le hk7⟩,
    k8 := ⟨k8,Nat.lt_succ_of_le hk8⟩
  }
  refine ⟨m,?_⟩
  simp [gaugeRefillSource,m,hb0eq,hb1eq,hb2eq,hb3eq,hb4eq,hb5eq,hb6eq,hb7eq,hb8eq]

/-- Exact bounded width9 source fibre of the full refund cap. No cap-port
hypothesis is needed for this converse; each classified source has the
actual right port by gauge_refill_cap. -/
theorem gauge_refill_fibre_iff (t a : Nat) (R : List Nat)
    (ht : t%6=0) (ha : a≤7) (hR : ∀ v ∈ R, v≤18) (hlen : R.length=9) :
    capNext t R=nineEntryTarget a++V (t+1) ↔
      ∃ m : RefillGauge, R=gaugeRefillSource a m := by
  constructor
  · intro hn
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
    exact classify9 t a b0 b1 b2 b3 b4 b5 b6 b7 b8 ht ha hR hn
  · rintro ⟨m,rfl⟩
    exact (gauge_refill_cap t a m ht ha).2.2.1

/-- Every source in the exact fibre supplies the original two-inner-tile
raw splice under its actual bounded source and actual LEFT inlet. This
identity does not establish reachability or an unlimited tile budget. -/
theorem gauge_refill_complete_splice (t a q : Nat) (m : RefillGauge) (A : List Nat)
    (ht : t%6=0) (ha : a≤7)
    (hJ : ∀ v ∈ word A (q+1) (gaugeRefillSource a m), v≤18)
    (hin : lowCarry t A=1) :
    mwNextJ 10 (B t) (U t) (word A (q+1) (gaugeRefillSource a m)) (V t) (C t)=
      U (t+1) ++ (word (leftEven t A 1 0) q (nineEntryTarget a) ++ rp (V (t+1)) 2) := by
  obtain ⟨hh,hi,hn,hp⟩ := gauge_refill_cap t a m ht ha
  have hop : lowCarry t A+highCarry t (gaugeRefillSource a m)=1 := by rw [hin,hh]
  have h := cap_even_transport t A
    [a,1+9*m.k1.val,8+9*m.k2.val,3+9*m.k3.val,1+9*m.k4.val,
      4+9*m.k5.val,1+9*m.k6.val,1+9*m.k7.val] q (4+9*m.k8.val) (by omega)
    (by simpa [gaugeRefillSource] using hJ) (by simpa [gaugeRefillSource] using hop)
  change mwNextJ 10 (B t) (U t) (word A (q+1) (gaugeRefillSource a m)) (V t) (C t)=
    U (t+1) ++ (leftEven t A (capIn t (gaugeRefillSource a m))
      (highCarry t (gaugeRefillSource a m)) ++ (List.replicate q 9 ++
        (capNext t (gaugeRefillSource a m) ++ capPort t (gaugeRefillSource a m)))) at h
  rw [hh,hi,hn,hp] at h
  simpa [word,rp,List.append_assoc] using h

#print axioms gauge_refill_cap
#print axioms gauge_refill_fibre_iff
#print axioms gauge_refill_complete_splice
end V3RefillFibre
