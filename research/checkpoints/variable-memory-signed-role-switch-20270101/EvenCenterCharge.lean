import Std

namespace Fusion196.EvenCenterCharge
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0

structure Port where
  p : Int
  a : Int
  b : Int

def compatible (s : Port) : Prop :=
  0≤s.p ∧ s.p≤18 ∧ 0≤s.a ∧ s.a≤1 ∧ 0≤s.b ∧ s.b≤1 ∧
  (s.a=0 → s.p≤9) ∧ (s.a=1 → 9≤s.p)

def charge (s : Port) : Int := s.p-10*s.a+s.b

/-- The actual recentered G pair: q.p is new raw, q.a and q.b the
    next inward carry labels. -/
def edge (s q : Port) (v : Int) : Prop :=
  compatible s ∧ compatible q ∧
  0≤q.p+s.a-10*q.a ∧ q.p+s.a-10*q.a≤9 ∧
  0≤s.p+q.b-10*s.b ∧ s.p+q.b-10*s.b≤9 ∧
  v=(q.p+s.a-10*q.a)+(s.p+q.b-10*s.b)

theorem charge_range (s : Port) (h : compatible s) :
    -1≤charge s ∧ charge s≤10 := by
  unfold compatible charge at *
  omega

theorem edge_charge (s q : Port) (v : Int) (h : edge s q v) :
    charge s+charge q=v+11*(s.b-s.a) := by
  unfold edge charge at *
  omega

/-- Any interior charge 1..9 forces the two prior carry bits matched;
    the emitted reflected digit is at least charge-1. -/
theorem middle_charge_gate (s q : Port) (v : Int)
    (h : edge s q v) (hc : 1≤charge s ∧ charge s≤9) :
    s.a=s.b ∧ charge s-1≤v := by
  unfold edge compatible charge at *
  omega

theorem charge7_min_symbol (s q : Port) (v : Int)
    (h : edge s q v) (hc : charge s%11=7) :
    6≤v := by
  have hr:=charge_range s h.1
  have he : charge s=7 := by omega
  have hgate:=middle_charge_gate s q v h (by omega)
  omega

def Path : List Int → Port → Port → Prop
  | [], s, q => s=q
  | v::w, s, q => ∃ u, edge s u v ∧ Path w u q

theorem path_split (u v : List Int) (s t : Port)
    (h : Path (u++v) s t) :
    ∃ m, Path u s m ∧ Path v m t := by
  induction u generalizing s with
  | nil => exact ⟨s,rfl,h⟩
  | cons a u ih =>
    obtain ⟨b,hb,ht⟩ := h
    obtain ⟨m,hm,hm'⟩ := ih b ht
    exact ⟨m,⟨b,hb,hm⟩,hm'⟩

def W : List Int := [3,4,3,2]

theorem W_charge_preserves (s t : Port) (h : Path W s t) :
    charge t%11=charge s%11 := by
  change ∃ a, edge s a 3 ∧ ∃ b, edge a b 4 ∧
    ∃ c, edge b c 3 ∧ ∃ d, edge c d 2 ∧ d=t at h
  obtain ⟨a,ha,b,hb,c,hc,d,hd,ht⟩ := h
  subst d
  have h1:=edge_charge s a 3 ha
  have h2:=edge_charge a b 4 hb
  have h3:=edge_charge b c 3 hc
  have h4:=edge_charge c t 2 hd
  omega

def repW : Nat → List Int
  | 0 => []
  | k+1 => W++repW k

theorem repeated_charge (k : Nat) (s t : Port)
    (h : Path (repW k) s t) : charge t%11=charge s%11 := by
  induction k generalizing s t with
  | zero =>
    have he : s=t := h
    subst t
    rfl
  | succ k ih =>
    change Path (W++repW k) s t at h
    obtain ⟨m,hm,ht⟩:=path_split W (repW k) s t h
    exact (ih m t ht).trans (W_charge_preserves s m hm)

/-- Every positive repetition of the retained reflected stock W is
    incompatible with exterior inlet charge7, regardless of its start
    or of any even-centre cap preceding it. -/
theorem no_reflected_stock_charge7 (k : Nat) (s t : Port)
    (hc : charge t%11=7) : ¬Path (repW (k+1)) s t := by
  intro h
  have hs:=repeated_charge (k+1) s t h
  have h7 : charge s%11=7 := hs.symm.trans hc
  change Path (W++repW k) s t at h
  obtain ⟨m,hm,_⟩:=path_split W (repW k) s t h
  change ∃ a, edge s a 3 ∧ Path [4,3,2] a m at hm
  obtain ⟨a,ha,_⟩:=hm
  have hb:=charge7_min_symbol s a 3 ha h7
  omega

/-- Even complementary center7 and a tail of complete even/odd pairs.
    The alpha/beta/gamma are the integer multiples of11 from exact
    successive charge transfers; S_A/S_B are even-positive sums.
    Ordinary pair contributes1 and defect contributes10. -/
theorem even_center_charge (a c k SA SB o d alpha beta gamma : Int)
    (ha : a = -1-SA+11*alpha)
    (hc : c = 7-a+11*beta)
    (hk : k = c+SB+11*gamma)
    (hp : SA+SB=o+10*d) :
    k%11=(8+o-d)%11 := by omega

theorem required_tail_excess (a c k SA SB o d alpha beta gamma : Int)
    (ha : a = -1-SA+11*alpha)
    (hc : c = 7-a+11*beta)
    (hk : k = c+SB+11*gamma)
    (hp : SA+SB=o+10*d) (h7:k%11=7) :
    (o-d)%11=10 := by omega

theorem minus_one_gate (s q : Port) (v : Int)
    (h : edge s q v) (hc : charge s=-1) : 9≤v := by
  unfold edge compatible charge at *
  omega

theorem charge4_at3 (s q : Port) (h : edge s q 3)
    (hc : charge s%11=4) : charge q=-1 := by
  have hr:=charge_range s h.1
  have he : charge s=4 := by omega
  unfold edge compatible charge at *
  omega

theorem into10_at2 (s q : Port) (h : edge s q 2)
    (hc : charge q%11=10) : charge q=-1 := by
  have hr:=charge_range q h.2.1
  unfold edge compatible charge at *
  omega

/-- Analytic first-copy classification: only 0,1,2 or residue10
    can possibly pass an entire W. -/
theorem W_inlet (s t : Port) (h : Path W s t) :
    charge s=0 ∨ charge s=1 ∨ charge s=2 ∨ charge s=10 := by
  change ∃ a, edge s a 3 ∧ ∃ b, edge a b 4 ∧
    ∃ c, edge b c 3 ∧ ∃ d, edge c d 2 ∧ d=t at h
  obtain ⟨a,ha,b,hb,c,hc,d,hd,ht⟩ := h
  subst d
  have hs:=charge_range s ha.1
  have hmin : charge s≠-1 := by
    intro he
    have hbad:=minus_one_gate s a 3 ha he
    omega
  have hmiddle : 1≤charge s ∧ charge s≤9 → charge s≤4 := by
    intro hh
    have hgate:=middle_charge_gate s a 3 ha hh
    omega
  have h1:=edge_charge s a 3 ha
  have h2:=edge_charge a b 4 hb
  have hb_range:=charge_range b hb.2.1
  have h4 : charge s≠4 := by
    intro he
    have hb5:charge b=5 := by omega
    have hbad:=middle_charge_gate b c 3 hc (by omega)
    omega
  have h3 : charge s≠3 := by
    intro he
    have hb4:charge b%11=4 := by omega
    have hc0:=charge4_at3 b c hc hb4
    have hbad:=minus_one_gate c t 2 hd hc0
    omega
  omega

theorem W_last10 (s t : Port) (h : Path W s t)
    (h10 : charge t%11=10) : charge t=-1 := by
  change ∃ a, edge s a 3 ∧ ∃ b, edge a b 4 ∧
    ∃ c, edge b c 3 ∧ ∃ d, edge c d 2 ∧ d=t at h
  obtain ⟨a,ha,b,hb,c,hc,d,hd,ht⟩ := h
  subst d
  exact into10_at2 c t hd h10

theorem W_twice_inlet (s t : Port) (h : Path (W++W) s t) :
    charge s=0 ∨ charge s=1 ∨ charge s=2 := by
  obtain ⟨m,hm,ht⟩:=path_split W W s t h
  rcases W_inlet s m hm with h0|h1|h2|h10
  · exact Or.inl h0
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr h2)
  · have h10m : charge m%11=10 := by
      rw [W_charge_preserves s m hm,h10]
      decide
    have hm1:=W_last10 s m hm h10m
    change ∃ a, edge m a 3 ∧ Path [4,3,2] a t at ht
    obtain ⟨a,ha,_⟩ := ht
    have hbad:=minus_one_gate m a 3 ha hm1
    omega

theorem W_arbitrary_inlet (k : Nat) (s t : Port)
    (h : Path (repW (k+2)) s t) :
    charge s=0 ∨ charge s=1 ∨ charge s=2 := by
  change Path (W++(W++repW k)) s t at h
  obtain ⟨a,ha,ht⟩:=path_split W (W++repW k) s t h
  obtain ⟨b,hb,_⟩:=path_split W (repW k) a t ht
  have hp : Path (W++W) s b := by
    change Path [3,4,3,2,3,4,3,2] s b
    change ∃ c, edge s c 3 ∧ ∃ d, edge c d 4 ∧
      ∃ e, edge d e 3 ∧ ∃ f, edge e f 2 ∧ f=a at ha
    obtain ⟨c,hc,d,hd,e,he,f,hf,hfa⟩ := ha
    subst f
    exact ⟨c,hc,d,hd,e,he,a,hf,hb⟩
  exact W_twice_inlet s b hp

def lowPort (k : Int) : Port := ⟨k,0,0⟩

/-- Every surviving charge does have a complete exact local W cycle,
    without implying a high/overlap/exterior simultaneous realization. -/
theorem W_loop (k : Int) (hk : 0≤k ∧ k≤2) :
    Path W (lowPort k) (lowPort k) := by
  change ∃ a, edge (lowPort k) a 3 ∧ ∃ b, edge a b 4 ∧
    ∃ c, edge b c 3 ∧ ∃ d, edge c d 2 ∧ d=lowPort k
  refine ⟨lowPort (3-k),?_,lowPort (1+k),?_,lowPort (2-k),?_,
    lowPort k,?_,rfl⟩ <;>
    simp [edge,compatible,lowPort] <;> omega

/-- Conditional old-exterior charge matching and even-center tail count
    for each now-possible repeated W charge. -/
theorem redesign_charge (k SB o d : Int)
    (hk : k=0 ∨ k=1 ∨ k=2)
    (hex : (k+2*SB+8)%11=0)
    (hmid : k%11=(8+o-d)%11) :
    (k=0 ∧ SB%11=7 ∧ (o-d)%11=3) ∨
    (k=1 ∧ SB%11=1 ∧ (o-d)%11=4) ∨
    (k=2 ∧ SB%11=6 ∧ (o-d)%11=5) := by omega

#print axioms W_inlet
#print axioms W_twice_inlet
#print axioms W_arbitrary_inlet
#print axioms W_loop
#print axioms redesign_charge
#print axioms charge_range
#print axioms edge_charge
#print axioms middle_charge_gate
#print axioms charge7_min_symbol
#print axioms W_charge_preserves
#print axioms repeated_charge
#print axioms no_reflected_stock_charge7
#print axioms even_center_charge
#print axioms required_tail_excess
end Fusion196.EvenCenterCharge
