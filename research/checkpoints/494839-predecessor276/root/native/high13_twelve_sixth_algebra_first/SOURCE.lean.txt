import P196.W20ScalarT240.Terminal76BoundaryAlgebra

/-! Symbolic sixth/seventh-column transport for the actual high13 fifth12 arm.
The actual adapter must supply the separate H13,H14,H15,H16 cut6 bits,
the two H13/H15 cut5 gates, and the stated seventh-column link.
No graph, diagnostic, or actual witness is asserted by this pure module. -/
namespace W20ScalarT240.Terminal13TwelveSixth
open ExceptionalPrefix Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def sixth14 (x a : Nat) : Nat := (x+1)%10+(x+a)%10
def sixth15 (x a b : Nat) : Nat :=
  sixth14 x a%10+5+(sixth14 x a+b)/10
def sixth16 (x a b c : Nat) : Nat :=
  (sixth15 x a b+1)%10+(sixth15 x a b+c)%10
def fifth17 (x a b c d : Nat) : Nat :=
  sixth16 x a b c%10+8+(sixth16 x a b c+d)/10

private theorem quotient_bit (s b : Nat) (hs : s≤18) (hb : b≤1) :
    (s+b)/10=0 ∨ (s+b)/10=1 := by
  omega

theorem step_thirteen_six (x a : Nat) (gate13 : (x+a)/10=1) :
    step 13 [8,6,6,8,12,x] a=[17,12,12,17,5,sixth14 x a] := by
  change [
    9+(8+(6+(6+(8+(12+(x+a)/10)/10)/10)/10)/10)%10,
    6+(6+(6+(8+(12+(x+a)/10)/10)/10)/10)%10,
    6+(6+(8+(12+(x+a)/10)/10)/10)%10,
    8+(8+(12+(x+a)/10)/10)%10,
    2+(12+(x+a)/10)%10,
    (x+1)%10+(x+a)%10]=[17,12,12,17,5,(x+1)%10+(x+a)%10]
  simp only [gate13]

theorem step_fourteen_six (s b : Nat) (hs : s≤18) (hb : b≤1) :
    step 14 [17,12,12,17,5,s] b=[8,11,6,11,13,s%10+5+(s+b)/10] := by
  change [
    8,
    3+(17+(12+(12+(17+(5+(s+b)/10)/10)/10)/10)/10)%10,
    3+(12+(12+(17+(5+(s+b)/10)/10)/10)/10)%10,
    8+(12+(17+(5+(s+b)/10)/10)/10)%10,
    6+(17+(5+(s+b)/10)/10)%10,
    s%10+(5+(s+b)/10)%10]=[8,11,6,11,13,s%10+5+(s+b)/10]
  rcases quotient_bit s b hs hb with h | h <;> simp only [h]

theorem step_fifteen_six (t c : Nat) (gate15 : (t+c)/10=1) :
    step 15 [8,11,6,11,13,t] c=[17,2,14,3,8,(t+1)%10+(t+c)%10] := by
  change [
    8+(8+(11+(6+(11+(13+(t+c)/10)/10)/10)/10)/10)%10,
    1+(11+(6+(11+(13+(t+c)/10)/10)/10)/10)%10,
    7+(6+(11+(13+(t+c)/10)/10)/10)%10,
    1+(11+(13+(t+c)/10)/10)%10,
    4+(13+(t+c)/10)%10,
    (t+1)%10+(t+c)%10]=[17,2,14,3,8,(t+1)%10+(t+c)%10]
  simp only [gate15]

theorem step_sixteen_six (u d : Nat) (hu : u≤18) (hd : d≤1) :
    step 16 [17,2,14,3,8,u] d=[10,7,8,11,u%10+8+(u+d)/10] := by
  change [
    3+(17+(2+(14+(3+(8+(u+d)/10)/10)/10)/10)/10)%10,
    4+(2+(14+(3+(8+(u+d)/10)/10)/10)/10)%10,
    4+(14+(3+(8+(u+d)/10)/10)/10)%10,
    8+(3+(8+(u+d)/10)/10)%10,
    u%10+(8+(u+d)/10)%10]=[10,7,8,11,u%10+8+(u+d)/10]
  rcases quotient_bit u d hu hd with h | h <;> simp only [h]

private theorem sixth14_bound (x a : Nat) : sixth14 x a≤18 := by
  unfold sixth14
  omega

private theorem sixth16_bound (x a b c : Nat) : sixth16 x a b c≤18 := by
  unfold sixth16
  omega

theorem sixth_selection (x a b c : Nat)
    (hx : x≤18) (ha : a≤1) (hb : b≤1) (hc : c≤1)
    (gate13 : (x+a)/10=1)
    (gate15 : (sixth15 x a b+c)/10=1) :
    11≤x ∧ x≤18 ∧ x≠15 ∧
    (x=11 → a=1 ∧ c=1) ∧
    (x=14 → a=0) ∧
    (x=16 → a=0 → c=1) := by
  let s := sixth14 x a
  have es : s=(x+1)%10+(x+a)%10 := rfl
  have hs : s≤18 := sixth14_bound x a
  have gt : (s%10+5+(s+b)/10+c)/10=1 := gate15
  have qx : (x+1)/10=0 ∨ (x+1)/10=1 := by omega
  have qs : s/10=0 ∨ s/10=1 := by omega
  have qb : (s+b)/10=0 ∨ (s+b)/10=1 := quotient_bit s b hs hb
  rcases qx with qx | qx <;> rcases qs with qs | qs <;>
    rcases qb with qb | qb <;> omega

theorem sixth_value_cover (x a b c : Nat)
    (hx : x≤18) (ha : a≤1) (hb : b≤1) (hc : c≤1)
    (gate13 : (x+a)/10=1)
    (gate15 : (sixth15 x a b+c)/10=1) :
    x=11 ∨ x=12 ∨ x=13 ∨ x=14 ∨ x=16 ∨ x=17 ∨ x=18 := by
  have p := sixth_selection x a b c hx ha hb hc gate13 gate15
  omega

theorem four_edge_transport (x a b c d : Nat)
    (hb : b≤1) (hd : d≤1)
    (gate13 : (x+a)/10=1)
    (gate15 : (sixth15 x a b+c)/10=1) :
    step 13 [8,6,6,8,12,x] a=[17,12,12,17,5,sixth14 x a] ∧
    step 14 [17,12,12,17,5,sixth14 x a] b=[8,11,6,11,13,sixth15 x a b] ∧
    step 15 [8,11,6,11,13,sixth15 x a b] c=[17,2,14,3,8,sixth16 x a b c] ∧
    step 16 [17,2,14,3,8,sixth16 x a b c] d=[10,7,8,11,fifth17 x a b c d] := by
  exact ⟨step_thirteen_six x a gate13,
    step_fourteen_six (sixth14 x a) b (sixth14_bound x a) hb,
    step_fifteen_six (sixth15 x a b) c gate15,
    step_sixteen_six (sixth16 x a b c) d (sixth16_bound x a b c) hd⟩

theorem step_thirteen_seven (x y a e : Nat)
    (hx : 11≤x) (hxmax : x≤18)
    (gate13 : (x+a)/10=1) (link : a=(y+e)/10) :
    step 13 [8,6,6,8,12,x,y] e=
      [17,12,12,17,5,sixth14 x a,(y+1)%10+(y+e)%10] := by
  have low6 : (x+1)/10=1 := by omega
  change [
    9+(8+(6+(6+(8+(12+(x+(y+e)/10)/10)/10)/10)/10)/10)%10,
    6+(6+(6+(8+(12+(x+(y+e)/10)/10)/10)/10)/10)%10,
    6+(6+(8+(12+(x+(y+e)/10)/10)/10)/10)%10,
    8+(8+(12+(x+(y+e)/10)/10)/10)%10,
    2+(12+(x+(y+e)/10)/10)%10,
    (x+1)%10+(x+(y+e)/10)%10,
    (y+(x+1)/10)%10+(y+e)%10]=
      [17,12,12,17,5,sixth14 x a,(y+1)%10+(y+e)%10]
  simp only [←link,gate13,low6,sixth14]

theorem seventh_cell_restriction (x y a b c e : Nat)
    (hx : x≤18) (ha : a≤1) (hb : b≤1) (hc : c≤1) (he : e≤1)
    (gate13 : (x+a)/10=1)
    (gate15 : (sixth15 x a b+c)/10=1)
    (link : a=(y+e)/10) :
    (x=11 → 9≤y) ∧ (x=14 → y≤9) := by
  have p := sixth_selection x a b c hx ha hb hc gate13 gate15
  constructor
  · intro h
    have aone := (p.2.2.2.1 h).1
    omega
  · intro h
    have azero := p.2.2.2.2.1 h
    omega


theorem fifth17_lower (x a b c d : Nat) : 8≤fifth17 x a b c d := by
  unfold fifth17
  omega

private theorem small_fifth_values : ∀ b d : Fin 2,
    fifth17 11 1 b.val 1 d.val=8 ∧
    fifth17 16 0 b.val 1 d.val=8 := by
  decide +kernel

private theorem middle_fifth_values : ∀ a b c d f : Fin 2,
    (11≤fifth17 13 a.val b.val c.val d.val ∧
      fifth17 13 a.val b.val c.val d.val≤16 ∧
      (fifth17 13 a.val b.val c.val d.val+f.val)/10=1) ∧
    (11≤fifth17 17 a.val b.val c.val d.val ∧
      fifth17 17 a.val b.val c.val d.val≤16 ∧
      (fifth17 17 a.val b.val c.val d.val+f.val)/10=1) := by
  decide +kernel

theorem small_sixth_late_zero (x a b c d f : Nat)
    (hx : x≤18) (ha : a≤1) (hb : b≤1) (hc : c≤1) (hd : d≤1) (hf : f≤1)
    (gate13 : (x+a)/10=1)
    (gate15 : (sixth15 x a b+c)/10=1)
    (small : x=11 ∨ (x=16 ∧ a=0)) :
    fifth17 x a b c d=8 ∧ (fifth17 x a b c d+f)/10=0 := by
  obtain ⟨_lo,_hi,_ne,at11,_at14,ct16⟩ :=
    sixth_selection x a b c hx ha hb hc gate13 gate15
  have value : fifth17 x a b c d=8 := by
    rcases small with rfl | ⟨rfl,rfl⟩
    · obtain ⟨aa,cc⟩ := at11 rfl
      simpa only [aa,cc] using
        (small_fifth_values ⟨b,by omega⟩ ⟨d,by omega⟩).1
    · have cc := ct16 rfl rfl
      simpa only [cc] using
        (small_fifth_values ⟨b,by omega⟩ ⟨d,by omega⟩).2
  refine ⟨value,?_⟩
  rw [value]
  omega

theorem middle_sixth_late_one (x a b c d f : Nat)
    (ha : a≤1) (hb : b≤1) (hc : c≤1) (hd : d≤1) (hf : f≤1)
    (middle : x=13 ∨ x=17) :
    11≤fifth17 x a b c d ∧ fifth17 x a b c d≤16 ∧
    (fifth17 x a b c d+f)/10=1 := by
  have p := middle_fifth_values ⟨a,by omega⟩ ⟨b,by omega⟩
    ⟨c,by omega⟩ ⟨d,by omega⟩ ⟨f,by omega⟩
  rcases middle with rfl | rfl
  · exact p.1
  · exact p.2

#print axioms fifth17_lower
#print axioms small_sixth_late_zero
#print axioms middle_sixth_late_one
#print axioms step_thirteen_six
#print axioms step_fourteen_six
#print axioms step_fifteen_six
#print axioms step_sixteen_six
#print axioms sixth_selection
#print axioms sixth_value_cover
#print axioms four_edge_transport
#print axioms step_thirteen_seven
#print axioms seventh_cell_restriction
end W20ScalarT240.Terminal13TwelveSixth
