import Std

/-! Necessary local inverse constraints for a retained old/new repunit
    factor and a strictly separated new cap. The decimal-word adapter and
    factor arithmetic are documented separately. -/
namespace Fusion196.SeparatedRankReturn
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0

abbrev Port := Bool × Bool
def bit (b : Bool) : Int := if b then 1 else 0
def p00 : Port := (false,false)
def p01 : Port := (false,true)
def p10 : Port := (true,false)
def p11 : Port := (true,true)

/-- Flat inverse: delta is high target digit minus low target digit. -/
def legal (delta : Int) (p q : Port) : Prop :=
  10*bit q.1 + bit q.2 = delta + bit p.1 + 10*bit p.2

/-- Every fixed observed digit difference has an injective partial transition. -/
theorem edge_injective (delta : Int) (p q z : Port)
    (h : legal delta p z) (h' : legal delta q z) : p=q := by
  rcases p with ⟨a,b⟩
  rcases q with ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [legal,bit] at h h' ⊢ <;> omega

def Path : List Int → Port → Port → Prop
  | [], p, q => p=q
  | d::w, p, q => ∃ z, legal d p z ∧ Path w z q

theorem path_injective (w : List Int) (p q z : Port)
    (h : Path w p z) (h' : Path w q z) : p=q := by
  induction w generalizing p q z with
  | nil =>
    exact h.trans h'.symm
  | cons d w ih =>
    obtain ⟨a,ha,ht⟩ := h
    obtain ⟨b,hb,ht'⟩ := h'
    have e := ih a b z ht ht'
    subst b
    exact edge_injective d p q a ha hb

theorem path_append (u v : List Int) (p q : Port) :
    Path (u++v) p q ↔ ∃ z, Path u p z ∧ Path v z q := by
  induction u generalizing p with
  | nil => simp [Path]
  | cons d w ih =>
    constructor
    · rintro ⟨a,ha,ht⟩
      obtain ⟨b,hb,hc⟩ := (ih a).mp ht
      exact ⟨b,⟨a,ha,hb⟩,hc⟩
    · rintro ⟨b,⟨a,ha,hb⟩,hc⟩
      exact ⟨a,ha,(ih a).mpr ⟨b,hb,hc⟩⟩

theorem outer_delta (p : Port) (d : Int) (h : legal d p00 p) :
    d=0 ∨ d=1 ∨ d=10 ∨ d=11 := by
  rcases p with ⟨a,b⟩
  cases a <;> cases b <;> simp [legal,bit,p00] at h <;> omega

/-- In a flat step the low outgoing carry at the outside is zero as
    the high outgoing carry is zero and the common raw sum is <=9. -/
theorem outer_flat_delta (p : Port) (d : Int)
    (h : legal d p00 p) (hl : p.1=false) :
    d=0 ∨ d=1 := by
  rcases p with ⟨a,b⟩
  cases a <;> cases b <;> simp [legal,bit,p00] at h hl <;> omega

theorem adjacent_c_five (c : Int) (p : Port)
    (h : legal (2*c-10) p00 p) (hl : p.1=false) : c=5 := by
  have hd := outer_flat_delta p (2*c-10) h hl
  omega

theorem zero_start (p : Port) (h : legal 0 p00 p) : p=p00 := by
  rcases p with ⟨a,b⟩
  cases a <;> cases b <;> simp [legal,bit,p00] at h ⊢

theorem zero_finish (p : Port) (h : legal 0 p11 p) : p=p11 := by
  rcases p with ⟨a,b⟩
  cases a <;> cases b <;> simp [legal,bit,p11] at h ⊢

theorem one_edge (p q : Port) (h : legal 1 p q) :
    (p=p00 ∧ q=p01) ∨ (p=p01 ∧ q=p11) := by
  rcases p with ⟨a,b⟩
  rcases q with ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [legal,bit,p00,p01,p11] at h ⊢

theorem double_one (p q : Port) (h : Path [1,1] p q) :
    p=p00 ∧ q=p11 := by
  change ∃ a, legal 1 p a ∧ ∃ b, legal 1 a b ∧ b=q at h
  obtain ⟨a,ha,b,hb,hq⟩ := h
  subst q
  rcases one_edge p a ha with h1|h1 <;>
    rcases one_edge a b hb with h2|h2 <;>
    simp_all [p00,p01,p11]

theorem no_one_from11 (q : Port) : ¬legal 1 p11 q := by
  intro h
  have he := one_edge p11 q h
  simp [p00,p01,p11] at he

theorem forbidden_two (p q : Port) : ¬legal 2 p q := by
  rcases p with ⟨a,b⟩
  rcases q with ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> simp [legal,bit]

theorem forbidden_neg_eight (p q : Port) : ¬legal (-8) p q := by
  rcases p with ⟨a,b⟩
  rcases q with ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> simp [legal,bit]

theorem adjacent_prefix (q : Port) : ¬Path [0,1,1,1] p00 q := by
  intro h
  change ∃ a, legal 0 p00 a ∧ Path [1,1,1] a q at h
  obtain ⟨a,ha,ht⟩ := h
  have h0 := zero_start a ha
  subst a
  obtain ⟨b,hb,hc⟩ := (path_append [1,1] [1] p00 q).mp ht
  have hb' := (double_one p00 b hb).2
  subst b
  obtain ⟨c,hc',_⟩ := hc
  exact no_one_from11 c hc'

/-- Two interior seams in the repeated block force the common
    middle difference word to map both 00 and 11 to 00, impossible. -/
theorem repeated_seams (w : List Int) (q : Port) :
    ¬Path (0::(w++([1,1]++(w++[1,1])))) p00 q := by
  intro h
  obtain ⟨a,ha,ht⟩ := h
  have h0 := zero_start a ha
  subst a
  obtain ⟨b,h1,hrest⟩ := (path_append w ([1,1]++(w++[1,1])) p00 q).mp ht
  obtain ⟨c,h2,hrest'⟩ := (path_append [1,1] (w++[1,1]) b q).mp hrest
  obtain ⟨d,h3,h4⟩ := (path_append w [1,1] c q).mp hrest'
  obtain ⟨hb,hc⟩ := double_one b c h2
  obtain ⟨hd,_⟩ := double_one d q h4
  subst b
  subst c
  subst d
  have he := path_injective w p00 p11 p00 h1 h3
  exact (by decide : p00≠p11) he

/-- The boundary e=4 passes the flat prefix, but its center carry is fixed. -/
theorem e4_port (q : Port) (h : Path [0,1,1,0] p00 q) : q=p11 := by
  change ∃ a, legal 0 p00 a ∧ Path [1,1,0] a q at h
  obtain ⟨a,ha,ht⟩ := h
  have h0 := zero_start a ha
  subst a
  obtain ⟨b,hb,hc⟩ := (path_append [1,1] [0] p00 q).mp ht
  have hb' := (double_one p00 b hb).2
  subst b
  obtain ⟨c,hc',he⟩ := hc
  have hq := zero_finish c hc'
  exact he.symm.trans hq

/-- At e=4 the flat source's outside digit pair is 5 and true
    center digit is 9; its lane zero has sum14. Other lanes at most18. -/
theorem e4_rank_obstruction (r m s1 s2 s3 : Nat)
    (hr : r=5) (hm : 2*m+1=9+10)
    (h1 : s1≤18) (h2 : s2≤18) (h3 : s3≤18) :
    ¬9999 ∣ r+m+10*s1+100*s2+1000*s3 := by
  rintro ⟨k,hk⟩
  omega

theorem cap_coefficient_bound (u c : Nat) (hu : 2≤u)
    (h : c*u ≤ 9*u+1) : c≤9 := by
  by_cases hc : c≤9
  · exact hc
  · have hh := Nat.mul_le_mul_right u (show 10≤c by omega)
    omega

def revBlock : Nat → Nat → Nat
  | 0, _ => 0
  | d+1, x => (x%10)*10^d + revBlock d (x/10)

/-- Sharp small-width arithmetic example, rendered by ordinary padded
    decimal reversal of its actual seven-digit width. -/
theorem e3_example :
    5494500 = 5500*999 ∧ revBlock 7 5494500 = 54945 ∧
    5494500+revBlock 7 5494500 = 5549445 ∧
    5549445 = 555*9999 ∧ 5549445 = 5555*999 ∧
    revBlock 7 5494500 ≠ 5494500 ∧
    revBlock 7 5549445 ≠ 5549445 := by decide

#print axioms edge_injective
#print axioms path_injective
#print axioms path_append
#print axioms adjacent_c_five
#print axioms forbidden_two
#print axioms forbidden_neg_eight
#print axioms adjacent_prefix
#print axioms repeated_seams
#print axioms e4_port
#print axioms e4_rank_obstruction
#print axioms cap_coefficient_bound
#print axioms e3_example
end Fusion196.SeparatedRankReturn
