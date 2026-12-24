import P196.N228Root173Refined65Alphabet.Basic
import P196.N228ClosingPrefix173Sixth.AllWidths
import P196.N228ClosingPrefix173SixthSix.AllWidths

namespace N228Root173SixthAlphabet
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

def C1Allowed (d x y : Nat) : Prop :=
  (d=13 → (x%2=0 → x≤y+2) ∧ (x%2=1 → y≤x ∨ y=9)) ∧
  (d=15 → (x%2=0 → x≤y+4) ∧ (x%2=1 → y+2≤x ∨ y=9))

instance (d x y : Nat) : Decidable (C1Allowed d x y) := by
  unfold C1Allowed
  infer_instance

def SixthAllowed (c d x y : Nat) : Prop :=
  (c=1 ∧ C1Allowed d x y) ∨
  (c=6 ∧ N228ClosingPrefix173SixthSix.Allowed d x y)

instance (c d x y : Nat) : Decidable (SixthAllowed c d x y) := by
  unfold SixthAllowed
  infer_instance

def retained (t : ((Nat × Nat) × Nat) × Nat) : Bool :=
  decide (SixthAllowed t.1.1.1 t.1.1.2 t.1.2 t.2)

/-- Combine the already proved fifth alphabet with both actual closing
    sixth-cell relations. Membership is necessary and asserts no witness. -/
def allowedQuadruples : List (((Nat × Nat) × Nat) × Nat) :=
  (N228Root173Refined65Alphabet.allowedTriples.flatMap fun t =>
    (List.range 19).map fun y => (t,y)).filter retained

theorem allowedQuadruples_length : allowedQuadruples.length=748 := by
  decide +kernel

private theorem triple_shapes :
    ∀ t ∈ N228Root173Refined65Alphabet.allowedTriples,
      (t.1.1=1 ∧ (t.1.2=13 ∨ t.1.2=15) ∧ 5≤t.2) ∨
      (t.1.1=6 ∧
        (t.1.2=0 ∨ t.1.2=1 ∨ t.1.2=2 ∨ t.1.2=10 ∨ t.1.2=11)) := by
  decide +kernel

/-- The original First228 predicate supplies every bound and closing edge
    separately at each root0,76,152. No width or equal-root premise is used. -/
theorem first228_prefix173_sixth_alphabet (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3)
    (c d x y : Nat) (T : List Nat)
    (hroot : Q (76*k.val)=[17,3,c,d,x,y]++T) :
    (((c,d),x),y) ∈ allowedQuadruples := by
  have h5 := N228Root173Refined65Alphabet.first228_prefix173_refined65_alphabet
    Q h k c d x (y::T) hroot
  have hy : y≤18 :=
    N228Construction.first228_seams_bounded Q h (76*k.val) (by omega) y
      (by simp [hroot])
  apply List.mem_filter.mpr
  refine ⟨?_,?_⟩
  · apply List.mem_flatMap.mpr
    refine ⟨((c,d),x),h5,?_⟩
    apply List.mem_map.mpr
    exact ⟨y,List.mem_range.mpr (by omega),rfl⟩
  · change decide (SixthAllowed c d x y)=true
    rw [decide_eq_true_eq]
    rcases triple_shapes ((c,d),x) h5 with ⟨hc,hd,hx⟩|⟨hc,hd⟩
    · change c = 1 at hc
      subst c
      exact Or.inl ⟨rfl,
        N228ClosingPrefix173Sixth.first228_prefix1731_sixth_all_widths
          Q h k d x y T hroot hd hx⟩
    · change c = 6 at hc
      subst c
      exact Or.inr ⟨rfl,
        N228ClosingPrefix173SixthSix.first228_prefix1736_sixth_all_widths
          Q h k d x y T hroot hd⟩

/-- An original root beginning17,3 has six actual coefficients in the
    finite alphabet, with its complete remaining physical tail retained. -/
theorem first228_prefix173_sixth_shape (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat)
    (hroot : Q (76*k.val)=17::3::T) :
    ∃ c d x y U, T=c::d::x::y::U ∧
      (((c,d),x),y) ∈ allowedQuadruples := by
  obtain ⟨c,d,x,U,hT,h5⟩ :=
    N228Root173Refined65Alphabet.first228_prefix173_refined65_shape
      Q h k T hroot
  have hp : Q (76*k.val)=[17,3,c,d,x]++U := by
    simpa only [hT] using hroot
  cases U with
  | nil =>
    rcases triple_shapes ((c,d),x) h5 with ⟨hc,hd,hx⟩|⟨hc,hd⟩
    · change c = 1 at hc
      subst c
      have hw := N228ClosingPrefix173Sixth.first228_prefix1731_width_seven
        Q h k d x [] hp hd hx
      simp only [hp,List.append_nil,List.length_cons,List.length_nil] at hw
      omega
    · change c = 6 at hc
      subst c
      have hw := N228ClosingPrefix173.first228_prefix1736_minimum_width
        Q h k [d,x] hp
      simp only [hp,List.append_nil,List.length_cons,List.length_nil] at hw
      omega
  | cons y U =>
    refine ⟨c,d,x,y,U,hT,?_⟩
    exact first228_prefix173_sixth_alphabet Q h k c d x y U hp

#print axioms allowedQuadruples_length
#print axioms first228_prefix173_sixth_alphabet
#print axioms first228_prefix173_sixth_shape
end N228Root173SixthAlphabet
