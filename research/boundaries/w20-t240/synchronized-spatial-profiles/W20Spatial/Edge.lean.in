import W20Spatial.Port

/-!
The local equations below mention one source coefficient, the coefficient
of its actual successor at the same cut, and the adjacent carry states.
Their full-word semantics fixes both normalization exits.
-/
namespace W20Spatial
open W20ScalarT240
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

def Left (t : Nat) (p : Port) : Prop :=
  p.lo = leftLow t (cut t) ∧ p.hi = leftHigh t (cut t) ∧
  Bind t (leftHighDigit t (cut t + 19)) ((leftRow ((t+1)%240)).getD (cut t % 20) 0) p.delay

def Right (t : Nat) (p : Port) : Prop :=
  Valid t p ∧ p.lo = scalarCarry t ∧ scalarCarry t = p.hi ∧
  Aligned t p.delay [] [] []

def Step (t : Nat) (p : Port) (x y : Nat) (q : Port) : Prop :=
  Valid t p ∧ x ≤ 18 ∧ y ≤ 18 ∧ (x+p.lo)/10 = q.lo ∧
  (x+q.hi)/10 = p.hi ∧ Emit t p.delay ((x+p.lo)%10) ((x+q.hi)%10) y ∧
  Bind t ((x+q.hi)%10) y q.delay

def Word (t : Nat) (p : Port) (X Y : List Nat) : Prop :=
  Valid t p ∧ X.length = Y.length ∧ (∀ x ∈ X, x ≤ 18) ∧ (∀ y ∈ Y, y ≤ 18) ∧
  (norm X p.lo).2 = scalarCarry t ∧ (norm X.reverse (scalarCarry t)).2 = p.hi ∧
  Aligned t p.delay (norm X p.lo).1 (norm X.reverse (scalarCarry t)).1.reverse Y

theorem word_nil (t : Nat) (p : Port) : Word t p [] [] ↔ Right t p := by
  simp [Word,Right,norm]

theorem word_cons (t : Nat) (p : Port) (x y : Nat) (X Y : List Nat) :
    Word t p (x::X) (y::Y) ↔ ∃ q, Step t p x y q ∧ Word t q X Y := by
  let l := (x + p.lo)/10
  let h := (norm X.reverse (scalarCarry t)).2
  have hv : (x+h)%10 ≤ 9 := by omega
  have hu := W20ScalarGauge.norm_digit_bound X l
  have rev : norm (x::X).reverse (scalarCarry t) =
      ((norm X.reverse (scalarCarry t)).1 ++ [(x+h)%10],(x+h)/10) := by
    rw [List.reverse_cons, W20ScalarGauge.norm_append]
    rfl
  unfold Word
  simp only [rev, List.reverse_append, show [(x+h)%10].reverse = [(x+h)%10] by rfl, List.singleton_append,
    List.length_cons, Nat.succ.injEq, List.forall_mem_cons, norm]
  rw [aligned_cons t p.delay _ _ _ _ _ _ hu hv]
  constructor
  · rintro ⟨hp,hlen,⟨hx,hX⟩,⟨hy,hY⟩,hl,hh,he,b,hb,hd,ha⟩
    have hl' : l ≤ 1 := by
      have := hp.1
      unfold l
      omega
    have hh' : h ≤ 1 := norm_carry_le_one _ _ (by simpa using hX) (scalarCarry_le_one t)
    exact ⟨⟨l,h,b⟩,⟨hp,hx,hy,rfl,hh,he,hd⟩,⟨hl',hh',hb⟩,hlen,hX,hY,hl,rfl,ha⟩
  · rintro ⟨⟨lo,hi,b⟩,⟨hp,hx,hy,hl',hh',he,hd⟩,hq,hlen,hX,hY,hl,hh,ha⟩
    change l = lo at hl'
    change h = hi at hh
    subst lo hi
    exact ⟨hp,hlen,⟨hx,hX⟩,⟨hy,hY⟩,hl,hh',he,b,hq.2.2,hd,ha⟩

private theorem raw_formula (w t : Nat) (X Y : List Nat)
    (hw : 0 < w) (hx : X.length = w) :
    Raw t (leftHighDigit t (cut t+19)) ((leftRow ((t+1)%240)).getD (cut t % 20) 0)
      (norm X (leftLow t (cut t))).1 (norm X.reverse (scalarCarry t)).1.reverse Y ↔
    rawWindow w t X = if advance t = 1 then
      (leftRow ((t+1)%240)).getD (cut t % 20) 0 :: Y else Y ++ [scalar ((t+1)%240)] := by
  rw [← W20ScalarGauge.rawR_zero, W20ScalarGauge.rawR_window _ w t X hw hx]
  rfl

/-- Full correspondence at the unmodified zero-rotation physical edge. -/
theorem edge_iff (w t : Nat) (X Y : List Nat) :
    edgeB w t X Y = true ↔ 0 < w ∧ X.length = w ∧
      ∃ p, Left t p ∧ Word t p X Y := by
  constructor
  · intro he
    have hr := W20ScalarGauge.edge_raw_eq 0 w t X Y
      ((W20ScalarGauge.edgeR_zero w t X Y).trans he)
    rw [W20ScalarGauge.rawR_zero] at hr
    simp only [edgeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at he
    rcases he with ⟨⟨⟨⟨⟨⟨⟨hw,hx⟩,hy⟩,hX⟩,hY⟩,hl⟩,hh⟩,_⟩
    have hh' : leftHigh t (cut t) ≤ 1 := by
      rw [← hh]
      exact norm_carry_le_one _ _ (by simpa using hX) (scalarCarry_le_one t)
    have hraw := (raw_formula w t X Y hw hx).mpr hr
    obtain ⟨b,hb,hbd,ha⟩ := (bind_iff _ _ _ _ _ _
      (W20ScalarGauge.norm_digit_bound _ _) (by unfold leftHighDigit; omega)).mp hraw
    exact ⟨hw,hx,⟨_,_,b⟩,⟨rfl,rfl,hbd⟩,⟨leftLow_le_one t _,hh',hb⟩,
      hx.trans hy.symm,hX,hY,hl,hh,ha⟩
  · rintro ⟨hw,hx,⟨lo,hi,b⟩,⟨hlo,hhi,hbd⟩,hp,hlen,hX,hY,hl,hh,ha⟩
    change lo = _ at hlo
    change hi = _ at hhi
    subst lo hi
    have hy := hlen.symm.trans hx
    have hraw := (raw_formula w t X Y hw hx).mp
      ((bind_iff _ _ _ _ _ _ (W20ScalarGauge.norm_digit_bound _ _)
        (by unfold leftHighDigit; omega)).mpr ⟨b,hp.2.2,hbd,ha⟩)
    simp only [edgeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨⟨⟨⟨⟨⟨⟨hw,hx⟩,hy⟩,hX⟩,hY⟩,hl⟩,hh⟩,?_⟩
    split
    · rename_i hm
      simp [hraw,hm]
    · rename_i hm
      simp [hraw,hm,List.take_append,hy,List.getElem?_append_right]

end W20Spatial
