import P196.PeriodicCarryStructure.TwoCellCycles.DecimalCycles

/-! Constant decimal bulks, including every boundary decoration of nine. -/

namespace PaperUniformCycles

open PaperTwoCell PaperTwoCell.DecimalCycles

theorem change_clock {b : Nat} {g : Bool} {w v : Row}
    (hs : Step b g w v) (hu : Uniform w) (g' : Bool) : Step b g' w v := by
  obtain ⟨hw,c,h,hc,hh,hv⟩ := hs
  have hl := low_uniform hw hc hu
  have hr := low_uniform hw hh.toLow hu
  change w.1 = w.2 at hu
  change h.2 = h.1 at hr
  refine ⟨hw,c,h,hc,hh,?_⟩
  cases g <;> cases g' <;> simpa [next,hu,hl,hr] using hv

theorem uniform_step_formula {g : Bool} {x y : Nat}
    (hs : Step 10 g (x,x) (y,y)) :
    x ≤ 18 ∧ ((x < 9 ∧ y = 2*x) ∨
      (x = 9 ∧ (y = 0 ∨ y = 9 ∨ y = 18)) ∨ (9 < x ∧ y+18 = 2*x)) := by
  obtain ⟨hw,c,h,hc,hh,hv⟩ := hs
  have hl := low_uniform hw hc (show Uniform (x,x) from rfl)
  have hr := low_uniform hw hh.toLow (show Uniform (x,x) from rfl)
  change h.2 = h.1 at hr
  have hx := hw.2.1
  have hc0 := hc.bit0
  have hh0 := hh.bit1
  have hec := hc.at0
  have heh := hh.at0
  have he := congrArg Prod.fst hv
  have hsum : y = (x+c.1)%10+(x+h.2)%10 := by
    cases g <;> simpa only [next,hr] using he
  change c.2 = (x+c.1)/10 at hec
  change h.1 = (x+h.2)/10 at heh
  change x ≤ 18 at hx
  refine ⟨hx,?_⟩
  by_cases hlo : x < 9
  · left; omega
  · by_cases hn : x = 9
    · right; left; omega
    · right; right; omega

theorem uniform_output_even_or_nine {g : Bool} {w v : Row}
    (hs : Step 10 g w v) (hu : Uniform w) : Even v ∨ v = (9,9) := by
  have hv := step_uniform hs hu
  rcases w with ⟨x,z⟩
  rcases v with ⟨y,k⟩
  change x=z at hu
  change y=k at hv
  subst z
  subst k
  have hf := uniform_step_formula hs
  by_cases hy : y=9
  · right; simp [hy]
  · left; unfold Even; omega

theorem path_last_even_or_nine {gs : List Bool} {w v : Row}
    (hp : Path 10 gs w v) (hne : gs ≠ []) (hu : Uniform w) :
    Even v ∨ v = (9,9) := by
  induction hp with
  | nil => exact False.elim (hne rfl)
  | @cons g gs w z v hs hp ih =>
    cases hp with
    | nil => exact uniform_output_even_or_nine hs hu
    | cons hs' hp' => exact ih (by simp) (step_uniform hs hu)

theorem change_path_clock {b : Nat} {gs : List Bool} {w v : Row}
    (hp : Path b gs w v) (hu : Uniform w) :
    Path b (List.replicate gs.length false) w v := by
  induction hp with
  | nil => exact Path.nil _
  | cons hs hp ih => exact Path.cons (change_clock hs hu false) (ih (step_uniform hs hu))

theorem nextCode_uniform (n : Nat) (hn : n < 100) (hu : n%11=0) :
    nextCode n % 11 = 0 := by
  exact (decode_uniform_iff _ (nextCode_lt n hn)).mp
    (step_uniform (decoded_step n hn) ((decode_uniform_iff n hn).mpr hu))

theorem uniform_iterate_path (gs : List Bool) (n : Nat) (hn : n < 100)
    (hu : n%11=0) :
    Path 10 gs (decode n) (decode (iterate gs.length n)) := by
  induction gs generalizing n with
  | nil => exact Path.nil _
  | cons g gs ih =>
    exact Path.cons (change_clock (decoded_step n hn) ((decode_uniform_iff n hn).mpr hu) g)
      (ih _ (nextCode_lt n hn) (nextCode_uniform n hn hu))

theorem nine_step (g : Bool) : Step 10 g (9,9) (9,9) := by
  refine ⟨⟨by decide,by decide,by decide⟩,(0,0),(1,1),?_,?_,?_⟩
  · exact ⟨by decide,by decide,by decide,by decide⟩
  · exact ⟨by decide,by decide,by decide,by decide⟩
  · cases g <;> decide

theorem nine_path (gs : List Bool) : Path 10 gs (9,9) (9,9) := by
  induction gs with
  | nil => exact Path.nil _
  | cons g gs ih => exact Path.cons (nine_step g) ih

theorem nine_zero (g : Bool) : Step 10 g (9,9) (0,0) := by
  refine ⟨⟨by decide,by decide,by decide⟩,(1,1),(1,1),?_,?_,?_⟩
  · exact ⟨by decide,by decide,by decide,by decide⟩
  · exact ⟨by decide,by decide,by decide,by decide⟩
  · cases g <;> decide

theorem nine_eighteen (g : Bool) : Step 10 g (9,9) (18,18) := by
  refine ⟨⟨by decide,by decide,by decide⟩,(0,0),(0,0),?_,?_,?_⟩
  · exact ⟨by decide,by decide,by decide,by decide⟩
  · exact ⟨by decide,by decide,by decide,by decide⟩
  · cases g <;> decide

/-- The full one-step iff includes both neutral exits, not only the
neutral self-loop needed by the cycle classification. -/
theorem uniform_step_iff (g : Bool) (x y : Nat) :
    Step 10 g (x,x) (y,y) ↔
    x ≤ 18 ∧ ((x < 9 ∧ y = 2*x) ∨
      (x = 9 ∧ (y = 0 ∨ y = 9 ∨ y = 18)) ∨ (9 < x ∧ y+18 = 2*x)) := by
  constructor
  · exact uniform_step_formula
  · rintro ⟨hx,hl | hn | hh⟩
    · obtain ⟨hl,rfl⟩ := hl
      have hd : x/10=0 := by omega
      have hm : x%10=x := by omega
      refine ⟨⟨by decide,hx,hx⟩,(0,0),(0,0),?_,?_,?_⟩
      · exact ⟨by decide,by decide,by simpa using hd.symm,by simpa using hd.symm⟩
      · exact ⟨by decide,by decide,by simpa using hd.symm,by simpa using hd.symm⟩
      · apply Prod.ext <;> cases g <;> simp [next,hm] <;> omega
    · obtain ⟨rfl,hy⟩ := hn
      rcases hy with rfl | rfl | rfl
      · exact nine_zero g
      · exact nine_step g
      · exact nine_eighteen g
    · obtain ⟨hh,hy⟩ := hh
      have hd : (x+1)/10=1 := by omega
      have hm : (x+1)%10+(x+1)%10=y := by omega
      refine ⟨⟨by decide,hx,hx⟩,(1,1),(1,1),?_,?_,?_⟩
      · exact ⟨by decide,by decide,hd.symm,hd.symm⟩
      · exact ⟨by decide,by decide,hd.symm,hd.symm⟩
      · apply Prod.ext <;> cases g <;> simpa [next] using hm.symm

end PaperUniformCycles
