import P196.Automata.RootLanguages.RootFactorBasis.Model

/-! The complete19-state subset construction. The generic verified F1
bit-image lemma is reused, with a different table and open-path semantics. -/

namespace PaperRootFactorBasis

def table (b : Bool) : List Nat :=
  if b then [0,0,0,0,0,0,0,0,0,1024,2,4,8,16,32,64,128,256,512]
  else [3,12,48,192,768,3072,12288,49152,196608,262144,0,0,0,0,0,0,0,0,0]

theorem table_correct : ∀ b : Bool,∀ x,x<19 → ∀ y,y<19 →
    (((table b).getD x 0).testBit y=true ↔ Edge b x y) := by decide +kernel

private theorem table_bound : ∀ b : Bool,∀ x,x<19 → (table b).getD x 0<2^19 := by decide +kernel

def after (b : Bool) (m : Nat) : Nat := F1.postN (table b) m 19
def full : Nat := 2^19-1
def runMask (m : Nat) (w : List Bool) : Nat := w.foldl (fun s b=>after b s) m
def wordState (w : List Bool) : Nat := runMask full w

theorem after_bits (b : Bool) (m y : Nat) (hy : y<19) :
    (after b m).testBit y=true ↔ ∃ x,x<19 ∧ m.testBit x=true ∧ Edge b x y := by
  rw [after,F1.postN_testBit]
  constructor
  · rintro ⟨x,hx,hm,he⟩
    exact ⟨x,hx,hm,(table_correct b x hx y hy).mp he⟩
  · rintro ⟨x,hx,hm,he⟩
    exact ⟨x,hx,hm,(table_correct b x hx y hy).mpr he⟩

theorem after_bound (b : Bool) (m : Nat) : after b m<2^19 := by
  have hh : ∀ n,n≤19 → F1.postN (table b) m n<2^19 := by
    intro n
    induction n with
    | zero => intro _; change 0<2^19; decide
    | succ n ih =>
      intro hn
      unfold F1.postN
      apply Nat.or_lt_two_pow (ih (by omega))
      split
      · exact table_bound b n (by omega)
      · decide
  exact hh 19 (Nat.le_refl _)

theorem after_zero (b : Bool) : after b 0=0 := F1.postN_zero _ _

theorem runMask_zero (w : List Bool) : runMask 0 w=0 := by
  induction w with
  | nil => rfl
  | cons b w ih => simpa only [runMask,List.foldl_cons,after_zero] using ih

theorem runMask_append (m : Nat) (u v : List Bool) :
    runMask m (u++v)=runMask (runMask m u) v := by simp only [runMask,List.foldl_append]

theorem runMask_bound (m : Nat) (w : List Bool) (hm : m<2^19) : runMask m w<2^19 := by
  induction w generalizing m with
  | nil => exact hm
  | cons b w ih => exact ih (after b m) (after_bound b m)

theorem runMask_bits (w : List Bool) (m y : Nat) (hy : y<19) :
    (runMask m w).testBit y=true ↔ ∃ x,x<19 ∧ m.testBit x=true ∧ Reach w x y := by
  induction w generalizing m with
  | nil =>
    constructor
    · intro h; exact ⟨y,hy,h,rfl⟩
    · rintro ⟨x,_,hx,he⟩; exact he ▸ hx
  | cons b w ih =>
    change (runMask (after b m) w).testBit y=true ↔ _
    rw [ih]
    constructor
    · rintro ⟨z,hz,hb,hr⟩
      obtain ⟨x,hx,hm,he⟩:=(after_bits b m z hz).mp hb
      exact ⟨x,hx,hm,z,he,hr⟩
    · rintro ⟨x,hx,hm,z,he,hr⟩
      have hz : z<19 := by have hh:=he.2.1; omega
      exact ⟨z,hz,(after_bits b m z hz).mpr ⟨x,hx,hm,he⟩,hr⟩

theorem mask_nonempty (m : Nat) (hm : m<2^19) :
    m≠0 ↔ ∃ x,x<19 ∧ m.testBit x=true := by
  constructor
  · intro hn
    obtain ⟨x,hx⟩:=Nat.ne_zero_implies_bit_true hn
    refine ⟨x,?_,hx⟩
    by_cases h : x<19
    · exact h
    · have hp : 2^19≤2^x := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
      have hz:=Nat.testBit_lt_two_pow (show m<2^x by omega)
      rw [hz] at hx
      contradiction
  · rintro ⟨x,_,hx⟩ hzero
    subst m
    simp at hx

theorem live_iff_state (w : List Bool) : Live w ↔ wordState w≠0 := by
  unfold wordState
  rw [mask_nonempty _ (runMask_bound full w (by decide))]
  constructor
  · rintro ⟨x,hx,y,hy,hr⟩
    refine ⟨y,by omega,(runMask_bits w full y (by omega)).mpr ⟨x,by omega,?_,hr⟩⟩
    simp only [full,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
    omega
  · rintro ⟨y,hy,hh⟩
    obtain ⟨x,hx,_,hr⟩:=(runMask_bits w full y hy).mp hh
    exact ⟨x,by omega,y,by omega,hr⟩

instance (w : List Bool) : Decidable (Live w) :=
  decidable_of_iff (wordState w≠0) (live_iff_state w).symm

instance (w : List Bool) : Decidable (MinimalEnds w) := by
  unfold MinimalEnds
  exact inferInstance

theorem initial_states : after false full=full ∧ after true full=2046 := by decide +kernel

theorem live_zero_prefix (w : List Bool) : Live (false::w) ↔ Live w := by
  rw [live_iff_state,live_iff_state]
  simp only [wordState,runMask,List.foldl_cons,initial_states.1]

end PaperRootFactorBasis
