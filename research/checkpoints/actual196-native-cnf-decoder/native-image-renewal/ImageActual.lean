import ImageLimit
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal
open Agent107.FoldedTransducer Agent107.FoldedDFA FinitePrefixCertificate Fusion196.Forward
open DecimalDigits FoldedDecimal
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
theorem link_deterministic {u v w : Word} (hv : Link u v) (hw : Link u w) : v = w := by
  obtain ⟨L,q,ha,hq,rfl⟩ := hv
  obtain ⟨W,r,hb,hr,rfl⟩ := hw
  have he : L = W := by rw [←width_fold L q,hq,←hr,width_fold]
  subst W
  have hc (i : Nat) (hi : i<L) : q i = r i := by
    rw [←col_fold L q ha.2.2.2.1 i hi,hq,←hr,col_fold L r hb.2.2.2.1 i hi]
  have hcarry := carry_congr_upto q r L hc L (Nat.le_refl _)
  have hwidth : nextWidth q L = nextWidth r L := by simp [nextWidth,hcarry]
  rw [hwidth]
  apply foldPrefix_congr
  intro i hi
  unfold nextWidth at hi
  unfold nextColumns
  rw [hcarry]
  by_cases hh : carry r L = 0
  · simp only [hh, if_true] at hi ⊢
    unfold columnSum reflected
    rw [output_congr_upto q r L hc i hi,output_congr_upto q r L hc _ (by omega)]
  · simp only [hh,if_false] at hi ⊢
    unfold columnSum reflected
    rw [extended_congr_upto q r L hc i,extended_congr_upto q r L hc _]
def seedCols (i : Nat) : Nat := if i=1 then 18 else 7
theorem seedAdmissible : Admissible 3 seedCols := by
  refine ⟨by decide,by decide,?_,?_,?_⟩
  · intro i hi
    have h : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases h with rfl|rfl|rfl <;> decide
  · intro i hi
    have h : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases h with rfl|rfl|rfl <;> decide
  · intro i hi he
    have h : i=1 := by omega
    subst i
    decide
def actualState : Nat → Nat × (Nat → Nat)
  | 0 => (3,seedCols)
  | t+1 => (nextWidth (actualState t).2 (actualState t).1,nextColumns (actualState t).2 (actualState t).1)
def actualWord (t : Nat) : Word := foldPrefix (actualState t).1 (actualState t).2
theorem actual_admissible (t : Nat) : Admissible (actualState t).1 (actualState t).2 := by
  induction t with
  | zero => exact seedAdmissible
  | succ t ih =>
    exact NormalizationBridge.admissible_next _ _ ih
theorem actual_link (t : Nat) : Link (actualWord t) (actualWord (t+1)) :=
  ⟨_,_,actual_admissible t,rfl,rfl⟩
theorem reach_actual (w : Word) : Reach w ↔ ∃ t, actualWord t = w := by
  constructor
  · intro h
    induction h with
    | seed => exact ⟨0,by decide +kernel⟩
    | next hu hl ih =>
      obtain ⟨t,ht⟩ := ih
      rw [←ht] at hl
      exact ⟨t+1,link_deterministic (actual_link t) hl⟩
  · rintro ⟨t,rfl⟩
    induction t with
    | zero => exact Reach.seed
    | succ t ih => exact Reach.next ih (actual_link t)
#print axioms link_deterministic
#print axioms seedAdmissible
#print axioms actual_admissible
#print axioms actual_link
#print axioms reach_actual
end Agent104.DFASafety.NativeCNF.Reverse.Renewal
