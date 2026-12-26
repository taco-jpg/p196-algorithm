import P196.Periodic.UniformFamilies.RegularNoReturn.Schema

/-! The literal seventeen digit rows in REPORT_212 §2.1. Every fixed
block is units first; the two variable runs retain the source exponent. -/

namespace PaperRegularNoReturn

open Agent120.Neutral PaperRegularFamily

def sourceRow : Nat → Row
  | 0 => ⟨[],0,[9,8],9,[0,1],0⟩
  | 1 => ⟨[1,0],9,[8,8,8,9],0,[1,1],2⟩
  | 2 => ⟨[2,1],9,[7,7,7,8],0,[2,2],2⟩
  | 3 => ⟨[4,3],9,[5,5,5,6],0,[4,4],2⟩
  | 4 => ⟨[8,7],9,[1,1,1,2],0,[8,8],2⟩
  | 5 => ⟨[6,6],0,[4,2,2,3],9,[5,7,1],2⟩
  | 6 => ⟨[7,3,6],9,[3,6,4,5,3],0,[6,3,8],3⟩
  | 7 => ⟨[5,7,2],0,[7,1,9,1,7],9,[2,7,5,1],3⟩
  | 8 => ⟨[6,2,0,3],9,[6,9,0,1,9,6],0,[3,9,2,7],4⟩
  | 9 => ⟨[3,5,9,6],9,[2,9,2,1,8,3],0,[7,9,4,3,1],4⟩
  | 10 => ⟨[4,8,3,6,7],0,[3,2,1,3,0,3,3],9,[6,6,4,9,4],5⟩
  | 11 => ⟨[8,7,8,2,4],0,[7,5,1,6,1,5,6],9,[3,3,8,7,9],5⟩
  | 12 => ⟨[7,5,7,6,7],9,[3,1,3,2,3,0,4],0,[8,5,6,5,8,1],5⟩
  | 13 => ⟨[8,3,3,3,3,8],0,[4,5,3,5,5,3,5,3],9,[7,3,3,3,4,9],6⟩
  | 14 => ⟨[7,8,6,6,6,5],0,[8,0,7,0,1,7,0,8],9,[5,7,6,6,7,7,1],6⟩
  | 15 => ⟨[8,5,4,3,3,3,6],9,[7,9,7,7,2,7,7,8,7],0,[6,2,3,3,4,6,9],7⟩
  | 16 => ⟨[7,2,9,6,6,5,2],0,[5,8,5,5,5,4,5,8,5],0,[3,6,6,6,8,1,8,1],7⟩
  | _ => ⟨[],0,[],0,[],0⟩

def phaseWord (t r : Nat) : List Nat := (sourceRow t).word r
def balancedRow (t : Nat) : Row := (sourceRow t).balance

def ValidDigits (a : Row) : Prop :=
  (a.low++a.middle++a.high).all (fun d => decide (d<10))=true ∧
    a.x<10 ∧ a.y<10 ∧ a.high≠[] ∧ a.high.getLast?≠some 0

theorem source_data : ∀ t : Fin 17,
    ValidDigits (sourceRow t.val) ∧ (balancedRow t.val).cut≤8 := by
  unfold ValidDigits
  decide +kernel

theorem edge_data : ∀ t : Fin 16, Edge (balancedRow t.val) (balancedRow (t.val+1)) := by
  unfold Edge
  decide +kernel

theorem phase_canonical (t r : Nat) (ht : t≤16) : Canonical 10 (phaseWord t r) := by
  have h := (source_data ⟨t,by omega⟩).1
  have hall : ∀ d∈(sourceRow t).low++(sourceRow t).middle++(sourceRow t).high, d<10 := by
    simpa only [List.all_eq_true,decide_eq_true_eq] using h.1
  exact row_canonical _ r
    (fun d hd => hall d (by simp only [List.mem_append]; exact Or.inl (Or.inl hd)))
    (fun d hd => hall d (by simp only [List.mem_append]; exact Or.inl (Or.inr hd)))
    (fun d hd => hall d (by simp only [List.mem_append]; exact Or.inr hd))
    h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

theorem balanced_phase (t r : Nat) (ht : t≤16) (hr : 20≤r) :
    (balancedRow t).word r=phaseWord t r :=
  balance_word (sourceRow t) r (Nat.le_trans (source_data ⟨t,by omega⟩).2 (by omega))

theorem phase_step (t r : Nat) (ht : t<16) (hr : 20≤r) :
    wordStep 10 (phaseWord t r)=phaseWord (t+1) r := by
  rw [←balanced_phase t r (by omega) hr,
    edge_word_step _ _ (edge_data ⟨t,ht⟩) r
      (Nat.le_trans (source_data ⟨t+1,by omega⟩).2 (by omega)),
    balanced_phase (t+1) r (by omega) hr]

theorem phase_zero (r : Nat) : phaseWord 0 r=W 10 r := by
  simp only [phaseWord,sourceRow,Row.word,band,W,Nat.sub_zero,List.nil_append]

theorem sixteen_step_table (r t : Nat) (hr : 20≤r) (ht : t≤16) :
    orbit 10 (val 10 (W 10 r)) t=val 10 (phaseWord t r) := by
  induction t with
  | zero => rw [phase_zero]; rfl
  | succ t ih =>
      rw [orbit,ih (by omega),ordinary_step 10 _ (by omega) (phase_canonical t r (by omega)),
        phase_step t r (by omega) hr]

theorem sixteen_digit_table (r t : Nat) (hr : 20≤r) (ht : t≤16) :
    digits 10 (orbit 10 (val 10 (W 10 r)) t)=phaseWord t r := by
  rw [sixteen_step_table r t hr ht,digits_val 10 (by omega) _ (phase_canonical t r ht)]

theorem source_early_units : ∀ t : Fin 15,
    (sourceRow (t.val+1)).low≠[] ∧ (sourceRow (t.val+1)).low.head?≠some 0 := by
  decide +kernel

theorem early_units_nonzero (m r : Nat) (hm : 1≤m) (hm16 : m<16) :
    (phaseWord m r).head?≠some 0 := by
  have h := source_early_units ⟨m-1,by omega⟩
  rw [show m-1+1=m by omega] at h
  unfold phaseWord Row.word band
  cases hl : (sourceRow m).low with
  | nil => exact False.elim (h.1 hl)
  | cons a xs => simpa only [hl,List.cons_append,List.head?_cons] using h.2

end PaperRegularNoReturn

#print axioms PaperRegularNoReturn.phase_step
#print axioms PaperRegularNoReturn.sixteen_step_table
#print axioms PaperRegularNoReturn.sixteen_digit_table
#print axioms PaperRegularNoReturn.early_units_nonzero
