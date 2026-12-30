import P196.RegularInvariantLanguages.RegularFamilies.Definitions

/-! Canonical ordinary integer representations and nonpalindromicity
of every displayed phase, including empty repeated bands. -/

namespace PaperRegularFamily

open Agent120.Neutral

theorem band_bounded (b : Nat) (L C R : List Nat) (x y r : Nat)
    (hL : ∀ d∈L,d<b) (hC : ∀ d∈C,d<b) (hR : ∀ d∈R,d<b)
    (hx : x<b) (hy : y<b) : ∀ d∈band L x C y R r,d<b := by
  intro d hd
  simp only [band,List.mem_append,List.mem_replicate] at hd
  rcases hd with hd | ⟨_,rfl⟩ | hd | ⟨_,rfl⟩ | hd
  · exact hL d hd
  · exact hx
  · exact hC d hd
  · exact hy
  · exact hR d hd

theorem W_canonical (b k : Nat) (hb : 2≤b) : Canonical b (W b k) := by
  constructor
  · intro d hd
    simp only [W,List.mem_append,List.mem_replicate,List.mem_cons,List.mem_nil_iff,or_false] at hd
    omega
  · unfold W
    rw [List.getLast?_append,List.getLast?_append,List.getLast?_append]
    change (some 1 : Option Nat)≠some 0
    decide

theorem Wt_canonical (b k : Nat) (hb : 2≤b) : Canonical b (Wt b k) := by
  have hc := W_canonical b k hb
  constructor
  · intro d hd
    change d∈0::W b k at hd
    rcases List.mem_cons.mp hd with rfl | hd
    · omega
    · exact hc.1 d hd
  · change ([0]++W b k).getLast?≠some 0
    unfold W
    rw [List.getLast?_append,List.getLast?_append,List.getLast?_append,List.getLast?_append]
    change (some 1 : Option Nat)≠some 0
    decide

theorem P_canonical (b a r : Nat) (ha : 1≤a) (hab : a<b) :
    Canonical b (P b a r) := by
  constructor
  · apply band_bounded
    all_goals try (intro d hd; simp only [List.mem_cons,List.mem_nil_iff,or_false] at hd)
    all_goals omega
  · unfold P band
    rw [List.getLast?_append,List.getLast?_append,List.getLast?_append,List.getLast?_append]
    change (some a : Option Nat)≠some 0
    simpa using (show a≠0 by omega)

theorem qCenter_bounded (b a : Nat) (ha : 1≤a) (hab : a<b) :
    ∀ d∈qCenter b a,d<b := by
  intro d hd
  unfold qCenter at hd
  split at hd <;> simp only [List.mem_cons,List.mem_nil_iff,or_false] at hd <;> omega

theorem Q_canonical (b a r : Nat) (ha : 1≤a) (hab : a<b) :
    Canonical b (Q b a r) := by
  constructor
  · apply band_bounded
    · intro d hd
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hd
      omega
    · exact qCenter_bounded b a ha hab
    · intro d hd
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hd
      omega
    · omega
    · omega
  · unfold Q band
    rw [List.getLast?_append,List.getLast?_append,List.getLast?_append,List.getLast?_append]
    change (some a : Option Nat)≠some 0
    simpa using (show a≠0 by omega)

theorem W_last (b k : Nat) : (W b k).getLast?=some 1 := by
  unfold W
  rw [List.getLast?_append,List.getLast?_append,List.getLast?_append]
  rfl

theorem Wt_last (b k : Nat) : (Wt b k).getLast?=some 1 := by
  change ([0]++W b k).getLast?=some 1
  rw [List.getLast?_append,W_last]
  rfl

theorem W_nonpal (b k : Nat) (hb : 2≤b) (hk : 1≤k) :
    ¬ IsPal b (val b (W b k)) := by
  intro hp
  unfold IsPal at hp
  rw [digits_val b hb _ (W_canonical b k hb)] at hp
  have hh := congrArg List.head? hp
  rw [List.head?_reverse,W_last] at hh
  obtain ⟨r,rfl⟩ : ∃ r,k=r+1 := ⟨k-1,by omega⟩
  simp [W,List.replicate_succ] at hh

theorem Wt_nonpal (b k : Nat) (hb : 2≤b) :
    ¬ IsPal b (val b (Wt b k)) := by
  intro hp
  unfold IsPal at hp
  rw [digits_val b hb _ (Wt_canonical b k hb)] at hp
  have hh := congrArg List.head? hp
  rw [List.head?_reverse,Wt_last] at hh
  simp [Wt] at hh

theorem unequal_second_nonpal (b a : Nat) (M : List Nat) (hb : 2≤b)
    (ha : 1≤a) (hc : Canonical b ([a,a-1]++M++[a,a])) :
    ¬ IsPal b (val b ([a,a-1]++M++[a,a])) := by
  intro hp
  unfold IsPal at hp
  rw [digits_val b hb _ hc] at hp
  have ht := congrArg (List.take 2) hp
  simp at ht
  omega

theorem P_nonpal (b a r : Nat) (ha : 1≤a) (hab : a<b) :
    ¬ IsPal b (val b (P b a r)) := by
  have hc := P_canonical b a r ha hab
  unfold P band at hc ⊢
  simp only [← List.append_assoc] at hc ⊢
  exact unequal_second_nonpal b a _ (by omega) ha hc

theorem Q_nonpal (b a r : Nat) (ha : 1≤a) (hab : a<b) :
    ¬ IsPal b (val b (Q b a r)) := by
  have hc := Q_canonical b a r ha hab
  unfold Q band at hc ⊢
  simp only [← List.append_assoc] at hc ⊢
  exact unequal_second_nonpal b a _ (by omega) ha hc

end PaperRegularFamily
