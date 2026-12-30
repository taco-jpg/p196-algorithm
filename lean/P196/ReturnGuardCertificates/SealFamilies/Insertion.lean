import P196.ReturnGuardCertificates.SealFamilies.Model

namespace PaperSealFamilies

open Agent120.Neutral PaperRegularFamily

/-- Complete carry-neutral insertion, including empty variable bands and
the actual terminal carry. No three block carries are freely supplied. -/
theorem neutral_insertion (b : Nat) (s : Phase) (n : Nat) (h : Legal b s) :
    wordStep b (word s n)=word (outPhase b s) n := by
  have hc:=phase_carries b s h
  have hn:=norm_neutral_band b n (alpha b s) (beta b s) (gamma b s)
    (lowCoeff s) (pairs s.C) (highCoeff s)
    (norm b (lowCoeff s) 0).1 (norm b (pairs s.C) (alpha b s)).1
    (norm b (highCoeff s) (beta b s)).1 h.1 hc.1 hc.2.1 rfl rfl rfl
  rw [wordStep,pairs_word b s n h,fullNorm,hn]
  simp only [word,outPhase,band,List.append_assoc]

theorem word_canonical (b : Nat) (s : Phase) (n : Nat) (h : Legal b s) :
    Canonical b (word s n) := by
  obtain ⟨hb,_,hxy,hL,hC,hR,hend⟩:=h
  constructor
  · exact band_bounded b s.L s.C s.R s.x s.y n hL hC hR (by omega) (by omega)
  · cases he : s.R.getLast? with
    | none => simp [he] at hend
    | some a =>
        have ha : a≠0 := by simpa only [he,Option.getD_some] using hend
        simpa [word,band,he] using ha

theorem word_reverse (s : Phase) (n : Nat) :
    (word s n).reverse=band s.R.reverse s.y s.C.reverse s.x s.L.reverse n := by
  simp [word,band,List.reverse_append,List.append_assoc]

theorem word_nonpal (b : Nat) (s : Phase) (n k : Nat) (h : Legal b s)
    (hk : k<s.L.length) (hne : s.L[k]?≠s.R.reverse[k]?) :
    ¬IsPal b (val b (word s n)) := by
  intro hp
  rw [IsPal,digits_val b h.1 _ (word_canonical b s n h)] at hp
  have he:=congrArg (fun W : List Nat=>W[k]?) hp
  have hl:=h.2.1
  rw [word_reverse] at he
  simp only [word,band,List.getElem?_append_left hk,
    List.getElem?_append_left (show k<s.R.reverse.length by simp; omega)] at he
  exact hne he

theorem word_positive (b : Nat) (s : Phase) (n : Nat) (h : Legal b s) :
    0<val b (word s n) := by
  apply val_pos_of_canonical b h.1 _ _ (word_canonical b s n h)
  intro he
  have hr : s.R=[] := by
    have hl:=congrArg List.length he
    simp only [word,band,List.length_append,List.length_replicate,List.length_nil] at hl
    exact List.length_eq_zero.mp (by omega)
  have hh:=h.2.2.2.2.2.2
  simp [hr] at hh

theorem replicate_slide (y n : Nat) (R : List Nat) :
    List.replicate n y++y::R=y::(List.replicate n y++R) := by
  rw [←List.singleton_append,←List.append_assoc,←List.replicate_succ',List.replicate_succ,List.cons_append]

theorem band_slide (L C R : List Nat) (x y n : Nat) :
    band L x C y (y::R) n=band L x (C++[y]) y R n := by
  simp only [band,List.append_assoc,List.singleton_append,replicate_slide]

def slideRaw (t : Phase) : Phase := ⟨t.L,t.x,t.C.dropLast,t.y,t.y::t.R⟩
def growRaw (t : Phase) : Phase := ⟨t.L,t.x,t.x::t.C,t.y,t.y::t.R⟩

theorem word_slide (t : Phase) (n : Nat) (hc : t.C=t.C.dropLast++[t.y]) :
    word (slideRaw t) n=word t n := by
  change band t.L t.x t.C.dropLast t.y (t.y::t.R) n=word t n
  rw [band_slide,←hc]
  rfl

theorem word_grow (t : Phase) (n : Nat) : word (growRaw t) n=word t (n+1) := by
  simp only [word,growRaw,band,List.replicate_succ',List.append_assoc,List.singleton_append,List.cons_append,List.nil_append]

def EdgeOK (b : Nat) (s t : Phase) (grow : Bool) : Prop :=
  if grow then outPhase b s=growRaw t else
    outPhase b s=t ∨ (outPhase b s=slideRaw t ∧ t.C=t.C.dropLast++[t.y])

instance (b : Nat) (s t : Phase) (grow : Bool) : Decidable (EdgeOK b s t grow) := by
  unfold EdgeOK; infer_instance

theorem edge_word_step (b : Nat) (s t : Phase) (grow : Bool) (n : Nat)
    (h : Legal b s) (he : EdgeOK b s t grow) :
    wordStep b (word s n)=word t (n+if grow then 1 else 0) := by
  rw [neutral_insertion b s n h]
  cases grow with
  | false =>
      change outPhase b s=t ∨ (outPhase b s=slideRaw t ∧ t.C=t.C.dropLast++[t.y]) at he
      simp only [Bool.false_eq_true,if_false,Nat.add_zero]
      rcases he with he | ⟨he,hc⟩
      · rw [he]
      · rw [he,word_slide t n hc]
  | true =>
      change outPhase b s=growRaw t at he
      simpa only [he,word_grow,if_true]

theorem edge_ordinary_step (b : Nat) (s t : Phase) (grow : Bool) (n : Nat)
    (h : Legal b s) (he : EdgeOK b s t grow) :
    step b (val b (word s n))=val b (word t (n+if grow then 1 else 0)) := by
  rw [ordinary_step b _ h.1 (word_canonical b s n h),edge_word_step b s t grow n h he]

end PaperSealFamilies
