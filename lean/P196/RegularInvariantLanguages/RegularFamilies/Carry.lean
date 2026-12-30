import P196.RegularInvariantLanguages.RegularFamilies.Canonical

/-! Complete ordinary normalization, using the existing base-generic
carry transducer. The finite digit equations retain every carried unit. -/

namespace PaperRegularFamily

open Agent120.Neutral

def fullNorm (b : Nat) (q : List Nat) : List Nat :=
  (norm b q 0).1 ++ if (norm b q 0).2=0 then [] else [(norm b q 0).2]

def wordStep (b : Nat) (D : List Nat) : List Nat := fullNorm b (pairs D)

theorem fullNorm_of_zero (b : Nat) (q D : List Nat) (h : norm b q 0=(D,0)) :
    fullNorm b q=D := by simp [fullNorm,h]

theorem fullNorm_of_one (b : Nat) (q D : List Nat) (h : norm b q 0=(D,1)) :
    fullNorm b q=D++[1] := by simp [fullNorm,h]

theorem val_fullNorm (b : Nat) (q : List Nat) : val b (fullNorm b q)=val b q := by
  have hv := norm_val b q 0
  unfold fullNorm
  split
  · rename_i hc
    simp only [hc,Nat.mul_zero,Nat.add_zero] at hv
    simpa using hv
  · rw [val_append,norm_length]
    simpa using hv

theorem ordinary_step (b : Nat) (D : List Nat) (hb : 2≤b) (hc : Canonical b D) :
    step b (val b D)=val b (wordStep b D) := by
  rw [step_eq_val_pairs b hb,digits_val b hb D hc,wordStep,val_fullNorm]

theorem norm_cons_digit (b v c d e : Nat) (w : List Nat)
    (hd : d<b) (he : v+c=d+b*e) :
    norm b (v::w) c=(d::(norm b w e).1,(norm b w e).2) := by
  rw [norm_cons,he,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hd,
    Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt hd,Nat.zero_add]

theorem norm_two (b c v₀ v₁ d₀ d₁ e₀ e₁ : Nat)
    (hd₀ : d₀<b) (hd₁ : d₁<b)
    (h₀ : v₀+c=d₀+b*e₀) (h₁ : v₁+e₀=d₁+b*e₁) :
    norm b [v₀,v₁] c=([d₀,d₁],e₁) := by
  rw [norm_cons_digit b v₀ c d₀ e₀ _ hd₀ h₀,
    norm_cons_digit b v₁ e₀ d₁ e₁ _ hd₁ h₁]
  rfl

theorem norm_three (b c v₀ v₁ v₂ d₀ d₁ d₂ e₀ e₁ e₂ : Nat)
    (hd₀ : d₀<b) (hd₁ : d₁<b) (hd₂ : d₂<b)
    (h₀ : v₀+c=d₀+b*e₀) (h₁ : v₁+e₀=d₁+b*e₁)
    (h₂ : v₂+e₁=d₂+b*e₂) : norm b [v₀,v₁,v₂] c=([d₀,d₁,d₂],e₂) := by
  rw [norm_cons_digit b v₀ c d₀ e₀ _ hd₀ h₀,
    norm_two b e₀ v₁ v₂ d₁ d₂ e₁ e₂ hd₁ hd₂ h₁ h₂]

theorem norm_four (b c v₀ v₁ v₂ v₃ d₀ d₁ d₂ d₃ e₀ e₁ e₂ e₃ : Nat)
    (hd₀ : d₀<b) (hd₁ : d₁<b) (hd₂ : d₂<b) (hd₃ : d₃<b)
    (h₀ : v₀+c=d₀+b*e₀) (h₁ : v₁+e₀=d₁+b*e₁)
    (h₂ : v₂+e₁=d₂+b*e₂) (h₃ : v₃+e₂=d₃+b*e₃) :
    norm b [v₀,v₁,v₂,v₃] c=([d₀,d₁,d₂,d₃],e₃) := by
  rw [norm_cons_digit b v₀ c d₀ e₀ _ hd₀ h₀,
    norm_three b e₀ v₁ v₂ v₃ d₁ d₂ d₃ e₁ e₂ e₃ hd₁ hd₂ hd₃ h₁ h₂ h₃]

theorem norm_neutral_band (b r e f g : Nat) (L C R DL DC DR : List Nat)
    (hb : 2≤b) (he : e≤1) (hf : f≤1)
    (hL : norm b L 0=(DL,e)) (hC : norm b C e=(DC,f))
    (hR : norm b R f=(DR,g)) :
    norm b (band L (b-1) C (b-1) R r) 0=
      (band DL ((b-1)*(1-e)) DC ((b-1)*(1-f)) DR r,g) := by
  unfold band
  rw [norm_append,hL]
  simp only
  rw [norm_append,norm_replicate_neutral b hb r e he]
  simp only
  rw [norm_append,hC]
  simp only
  rw [norm_append,norm_replicate_neutral b hb r f hf]
  simp only
  rw [hR]

end PaperRegularFamily
