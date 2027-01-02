import P196.OriginalMotifScalarTenCalendar

/-! SOURCE_ONLY_UNCOMPILED. Mixed-radix decoding of the existing
physical ten-clock port, not a new state representation.
The proof is independent of the cap width and the graph certificates. -/
namespace P196.OriginalMotifScalarTenPortDecode
open P196.OriginalMotifScalarTenGraph
open P196.OriginalMotifScalarTenCalendar
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000

theorem graphSlots_eq (m n : Nat) : graphSlots m n=slots m n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change graphSlots m n+bit10 m n=slots m n+bit10 m n
    rw [ih]

theorem graphBase_eq (m : Nat) : graphBase m=10^(slots m 10) := by
  change 10^(graphSlots m 10)=10^(slots m 10)
  rw [graphSlots_eq]

private theorem graphMask_eq (f : Nat → Nat) : graphMask f 10=mask10 f := by
  simp [graphMask,mask10] <;> omega

private theorem graphDelay_eq (m : Nat) (f : Nat → Nat) (n : Nat) :
    graphDelay m f n=delayCode m f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [graphDelay,delayCode,ih,graphSlots_eq,bit10]

theorem graphPort_eq (m : Nat) (l h d : Nat → Nat) :
    graphPort m l h d=port10 m l h d := by
  simp only [graphPort,port10,graphMask_eq,graphBase_eq,graphDelay_eq]

private theorem slot_bit_bound (m t : Nat) : bit10 m t≤1 := by
  unfold bit10
  omega

private theorem slot_mono (m : Nat) :
    ∀ n t, t≤n → slots m t≤slots m n := by
  intro n
  induction n with
  | zero =>
    intro t ht
    have he : t=0 := by omega
    rw [he]
  | succ n ih =>
    intro t ht
    by_cases he : t=n+1
    · rw [he]
    · have hb := ih t (by omega)
      change slots m t≤slots m n+bit10 m n
      omega

/-- A delay word at any prefix is strictly smaller than its exact
mixed-radix base, including calendars with zero growths. -/
theorem delayCode_bound (m : Nat) (f : Nat → Nat) (n : Nat)
    (h : ∀ t, t<n → f t<10) :
    delayCode m f n<10^(slots m n) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hp := ih (fun t ht => h t (by omega))
    have hf : f n≤9 := by have := h n (by omega); omega
    have hb := slot_bit_bound m n
    by_cases hg : bit10 m n=1
    · simp only [delayCode,slots,hg,if_pos,Nat.pow_add_one]
      have hmul := Nat.mul_le_mul_right (10^(slots m n)) hf
      omega
    · have hg0 : bit10 m n=0 := by omega
      simpa only [delayCode,slots,hg0,Nat.zero_ne_one,if_false,Nat.add_zero]
        using hp

/-- Later growth slots do not alter any earlier stored digit. -/
theorem delayCode_digit (m : Nat) (f : Nat → Nat) (n t : Nat)
    (h : ∀ j, j<n → f j<10)
    (ht : t<n) (hg : bit10 m t=1) :
    delayCode m f n/10^(slots m t)%10=f t := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hprev : ∀ j, j<n → f j<10 := fun j hj => h j (by omega)
    have hB : 0<10^(slots m t) := Nat.pow_pos (by decide)
    by_cases he : t=n
    · subst t
      have hsmall := delayCode_bound m f n hprev
      have hf := h n (by omega)
      simp only [delayCode,hg,if_pos]
      rw [Nat.add_mul_div_right _ _ hB,Nat.div_eq_of_lt hsmall,
        Nat.zero_add,Nat.mod_eq_of_lt hf]
    · have ht' : t<n := by omega
      have hold := ih hprev ht'
      by_cases hg' : bit10 m n=1
      · have hs := slot_mono m n (t+1) (by omega)
        change slots m t+bit10 m t≤slots m n at hs
        rw [hg] at hs
        have hex : slots m n=slots m t+1+(slots m n-(slots m t+1)) := by omega
        have hpow : 10^(slots m n)=
            10^(slots m t)*10*10^(slots m n-(slots m t+1)) := by
          calc
            10^(slots m n) =
              10^(slots m t+1+(slots m n-(slots m t+1))) :=
                congrArg (fun k : Nat => 10^k) hex
            _ = _ := by rw [Nat.pow_add,Nat.pow_add_one]
        have hterm : f n*10^(slots m n)=
            10^(slots m t)*(10*(f n*10^(slots m n-(slots m t+1)))) := by
          rw [hpow]
          ac_rfl
        simp only [delayCode,hg',if_pos]
        rw [hterm,Nat.add_mul_div_left _ _ hB,Nat.add_mul_mod_self_left]
        exact hold
      · simpa only [delayCode,hg',if_false,Nat.add_zero] using hold

private theorem mask10_bound_again (f : Nat → Nat)
    (h : ∀ t, t<10 → f t≤1) : mask10 f<1024 := by
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  have h4 := h 4 (by decide)
  have h5 := h 5 (by decide)
  have h6 := h 6 (by decide)
  have h7 := h 7 (by decide)
  have h8 := h 8 (by decide)
  have h9 := h 9 (by decide)
  unfold mask10
  omega

/-- The physical port decodes to precisely its two binary carry
streams and its stored digits at every growth phase. -/
theorem port10_decode (m : Nat) (l h d : Nat → Nat)
    (hl : ∀ t, t<10 → l t≤1)
    (hh : ∀ t, t<10 → h t≤1)
    (hd : ∀ t, t<10 → d t<10) :
    let s := port10 m l h d
    (∀ t, t<10 →
      (s/graphBase m/1024)/2^t%2=l t ∧
      (s/graphBase m%1024)/2^t%2=h t) ∧
    (∀ t, t<10 → bit10 m t=1 →
      (s%graphBase m)/10^(graphSlots m t)%10=d t) := by
  let B := 10^(slots m 10)
  let M := mask10 l*1024+mask10 h
  let D := delayCode m d 10
  let s := port10 m l h d
  have hs : s=M*B+D := rfl
  have hD : D<B := delayCode_bound m d 10 hd
  have hB : 0<B := Nat.pow_pos (by decide)
  have hq : s/B=M := by
    rw [hs,Nat.mul_comm M B,Nat.mul_add_div hB,
      Nat.div_eq_of_lt hD,Nat.add_zero]
  have hr : s%B=D := by
    rw [hs,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt hD]
  have hmh := mask10_bound_again h hh
  have hml : M/1024=mask10 l := by dsimp [M]; omega
  have hmr : M%1024=mask10 h := by dsimp [M]; omega
  change (∀ t, t<10 →
      (s/graphBase m/1024)/2^t%2=l t ∧
      (s/graphBase m%1024)/2^t%2=h t) ∧
    (∀ t, t<10 → bit10 m t=1 →
      (s%graphBase m)/10^(graphSlots m t)%10=d t)
  constructor
  · intro t ht
    rw [graphBase_eq,show 10^(slots m 10)=B from rfl,hq,hml,hmr]
    exact ⟨bit10_mask10 l hl t ht,bit10_mask10 h hh t ht⟩
  · intro t ht hg
    rw [graphBase_eq,show 10^(slots m 10)=B from rfl,hr,graphSlots_eq]
    exact delayCode_digit m d 10 t hd ht hg

/-- Only the digits stored at growth phases affect a delay word. -/
theorem delayCode_growth_congr (m : Nat) (a b : Nat → Nat) (n : Nat)
    (h : ∀ t, t<n → bit10 m t=1 → a t=b t) :
    delayCode m a n=delayCode m b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [delayCode,ih (fun t ht => h t (by omega))]
    by_cases hg : bit10 m n=1
    · simp only [hg,if_pos,h n (by omega) hg]
    · simp only [hg,if_false]

#print axioms graphSlots_eq
#print axioms graphBase_eq
#print axioms graphPort_eq
#print axioms delayCode_bound
#print axioms delayCode_digit
#print axioms port10_decode
#print axioms delayCode_growth_congr
end P196.OriginalMotifScalarTenPortDecode
