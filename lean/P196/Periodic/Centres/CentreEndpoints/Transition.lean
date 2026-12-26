import P196.Periodic.Centres.CentreEndpoints.Graph

/-! Necessity from actual ordinary columns, including every overflow and width. -/
namespace PaperCentreEndpoints
open DecimalDigits ExactLengthResidues X07GuardBridge PaperSaturatedReturn Lychrel196

theorem word_middle_column (K : Nat) (s : State) (k i : Nat) (hi : K≤i) (hj : i<K+k) :
    columnSum (word K s k) (width K k) i=2*s.digit := by
  unfold columnSum reflected
  rw [word_middle K s k i hi hj,
    word_middle K s k (width K k-1-i) (by unfold width; omega) (by unfold width; omega)]
  omega

theorem actual_middle_carry (K : Nat) (s : State) (k i : Nat) (hs : Valid K s)
    (hi : K≤i) (hj : i<K+k) :
    carry (columnSum (word K s k) (width K k)) (i+1)=middleCarry s.digit := by
  have hc:=carry_bounded _ _ (columnSum_bounded _ _ (word_bounded K s k hs)) i
    (by unfold width; omega)
  rw [carry,word_middle_column K s k i hi hj]
  exact central_reset s.digit _ hs.2.2.1 hc

theorem actual_transition_necessary (K : Nat) (s t : State) (k j : Nat)
    (hK : 1≤K) (hk : 2≤k) (hs : Valid K s) (ht : Valid K t)
    (he : step (number K s k)=number K t j) :
    Enabled K s ∧ t=next K s ∧ j=k+gain K s := by
  have hsrc:=word_canonical K s k hK hs
  have hout : Canonical (step (number K s k)) (word K t j) (width K j) := by
    rw [he]
    exact word_canonical K t j hK ht
  obtain ⟨hw,hdig⟩:=successor_digits _ _ _ _ _ hsrc hout
  have hcb:=carry_bounded _ _ (columnSum_bounded _ _ hsrc.2.1) (width K k) (by omega)
  have hj : k≤j ∧ j≤k+1 := by
    change K+j+K=K+k+K+carry (columnSum (word K s k) (width K k)) (width K k) at hw
    omega
  have hck:=carry_bounded _ _ (columnSum_bounded _ _ hsrc.2.1) K (by unfold width; omega)
  have hc1:=actual_middle_carry K s k K hs (by omega) (by omega)
  have hd1:=hdig (K+1) (by unfold width; omega)
  rw [word_middle K t j (K+1) (by omega) (by omega)] at hd1
  unfold output at hd1
  rw [word_middle_column K s k (K+1) (by omega) (by omega),hc1,
    central_steady s.digit hs.2.2.1] at hd1
  have hd0:=hdig K (by unfold width; omega)
  rw [word_middle K t j K (by omega) (by omega),hd1] at hd0
  unfold output at hd0
  rw [word_middle_column K s k K (by omega) (by omega)] at hd0
  have hc0:=(central_first_iff s.digit _ hs.2.2.1 hck).mp hd0.symm
  have hledger:=low_block_ledger _ _ _ _ _ K hsrc hout (by unfold width; omega)
  rw [word_low_value K s k hs,word_reflected_low_value K s k,
    word_low_value K t j ht,hc0] at hledger
  change lowerSum K s=t.low+middleCarry s.digit*10^K at hledger
  have hband : middleCarry s.digit*10^K≤lowerSum K s ∧
      lowerSum K s<(middleCarry s.digit+1)*10^K := by
    have hb:=ht.2.2.2
    rw [Nat.add_mul,Nat.one_mul]
    omega
  have hlow : t.low=(next K s).low := by
    change t.low=lowerSum K s-middleCarry s.digit*10^K
    omega
  have hv:=normalized_value K s k hK hs ((low_band_iff K s).mp hband)
  rw [he] at hv
  unfold number at hv
  rw [hlow,hd1] at hv
  have hc := Nat.add_left_cancel hv
  have hc' := Nat.mul_left_cancel (Nat.pow_pos (by decide : 0<10) : 0<10^K) hc
  by_cases hj0 : j=k
  · subst j
    have hu : upperSum K s=t.high := by
      have hh:=Nat.add_left_cancel hc'
      exact (Nat.mul_left_cancel (Nat.pow_pos (by decide : 0<10) : 0<10^k) hh).symm
    have ho : upperSum K s<10^K := by rw [hu]; exact ht.2.1
    refine ⟨⟨hband.1,hband.2,Or.inl ho⟩,?_,?_⟩
    · cases t with
      | mk a d b =>
        dsimp [next]
        rw [if_pos ho]
        dsimp at hu hd1 hlow
        exact congrArg (fun x : Nat×Nat×Nat=>State.mk x.1 x.2.1 x.2.2)
          (show (a,d,b)=(upperSum K s,digitNext s.digit,lowerSum K s-middleCarry s.digit*10^K) by
            rw [←hu,hd1,hlow]; rfl)
    · simp [gain,ho]
  · have hj1 : j=k+1 := by omega
    subst j
    have hrun : runValue (digitNext s.digit) (k+1)=
        runValue (digitNext s.digit) k+digitNext s.digit*10^k := rfl
    rw [hrun,Nat.pow_succ] at hc'
    have hu : upperSum K s=digitNext s.digit+10*t.high := by
      have hm : digitNext s.digit*10^k+(10^k*10)*t.high=
          10^k*(digitNext s.digit+10*t.high) := by
        rw [Nat.mul_add]
        ac_rfl
      rw [Nat.add_assoc,hm] at hc'
      have hh:=Nat.add_left_cancel hc'
      exact (Nat.mul_left_cancel (Nat.pow_pos (by decide : 0<10) : 0<10^k) hh).symm
    have hg:=(digit_bounds s.digit hs.2.2.1).2
    have hp:=width_power K hK
    have ha:=ht.1
    have ho : ¬upperSum K s<10^K := by omega
    have hur : upperSum K s%10=digitNext s.digit := by omega
    have hud : upperSum K s/10=t.high := by omega
    refine ⟨⟨hband.1,hband.2,Or.inr hur⟩,?_,?_⟩
    · cases t with
      | mk a d b =>
        dsimp [next]
        rw [if_neg ho]
        dsimp at hud hd1 hlow
        exact congrArg (fun x : Nat×Nat×Nat=>State.mk x.1 x.2.1 x.2.2)
          (show (a,d,b)=(upperSum K s/10,digitNext s.digit,lowerSum K s-middleCarry s.digit*10^K) by
            rw [hud,hd1,hlow]; rfl)
    · simp [gain,ho]

/-- Complete ordinary transition iff, for arbitrary end width and all k>=2. -/
theorem actual_transition_iff (K : Nat) (s t : State) (k j : Nat)
    (hK : 1≤K) (hk : 2≤k) (hs : Valid K s) (ht : Valid K t) :
    step (number K s k)=number K t j ↔
      Enabled K s ∧ t=next K s ∧ j=k+gain K s := by
  constructor
  · exact actual_transition_necessary K s t k j hK hk hs ht
  · rintro ⟨he,rfl,rfl⟩
    exact enabled_step K s k hK hs he

theorem uniform_successor_iff (K : Nat) (s : State) (k : Nat)
    (hK : 1≤K) (hk : 2≤k) (hs : Valid K s) :
    (∃t j,Valid K t ∧ 2≤j ∧ step (number K s k)=number K t j) ↔ Enabled K s := by
  constructor
  · rintro ⟨t,j,ht,hj,he⟩
    exact (actual_transition_necessary K s t k j hK hk hs ht he).1
  · intro he
    exact ⟨next K s,k+gain K s,next_valid K s hK hs he,by omega,enabled_step K s k hK hs he⟩

end PaperCentreEndpoints
