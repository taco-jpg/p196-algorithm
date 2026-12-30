import P196.ThreeLapSeamCycles.ClosingRootPrefixes.Prefix8_5_6.SixEdges.Core

namespace N228ClosingPrefix86
open N152CarrySeparation NeutralRunInverse NeutralEvenBarrier TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N228ClosingPrefix N76LiteralBridge MovingWall N76CycleLift
open N228ClosingPrefix856FourEdges N228ClosingPrefix856SixEdges
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem phase72_head10_inverse (a g : Nat)
    (ha : a≤18) (hg : g≤1)
    (h : (a+1)%10+(8+(a+g)/10)=10) : a=1 ∨ a=10 := by
  have hg_cases : g=0 ∨ g=1 := by omega
  rcases hg_cases with rfl | rfl
  · simp only [Nat.add_zero] at h
    have hq_cases : (a+1)/10=0 ∨ (a+1)/10=1 := by omega
    have hr_cases : a/10=0 ∨ a/10=1 := by omega
    have hdec := Nat.mod_add_div (a+1) 10
    rcases hq_cases with hq | hq
    · rcases hr_cases with hr | hr
      · rw [hr] at h
        rw [hq] at hdec
        exact Or.inl (by omega)
      · rw [hr] at h
        rw [hq] at hdec
        have ha0 : a=0 := by omega
        subst a
        simp at hr
    · rcases hr_cases with hr | hr
      · rw [hr] at h
        rw [hq] at hdec
        have ha11 : a=11 := by omega
        subst a
        simp at hr
      · rw [hr] at h
        rw [hq] at hdec
        exact Or.inr (by omega)
  · omega

private theorem phase72_three_formula (a b c k : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hk : k≤1) :
    prefixFrame closing72 [a,b,c] k =
      [(a+1)%10+(8+(a+(b+(c+k)/10)/10)/10),
       (b+(a+1)/10)%10+(a+(b+(c+k)/10)/10)%10,
       (c+(b+(a+1)/10)/10)%10+(b+(c+k)/10)%10] := by
  have he : (c+k)/10≤1 := by omega
  have hg : (b+(c+k)/10)/10≤1 := by omega
  have hh : (a+(b+(c+k)/10)/10)/10=0 ∨
      (a+(b+(c+k)/10)/10)/10=1 := by omega
  rcases hh with hh|hh <;>
    simp [prefixFrame,closing72,digits,exitCarry,hh]

private theorem lowthird_formula71_two (a b k : Nat) :
    prefixFrame closing71 [a,b] k =
      [a%10+(a+(b+k)/10)%10,
       (b+a/10)%10+(b+k)%10] := by
  simp [prefixFrame,closing71,digits,exitCarry]

private theorem lowthird_second_inverse (b e : Nat)
    (hb : b≤18) (he : e≤1)
    (h : (b+1)%10+(b+e)/10=1) :
    b=0 ∨ (b=9 ∧ e=1) := by
  have hq_cases : (b+1)/10=0 ∨ (b+1)/10=1 := by omega
  have hg_cases : (b+e)/10=0 ∨ (b+e)/10=1 := by omega
  have hd := Nat.mod_add_div (b+1) 10
  rcases hq_cases with hq | hq
  · rcases hg_cases with hg | hg
    · rw [hq] at hd
      rw [hg] at h
      exact Or.inl (by omega)
    · rw [hq] at hd
      rw [hg] at h
      omega
  · rcases hg_cases with hg | hg
    · rw [hq] at hd
      rw [hg] at h
      have hb10 : b=10 := by omega
      subst b
      omega
    · rw [hq] at hd
      rw [hg] at h
      have hb9 : b=9 := by omega
      subst b
      exact Or.inr ⟨rfl,by omega⟩

private theorem lowthird_zero_inverse (c k : Nat)
    (hc : c≤18) (hk : k≤1)
    (h : c%10+((c+k)/10)%10=0) : c=0 := by
  have he : (c+k)/10<10 := by omega
  rw [Nat.mod_eq_of_lt he] at h
  have he0 : (c+k)/10=0 := by omega
  have hc10 : c<10 := by omega
  rw [Nat.mod_eq_of_lt hc10] at h
  omega

private theorem phase72_1010_inverse (a b c k : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hk : k≤1)
    (h0 : (a+1)%10+(8+(a+(b+(c+k)/10)/10)/10)=10)
    (h1 : (b+(a+1)/10)%10+(a+(b+(c+k)/10)/10)%10=1)
    (h2 : (c+(b+(a+1)/10)/10)%10+(b+(c+k)/10)%10=0) :
    (a=1 ∧ b=0 ∧ c=0) ∨
    (a=10 ∧ b=0 ∧ c=0) ∨
    (a=10 ∧ b=9 ∧ c=9 ∧ k=1) := by
  have he : (c+k)/10≤1 := by omega
  have hg : (b+(c+k)/10)/10≤1 := by omega
  have hg_cases : (b+(c+k)/10)/10=0 ∨
      (b+(c+k)/10)/10=1 := by omega
  have ha_cases : a=1 ∨ a=10 := phase72_head10_inverse a _ ha hg h0
  rcases ha_cases with ha1 | ha10
  · subst a
    have hg0 : (b+(c+k)/10)/10=0 := by
      rcases hg_cases with hz | ho
      · exact hz
      · rw [ho] at h1
        simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] at h1
        omega
    have hb10 : b<10 := by omega
    rw [hg0] at h1
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero,
      Nat.mod_eq_of_lt hb10] at h1
    have hb0 : b=0 := by omega
    subst b
    have hz : c%10+((c+k)/10)%10=0 := by
      simpa only [Nat.reduceAdd,Nat.reduceDiv,Nat.add_zero,Nat.zero_add] using h2
    have hc0 := lowthird_zero_inverse c k hc hk hz
    exact Or.inl ⟨rfl,rfl,hc0⟩
  · subst a
    have hbcase : b=0 ∨ (b=9 ∧ (c+k)/10=1) := by
      apply lowthird_second_inverse b _ hb he
      rcases hg_cases with hz | ho
      · rw [hz] at h1 ⊢
        simpa only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using h1
      · rw [ho] at h1 ⊢
        simpa only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using h1
    rcases hbcase with hb0 | ⟨hb9,he1⟩
    · subst b
      have hz : c%10+((c+k)/10)%10=0 := by
        simpa only [Nat.reduceAdd,Nat.reduceDiv,Nat.add_zero,Nat.zero_add] using h2
      have hc0 := lowthird_zero_inverse c k hc hk hz
      exact Or.inr (Or.inl ⟨rfl,rfl,hc0⟩)
    · subst b
      rw [he1] at h2
      simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] at h2
      have hd := Nat.mod_add_div (c+1) 10
      have hq_cases : (c+1)/10=0 ∨ (c+1)/10=1 := by omega
      have hc9 : c=9 := by
        rcases hq_cases with hq | hq
        · rw [hq] at hd
          omega
        · rw [hq] at hd
          omega
      subst c
      have hk1 : k=1 := by omega
      exact Or.inr (Or.inr ⟨rfl,rfl,rfl,hk1⟩)

/-- The full phase72 edge retains the actual source suffix in all three
possibilities. No independently chosen carry or width premise is used. -/
theorem phase72_prefix1010_source (P T : List Nat)
    (h : Accept closing72 P (10::1::0::T)) :
    ∃ A, P=1::0::0::A ∨ P=10::0::0::A ∨
      (P=10::9::9::A ∧ exitCarry A.reverse 1=1) := by
  have hs : ∃ a b c A, P=a::b::c::A := by
    have hn := accepted_length closing72 P (10::1::0::T) (by decide) h
    cases P with
    | nil => simp at hn
    | cons a P =>
      cases P with
      | nil => simp at hn
      | cons b P =>
        cases P with
        | nil => simp at hn
        | cons c A => exact ⟨a,b,c,A,rfl⟩
  obtain ⟨a,b,c,A,rfl⟩ := hs
  have ha := h.1 a (by simp)
  have hb := h.1 b (by simp)
  have hc := h.1 c (by simp)
  have hk : exitCarry A.reverse 1≤1 := exit_bound A.reverse 1 (by decide)
    (fun z hz => h.1 z (by simp [List.mem_reverse.mp hz]))
  have hp := take_window_prefix closing72 [a,b,c] A
  have hw := h.2.2.1
  change frameWindow closing72 ([a,b,c]++A) =
    []++(10::1::0::T)++[5] at hw
  rw [hw] at hp
  have hp' : prefixFrame closing72 [a,b,c] (exitCarry A.reverse 1)=[10,1,0] := by
    simpa [closing72] using hp.symm
  rw [phase72_three_formula a b c _ ha hb hc hk] at hp'
  simp only [List.cons.injEq] at hp'
  have hi := phase72_1010_inverse a b c _ ha hb hc hk
    hp'.1 hp'.2.1 hp'.2.2.1
  rcases hi with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,hk1⟩
  · exact ⟨A,Or.inl rfl⟩
  · exact ⟨A,Or.inr (Or.inl rfl)⟩
  · exact ⟨A,Or.inr (Or.inr ⟨rfl,hk1⟩)⟩

private theorem phase71_head10_inverse (a e : Nat)
    (ha : a≤18) (he : e≤1)
    (hg : (a+e)/10=1)
    (h : a%10+(a+e)%10=10) : a=15 ∧ e=0 := by
  have hd := Nat.mod_add_div a 10
  have he_cases : e=0 ∨ e=1 := by omega
  rcases he_cases with rfl | rfl
  · simp only [Nat.add_zero] at hg h
    rw [hg] at hd
    exact ⟨by omega,rfl⟩
  · have hd1 := Nat.mod_add_div (a+1) 10
    rw [hg] at hd1
    have hr_cases : a/10=0 ∨ a/10=1 := by omega
    rcases hr_cases with hr | hr
    · rw [hr] at hd
      omega
    · rw [hr] at hd
      omega

private theorem phase71_ten_zero_impossible (a b k : Nat)
    (ha : a≤18) (hb : b≤18) (hk : k≤1)
    (hg : (a+(b+k)/10)/10=1)
    (h0 : a%10+(a+(b+k)/10)%10=10)
    (h1 : (b+a/10)%10+(b+k)%10=0) : False := by
  have he : (b+k)/10≤1 := by omega
  obtain ⟨ha15,he0⟩ := phase71_head10_inverse a _ ha he hg h0
  subst a
  have hbkl : b+k<10 := by omega
  rw [Nat.mod_eq_of_lt hbkl] at h1
  simp only [Nat.reduceDiv] at h1
  have hb0 : b=0 := by omega
  subst b
  simp at h1

/-- The actual phase71 high-exit guard rules out this complete target
prefix, for every finite suffix, including an empty suffix. -/
theorem phase71_no_prefix100 (P T : List Nat)
    (h : Accept closing71 P (10::0::T)) : False := by
  have hs : ∃ a b A, P=a::b::A := by
    have hn := accepted_length closing71 P (10::0::T) (by decide) h
    cases P with
    | nil => simp at hn
    | cons a P =>
      cases P with
      | nil => simp at hn
      | cons b A => exact ⟨a,b,A,rfl⟩
  obtain ⟨a,b,A,rfl⟩ := hs
  have ha := h.1 a (by simp)
  have hb := h.1 b (by simp)
  have hk : exitCarry A.reverse 0≤1 := exit_bound A.reverse 0 (by decide)
    (fun z hz => h.1 z (by simp [List.mem_reverse.mp hz]))
  have hfull := exit_bound (a::b::A).reverse 0 (by decide)
    (fun z hz => h.1 z (List.mem_reverse.mp hz))
  have hne : exitCarry (a::b::A).reverse 0≠0 := by
    intro hz
    have hg := h.2.1
    change (if exitCarry (a::b::A).reverse 0=0 then false else true)=true at hg
    rw [hz] at hg
    simp at hg
  have hg : exitCarry (a::b::A).reverse 0=1 := by omega
  rw [high_cons,high_cons] at hg
  have hp := take_window_prefix closing71 [a,b] A
  have hw := h.2.2.1
  change frameWindow closing71 ([a,b]++A)=[]++(10::0::T)++[10] at hw
  rw [hw] at hp
  have hp' : prefixFrame closing71 [a,b] (exitCarry A.reverse 0)=[10,0] := by
    simpa [closing71] using hp.symm
  rw [lowthird_formula71_two] at hp'
  simp only [List.cons.injEq] at hp'
  exact phase71_ten_zero_impossible a b _ ha hb hk hg hp'.1 hp'.2.1

/-- The predecessor words in the two actual edges are identical. This
removes one phase72 alternative without choosing another source word. -/
theorem literal_71_72_prefix1010_source (R P T : List Nat)
    (h71 : Accept closing71 R P)
    (h72 : Accept closing72 P (10::1::0::T)) :
    ∃ A, P=1::0::0::A ∨
      (P=10::9::9::A ∧ exitCarry A.reverse 1=1) := by
  obtain ⟨A,hp⟩ := phase72_prefix1010_source P T h72
  rcases hp with hp | hp | ⟨hp,hk⟩
  · exact ⟨A,Or.inl hp⟩
  · subst P
    exact False.elim (phase71_no_prefix100 R (0::A) h71)
  · exact ⟨A,Or.inr ⟨hp,hk⟩⟩

/-- The original modulo228 closure supplies the same two edges for each
independent lap. This is a conditional predecessor constraint only. -/
theorem first228_phase225_prefix1010_source
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T : List Nat)
    (ht : Q ((76*k.val+225)%228)=10::1::0::T) :
    ∃ A, Q ((76*k.val+224)%228)=1::0::0::A ∨
      (Q ((76*k.val+224)%228)=10::9::9::A ∧ exitCarry A.reverse 1=1) := by
  let s := (76*k.val+223)%228
  have hk := k.isLt
  have hs : s<228 := by dsimp [s]; omega
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hs2 : s+2<228 := by dsimp [s]; omega
  have hm0 : s%76=71 := by dsimp [s]; omega
  have hm1 : (s+1)%76=72 := by dsimp [s]; omega
  have hr1 : s+1=(76*k.val+224)%228 := by dsimp [s]; omega
  have hr2 : s+2=(76*k.val+225)%228 := by dsimp [s]; omega
  have hl := (literal_first228_iff_original Q).mpr h
  have he0 := hl s hs
  have he1 := hl (s+1) hs1
  have h71 : Accept closing71 (Q s) (Q (s+1)) := by
    simpa only [hm0,table71,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1] using he0
  have h72 : Accept closing72 (Q (s+1)) (10::1::0::T) := by
    have hadd : s+1+1=s+2 := by omega
    have he : Accept closing72 (Q (s+1)) (Q (s+2)) := by
      simpa only [hm1,table72,hadd,Nat.mod_eq_of_lt hs1,
        Nat.mod_eq_of_lt hs2] using he1
    simpa only [hr2,ht] using he
  have hout := literal_71_72_prefix1010_source (Q s) (Q (s+1)) T h71 h72
  simpa only [hr1] using hout

#print axioms phase72_prefix1010_source
#print axioms phase71_no_prefix100
#print axioms literal_71_72_prefix1010_source
#print axioms first228_phase225_prefix1010_source
end N228ClosingPrefix86
