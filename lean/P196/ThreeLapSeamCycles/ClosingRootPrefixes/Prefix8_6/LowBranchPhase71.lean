import P196.ThreeLapSeamCycles.ClosingRootPrefixes.Prefix8_6.Phase72LowThird

namespace N228ClosingPrefix86
open N152CarrySeparation NeutralRunInverse NeutralEvenBarrier TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N228ClosingPrefix N76LiteralBridge MovingWall N76CycleLift
open N228ClosingPrefix856FourEdges N228ClosingPrefix856SixEdges
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem lowbranch_source_two
    (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame)
    (P T : List Nat) (x y : Nat) (gf : Geometry f)
    (h : Accept f P (x::y::T)) : ∃ a b A, P=a::b::A := by
  have hn := accepted_length f P (x::y::T) gf h
  cases P with
  | nil => simp at hn
  | cons a P =>
    cases P with
    | nil => simp at hn
    | cons b A => exact ⟨a,b,A,rfl⟩

private theorem lowbranch_prefix_two
    (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame)
    (a b x y : Nat) (A T : List Nat) (hf : f.targetLeft=[])
    (h : Accept f (a::b::A) (x::y::T)) :
    prefixFrame f [a,b] (exitCarry A.reverse f.highIn)=[x,y] := by
  have hp := take_window_prefix f [a,b] A
  have hw := h.2.2.1
  change frameWindow f ([a,b]++A)=f.targetLeft++(x::y::T)++f.targetRight at hw
  rw [hw] at hp
  simpa [hf] using hp.symm

private theorem lowbranch_formula70_two (a b k : Nat)
    (ha : a≤18) (hb : b≤18) (hk : k≤1) :
    prefixFrame closing70 [a,b] k =
      [(a+1)%10+(5+(a+(b+k)/10)/10),
       (b+(a+1)/10)%10+(a+(b+k)/10)%10] := by
  have hbq : (b+k)/10≤1 := by omega
  have haq : (a+(b+k)/10)/10=0 ∨ (a+(b+k)/10)/10=1 := by omega
  rcases haq with haq|haq <;>
    simp [prefixFrame,closing70,digits,exitCarry,haq]

private theorem lowbranch_head71_ten (a e : Nat)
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

private theorem lowbranch_source_three
    (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame)
    (P T : List Nat) (x y z : Nat) (gf : Geometry f)
    (h : Accept f P (x::y::z::T)) : ∃ a b c A, P=a::b::c::A := by
  have hn := accepted_length f P (x::y::z::T) gf h
  cases P with
  | nil => simp at hn
  | cons a P =>
    cases P with
    | nil => simp at hn
    | cons b P =>
      cases P with
      | nil => simp at hn
      | cons c A => exact ⟨a,b,c,A,rfl⟩

private theorem lowbranch_prefix_three
    (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame)
    (a b c x y z : Nat) (A T : List Nat) (hf : f.targetLeft=[])
    (h : Accept f (a::b::c::A) (x::y::z::T)) :
    prefixFrame f [a,b,c] (exitCarry A.reverse f.highIn)=[x,y,z] := by
  have hp := take_window_prefix f [a,b,c] A
  have hw := h.2.2.1
  change frameWindow f ([a,b,c]++A)=f.targetLeft++(x::y::z::T)++f.targetRight at hw
  rw [hw] at hp
  simpa [hf] using hp.symm

private theorem lowbranch_formula71_three (a b c k : Nat) :
    prefixFrame closing71 [a,b,c] k =
      [a%10+(a+(b+(c+k)/10)/10)%10,
       (b+a/10)%10+(b+(c+k)/10)%10,
       (c+(b+a/10)/10)%10+(c+k)%10] := by
  simp [prefixFrame,closing71,digits,exitCarry]

private theorem lowbranch_high71 (a b c : Nat) (A T : List Nat)
    (h : Accept closing71 (a::b::c::A) T) :
    (a+(b+(c+exitCarry A.reverse 0)/10)/10)/10=1 := by
  have hb := exit_bound (a::b::c::A).reverse 0 (by decide)
    (fun z hz => h.1 z (List.mem_reverse.mp hz))
  have hn : exitCarry (a::b::c::A).reverse 0≠0 := by
    intro hz
    have hg := h.2.1
    change (if exitCarry (a::b::c::A).reverse 0=0 then false else true)=true at hg
    rw [hz] at hg
    simp at hg
  have hg : exitCarry (a::b::c::A).reverse 0=1 := by omega
  rw [high_cons,high_cons,high_cons] at hg
  exact hg

private theorem lowbranch_head71_one (a e : Nat)
    (ha : a≤18) (he : e≤1)
    (hg : (a+e)/10=1) (h : a%10+(a+e)%10=1) : a=10 ∧ e=1 := by
  have he_cases : e=0 ∨ e=1 := by omega
  rcases he_cases with he0 | he1
  · rw [he0] at hg h
    simp only [Nat.add_zero] at hg h
    omega
  · rw [he1] at hg h
    have hq_cases : a/10=0 ∨ a/10=1 := by omega
    have hd := Nat.mod_add_div a 10
    have hd1 := Nat.mod_add_div (a+1) 10
    rw [hg] at hd1
    rcases hq_cases with hq0 | hq1
    · rw [hq0] at hd
      omega
    · rw [hq1] at hd
      exact ⟨by omega,he1⟩

private theorem lowbranch_zero_high (c k : Nat)
    (hc : c≤18) (hk : k≤1) (hq : (c+k)/10=1)
    (h : (c+1)%10+(c+k)%10=0) : c=9 ∧ k=1 := by
  have hz1 : (c+1)%10=0 := by omega
  have hz2 : (c+k)%10=0 := by omega
  have hd1 := Nat.mod_add_div (c+1) 10
  have hd2 := Nat.mod_add_div (c+k) 10
  rw [hz2,hq] at hd2
  have hr_cases : (c+1)/10=0 ∨ (c+1)/10=1 := by omega
  rcases hr_cases with hr0 | hr1
  · rw [hz1,hr0] at hd1
    omega
  · rw [hz1,hr1] at hd1
    exact ⟨by omega,by omega⟩

private theorem lowbranch_nine_low (c k : Nat)
    (hc : c≤18) (hk : k≤1) (hq : (c+k)/10=0)
    (h : (c+1)%10+(c+k)%10=9) : (c=4 ∨ c=9) ∧ k=0 := by
  have hlt : c+k<10 := by omega
  rw [Nat.mod_eq_of_lt hlt] at h
  have hc_cases : c=9 ∨ c<9 := by omega
  rcases hc_cases with hc9 | hsmall
  · subst c
    simp only [Nat.reduceAdd,Nat.reduceMod] at h
    exact ⟨Or.inr rfl,by omega⟩
  · have hsmall1 : c+1<10 := by omega
    rw [Nat.mod_eq_of_lt hsmall1] at h
    have hk_cases : k=0 ∨ k=1 := by omega
    rcases hk_cases with hk0 | hk1
    · rw [hk0] at h
      exact ⟨Or.inl (by omega),hk0⟩
    · rw [hk1] at h
      omega

private theorem lowbranch_phase70_no154 (P T : List Nat)
    (h : Accept closing70 P (15::4::T)) : False := by
  obtain ⟨a,b,A,rfl⟩ := lowbranch_source_two closing70 P T 15 4 (by decide) h
  have ha := h.1 a (by simp)
  have hb := h.1 b (by simp)
  have hk : exitCarry A.reverse 0≤1 := exit_bound A.reverse 0 (by decide)
    (fun z hz => h.1 z (by simp [List.mem_reverse.mp hz]))
  have hp := lowbranch_prefix_two closing70 a b 15 4 A T rfl h
  change prefixFrame closing70 [a,b] (exitCarry A.reverse 0)=[15,4] at hp
  rw [lowbranch_formula70_two a b _ ha hb hk] at hp
  simp only [List.cons.injEq] at hp
  have h0 := hp.1
  have h1 := hp.2.1
  have ht : (b+exitCarry A.reverse 0)/10≤1 := by omega
  have hq : (a+1)/10=0 ∨ (a+1)/10=1 := by omega
  have hg : (a+(b+exitCarry A.reverse 0)/10)/10=0 ∨
      (a+(b+exitCarry A.reverse 0)/10)/10=1 := by omega
  have hd := Nat.mod_add_div (a+1) 10
  have ha18 : a=18 := by
    rcases hq with hq | hq
    all_goals rcases hg with hg | hg
    all_goals rw [hq] at hd
    all_goals rw [hg] at h0
    all_goals omega
  subst a
  have hrem : 8≤(18+(b+exitCarry A.reverse 0)/10)%10 := by omega
  omega

/-- The actual phase71 high guard fixes all three source cells and the
reverse-input0 carry of the same finite source remainder. -/
theorem phase71_prefix100_source (R T : List Nat)
    (h : Accept closing71 R (1::0::0::T)) :
    ∃ A, R=10::9::9::A ∧ exitCarry A.reverse 0=1 := by
  obtain ⟨a,b,c,A,rfl⟩ := lowbranch_source_three closing71 R T 1 0 0 (by decide) h
  have ha := h.1 a (by simp)
  have hb := h.1 b (by simp)
  have hc := h.1 c (by simp)
  let k := exitCarry A.reverse 0
  have hk : k≤1 := exit_bound A.reverse 0 (by decide)
    (fun z hz => h.1 z (by simp [List.mem_reverse.mp hz]))
  have he : (c+k)/10≤1 := by omega
  have hg : (b+(c+k)/10)/10≤1 := by omega
  have hhigh := lowbranch_high71 a b c A (1::0::0::T) h
  have hp := lowbranch_prefix_three closing71 a b c 1 0 0 A T rfl h
  change prefixFrame closing71 [a,b,c] k=[1,0,0] at hp
  rw [lowbranch_formula71_three] at hp
  simp only [List.cons.injEq] at hp
  obtain ⟨ha10,hg1⟩ := lowbranch_head71_one a _ ha hg hhigh hp.1
  subst a
  have hb0 := hp.2.1
  simp only [Nat.reduceDiv] at hb0
  obtain ⟨hb9,he1⟩ := lowbranch_zero_high b _ hb he hg1 hb0
  subst b
  have hc0 := hp.2.2.1
  simp only [Nat.reduceAdd,Nat.reduceDiv] at hc0
  obtain ⟨hc9,hk1⟩ := lowbranch_zero_high c k hc hk he1 hc0
  subst c
  exact ⟨A,rfl,hk1⟩

/-- Both incoming edges share the identical middle word. The phase70
edge removes the possible second source cell4; no alternate source is chosen. -/
theorem phases70_71_prefix1099_source (S R T : List Nat)
    (h70 : Accept closing70 S R)
    (h71 : Accept closing71 R (10::9::9::T)) :
    ∃ c A, R=15::9::c::A ∧ (c=4 ∨ c=9) ∧ exitCarry A.reverse 0=0 := by
  obtain ⟨a,b,c,A,rfl⟩ := lowbranch_source_three closing71 R T 10 9 9 (by decide) h71
  have ha := h71.1 a (by simp)
  have hb := h71.1 b (by simp)
  have hc := h71.1 c (by simp)
  let k := exitCarry A.reverse 0
  have hk : k≤1 := exit_bound A.reverse 0 (by decide)
    (fun z hz => h71.1 z (by simp [List.mem_reverse.mp hz]))
  have he : (c+k)/10≤1 := by omega
  have hg : (b+(c+k)/10)/10≤1 := by omega
  have hhigh := lowbranch_high71 a b c A (10::9::9::T) h71
  have hp := lowbranch_prefix_three closing71 a b c 10 9 9 A T rfl h71
  change prefixFrame closing71 [a,b,c] k=[10,9,9] at hp
  rw [lowbranch_formula71_three] at hp
  simp only [List.cons.injEq] at hp
  obtain ⟨ha15,hg0⟩ := lowbranch_head71_ten a _ ha hg hhigh hp.1
  subst a
  have hb9 := hp.2.1
  simp only [Nat.reduceDiv] at hb9
  obtain ⟨hb_cases,he0⟩ := lowbranch_nine_low b _ hb he hg0 hb9
  rcases hb_cases with hb4 | hb9
  · subst b
    exact False.elim (lowbranch_phase70_no154 S (c::A) h70)
  · subst b
    have hc9 := hp.2.2.1
    simp only [Nat.reduceAdd,Nat.reduceDiv] at hc9
    obtain ⟨hc_cases,hk0⟩ := lowbranch_nine_low c k hc hk he0 hc9
    exact ⟨c,A,rfl,hc_cases,hk0⟩

/-- Conditional original-First228 predecessor structure for each independent
lap. The phase72 word, phase71 word and both physical suffixes remain correlated. -/
theorem first228_phase225_prefix1010_phase71_source
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T : List Nat)
    (ht : Q ((76*k.val+225)%228)=10::1::0::T) :
    ∃ A B,
      (Q ((76*k.val+224)%228)=1::0::0::A ∧
       Q ((76*k.val+223)%228)=10::9::9::B ∧ exitCarry B.reverse 0=1) ∨
      (Q ((76*k.val+224)%228)=10::9::9::A ∧ exitCarry A.reverse 1=1 ∧
       ∃ c, (c=4 ∨ c=9) ∧ Q ((76*k.val+223)%228)=15::9::c::B ∧
         exitCarry B.reverse 0=0) := by
  obtain ⟨A,hp⟩ := first228_phase225_prefix1010_source Q h k T ht
  let s := (76*k.val+222)%228
  have hk := k.isLt
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hs2 : s+2<228 := by dsimp [s]; omega
  have hm0 : s%76=70 := by dsimp [s]; omega
  have hm1 : (s+1)%76=71 := by dsimp [s]; omega
  have hr1 : s+1=(76*k.val+223)%228 := by dsimp [s]; omega
  have hr2 : s+2=(76*k.val+224)%228 := by dsimp [s]; omega
  have hl := (literal_first228_iff_original Q).mpr h
  have h70 : Accept closing70 (Q s) (Q (s+1)) := by
    simpa only [hm0,table70,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1] using hl s hs
  have h71 : Accept closing71 (Q (s+1)) (Q (s+2)) := by
    have hadd : s+1+1=s+2 := by omega
    simpa only [hm1,table71,hadd,Nat.mod_eq_of_lt hs1,Nat.mod_eq_of_lt hs2] using hl (s+1) hs1
  rcases hp with hp | ⟨hp,hA⟩
  · have hP : Q (s+2)=1::0::0::A := by simpa only [hr2] using hp
    have h71' : Accept closing71 (Q (s+1)) (1::0::0::A) := by
      simpa only [hP] using h71
    obtain ⟨B,hR,hB⟩ := phase71_prefix100_source (Q (s+1)) A h71'
    have hR' : Q ((76*k.val+223)%228)=10::9::9::B := by
      simpa only [hr1] using hR
    exact ⟨A,B,Or.inl ⟨hp,hR',hB⟩⟩
  · have hP : Q (s+2)=10::9::9::A := by simpa only [hr2] using hp
    have h71' : Accept closing71 (Q (s+1)) (10::9::9::A) := by
      simpa only [hP] using h71
    obtain ⟨c,B,hR,hc,hB⟩ := phases70_71_prefix1099_source
      (Q s) (Q (s+1)) A h70 h71'
    have hR' : Q ((76*k.val+223)%228)=15::9::c::B := by
      simpa only [hr1] using hR
    exact ⟨A,B,Or.inr ⟨hp,hA,c,hc,hR',hB⟩⟩

#print axioms phase71_prefix100_source
#print axioms phases70_71_prefix1099_source
#print axioms first228_phase225_prefix1010_phase71_source
end N228ClosingPrefix86
