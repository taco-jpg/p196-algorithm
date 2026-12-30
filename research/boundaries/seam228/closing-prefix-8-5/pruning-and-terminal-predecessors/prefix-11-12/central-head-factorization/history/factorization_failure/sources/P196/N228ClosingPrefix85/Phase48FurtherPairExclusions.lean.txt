import P196.N228ClosingPrefix85.Phase48HeadTwoExclusion

namespace N228ClosingPrefix85
open N152CarrySeparation NeutralRunInverse TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 4000000

private theorem phase48_two_cell_formula (A T : List Nat) (x y : Nat)
    (h48 : Accept closing48 A (x::y::T)) :
    ∃ a b F, A=a::b::F ∧ bounded F ∧ a≤18 ∧ b≤18 ∧
      exitCarry F.reverse 1≤1 ∧
      (a+1)%10+(1+(a+(b+exitCarry F.reverse 1)/10)/10)=x ∧
      (b+(a+1)/10)%10+(a+(b+exitCarry F.reverse 1)/10)%10=y := by
  obtain ⟨a,b,F,rfl⟩ : ∃ a b F, A=a::b::F := by
    have hn := accepted_length closing48 A (x::y::T) (by decide) h48
    cases A with
    | nil => simp at hn
    | cons a A =>
      cases A with
      | nil => simp at hn
      | cons b F => exact ⟨a,b,F,rfl⟩
  have ha : a≤18 := h48.1 a (by simp)
  have hb : b≤18 := h48.1 b (by simp)
  have bF : bounded F := fun z hz => h48.1 z (by simp [hz])
  have hk : exitCarry F.reverse 1≤1 :=
    exit_bound _ 1 (by decide) (fun z hz => bF z (List.mem_reverse.mp hz))
  have hr : (b+exitCarry F.reverse 1)/10≤1 := by omega
  have he : (a+(b+exitCarry F.reverse 1)/10)/10=0 ∨
      (a+(b+exitCarry F.reverse 1)/10)/10=1 := by omega
  have hp := take_window_prefix closing48 [a,b] F
  have hw := h48.2.2.1
  change frameWindow closing48 ([a,b]++F)=[]++(x::y::T)++[5] at hw
  rw [hw] at hp
  have hp0 : prefixFrame closing48 [a,b] (exitCarry F.reverse 1)=[x,y] := by
    simpa [closing48] using hp.symm
  have hp1 :
      [(a+1)%10+(1+(a+(b+exitCarry F.reverse 1)/10)/10),
       (b+(a+1)/10)%10+(a+(b+exitCarry F.reverse 1)/10)%10]=[x,y] := by
    rcases he with he|he
    all_goals simpa [prefixFrame,closing48,digits,exitCarry,he] using hp0
  simp only [List.cons.injEq] at hp1
  exact ⟨a,b,F,rfl,bF,ha,hb,hk,hp1.1,hp1.2.1⟩

private theorem phase48_pair_bounds_scalar (a b k x y : Nat)
    (ha : a≤18) (hb : b≤18) (hk : k≤1)
    (h0 : (a+1)%10+(1+(a+(b+k)/10)/10)=x)
    (h1 : (b+(a+1)/10)%10+(a+(b+k)/10)%10=y) :
    (x=5 → 2≤y) ∧ (x=2 → y≤10) ∧ (x=7 → 4≤y) := by
  have hr : (b+k)/10≤1 := by omega
  have hl : (a+1)/10=0 ∨ (a+1)/10=1 := by omega
  have he : (a+(b+k)/10)/10=0 ∨ (a+(b+k)/10)/10=1 := by omega
  have hd := Nat.mod_add_div (a+1) 10
  have heq := Nat.mod_add_div (a+(b+k)/10) 10
  have hbm : (b+(a+1)/10)%10<10 := Nat.mod_lt _ (by decide)
  refine ⟨?_,?_,?_⟩
  · intro hx
    rcases hl with hl|hl <;> rcases he with he|he
    all_goals
      rw [hl] at hd
      rw [he] at heq
      omega
  · intro hx
    rcases hl with hl|hl <;> rcases he with he|he
    all_goals
      rw [hl] at hd
      rw [he] at heq
      omega
  · intro hx
    rcases hl with hl|hl <;> rcases he with he|he
    all_goals
      rw [hl] at hd
      rw [he] at heq
      omega

private theorem phase48_pair_bounds (A T : List Nat) (x y : Nat)
    (h48 : Accept closing48 A (x::y::T)) :
    (x=5 → 2≤y) ∧ (x=2 → y≤10) ∧ (x=7 → 4≤y) := by
  obtain ⟨a,b,F,rfl,bF,ha,hb,hk,h0,h1⟩ :=
    phase48_two_cell_formula A T x y h48
  exact phase48_pair_bounds_scalar a b (exitCarry F.reverse 1) x y ha hb hk h0 h1

private theorem phase49_two_cell_formula_for_restriction (A T : List Nat) (x y : Nat)
    (h49 : Accept closing49 A (x::y::T)) :
    ∃ a b F, A=a::b::F ∧ bounded F ∧ a≤18 ∧ b≤18 ∧
      exitCarry F.reverse 0≤1 ∧
      (a+(b+exitCarry F.reverse 0)/10)/10=0 ∧
      (a+1)%10+(a+(b+exitCarry F.reverse 0)/10)%10=x ∧
      (b+(a+1)/10)%10+(b+exitCarry F.reverse 0)%10=y := by
  obtain ⟨a,b,F,rfl⟩ : ∃ a b F, A=a::b::F := by
    have hn := accepted_length closing49 A (x::y::T) (by decide) h49
    cases A with
    | nil => simp at hn
    | cons a A =>
      cases A with
      | nil => simp at hn
      | cons b F => exact ⟨a,b,F,rfl⟩
  have ha : a≤18 := h49.1 a (by simp)
  have hb : b≤18 := h49.1 b (by simp)
  have bF : bounded F := fun z hz => h49.1 z (by simp [hz])
  have hk : exitCarry F.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun x hx => bF x (List.mem_reverse.mp hx))
  have hhi : exitCarry (a::b::F).reverse 0=0 := by
    by_cases hz : exitCarry (a::b::F).reverse 0=0
    · exact hz
    · have hg := h49.2.1
      change (if exitCarry (a::b::F).reverse 0=0 then true else false)=true at hg
      rw [if_neg hz] at hg
      cases hg
  have hq : (a+(b+exitCarry F.reverse 0)/10)/10=0 := by
    simpa only [high_cons] using hhi
  have hp := take_window_prefix closing49 [a,b] F
  have hw := h49.2.2.1
  change frameWindow closing49 ([a,b]++F)=[]++(x::y::T)++[10] at hw
  rw [hw] at hp
  have hp0 : prefixFrame closing49 [a,b] (exitCarry F.reverse 0)=[x,y] := by
    simpa [closing49,f5] using hp.symm
  have hp1 :
      [(a+1)%10+(a+(b+exitCarry F.reverse 0)/10)%10,
       (b+(a+1)/10)%10+(b+exitCarry F.reverse 0)%10]=[x,y] := by
    simpa [prefixFrame,closing49,f5,digits,exitCarry] using hp0
  simp only [List.cons.injEq] at hp1
  exact ⟨a,b,F,rfl,bF,ha,hb,hk,hq,hp1.1,hp1.2.1⟩

private theorem phase49_forbidden_pair_sources_scalar (a b k x y : Nat)
    (ha : a≤18) (hb : b≤18) (hk : k≤1)
    (hq : (a+(b+k)/10)/10=0)
    (h0 : (a+1)%10+(a+(b+k)/10)%10=x)
    (h1 : (b+(a+1)/10)%10+(b+k)%10=y)
    (hbad : (x=11 ∧ y=3) ∨ (x=6 ∧ y=4) ∨ (x=6 ∧ y=13) ∨ (x=15 ∧ y=4)) :
    (a=5 ∧ b=1 ∧ k=1) ∨ (a=2 ∧ b=12 ∧ k=0) ∨
      (a=2 ∧ b=16 ∧ k=1) ∨ (a=7 ∧ b=2 ∧ k=0) := by
  have hr : (b+k)/10≤1 := by omega
  have hart : a+(b+k)/10<10 := by omega
  rw [Nat.mod_eq_of_lt hart] at h0
  have hl : (a+1)/10=0 ∨ (a+1)/10=1 := by omega
  have hda := Nat.mod_add_div (a+1) 10
  rcases hbad with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have hac : a=5 ∧ (b+k)/10=0 := by
      rcases hl with hl|hl
      all_goals
        rw [hl] at hda
        omega
    obtain ⟨rfl,hr0⟩ := hac
    have hbkl : b+k<10 := by omega
    have hbl : b<10 := by omega
    have hdiv : (5+1)/10=0 := by decide
    rw [hdiv,Nat.add_zero,Nat.mod_eq_of_lt hbl,Nat.mod_eq_of_lt hbkl] at h1
    exact Or.inl ⟨rfl,by omega,by omega⟩
  · have hac : a=2 ∧ (b+k)/10=1 := by
      rcases hl with hl|hl
      all_goals
        rw [hl] at hda
        omega
    obtain ⟨rfl,hr1⟩ := hac
    have hdiv : (2+1)/10=0 := by decide
    rw [hdiv,Nat.add_zero] at h1
    have hbq : b/10=0 ∨ b/10=1 := by omega
    have hdb := Nat.mod_add_div b 10
    have hdbk := Nat.mod_add_div (b+k) 10
    rw [hr1] at hdbk
    have hbc : b=12 ∧ k=0 := by
      rcases hbq with hbq|hbq
      all_goals
        rw [hbq] at hdb
        omega
    exact Or.inr (Or.inl ⟨rfl,hbc.1,hbc.2⟩)
  · have hac : a=2 ∧ (b+k)/10=1 := by
      rcases hl with hl|hl
      all_goals
        rw [hl] at hda
        omega
    obtain ⟨rfl,hr1⟩ := hac
    have hdiv : (2+1)/10=0 := by decide
    rw [hdiv,Nat.add_zero] at h1
    have hbq : b/10=0 ∨ b/10=1 := by omega
    have hdb := Nat.mod_add_div b 10
    have hdbk := Nat.mod_add_div (b+k) 10
    rw [hr1] at hdbk
    have hbc : b=16 ∧ k=1 := by
      rcases hbq with hbq|hbq
      all_goals
        rw [hbq] at hdb
        omega
    exact Or.inr (Or.inr (Or.inl ⟨rfl,hbc.1,hbc.2⟩))
  · have hac : a=7 ∧ (b+k)/10=0 := by
      rcases hl with hl|hl
      all_goals
        rw [hl] at hda
        omega
    obtain ⟨rfl,hr0⟩ := hac
    have hbkl : b+k<10 := by omega
    have hbl : b<10 := by omega
    have hdiv : (7+1)/10=0 := by decide
    rw [hdiv,Nat.add_zero,Nat.mod_eq_of_lt hbl,Nat.mod_eq_of_lt hbkl] at h1
    exact Or.inr (Or.inr (Or.inr ⟨rfl,by omega,by omega⟩))

/-- Four additional target pairs force phase49 sources which violate
the two-cell bounds of the preceding actual phase48 edge. -/
theorem phases48_49_no_forbidden_pairs (A B T : List Nat) (x y : Nat)
    (h48 : Accept closing48 A B) (h49 : Accept closing49 B (x::y::T))
    (hbad : (x=11 ∧ y=3) ∨ (x=6 ∧ y=4) ∨ (x=6 ∧ y=13) ∨ (x=15 ∧ y=4)) : False := by
  obtain ⟨a,b,F,rfl,bF,ha,hb,hk,hq,h0,h1⟩ :=
    phase49_two_cell_formula_for_restriction B T x y h49
  have hbounds := phase48_pair_bounds A F a b h48
  have hs := phase49_forbidden_pair_sources_scalar
    a b (exitCarry F.reverse 0) x y ha hb hk hq h0 h1 hbad
  rcases hs with ⟨ha,hb,hc⟩|⟨ha,hb,hc⟩|⟨ha,hb,hc⟩|⟨ha,hb,hc⟩
  · have hy := hbounds.1 ha
    omega
  · have hy := hbounds.2.1 ha
    omega
  · have hy := hbounds.2.1 ha
    omega
  · have hy := hbounds.2.2 ha
    omega

/-- The exclusions apply to the actual phase50 word in each independent
lap of the original228 edges, with its original two predecessors. -/
theorem first228_phase50_no_forbidden_pairs
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T : List Nat) (x y : Nat)
    (h50 : Q ((76*k.val+202)%228)=x::y::T)
    (hbad : (x=11 ∧ y=3) ∨ (x=6 ∧ y=4) ∨ (x=6 ∧ y=13) ∨ (x=15 ∧ y=4)) : False := by
  let s : Nat := (76*k.val+200)%228
  have hk : k.val<3 := k.isLt
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hs2 : s+2<228 := by dsimp [s]; omega
  have hm0 : s%76=48 := by dsimp [s]; omega
  have hm1 : (s+1)%76=49 := by dsimp [s]; omega
  have hn : s+1+1=s+2 := by omega
  have hr : (76*k.val+202)%228=s+2 := by dsimp [s]; omega
  have hl := (literal_first228_iff_original Q).mpr h
  have he48 : Accept closing48 (Q s) (Q (s+1)) := by
    simpa only [hm0,table48,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1]
      using hl s hs
  have he49 : Accept closing49 (Q (s+1)) (Q (s+2)) := by
    simpa only [hm1,table49,hn,Nat.mod_eq_of_lt hs1,Nat.mod_eq_of_lt hs2]
      using hl (s+1) hs1
  have ht : Q (s+2)=x::y::T := by simpa only [hr] using h50
  have he49' : Accept closing49 (Q (s+1)) (x::y::T) := by
    simpa only [ht] using he49
  exact phases48_49_no_forbidden_pairs (Q s) (Q (s+1)) T x y he48 he49' hbad

/-- The surviving phase50 source pairs are now11,12;15,13;
and the two correlated final-family alternatives6,9 and15,18.
All three later words and their actual carry conditions are retained. -/
theorem first228_phase53_prefix97_phase50_pairs_refined
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T : List Nat)
    (h53 : Q ((76*k.val+205)%228)=9::7::T) :
    ∃ F G H a b, bounded F ∧ bounded G ∧ bounded H ∧
      Q ((76*k.val+202)%228)=a::b::H ∧
      ((Q ((76*k.val+204)%228)=6::10::F ∧
        Q ((76*k.val+203)%228)=3::5::G ∧ exitCarry G.reverse 0=0 ∧
        a=11 ∧ b=12) ∨
       (Q ((76*k.val+204)%228)=15::1::F ∧
        Q ((76*k.val+203)%228)=7::10::G ∧ exitCarry G.reverse 0=1 ∧
        a=15 ∧ b=13) ∨
       (Q ((76*k.val+204)%228)=15::10::F ∧
        Q ((76*k.val+203)%228)=7::15::G ∧ exitCarry G.reverse 0=0 ∧
        ((a=6 ∧ b=9 ∧ exitCarry H.reverse 1=0) ∨ (a=15 ∧ b=18)))) := by
  obtain ⟨F,G,H,a,b,bF,bG,bH,h50,hcase⟩ :=
    first228_phase53_prefix97_phase50_head_refined Q h k T h53
  refine ⟨F,G,H,a,b,bF,bG,bH,h50,?_⟩
  rcases hcase with ⟨h52,h51,hcarry,ha,hb⟩|⟨h52,h51,hcarry,ha,hb⟩|hc
  · rcases hb with hb|hb
    · have hbad : Q ((76*k.val+202)%228)=11::3::H := by
        simpa only [ha,hb] using h50
      exact False.elim (first228_phase50_no_forbidden_pairs Q h k H 11 3 hbad
        (Or.inl ⟨rfl,rfl⟩))
    · exact Or.inl ⟨h52,h51,hcarry,ha,hb⟩
  · rcases ha with ha|ha
    · rcases hb with hb|hb
      · have hbad : Q ((76*k.val+202)%228)=6::4::H := by
          simpa only [ha,hb] using h50
        exact False.elim (first228_phase50_no_forbidden_pairs Q h k H 6 4 hbad
          (Or.inr (Or.inl ⟨rfl,rfl⟩)))
      · have hbad : Q ((76*k.val+202)%228)=6::13::H := by
          simpa only [ha,hb] using h50
        exact False.elim (first228_phase50_no_forbidden_pairs Q h k H 6 13 hbad
          (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))))
    · rcases hb with hb|hb
      · have hbad : Q ((76*k.val+202)%228)=15::4::H := by
          simpa only [ha,hb] using h50
        exact False.elim (first228_phase50_no_forbidden_pairs Q h k H 15 4 hbad
          (Or.inr (Or.inr (Or.inr ⟨rfl,rfl⟩))))
      · exact Or.inr (Or.inl ⟨h52,h51,hcarry,ha,hb⟩)
  · exact Or.inr (Or.inr hc)

/-- The original phase59 prefix9,11 route inherits the same four
remaining pairs separately in every original lap. -/
theorem first228_phase59_prefix911_phase50_pairs_refined
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T : List Nat)
    (h59 : Q ((76*k.val+211)%228)=9::11::T) :
    ∃ F G H a b, bounded F ∧ bounded G ∧ bounded H ∧
      Q ((76*k.val+202)%228)=a::b::H ∧
      ((Q ((76*k.val+204)%228)=6::10::F ∧
        Q ((76*k.val+203)%228)=3::5::G ∧ exitCarry G.reverse 0=0 ∧
        a=11 ∧ b=12) ∨
       (Q ((76*k.val+204)%228)=15::1::F ∧
        Q ((76*k.val+203)%228)=7::10::G ∧ exitCarry G.reverse 0=1 ∧
        a=15 ∧ b=13) ∨
       (Q ((76*k.val+204)%228)=15::10::F ∧
        Q ((76*k.val+203)%228)=7::15::G ∧ exitCarry G.reverse 0=0 ∧
        ((a=6 ∧ b=9 ∧ exitCarry H.reverse 1=0) ∨ (a=15 ∧ b=18)))) := by
  obtain ⟨u,v,g,J,H,bJ,bH,h55,h54,h53,hrest⟩ :=
    first228_phase59_prefix911_phase53_sources Q h k T h59
  exact first228_phase53_prefix97_phase50_pairs_refined Q h k (g::H) h53

#print axioms phases48_49_no_forbidden_pairs
#print axioms first228_phase50_no_forbidden_pairs
#print axioms first228_phase53_prefix97_phase50_pairs_refined
#print axioms first228_phase59_prefix911_phase50_pairs_refined
end N228ClosingPrefix85
