import P196.N228ClosingPrefix85.Phase52NineSevenSources

namespace N228ClosingPrefix85
open N152CarrySeparation NeutralRunInverse TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 4000000

private theorem phase51_two_cell_formula (A T : List Nat) (x y : Nat)
    (h51 : Accept closing51 A (x::y::T)) :
    ∃ a b F, A=a::b::F ∧ bounded F ∧ a≤18 ∧ b≤18 ∧
      exitCarry F.reverse 0≤1 ∧
      (a+(b+exitCarry F.reverse 0)/10)/10=0 ∧
      a%10+(a+(b+exitCarry F.reverse 0)/10)%10=x ∧
      (b+a/10)%10+(b+exitCarry F.reverse 0)%10=y := by
  obtain ⟨a,b,F,rfl⟩ : ∃ a b F, A=a::b::F := by
    have hn := accepted_length closing51 A (x::y::T) (by decide) h51
    cases A with
    | nil => simp at hn
    | cons a A =>
      cases A with
      | nil => simp at hn
      | cons b F => exact ⟨a,b,F,rfl⟩
  have ha : a≤18 := h51.1 a (by simp)
  have hb : b≤18 := h51.1 b (by simp)
  have bF : bounded F := fun z hz => h51.1 z (by simp [hz])
  have hk : exitCarry F.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun x hx => bF x (List.mem_reverse.mp hx))
  have hr : (b+exitCarry F.reverse 0)/10≤1 := by omega
  have hhi : exitCarry (a::b::F).reverse 0=0 := by
    by_cases hz : exitCarry (a::b::F).reverse 0=0
    · exact hz
    · have hg := h51.2.1
      change (if exitCarry (a::b::F).reverse 0=0 then true else false)=true at hg
      rw [if_neg hz] at hg
      cases hg
  have hq : (a+(b+exitCarry F.reverse 0)/10)/10=0 := by
    simpa only [high_cons] using hhi
  have hp := take_window_prefix closing51 [a,b] F
  have hw := h51.2.2.1
  change frameWindow closing51 ([a,b]++F)=[]++(x::y::T)++[4] at hw
  rw [hw] at hp
  have hp0 : prefixFrame closing51 [a,b] (exitCarry F.reverse 0)=[x,y] := by
    simpa [closing51] using hp.symm
  have hp1 :
      [a%10+(a+(b+exitCarry F.reverse 0)/10)%10,
       (b+a/10)%10+(b+exitCarry F.reverse 0)%10]=[x,y] := by
    simpa [prefixFrame,closing51,digits,exitCarry] using hp0
  simp only [List.cons.injEq] at hp1

  exact ⟨a,b,F,rfl,bF,ha,hb,hk,hq,hp1.1,hp1.2.1⟩

private theorem phase51_three_pairs_scalar (a b k x y : Nat)
    (ha : a≤18) (hb : b≤18) (hk : k≤1)
    (hq : (a+(b+k)/10)/10=0)
    (h0 : a%10+(a+(b+k)/10)%10=x)
    (h1 : (b+a/10)%10+(b+k)%10=y)
    (hxy : (x=6 ∧ y=10) ∨ (x=15 ∧ y=1) ∨ (x=15 ∧ y=10)) :
    (x=6 ∧ y=10 ∧ a=3 ∧ b=5 ∧ k=0) ∨
    (x=15 ∧ y=1 ∧ a=7 ∧ b=10 ∧ k=1) ∨
    (x=15 ∧ y=10 ∧ a=7 ∧ b=15 ∧ k=0) := by
  have hr : (b+k)/10≤1 := by omega
  have halt : a<10 := by omega
  have hart : a+(b+k)/10<10 := by omega
  rw [Nat.mod_eq_of_lt halt,Nat.mod_eq_of_lt hart] at h0
  rw [Nat.div_eq_of_lt halt] at h1
  simp only [Nat.add_zero] at h1
  have hbq : b/10=0 ∨ b/10=1 := by omega
  have hdb := Nat.mod_add_div b 10
  have hdbk := Nat.mod_add_div (b+k) 10
  rcases hxy with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have hac : a=3 ∧ (b+k)/10=0 := by omega
    rcases hbq with hbq|hbq
    all_goals
      rw [hbq] at hdb
      rw [hac.2] at hdbk
      have hbc : b=5 ∧ k=0 := by omega
      exact Or.inl ⟨rfl,rfl,hac.1,hbc.1,hbc.2⟩
  · have hac : a=7 ∧ (b+k)/10=1 := by omega
    rcases hbq with hbq|hbq
    all_goals
      rw [hbq] at hdb
      rw [hac.2] at hdbk
      have hbc : b=10 ∧ k=1 := by omega
      exact Or.inr (Or.inl ⟨rfl,rfl,hac.1,hbc.1,hbc.2⟩)
  · have hac : a=7 ∧ (b+k)/10=1 := by omega
    rcases hbq with hbq|hbq
    all_goals
      rw [hbq] at hdb
      rw [hac.2] at hdbk
      have hbc : b=15 ∧ k=0 := by omega
      exact Or.inr (Or.inr ⟨rfl,rfl,hac.1,hbc.1,hbc.2⟩)

/-- The actual phase51 edge determines a correlated predecessor pair and
its actual suffix carry for each surviving phase52 pair. -/
theorem phase51_three_pair_sources (A T : List Nat) (x y : Nat)
    (hxy : (x=6 ∧ y=10) ∨ (x=15 ∧ y=1) ∨ (x=15 ∧ y=10))
    (h51 : Accept closing51 A (x::y::T)) :
    ∃ F, bounded F ∧
      ((x=6 ∧ y=10 ∧ A=3::5::F ∧ exitCarry F.reverse 0=0) ∨
       (x=15 ∧ y=1 ∧ A=7::10::F ∧ exitCarry F.reverse 0=1) ∨
       (x=15 ∧ y=10 ∧ A=7::15::F ∧ exitCarry F.reverse 0=0)) := by
  obtain ⟨a,b,F,rfl,bF,ha,hb,hk,hq,h0,h1⟩ :=
    phase51_two_cell_formula A T x y h51
  have hc := phase51_three_pairs_scalar a b (exitCarry F.reverse 0) x y
    ha hb hk hq h0 h1 hxy
  rcases hc with ⟨rfl,rfl,rfl,rfl,hk⟩|⟨rfl,rfl,rfl,rfl,hk⟩|⟨rfl,rfl,rfl,rfl,hk⟩
  · exact ⟨F,bF,Or.inl ⟨rfl,rfl,rfl,hk⟩⟩
  · exact ⟨F,bF,Or.inr (Or.inl ⟨rfl,rfl,rfl,hk⟩)⟩
  · exact ⟨F,bF,Or.inr (Or.inr ⟨rfl,rfl,rfl,hk⟩)⟩

/-- The two actual predecessor words of a phase53 prefix9,7 belong to
three paired families. The two tails are not identified with each other. -/
theorem first228_phase53_prefix97_phase51_sources
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T : List Nat)
    (h53 : Q ((76*k.val+205)%228)=9::7::T) :
    ∃ F G, bounded F ∧ bounded G ∧
      ((Q ((76*k.val+204)%228)=6::10::F ∧
        Q ((76*k.val+203)%228)=3::5::G ∧ exitCarry G.reverse 0=0) ∨
       (Q ((76*k.val+204)%228)=15::1::F ∧
        Q ((76*k.val+203)%228)=7::10::G ∧ exitCarry G.reverse 0=1) ∨
       (Q ((76*k.val+204)%228)=15::10::F ∧
        Q ((76*k.val+203)%228)=7::15::G ∧ exitCarry G.reverse 0=0)) := by
  let s : Nat := (76*k.val+203)%228
  have hk : k.val<3 := k.isLt
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hm : s%76=51 := by dsimp [s]; omega
  have hn : (76*k.val+204)%228=s+1 := by dsimp [s]; omega
  have hl := (literal_first228_iff_original Q).mpr h
  have he : Accept closing51 (Q s) (Q ((76*k.val+204)%228)) := by
    simpa only [hm,table51,hn,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1]
      using hl s hs
  obtain ⟨F,bF,hF⟩ := first228_phase53_prefix97_sources Q h k T h53
  rcases hF with hF|hF|hF
  · have he' : Accept closing51 (Q s) (6::10::F) := by simpa only [hF] using he
    obtain ⟨G,bG,hG⟩ := phase51_three_pair_sources (Q s) F 6 10
      (Or.inl ⟨rfl,rfl⟩) he'
    have hh : Q s=3::5::G ∧ exitCarry G.reverse 0=0 := by simpa using hG
    exact ⟨F,G,bF,bG,Or.inl ⟨hF,hh.1,hh.2⟩⟩
  · have he' : Accept closing51 (Q s) (15::1::F) := by simpa only [hF] using he
    obtain ⟨G,bG,hG⟩ := phase51_three_pair_sources (Q s) F 15 1
      (Or.inr (Or.inl ⟨rfl,rfl⟩)) he'
    have hh : Q s=7::10::G ∧ exitCarry G.reverse 0=1 := by simpa using hG
    exact ⟨F,G,bF,bG,Or.inr (Or.inl ⟨hF,hh.1,hh.2⟩)⟩
  · have he' : Accept closing51 (Q s) (15::10::F) := by simpa only [hF] using he
    obtain ⟨G,bG,hG⟩ := phase51_three_pair_sources (Q s) F 15 10
      (Or.inr (Or.inr ⟨rfl,rfl⟩)) he'
    have hh : Q s=7::15::G ∧ exitCarry G.reverse 0=0 := by simpa using hG
    exact ⟨F,G,bF,bG,Or.inr (Or.inr ⟨hF,hh.1,hh.2⟩)⟩

/-- The original phase59 prefix9,11 route retains all three correlated
phase51/52 predecessor families and their actual carries. -/
theorem first228_phase59_prefix911_phase51_sources
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T : List Nat)
    (h59 : Q ((76*k.val+211)%228)=9::11::T) :
    ∃ F G, bounded F ∧ bounded G ∧
      ((Q ((76*k.val+204)%228)=6::10::F ∧
        Q ((76*k.val+203)%228)=3::5::G ∧ exitCarry G.reverse 0=0) ∨
       (Q ((76*k.val+204)%228)=15::1::F ∧
        Q ((76*k.val+203)%228)=7::10::G ∧ exitCarry G.reverse 0=1) ∨
       (Q ((76*k.val+204)%228)=15::10::F ∧
        Q ((76*k.val+203)%228)=7::15::G ∧ exitCarry G.reverse 0=0)) := by
  obtain ⟨u,v,g,J,H,bJ,bH,h55,h54,h53,hrest⟩ :=
    first228_phase59_prefix911_phase53_sources Q h k T h59
  exact first228_phase53_prefix97_phase51_sources Q h k (g::H) h53

#print axioms phase51_three_pair_sources
#print axioms first228_phase53_prefix97_phase51_sources
#print axioms first228_phase59_prefix911_phase51_sources
end N228ClosingPrefix85
