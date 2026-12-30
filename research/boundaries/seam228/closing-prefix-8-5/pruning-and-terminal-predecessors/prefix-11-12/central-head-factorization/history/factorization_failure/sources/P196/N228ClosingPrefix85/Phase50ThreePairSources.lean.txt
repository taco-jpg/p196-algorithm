import P196.N228ClosingPrefix85.Phase51ThreePairSources

namespace N228ClosingPrefix85
open N152CarrySeparation NeutralRunInverse TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 4000000

private theorem phase50_two_cell_formula (A T : List Nat) (x y : Nat)
    (h50 : Accept closing50 A (x::y::T)) :
    ∃ a b F, A=a::b::F ∧ bounded F ∧ a≤18 ∧ b≤18 ∧
      exitCarry F.reverse 1≤1 ∧
      a%10+(1+(a+(b+exitCarry F.reverse 1)/10)/10)=x ∧
      (b+a/10)%10+(a+(b+exitCarry F.reverse 1)/10)%10=y := by
  obtain ⟨a,b,F,rfl⟩ : ∃ a b F, A=a::b::F := by
    have hn := accepted_length closing50 A (x::y::T) (by decide) h50
    cases A with
    | nil => simp at hn
    | cons a A =>
      cases A with
      | nil => simp at hn
      | cons b F => exact ⟨a,b,F,rfl⟩
  have ha : a≤18 := h50.1 a (by simp)
  have hb : b≤18 := h50.1 b (by simp)
  have bF : bounded F := fun z hz => h50.1 z (by simp [hz])
  have hk : exitCarry F.reverse 1≤1 :=
    exit_bound _ 1 (by decide) (fun x hx => bF x (List.mem_reverse.mp hx))
  have hr : (b+exitCarry F.reverse 1)/10≤1 := by omega
  have he : (a+(b+exitCarry F.reverse 1)/10)/10=0 ∨
      (a+(b+exitCarry F.reverse 1)/10)/10=1 := by omega
  have hp := take_window_prefix closing50 [a,b] F
  have hw := h50.2.2.1
  change frameWindow closing50 ([a,b]++F)=[]++(x::y::T)++[2] at hw
  rw [hw] at hp
  have hp0 : prefixFrame closing50 [a,b] (exitCarry F.reverse 1)=[x,y] := by
    simpa [closing50] using hp.symm
  have hp1 :
      [a%10+(1+(a+(b+exitCarry F.reverse 1)/10)/10),
       (b+a/10)%10+(a+(b+exitCarry F.reverse 1)/10)%10]=[x,y] := by
    rcases he with he|he
    all_goals simpa [prefixFrame,closing50,digits,exitCarry,he] using hp0
  simp only [List.cons.injEq] at hp1
  exact ⟨a,b,F,rfl,bF,ha,hb,hk,hp1.1,hp1.2.1⟩

private theorem phase50_target_head (a r x : Nat)
    (ha : a≤18) (hr : r≤1)
    (h0 : a%10+(1+(a+r)/10)=x) :
    (x=3 → a=2 ∨ a=11) ∧ (x=7 → a=6 ∨ a=15) := by
  have hl : a/10=0 ∨ a/10=1 := by omega
  have hh : (a+r)/10=0 ∨ (a+r)/10=1 := by omega
  have hdl := Nat.mod_add_div a 10
  constructor <;> intro hx
  all_goals
    rcases hl with hl|hl <;> rcases hh with hh|hh
    all_goals
      rw [hl] at hdl
      rw [hh] at h0
      omega

private theorem phase50_three_pairs_scalar (a b k x y : Nat)
    (ha : a≤18) (hb : b≤18) (hk : k≤1)
    (h0 : a%10+(1+(a+(b+k)/10)/10)=x)
    (h1 : (b+a/10)%10+(a+(b+k)/10)%10=y)
    (hxy : (x=3 ∧ y=5) ∨ (x=7 ∧ y=10) ∨ (x=7 ∧ y=15)) :
    (x=3 ∧ y=5 ∧ (a=2 ∨ a=11) ∧ (b=3 ∨ b=12)) ∨
    (x=7 ∧ y=10 ∧ (a=6 ∨ a=15) ∧ (b=4 ∨ b=13)) ∨
    (x=7 ∧ y=15 ∧
      ((a=6 ∧ b=9 ∧ k=0) ∨ (a=6 ∧ b=18) ∨ (a=15 ∧ b=18))) := by
  have hr : (b+k)/10≤1 := by omega
  have hc := phase50_target_head a ((b+k)/10) x ha hr h0
  rcases hxy with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have hac : a=2 ∨ a=11 := hc.1 rfl
    rcases hac with rfl|rfl
    · have hm : (2+(b+k)/10)%10=2+(b+k)/10 := by omega
      rw [hm] at h1
      have hbc : b=3 ∨ b=12 := by
        have hlow : 2/10=0 := by decide
        rw [hlow, Nat.add_zero] at h1
        have hbd := Nat.mod_add_div (b) 10
        have hkd := Nat.mod_add_div (b+k) 10
        have hbm : (b)%10<10 := Nat.mod_lt _ (by decide)
        have hkm : (b+k)%10<10 := Nat.mod_lt _ (by decide)
        have hbq : (b)/10=0 ∨ (b)/10=1 := by omega
        have hkq : (b+k)/10=0 ∨ (b+k)/10=1 := by omega
        rcases hbq with hbq|hbq <;> rcases hkq with hkq|hkq
        all_goals
          rw [hbq] at hbd
          rw [hkq] at hkd h1
          omega
      exact Or.inl ⟨rfl,rfl,Or.inl rfl,hbc⟩
    · have hm : (11+(b+k)/10)%10=1+(b+k)/10 := by omega
      rw [hm] at h1
      have hbc : b=3 ∨ b=12 := by
        have hlow : 11/10=1 := by decide
        rw [hlow] at h1
        have hbd := Nat.mod_add_div (b+1) 10
        have hkd := Nat.mod_add_div (b+k) 10
        have hbm : (b+1)%10<10 := Nat.mod_lt _ (by decide)
        have hkm : (b+k)%10<10 := Nat.mod_lt _ (by decide)
        have hbq : (b+1)/10=0 ∨ (b+1)/10=1 := by omega
        have hkq : (b+k)/10=0 ∨ (b+k)/10=1 := by omega
        rcases hbq with hbq|hbq <;> rcases hkq with hkq|hkq
        all_goals
          rw [hbq] at hbd
          rw [hkq] at hkd h1
          omega
      exact Or.inl ⟨rfl,rfl,Or.inr rfl,hbc⟩
  · have hac : a=6 ∨ a=15 := hc.2 rfl
    rcases hac with rfl|rfl
    · have hm : (6+(b+k)/10)%10=6+(b+k)/10 := by omega
      rw [hm] at h1
      have hbc : b=4 ∨ b=13 := by
        have hlow : 6/10=0 := by decide
        rw [hlow, Nat.add_zero] at h1
        have hbd := Nat.mod_add_div (b) 10
        have hkd := Nat.mod_add_div (b+k) 10
        have hbm : (b)%10<10 := Nat.mod_lt _ (by decide)
        have hkm : (b+k)%10<10 := Nat.mod_lt _ (by decide)
        have hbq : (b)/10=0 ∨ (b)/10=1 := by omega
        have hkq : (b+k)/10=0 ∨ (b+k)/10=1 := by omega
        rcases hbq with hbq|hbq <;> rcases hkq with hkq|hkq
        all_goals
          rw [hbq] at hbd
          rw [hkq] at hkd h1
          omega
      exact Or.inr (Or.inl ⟨rfl,rfl,Or.inl rfl,hbc⟩)
    · have hm : (15+(b+k)/10)%10=5+(b+k)/10 := by omega
      rw [hm] at h1
      have hbc : b=4 ∨ b=13 := by
        have hlow : 15/10=1 := by decide
        rw [hlow] at h1
        have hbd := Nat.mod_add_div (b+1) 10
        have hkd := Nat.mod_add_div (b+k) 10
        have hbm : (b+1)%10<10 := Nat.mod_lt _ (by decide)
        have hkm : (b+k)%10<10 := Nat.mod_lt _ (by decide)
        have hbq : (b+1)/10=0 ∨ (b+1)/10=1 := by omega
        have hkq : (b+k)/10=0 ∨ (b+k)/10=1 := by omega
        rcases hbq with hbq|hbq <;> rcases hkq with hkq|hkq
        all_goals
          rw [hbq] at hbd
          rw [hkq] at hkd h1
          omega
      exact Or.inr (Or.inl ⟨rfl,rfl,Or.inr rfl,hbc⟩)
  · have hac : a=6 ∨ a=15 := hc.2 rfl
    rcases hac with rfl|rfl
    · have hm : (6+(b+k)/10)%10=6+(b+k)/10 := by omega
      rw [hm] at h1
      have hbc : (b=9 ∧ k=0) ∨ b=18 := by
        have hlow : 6/10=0 := by decide
        rw [hlow, Nat.add_zero] at h1
        have hbd := Nat.mod_add_div (b) 10
        have hkd := Nat.mod_add_div (b+k) 10
        have hbm : (b)%10<10 := Nat.mod_lt _ (by decide)
        have hkm : (b+k)%10<10 := Nat.mod_lt _ (by decide)
        have hbq : (b)/10=0 ∨ (b)/10=1 := by omega
        have hkq : (b+k)/10=0 ∨ (b+k)/10=1 := by omega
        rcases hbq with hbq|hbq <;> rcases hkq with hkq|hkq
        all_goals
          rw [hbq] at hbd
          rw [hkq] at hkd h1
          omega
      rcases hbc with ⟨rfl,hk0⟩|rfl
      · exact Or.inr (Or.inr ⟨rfl,rfl,Or.inl ⟨rfl,rfl,hk0⟩⟩)
      · exact Or.inr (Or.inr ⟨rfl,rfl,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩)
    · have hm : (15+(b+k)/10)%10=5+(b+k)/10 := by omega
      rw [hm] at h1
      have hbc : b=18 := by
        have hlow : 15/10=1 := by decide
        rw [hlow] at h1
        have hbd := Nat.mod_add_div (b+1) 10
        have hkd := Nat.mod_add_div (b+k) 10
        have hbm : (b+1)%10<10 := Nat.mod_lt _ (by decide)
        have hkm : (b+k)%10<10 := Nat.mod_lt _ (by decide)
        have hbq : (b+1)/10=0 ∨ (b+1)/10=1 := by omega
        have hkq : (b+k)/10=0 ∨ (b+k)/10=1 := by omega
        rcases hbq with hbq|hbq <;> rcases hkq with hkq|hkq
        all_goals
          rw [hbq] at hbd
          rw [hkq] at hkd h1
          omega
      exact Or.inr (Or.inr ⟨rfl,rfl,Or.inr (Or.inr ⟨rfl,hbc⟩)⟩)

/-- Exact phase50 predecessor families of the three surviving phase51
pairs. The 6,9 case retains the carry of the actual remaining suffix. -/
theorem phase50_three_pair_sources (A T : List Nat) (x y : Nat)
    (hxy : (x=3 ∧ y=5) ∨ (x=7 ∧ y=10) ∨ (x=7 ∧ y=15))
    (h50 : Accept closing50 A (x::y::T)) :
    ∃ a b F, A=a::b::F ∧ bounded F ∧
      ((x=3 ∧ y=5 ∧ (a=2 ∨ a=11) ∧ (b=3 ∨ b=12)) ∨
       (x=7 ∧ y=10 ∧ (a=6 ∨ a=15) ∧ (b=4 ∨ b=13)) ∨
       (x=7 ∧ y=15 ∧
         ((a=6 ∧ b=9 ∧ exitCarry F.reverse 1=0) ∨
          (a=6 ∧ b=18) ∨ (a=15 ∧ b=18)))) := by
  obtain ⟨a,b,F,rfl,bF,ha,hb,hk,h0,h1⟩ := phase50_two_cell_formula A T x y h50
  exact ⟨a,b,F,rfl,bF,phase50_three_pairs_scalar a b (exitCarry F.reverse 1)
    x y ha hb hk h0 h1 hxy⟩

/-- Three consecutive actual predecessor words remain correlated.
No independently chosen carry or independently realizable tail is used. -/
theorem first228_phase53_prefix97_phase50_sources
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T : List Nat)
    (h53 : Q ((76*k.val+205)%228)=9::7::T) :
    ∃ F G H a b, bounded F ∧ bounded G ∧ bounded H ∧
      Q ((76*k.val+202)%228)=a::b::H ∧
      ((Q ((76*k.val+204)%228)=6::10::F ∧
        Q ((76*k.val+203)%228)=3::5::G ∧ exitCarry G.reverse 0=0 ∧
        (a=2 ∨ a=11) ∧ (b=3 ∨ b=12)) ∨
       (Q ((76*k.val+204)%228)=15::1::F ∧
        Q ((76*k.val+203)%228)=7::10::G ∧ exitCarry G.reverse 0=1 ∧
        (a=6 ∨ a=15) ∧ (b=4 ∨ b=13)) ∨
       (Q ((76*k.val+204)%228)=15::10::F ∧
        Q ((76*k.val+203)%228)=7::15::G ∧ exitCarry G.reverse 0=0 ∧
        ((a=6 ∧ b=9 ∧ exitCarry H.reverse 1=0) ∨
         (a=6 ∧ b=18) ∨ (a=15 ∧ b=18)))) := by
  let s : Nat := (76*k.val+202)%228
  have hk : k.val<3 := k.isLt
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hm : s%76=50 := by dsimp [s]; omega
  have hn : (76*k.val+203)%228=s+1 := by dsimp [s]; omega
  have hl := (literal_first228_iff_original Q).mpr h
  have he : Accept closing50 (Q s) (Q ((76*k.val+203)%228)) := by
    simpa only [hm,table50,hn,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1]
      using hl s hs
  obtain ⟨F,G,bF,bG,hG⟩ := first228_phase53_prefix97_phase51_sources Q h k T h53
  rcases hG with ⟨h52,h51,hc⟩|⟨h52,h51,hc⟩|⟨h52,h51,hc⟩
  · have he' : Accept closing50 (Q s) (3::5::G) := by simpa only [h51] using he
    obtain ⟨a,b,H,hH,bH,hcase⟩ := phase50_three_pair_sources (Q s) G 3 5
      (Or.inl ⟨rfl,rfl⟩) he'
    have hab : (a=2 ∨ a=11) ∧ (b=3 ∨ b=12) := by simpa using hcase
    exact ⟨F,G,H,a,b,bF,bG,bH,hH,Or.inl ⟨h52,h51,hc,hab.1,hab.2⟩⟩
  · have he' : Accept closing50 (Q s) (7::10::G) := by simpa only [h51] using he
    obtain ⟨a,b,H,hH,bH,hcase⟩ := phase50_three_pair_sources (Q s) G 7 10
      (Or.inr (Or.inl ⟨rfl,rfl⟩)) he'
    have hab : (a=6 ∨ a=15) ∧ (b=4 ∨ b=13) := by simpa using hcase
    exact ⟨F,G,H,a,b,bF,bG,bH,hH,Or.inr (Or.inl ⟨h52,h51,hc,hab.1,hab.2⟩)⟩
  · have he' : Accept closing50 (Q s) (7::15::G) := by simpa only [h51] using he
    obtain ⟨a,b,H,hH,bH,hcase⟩ := phase50_three_pair_sources (Q s) G 7 15
      (Or.inr (Or.inr ⟨rfl,rfl⟩)) he'
    have hab : (a=6 ∧ b=9 ∧ exitCarry H.reverse 1=0) ∨
        (a=6 ∧ b=18) ∨ (a=15 ∧ b=18) := by simpa using hcase
    exact ⟨F,G,H,a,b,bF,bG,bH,hH,Or.inr (Or.inr ⟨h52,h51,hc,hab⟩)⟩

/-- The original phase59 prefix9,11 route has the same correlated
phase50/51/52 source families in each of its three original laps. -/
theorem first228_phase59_prefix911_phase50_sources
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T : List Nat)
    (h59 : Q ((76*k.val+211)%228)=9::11::T) :
    ∃ F G H a b, bounded F ∧ bounded G ∧ bounded H ∧
      Q ((76*k.val+202)%228)=a::b::H ∧
      ((Q ((76*k.val+204)%228)=6::10::F ∧
        Q ((76*k.val+203)%228)=3::5::G ∧ exitCarry G.reverse 0=0 ∧
        (a=2 ∨ a=11) ∧ (b=3 ∨ b=12)) ∨
       (Q ((76*k.val+204)%228)=15::1::F ∧
        Q ((76*k.val+203)%228)=7::10::G ∧ exitCarry G.reverse 0=1 ∧
        (a=6 ∨ a=15) ∧ (b=4 ∨ b=13)) ∨
       (Q ((76*k.val+204)%228)=15::10::F ∧
        Q ((76*k.val+203)%228)=7::15::G ∧ exitCarry G.reverse 0=0 ∧
        ((a=6 ∧ b=9 ∧ exitCarry H.reverse 1=0) ∨
         (a=6 ∧ b=18) ∨ (a=15 ∧ b=18)))) := by
  obtain ⟨u,v,g,J,H,bJ,bH,h55,h54,h53,hrest⟩ :=
    first228_phase59_prefix911_phase53_sources Q h k T h59
  exact first228_phase53_prefix97_phase50_sources Q h k (g::H) h53

#print axioms phase50_three_pair_sources
#print axioms first228_phase53_prefix97_phase50_sources
#print axioms first228_phase59_prefix911_phase50_sources
end N228ClosingPrefix85
