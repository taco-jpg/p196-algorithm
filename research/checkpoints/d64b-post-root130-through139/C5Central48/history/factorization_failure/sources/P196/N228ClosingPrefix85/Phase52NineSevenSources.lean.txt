import P196.N228ClosingPrefix85.Phase53FourteenSources

namespace N228ClosingPrefix85
open N152CarrySeparation NeutralRunInverse TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 4000000

def closing50 : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame :=
  ⟨0,1,0,[0],[1],[],true,true,[1],[2],[],true,true,[],[2]⟩

def closing51 : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame :=
  ⟨0,0,0,[2],[],[2],true,true,[3],[],[2],false,true,[],[4]⟩

theorem table50 : tableFrame 50=closing50 := rfl
theorem table51 : tableFrame 51=closing51 := rfl

private theorem phase52_nine_seven_scalar (a b k : Nat)
    (ha : a≤18) (hb : b≤18) (hk : k≤1)
    (h0 : (a+1)%10+(2+(a+(b+k)/10)/10)=9)
    (h1 : (b+(a+1)/10)%10+(a+(b+k)/10)%10=7) :
    (a=6 ∨ a=15) ∧ (b=1 ∨ b=10) := by
  have hr : (b+k)/10≤1 := by omega
  have hl : (a+1)/10=0 ∨ (a+1)/10=1 := by omega
  have hh : (a+(b+k)/10)/10=0 ∨ (a+(b+k)/10)/10=1 := by omega
  have hdl := Nat.mod_add_div (a+1) 10
  have hdh := Nat.mod_add_div (a+(b+k)/10) 10
  have hac : a=6 ∨ a=15 := by
    rcases hl with hl|hl <;> rcases hh with hh|hh
    all_goals
      rw [hl] at hdl
      rw [hh] at hdh h0
      omega
  rcases hac with rfl|rfl
  · have hm : (6+(b+k)/10)%10=6+(b+k)/10 := by omega
    rw [hm] at h1
    have hbc : b=1 ∨ b=10 := by
      have hlow : (6+1)/10=0 := by decide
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
    exact ⟨Or.inl rfl,hbc⟩
  · have hm : (15+(b+k)/10)%10=5+(b+k)/10 := by omega
    rw [hm] at h1
    have hbc : b=1 ∨ b=10 := by
      have hlow : (15+1)/10=1 := by decide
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
    exact ⟨Or.inr rfl,hbc⟩

/-- The actual phase52 source of target9,7 has four possible head pairs.
The complete accepted edge and the actual remainder carry are retained. -/
theorem phase52_prefix97_source_pairs (A T : List Nat)
    (h52 : Accept closing52 A (9::7::T)) :
    ∃ a b F, A=a::b::F ∧ bounded F ∧
      (a=6 ∨ a=15) ∧ (b=1 ∨ b=10) := by
  obtain ⟨a,b,F,rfl⟩ : ∃ a b F, A=a::b::F := by
    have hn := accepted_length closing52 A (9::7::T) (by decide) h52
    cases A with
    | nil => simp at hn
    | cons a A =>
      cases A with
      | nil => simp at hn
      | cons b F => exact ⟨a,b,F,rfl⟩
  have ha : a≤18 := h52.1 a (by simp)
  have hb : b≤18 := h52.1 b (by simp)
  have bF : bounded F := fun z hz => h52.1 z (by simp [hz])
  have hk : exitCarry F.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun x hx => bF x (List.mem_reverse.mp hx))
  have hr : (b+exitCarry F.reverse 0)/10≤1 := by omega
  have he : (a+(b+exitCarry F.reverse 0)/10)/10=0 ∨
      (a+(b+exitCarry F.reverse 0)/10)/10=1 := by omega
  have hp := take_window_prefix closing52 [a,b] F
  have hw := h52.2.2.1
  change frameWindow closing52 ([a,b]++F)=[]++(9::7::T)++[5] at hw
  rw [hw] at hp
  have hp0 : prefixFrame closing52 [a,b] (exitCarry F.reverse 0)=[9,7] := by
    simpa [closing52] using hp.symm
  have hp1 :
      [(a+1)%10+(2+(a+(b+exitCarry F.reverse 0)/10)/10),
       (b+(a+1)/10)%10+(a+(b+exitCarry F.reverse 0)/10)%10]=[9,7] := by
    rcases he with he|he
    all_goals simpa [prefixFrame,closing52,digits,exitCarry,he] using hp0
  simp only [List.cons.injEq] at hp1
  have hc := phase52_nine_seven_scalar a b (exitCarry F.reverse 0)
    ha hb hk hp1.1 hp1.2.1
  exact ⟨a,b,F,rfl,bF,hc.1,hc.2⟩

private theorem phase50_three_zero_scalar (a r B : Nat)
    (ha : a≤18) (hr : r≤1)
    (h0 : a%10+(1+(a+r)/10)=3)
    (h1 : B+(a+r)%10=0) : False := by
  have hl : a/10=0 ∨ a/10=1 := by omega
  have hh : (a+r)/10=0 ∨ (a+r)/10=1 := by omega
  have hdl := Nat.mod_add_div a 10
  have hdh := Nat.mod_add_div (a+r) 10
  rcases hl with hl|hl <;> rcases hh with hh|hh
  all_goals
    rw [hl] at hdl
    rw [hh] at hdh h0
    omega

private theorem phase50_no_prefix30 (A T : List Nat)
    (h50 : Accept closing50 A (3::0::T)) : False := by
  obtain ⟨a,b,F,rfl⟩ : ∃ a b F, A=a::b::F := by
    have hn := accepted_length closing50 A (3::0::T) (by decide) h50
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
  change frameWindow closing50 ([a,b]++F)=[]++(3::0::T)++[2] at hw
  rw [hw] at hp
  have hp0 : prefixFrame closing50 [a,b] (exitCarry F.reverse 1)=[3,0] := by
    simpa [closing50] using hp.symm
  have hp1 :
      [a%10+(1+(a+(b+exitCarry F.reverse 1)/10)/10),
       (b+a/10)%10+(a+(b+exitCarry F.reverse 1)/10)%10]=[3,0] := by
    rcases he with he|he
    all_goals simpa [prefixFrame,closing50,digits,exitCarry,he] using hp0
  simp only [List.cons.injEq] at hp1
  exact phase50_three_zero_scalar a ((b+exitCarry F.reverse 1)/10)
    ((b+a/10)%10) ha hr hp1.1 hp1.2.1

private theorem phase51_prefix61_source (A T : List Nat)
    (h51 : Accept closing51 A (6::1::T)) :
    ∃ F, A=3::0::F ∧ exitCarry F.reverse 0=1 := by
  obtain ⟨a,b,F,rfl⟩ : ∃ a b F, A=a::b::F := by
    have hn := accepted_length closing51 A (6::1::T) (by decide) h51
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
  change frameWindow closing51 ([a,b]++F)=[]++(6::1::T)++[4] at hw
  rw [hw] at hp
  have hp0 : prefixFrame closing51 [a,b] (exitCarry F.reverse 0)=[6,1] := by
    simpa [closing51] using hp.symm
  have hp1 :
      [a%10+(a+(b+exitCarry F.reverse 0)/10)%10,
       (b+a/10)%10+(b+exitCarry F.reverse 0)%10]=[6,1] := by
    simpa [prefixFrame,closing51,digits,exitCarry] using hp0
  simp only [List.cons.injEq] at hp1
  have halt : a<10 := by omega
  have hart : a+(b+exitCarry F.reverse 0)/10<10 := by omega
  have hh := hp1.1
  rw [Nat.mod_eq_of_lt halt,Nat.mod_eq_of_lt hart] at hh
  have hac : a=3 ∧ (b+exitCarry F.reverse 0)/10=0 := by omega
  obtain ⟨rfl,hbq⟩ := hac
  have hblt : b<10 := by omega
  have hbkt : b+exitCarry F.reverse 0<10 := by omega
  have hs := hp1.2.1
  simp only [Nat.reduceDiv,Nat.add_zero] at hs
  rw [Nat.mod_eq_of_lt hblt,Nat.mod_eq_of_lt hbkt] at hs
  have hbc : b=0 ∧ exitCarry F.reverse 0=1 := by omega
  exact ⟨F,by simp [hbc.1],hbc.2⟩

/-- The same three consecutive actual edges eliminate source pair6,1.
Its forced phase51 predecessor3,0 violates the preceding phase50 edge. -/
theorem phases50_to52_prefix97_three_sources (A B C T : List Nat)
    (h50 : Accept closing50 A B) (h51 : Accept closing51 B C)
    (h52 : Accept closing52 C (9::7::T)) :
    ∃ F, bounded F ∧
      (C=6::10::F ∨ C=15::1::F ∨ C=15::10::F) := by
  obtain ⟨a,b,F,rfl,bF,ha,hb⟩ := phase52_prefix97_source_pairs C T h52
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
  · obtain ⟨G,rfl,hG⟩ := phase51_prefix61_source B F h51
    exact False.elim (phase50_no_prefix30 A G h50)
  · exact ⟨F,bF,Or.inl rfl⟩
  · exact ⟨F,bF,Or.inr (Or.inl rfl)⟩
  · exact ⟨F,bF,Or.inr (Or.inr rfl)⟩

/-- The necessary source families apply independently to each original
lap; every intermediate word is the actual word of the same Q. -/
theorem first228_phase53_prefix97_sources
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T : List Nat)
    (h53 : Q ((76*k.val+205)%228)=9::7::T) :
    ∃ F, bounded F ∧
      (Q ((76*k.val+204)%228)=6::10::F ∨
       Q ((76*k.val+204)%228)=15::1::F ∨
       Q ((76*k.val+204)%228)=15::10::F) := by
  let s : Nat := (76*k.val+202)%228
  have hk : k.val<3 := k.isLt
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hs2 : s+2<228 := by dsimp [s]; omega
  have hs3 : s+3<228 := by dsimp [s]; omega
  have hm0 : s%76=50 := by dsimp [s]; omega
  have hm1 : (s+1)%76=51 := by dsimp [s]; omega
  have hm2 : (s+2)%76=52 := by dsimp [s]; omega
  have hr2 : (76*k.val+204)%228=s+2 := by dsimp [s]; omega
  have hr3 : (76*k.val+205)%228=s+3 := by dsimp [s]; omega
  have hn1 : s+1+1=s+2 := by omega
  have hn2 : s+2+1=s+3 := by omega
  have hl := (literal_first228_iff_original Q).mpr h
  have he50 : Accept closing50 (Q s) (Q (s+1)) := by
    simpa only [hm0,table50,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1]
      using hl s hs
  have he51 : Accept closing51 (Q (s+1)) (Q (s+2)) := by
    simpa only [hm1,table51,hn1,Nat.mod_eq_of_lt hs1,Nat.mod_eq_of_lt hs2]
      using hl (s+1) hs1
  have he52 : Accept closing52 (Q (s+2)) (Q (s+3)) := by
    simpa only [hm2,table52,hn2,Nat.mod_eq_of_lt hs2,Nat.mod_eq_of_lt hs3]
      using hl (s+2) hs2
  have ht : Q (s+3)=9::7::T := by simpa only [hr3] using h53
  have he : Accept closing52 (Q (s+2)) (9::7::T) := by
    simpa only [ht] using he52
  have hc := phases50_to52_prefix97_three_sources
    (Q s) (Q (s+1)) (Q (s+2)) T he50 he51 he
  simpa only [hr2] using hc

/-- The surviving original phase59 prefix9,11 route has only these three
actual phase52 source families. This is a necessary condition, not an
existence assertion or a complete exclusion of that route. -/
theorem first228_phase59_prefix911_phase52_sources
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T : List Nat)
    (h59 : Q ((76*k.val+211)%228)=9::11::T) :
    ∃ F, bounded F ∧
      (Q ((76*k.val+204)%228)=6::10::F ∨
       Q ((76*k.val+204)%228)=15::1::F ∨
       Q ((76*k.val+204)%228)=15::10::F) := by
  obtain ⟨u,v,g,J,H,bJ,bH,h55,h54,h53,hrest⟩ :=
    first228_phase59_prefix911_phase53_sources Q h k T h59
  exact first228_phase53_prefix97_sources Q h k (g::H) h53

#print axioms phase52_prefix97_source_pairs
#print axioms phases50_to52_prefix97_three_sources
#print axioms first228_phase53_prefix97_sources
#print axioms first228_phase59_prefix911_phase52_sources
end N228ClosingPrefix85
