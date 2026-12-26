import P196.N228ClosingPrefix85.Phase50ThreePairSources

namespace N228ClosingPrefix85
open N152CarrySeparation NeutralRunInverse TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 4000000

def closing49 : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame := f5

theorem table49 : tableFrame 49=closing49 := rfl

private theorem phase49_two_cell_formula (A T : List Nat) (x y : Nat)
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

private theorem phase49_six_eighteen_scalar (a b k : Nat)
    (ha : a≤18) (hb : b≤18) (hk : k≤1)
    (hq : (a+(b+k)/10)/10=0)
    (h0 : (a+1)%10+(a+(b+k)/10)%10=6)
    (h1 : (b+(a+1)/10)%10+(b+k)%10=18) : False := by
  have hr : (b+k)/10≤1 := by omega
  have halt : a<10 := by omega
  have hart : a+(b+k)/10<10 := by omega
  rw [Nat.mod_eq_of_lt hart] at h0
  have hl : (a+1)/10=0 ∨ (a+1)/10=1 := by omega
  have hda := Nat.mod_add_div (a+1) 10
  have hac : a=2 ∧ (b+k)/10=1 := by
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
  rcases hbq with hbq|hbq
  all_goals
    rw [hbq] at hdb
    omega

/-- The full phase49 edge cannot emit the pair6,18. Its high guard
and the carry of the actual remaining suffix are both retained. -/
theorem phase49_no_prefix618 (A T : List Nat)
    (h49 : Accept closing49 A (6::18::T)) : False := by
  obtain ⟨a,b,F,rfl,bF,ha,hb,hk,hq,h0,h1⟩ :=
    phase49_two_cell_formula A T 6 18 h49
  exact phase49_six_eighteen_scalar a b (exitCarry F.reverse 0)
    ha hb hk hq h0 h1

/-- Every original lap has the same local obstruction at its actual
phase50 word; no equality between the three laps is assumed. -/
theorem first228_phase50_no_prefix618
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T : List Nat)
    (h50 : Q ((76*k.val+202)%228)=6::18::T) : False := by
  let s : Nat := (76*k.val+201)%228
  have hk : k.val<3 := k.isLt
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hm : s%76=49 := by dsimp [s]; omega
  have hn : (76*k.val+202)%228=s+1 := by dsimp [s]; omega
  have hl := (literal_first228_iff_original Q).mpr h
  have he : Accept closing49 (Q s) (Q ((76*k.val+202)%228)) := by
    simpa only [hm,table49,hn,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1,Nat.mod_mod]
      using hl s hs
  have he' : Accept closing49 (Q s) (6::18::T) := by
    simpa only [h50] using he
  exact phase49_no_prefix618 (Q s) T he'

/-- The preceding actual edge removes the6,18 source family without
changing the surviving tails or their already fixed carry correlations. -/
theorem first228_phase53_prefix97_phase50_sources_refined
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
        ((a=6 ∧ b=9 ∧ exitCarry H.reverse 1=0) ∨ (a=15 ∧ b=18)))) := by
  obtain ⟨F,G,H,a,b,bF,bG,bH,h50,hcase⟩ :=
    first228_phase53_prefix97_phase50_sources Q h k T h53
  refine ⟨F,G,H,a,b,bF,bG,bH,h50,?_⟩
  rcases hcase with hc|hc|⟨h52,h51,hcarry,hpairs⟩
  · exact Or.inl hc
  · exact Or.inr (Or.inl hc)
  · rcases hpairs with h69|⟨ha,hb⟩|h1518
    · exact Or.inr (Or.inr ⟨h52,h51,hcarry,Or.inl h69⟩)
    · have hbad : Q ((76*k.val+202)%228)=6::18::H := by
        simpa only [ha,hb] using h50
      exact False.elim (first228_phase50_no_prefix618 Q h k H hbad)
    · exact Or.inr (Or.inr ⟨h52,h51,hcarry,Or.inr h1518⟩)

/-- The original phase59 prefix9,11 route retains the refined source
families separately in all three original laps. -/
theorem first228_phase59_prefix911_phase50_sources_refined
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
        ((a=6 ∧ b=9 ∧ exitCarry H.reverse 1=0) ∨ (a=15 ∧ b=18)))) := by
  obtain ⟨u,v,g,J,H,bJ,bH,h55,h54,h53,hrest⟩ :=
    first228_phase59_prefix911_phase53_sources Q h k T h59
  exact first228_phase53_prefix97_phase50_sources_refined Q h k (g::H) h53

#print axioms phase49_no_prefix618
#print axioms first228_phase50_no_prefix618
#print axioms first228_phase53_prefix97_phase50_sources_refined
#print axioms first228_phase59_prefix911_phase50_sources_refined
end N228ClosingPrefix85
