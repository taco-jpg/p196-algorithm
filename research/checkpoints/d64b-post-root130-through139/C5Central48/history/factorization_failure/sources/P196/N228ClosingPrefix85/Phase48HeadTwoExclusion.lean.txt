import P196.N228ClosingPrefix85.Phase49NoSixEighteen

namespace N228ClosingPrefix85
open N152CarrySeparation NeutralRunInverse TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 4000000

def closing48 : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame :=
  ⟨1,1,0,[0],[1],[],true,true,[1],[2],[],true,true,[],[5]⟩

theorem table48 : tableFrame 48=closing48 := rfl

private theorem phase48_no_head0 (A T : List Nat)
    (h48 : Accept closing48 A (0::T)) : False := by
  obtain ⟨a,F,rfl⟩ : ∃ a F, A=a::F := by
    have hn := accepted_length closing48 A (0::T) (by decide) h48
    cases A with
    | nil => simp at hn
    | cons a F => exact ⟨a,F,rfl⟩
  have ha : a≤18 := h48.1 a (by simp)
  have bF : bounded F := fun z hz => h48.1 z (by simp [hz])
  have hk : exitCarry F.reverse 1≤1 :=
    exit_bound _ 1 (by decide) (fun x hx => bF x (List.mem_reverse.mp hx))
  have he : (a+exitCarry F.reverse 1)/10=0 ∨
      (a+exitCarry F.reverse 1)/10=1 := by omega
  have hp := take_window_prefix closing48 [a] F
  have hw := h48.2.2.1
  change frameWindow closing48 ([a]++F)=[]++(0::T)++[5] at hw
  rw [hw] at hp
  have hp0 : prefixFrame closing48 [a] (exitCarry F.reverse 1)=[0] := by
    simpa [closing48] using hp.symm
  have hp1 : [(a+1)%10+(1+(a+exitCarry F.reverse 1)/10)]=[0] := by
    rcases he with he|he
    all_goals simpa [prefixFrame,closing48,digits,exitCarry,he] using hp0
  simp only [List.cons.injEq] at hp1
  omega

private theorem phase49_head2_source (A T : List Nat)
    (h49 : Accept closing49 A (2::T)) :
    ∃ F, A=0::F ∧ bounded F ∧ exitCarry F.reverse 0=1 := by
  obtain ⟨a,F,rfl⟩ : ∃ a F, A=a::F := by
    have hn := accepted_length closing49 A (2::T) (by decide) h49
    cases A with
    | nil => simp at hn
    | cons a F => exact ⟨a,F,rfl⟩
  have ha : a≤18 := h49.1 a (by simp)
  have bF : bounded F := fun z hz => h49.1 z (by simp [hz])
  have hk : exitCarry F.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun x hx => bF x (List.mem_reverse.mp hx))
  have hhi : exitCarry (a::F).reverse 0=0 := by
    by_cases hz : exitCarry (a::F).reverse 0=0
    · exact hz
    · have hg := h49.2.1
      change (if exitCarry (a::F).reverse 0=0 then true else false)=true at hg
      rw [if_neg hz] at hg
      cases hg
  have hq : (a+exitCarry F.reverse 0)/10=0 := by
    simpa only [high_cons] using hhi
  have hp := take_window_prefix closing49 [a] F
  have hw := h49.2.2.1
  change frameWindow closing49 ([a]++F)=[]++(2::T)++[10] at hw
  rw [hw] at hp
  have hp0 : prefixFrame closing49 [a] (exitCarry F.reverse 0)=[2] := by
    simpa [closing49,f5] using hp.symm
  have hp1 : [(a+1)%10+(a+exitCarry F.reverse 0)%10]=[2] := by
    simpa [prefixFrame,closing49,f5,digits,exitCarry] using hp0
  simp only [List.cons.injEq] at hp1
  have h0 := hp1.1
  have hart : a+exitCarry F.reverse 0<10 := by omega
  rw [Nat.mod_eq_of_lt hart] at h0
  have hl : (a+1)/10=0 ∨ (a+1)/10=1 := by omega
  have hda := Nat.mod_add_div (a+1) 10
  have hac : a=0 ∧ exitCarry F.reverse 0=1 := by
    rcases hl with hl|hl
    all_goals
      rw [hl] at hda
      omega
  exact ⟨F,by simp [hac.1],bF,hac.2⟩

/-- The actual phase48 target cannot be the zero-headed source forced
by a phase49 target beginning with2. Both complete edges are retained. -/
theorem phases48_49_no_head2 (A B T : List Nat)
    (h48 : Accept closing48 A B) (h49 : Accept closing49 B (2::T)) : False := by
  obtain ⟨F,rfl,bF,hcarry⟩ := phase49_head2_source B T h49
  exact phase48_no_head0 A F h48

/-- No actual phase50 word in any of the three original laps begins
with2. The predecessor words are taken from the same original Q. -/
theorem first228_phase50_no_head2
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T : List Nat)
    (h50 : Q ((76*k.val+202)%228)=2::T) : False := by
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
  have ht : Q (s+2)=2::T := by simpa only [hr] using h50
  have he49' : Accept closing49 (Q (s+1)) (2::T) := by
    simpa only [ht] using he49
  exact phases48_49_no_head2 (Q s) (Q (s+1)) T he48 he49'

/-- The6,10 intermediate family now has actual phase50 head11.
Every other surviving pair, suffix, and carry correlation is preserved. -/
theorem first228_phase53_prefix97_phase50_head_refined
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T : List Nat)
    (h53 : Q ((76*k.val+205)%228)=9::7::T) :
    ∃ F G H a b, bounded F ∧ bounded G ∧ bounded H ∧
      Q ((76*k.val+202)%228)=a::b::H ∧
      ((Q ((76*k.val+204)%228)=6::10::F ∧
        Q ((76*k.val+203)%228)=3::5::G ∧ exitCarry G.reverse 0=0 ∧
        a=11 ∧ (b=3 ∨ b=12)) ∨
       (Q ((76*k.val+204)%228)=15::1::F ∧
        Q ((76*k.val+203)%228)=7::10::G ∧ exitCarry G.reverse 0=1 ∧
        (a=6 ∨ a=15) ∧ (b=4 ∨ b=13)) ∨
       (Q ((76*k.val+204)%228)=15::10::F ∧
        Q ((76*k.val+203)%228)=7::15::G ∧ exitCarry G.reverse 0=0 ∧
        ((a=6 ∧ b=9 ∧ exitCarry H.reverse 1=0) ∨ (a=15 ∧ b=18)))) := by
  obtain ⟨F,G,H,a,b,bF,bG,bH,h50,hcase⟩ :=
    first228_phase53_prefix97_phase50_sources_refined Q h k T h53
  refine ⟨F,G,H,a,b,bF,bG,bH,h50,?_⟩
  rcases hcase with ⟨h52,h51,hcarry,ha,hb⟩|hc|hc
  · rcases ha with ha|ha
    · have hbad : Q ((76*k.val+202)%228)=2::b::H := by
        simpa only [ha] using h50
      exact False.elim (first228_phase50_no_head2 Q h k (b::H) hbad)
    · exact Or.inl ⟨h52,h51,hcarry,ha,hb⟩
  · exact Or.inr (Or.inl hc)
  · exact Or.inr (Or.inr hc)

/-- The original phase59 prefix9,11 route inherits the strict source
reduction without identifying any two of its original laps. -/
theorem first228_phase59_prefix911_phase50_head_refined
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T : List Nat)
    (h59 : Q ((76*k.val+211)%228)=9::11::T) :
    ∃ F G H a b, bounded F ∧ bounded G ∧ bounded H ∧
      Q ((76*k.val+202)%228)=a::b::H ∧
      ((Q ((76*k.val+204)%228)=6::10::F ∧
        Q ((76*k.val+203)%228)=3::5::G ∧ exitCarry G.reverse 0=0 ∧
        a=11 ∧ (b=3 ∨ b=12)) ∨
       (Q ((76*k.val+204)%228)=15::1::F ∧
        Q ((76*k.val+203)%228)=7::10::G ∧ exitCarry G.reverse 0=1 ∧
        (a=6 ∨ a=15) ∧ (b=4 ∨ b=13)) ∨
       (Q ((76*k.val+204)%228)=15::10::F ∧
        Q ((76*k.val+203)%228)=7::15::G ∧ exitCarry G.reverse 0=0 ∧
        ((a=6 ∧ b=9 ∧ exitCarry H.reverse 1=0) ∨ (a=15 ∧ b=18)))) := by
  obtain ⟨u,v,g,J,H,bJ,bH,h55,h54,h53,hrest⟩ :=
    first228_phase59_prefix911_phase53_sources Q h k T h59
  exact first228_phase53_prefix97_phase50_head_refined Q h k (g::H) h53

#print axioms phases48_49_no_head2
#print axioms first228_phase50_no_head2
#print axioms first228_phase53_prefix97_phase50_head_refined
#print axioms first228_phase59_prefix911_phase50_head_refined
end N228ClosingPrefix85
