import P196.N228ClosingPrefix85.Phase59Sources

namespace N228ClosingPrefix85
open N152CarrySeparation NeutralRunInverse TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 4000000

/-- The complete original phase58 frame retains its actual right border5. -/
def closing58 : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame :=
  ⟨1,1,0,[0],[5],[],true,true,[1],[6],[],true,true,[],[5]⟩

theorem table58 : tableFrame 58=closing58 := rfl

private theorem phase58_three_formula (a b c k : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hk : k≤1) :
    prefixFrame closing58 [a,b,c] k =
      [(a+1)%10+(5+(a+(b+(c+k)/10)/10)/10),
       (b+(a+1)/10)%10+(a+(b+(c+k)/10)/10)%10,
       (c+(b+(a+1)/10)/10)%10+(b+(c+k)/10)%10] := by
  have hq : (c+k)/10≤1 := by omega
  have hr : (b+(c+k)/10)/10≤1 := by omega
  have he : (a+(b+(c+k)/10)/10)/10=0 ∨
      (a+(b+(c+k)/10)/10)/10=1 := by omega
  rcases he with he|he <;> simp [prefixFrame,closing58,digits,exitCarry,he]

private theorem phase58_head_nine (a r : Nat)
    (ha : a≤18) (hr : r≤1)
    (h : (a+1)%10+(5+(a+r)/10)=9) : a=3 ∨ a=12 := by
  have hd := Nat.mod_add_div (a+1) 10
  have hl : (a+1)/10=0 ∨ (a+1)/10=1 := by omega
  have hh : (a+r)/10=0 ∨ (a+r)/10=1 := by omega
  rcases hl with hl|hl <;> rcases hh with hh|hh
  all_goals
    rw [hl] at hd
    rw [hh] at h
    omega

private theorem phase58_pair_nine_thirteen (a b q : Nat)
    (ha : a≤18) (hb : b≤18) (hq : q≤1)
    (h0 : (a+1)%10+(5+(a+(b+q)/10)/10)=9)
    (h1 : (b+(a+1)/10)%10+(a+(b+q)/10)%10=13) :
    a=3 ∧ b=9 ∧ q=1 := by
  have hr : (b+q)/10≤1 := by omega
  have hrc : (b+q)/10=0 ∨ (b+q)/10=1 := by omega
  rcases phase58_head_nine a ((b+q)/10) ha hr h0 with rfl|rfl
  · have hm : b%10≤9 := by omega
    rcases hrc with hz|ho
    · simp only [hz,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] at h1
      omega
    · simp only [ho,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] at h1
      have hd := Nat.mod_add_div b 10
      have hbd : b/10=0 ∨ b/10=1 := by omega
      have hb9 : b=9 := by
        rcases hbd with hbd|hbd <;> rw [hbd] at hd <;> omega
      exact ⟨rfl,hb9,by omega⟩
  · have hm : (b+1)%10≤9 := by omega
    rcases hrc with hrc|hrc <;>
      simp only [hrc,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] at h1 <;>
      omega

/-- A physical phase58 target beginning9,13 has third cell at most9.
The same source remainder and its reverse-input1 carry are retained. -/
theorem phase58_prefix913_source (P T : List Nat) (x : Nat)
    (h58 : Accept closing58 P (9::13::x::T)) :
    ∃ c F, P=3::9::c::F ∧ c≤18 ∧ bounded F ∧
      exitCarry (c::F).reverse 1=1 ∧ x=c%10 := by
  obtain ⟨a,b,c,F,rfl⟩ : ∃ a b c F, P=a::b::c::F := by
    have hn := accepted_length closing58 P (9::13::x::T) (by decide) h58
    cases P with
    | nil => simp at hn
    | cons a P =>
      cases P with
      | nil => simp at hn
      | cons b P =>
        cases P with
        | nil => simp at hn
        | cons c F => exact ⟨a,b,c,F,rfl⟩
  have ha : a≤18 := h58.1 a (by simp)
  have hb : b≤18 := h58.1 b (by simp)
  have hc : c≤18 := h58.1 c (by simp)
  have bF : bounded F := fun v hv => h58.1 v (by simp [hv])
  have hk : exitCarry F.reverse 1≤1 := exit_bound F.reverse 1 (by decide)
    (fun v hv => bF v (List.mem_reverse.mp hv))
  have hq : (c+exitCarry F.reverse 1)/10≤1 := by omega
  have hp := take_window_prefix closing58 [a,b,c] F
  have hw := h58.2.2.1
  change frameWindow closing58 ([a,b,c]++F)=[]++(9::13::x::T)++[5] at hw
  rw [hw] at hp
  have hp' : prefixFrame closing58 [a,b,c] (exitCarry F.reverse 1)=[9,13,x] := by
    simpa [closing58] using hp.symm
  rw [phase58_three_formula a b c _ ha hb hc hk] at hp'
  simp only [List.cons.injEq] at hp'
  obtain ⟨rfl,rfl,hq1⟩ := phase58_pair_nine_thirteen a b
    ((c+exitCarry F.reverse 1)/10) ha hb hq hp'.1 hp'.2.1
  have hc1 : exitCarry (c::F).reverse 1=1 := by
    simpa only [high_cons] using hq1
  have hx : x=c%10 := by simpa [hq1] using hp'.2.2.1.symm
  exact ⟨c,F,rfl,hc,bF,hc1,hx⟩

theorem phase58_no_prefix91314 (P T : List Nat)
    (h58 : Accept closing58 P (9::13::14::T)) : False := by
  obtain ⟨c,F,hP,hc,bF,hcarry,hx⟩ := phase58_prefix913_source P T 14 h58
  have hm : c%10≤9 := by omega
  omega

/-- The actual phase58 edge eliminates the source9 branch from the
adjacent phase59/60 restrictions into17,17. All surviving tails remain
attached to their original words. -/
theorem phase58_phase60_prefix1717_sources
    (P R S T : List Nat) (x : Nat)
    (h58 : Accept closing58 P R)
    (h59 : Accept closing59 R S)
    (h60 : Accept closing60 S (17::17::x::T)) :
    ∃ F G, bounded F ∧ bounded G ∧ S=9::7::9::F ∧
      exitCarry F.reverse 1=1 ∧ exitCarry G.reverse 0=0 ∧
      (R=14::13::4::G ∨ R=14::13::9::G) := by
  obtain ⟨F,G,bF,bG,hS,hF,hG,hR⟩ :=
    phase59_phase60_prefix1717_sources R S T x h59 h60
  rcases hR with h9|h4|h14
  · have he : Accept closing58 P (9::13::14::G) := by
      simpa only [h9] using h58
    exact (phase58_no_prefix91314 P G he).elim
  · exact ⟨F,G,bF,bG,hS,hF,hG,Or.inl h4⟩
  · exact ⟨F,G,bF,bG,hS,hF,hG,Or.inr h14⟩

/-- The three physical edges at phases58,59,60 of each independent
original lap force the same two surviving phase59 triples. -/
theorem first228_phase61_prefix1717_no_source9
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T : List Nat) (x : Nat)
    (h61 : Q ((76*k.val+213)%228)=17::17::x::T) :
    ∃ F G, bounded F ∧ bounded G ∧
      Q ((76*k.val+212)%228)=9::7::9::F ∧
      exitCarry F.reverse 1=1 ∧ exitCarry G.reverse 0=0 ∧
      (Q ((76*k.val+211)%228)=14::13::4::G ∨
       Q ((76*k.val+211)%228)=14::13::9::G) := by
  let s : Nat := (76*k.val+210)%228
  have hk : k.val<3 := k.isLt
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hs2 : s+2<228 := by dsimp [s]; omega
  have hs3 : s+3<228 := by dsimp [s]; omega
  have hm0 : s%76=58 := by dsimp [s]; omega
  have hm1 : (s+1)%76=59 := by dsimp [s]; omega
  have hm2 : (s+2)%76=60 := by dsimp [s]; omega
  have hr1 : (76*k.val+211)%228=s+1 := by dsimp [s]; omega
  have hr2 : (76*k.val+212)%228=s+2 := by dsimp [s]; omega
  have hr3 : (76*k.val+213)%228=s+3 := by dsimp [s]; omega
  have hn1 : s+1+1=s+2 := by omega
  have hn2 : s+2+1=s+3 := by omega
  have hl := (literal_first228_iff_original Q).mpr h
  have he58 : Accept closing58 (Q s) (Q (s+1)) := by
    simpa only [hm0,table58,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1]
      using hl s hs
  have he59 : Accept closing59 (Q (s+1)) (Q (s+2)) := by
    simpa only [hm1,table59,hn1,Nat.mod_eq_of_lt hs1,Nat.mod_eq_of_lt hs2]
      using hl (s+1) hs1
  have he60 : Accept closing60 (Q (s+2)) (Q (s+3)) := by
    simpa only [hm2,table60,hn2,Nat.mod_eq_of_lt hs2,Nat.mod_eq_of_lt hs3]
      using hl (s+2) hs2
  have ht : Q (s+3)=17::17::x::T := by simpa only [hr3] using h61
  have he : Accept closing60 (Q (s+2)) (17::17::x::T) := by
    simpa only [ht] using he60
  simpa only [hr1,hr2] using
    phase58_phase60_prefix1717_sources (Q s) (Q (s+1)) (Q (s+2)) T x he58 he59 he

#print axioms phase58_prefix913_source
#print axioms phase58_no_prefix91314
#print axioms phase58_phase60_prefix1717_sources
#print axioms first228_phase61_prefix1717_no_source9
end N228ClosingPrefix85
