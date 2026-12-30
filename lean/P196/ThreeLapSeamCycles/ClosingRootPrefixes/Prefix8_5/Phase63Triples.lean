import P196.ThreeLapSeamCycles.ClosingRootPrefixes.Prefix8_5.Phase63Source

namespace N228ClosingPrefix85
open N152CarrySeparation NeutralRunInverse NeutralEvenBarrier TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N228ClosingPrefix N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem phase63_second_one (b q : Nat)
    (hb : b≤18) (hq : q≤1) (hp : (b+q)/10=1)
    (hs : b%10+(b+q)%10=1) : b=10 ∧ q=1 := by
  have hd := Nat.mod_add_div b 10
  have he := Nat.mod_add_div (b+q) 10
  rw [hp] at he
  have hbd : b/10=0 ∨ b/10=1 := by omega
  rcases hbd with hbd | hbd
  · rw [hbd] at hd
    omega
  · rw [hbd] at hd
    omega

private theorem phase63_prefix8_formula (b c k : Nat) :
    prefixFrame f5 [8,b,c] k =
      [9+(8+(b+(c+k)/10)/10)%10,
       b%10+(b+(c+k)/10)%10,
       (c+b/10)%10+(c+k)%10] := by
  simp [prefixFrame,f5,digits,exitCarry]

private theorem phase63_prefix18_data (P T : List Nat) (y z : Nat)
    (h63 : Accept f5 P (18::y::z::T)) :
    ∃ b c F, bounded F ∧ P=8::b::c::F ∧ b≤18 ∧ c≤18 ∧
      exitCarry F.reverse 0≤1 ∧
      (b+(c+exitCarry F.reverse 0)/10)/10=1 ∧
      b%10+(b+(c+exitCarry F.reverse 0)/10)%10=y ∧
      (c+b/10)%10+(c+exitCarry F.reverse 0)%10=z := by
  obtain ⟨A,bA,rfl,hcarry⟩ := phase63_head18_preimage P (y::z::T) h63
  obtain ⟨b,c,F,rfl⟩ : ∃ b c F, A=b::c::F := by
    have hn := accepted_length f5 (8::A) (18::y::z::T) (by decide) h63
    cases A with
    | nil => simp at hn
    | cons b A =>
      cases A with
      | nil => simp at hn
      | cons c F => exact ⟨b,c,F,rfl⟩
  have hb : b≤18 := h63.1 b (by simp)
  have hc : c≤18 := h63.1 c (by simp)
  have bF : bounded F := fun v hv => h63.1 v (by simp [hv])
  have hk : exitCarry F.reverse 0≤1 := exit_bound F.reverse 0 (by decide)
    (fun v hv => bF v (List.mem_reverse.mp hv))
  have hcarry' : (b+(c+exitCarry F.reverse 0)/10)/10=1 := by
    simpa [List.reverse_cons,exit_append,exitCarry] using hcarry
  have hp := take_window_prefix f5 [8,b,c] F
  have hw := h63.2.2.1
  change frameWindow f5 ([8,b,c]++F)=[]++(18::y::z::T)++[10] at hw
  rw [hw] at hp
  have hp' : prefixFrame f5 [8,b,c] (exitCarry F.reverse 0)=[18,y,z] := by
    simpa [f5] using hp.symm
  rw [phase63_prefix8_formula] at hp'
  simp only [List.cons.injEq] at hp'
  exact ⟨b,c,F,bF,rfl,hb,hc,hk,hcarry',hp'.2.1,hp'.2.2.1⟩

private theorem third63_two_seven (c k x : Nat)
    (hc : c≤18) (hk : k≤1) (hcarry : (c+k)/10=1)
    (hx : x=2 ∨ x=7)
    (ht : (c+1)%10+(c+k)%10=x) :
    (x=2 ∧ c=10 ∧ k=1) ∨ (x=7 ∧ c=13 ∧ k=0) := by
  have hc9 : 9≤c := by omega
  by_cases hc10 : 10≤c
  · have hq : (c+1)/10=1 := by omega
    have hd := Nat.mod_add_div (c+1) 10
    have he := Nat.mod_add_div (c+k) 10
    rw [hq] at hd
    rw [hcarry] at he
    rcases hx with rfl|rfl <;> omega
  · have hc' : c=9 := by omega
    subst c
    have hk' : k=1 := by omega
    subst k
    rcases hx with rfl|rfl <;> simp at ht

/-- The actual phase63 preimages of18,1,2 and18,1,7 retain the same
physical remainder and its respective reverse-input0 carry1 or0. -/
theorem phase63_prefix181_two_seven_preimages (P T : List Nat) (x : Nat)
    (hx : x=2 ∨ x=7)
    (h63 : Accept f5 P (18::1::x::T)) :
    ∃ F, bounded F ∧
      ((x=2 ∧ P=8::10::10::F ∧ exitCarry F.reverse 0=1) ∨
       (x=7 ∧ P=8::10::13::F ∧ exitCarry F.reverse 0=0)) := by
  obtain ⟨b,c,F,bF,hP,hb,hc,hk,hp,hs,ht⟩ :=
    phase63_prefix18_data P T 1 x h63
  have hq : (c+exitCarry F.reverse 0)/10≤1 := by omega
  obtain ⟨rfl,hq1⟩ :=
    phase63_second_one b ((c+exitCarry F.reverse 0)/10) hb hq hp hs
  have ht' : (c+1)%10+(c+exitCarry F.reverse 0)%10=x := by
    simpa using ht
  have hh := third63_two_seven c (exitCarry F.reverse 0) x hc hk hq1 hx ht'
  refine ⟨F,bF,?_⟩
  rcases hh with ⟨rfl,rfl,hk1⟩|⟨rfl,rfl,hk0⟩
  · exact Or.inl ⟨rfl,hP,hk1⟩
  · exact Or.inr ⟨rfl,hP,hk0⟩

/-- The same preimages hold at the phase63 source of each independent
original lap. No leading85 or fixed-width premise is imposed. -/
theorem first228_phase64_181_two_seven_preimages (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat)
    (x : Nat) (hx : x=2 ∨ x=7)
    (h64 : Q ((76*k.val+216)%228)=18::1::x::T) :
    ∃ F, bounded F ∧
      ((x=2 ∧ Q ((76*k.val+215)%228)=8::10::10::F ∧ exitCarry F.reverse 0=1) ∨
       (x=7 ∧ Q ((76*k.val+215)%228)=8::10::13::F ∧ exitCarry F.reverse 0=0)) := by
  let s : Nat := (76*k.val+215)%228
  have hk : k.val<3 := k.isLt
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hm : s%76=63 := by dsimp [s]; omega
  have hr : (76*k.val+216)%228=s+1 := by dsimp [s]; omega
  have hy : Q (s+1)=18::1::x::T := by simpa only [hr] using h64
  have hl := (literal_first228_iff_original Q).mpr h
  have he : Accept f5 (Q s) (18::1::x::T) := by
    simpa only [hm,table63,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1,hy]
      using hl s hs
  exact phase63_prefix181_two_seven_preimages (Q s) T x hx he

#print axioms phase63_prefix181_two_seven_preimages
#print axioms first228_phase64_181_two_seven_preimages
end N228ClosingPrefix85
