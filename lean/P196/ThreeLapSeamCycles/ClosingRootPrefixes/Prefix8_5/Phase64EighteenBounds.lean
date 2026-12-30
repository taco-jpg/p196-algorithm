import P196.ThreeLapSeamCycles.ClosingRootPrefixes.Prefix8_5.Phase62ThirdBounds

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

private theorem phase63_second_ten (b q : Nat)
    (hb : b≤18) (hq : q≤1) (hp : (b+q)/10=1)
    (hs : b%10+(b+q)%10=10) : b=15 ∧ q=0 := by
  have hd := Nat.mod_add_div b 10
  have he := Nat.mod_add_div (b+q) 10
  rw [hp] at he
  have hbd : b/10=0 ∨ b/10=1 := by omega
  rcases hbd with hbd | hbd
  · rw [hbd] at hd
    omega
  · rw [hbd] at hd
    omega

private theorem phase63_third_after_ten (c k : Nat)
    (hc : c≤14) (hk : k≤1) (hcarry : (c+k)/10=1) :
    (c+1)%10+(c+k)%10≤10 := by
  have hc9 : 9≤c := by omega
  by_cases hc10 : 10≤c
  · have hq : (c+1)/10=1 := by omega
    have hd := Nat.mod_add_div (c+1) 10
    have he := Nat.mod_add_div (c+k) 10
    rw [hq] at hd
    rw [hcarry] at he
    omega
  · have hc' : c=9 := by omega
    subst c
    have hk' : k=1 := by omega
    subst k
    simp

private theorem phase63_third_after_fifteen (c k : Nat)
    (hc : 8≤c) (hk : k≤1) (hcarry : (c+k)/10=0) :
    (c+1)%10+(c+k)%10=9 ∨
      (c+1)%10+(c+k)%10=17 ∨ (c+1)%10+(c+k)%10=18 := by
  have hc' : c=8 ∨ c=9 := by omega
  rcases hc' with rfl | rfl
  · have hk' : k=0 ∨ k=1 := by omega
    rcases hk' with rfl | rfl <;> simp
  · have hk' : k=0 := by omega
    subst k
    simp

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

/-- Two consecutive actual edges bound the phase64 third cell after18,1.
The preceding phase62 bound is applied to the same phase63 source word
8,10,c,F. The reverse-input0 carry of c::F is1; F supplies its own actual carry. -/
theorem phase63_prefix181_third_bound (P R T : List Nat) (x : Nat)
    (h62 : Accept closing62 P R)
    (h63 : Accept f5 R (18::1::x::T)) : x≤10 := by
  obtain ⟨b,c,F,bF,hR,hb,hc,hk,hp,hs,ht⟩ :=
    phase63_prefix18_data R T 1 x h63
  have hq : (c+exitCarry F.reverse 0)/10≤1 := by omega
  obtain ⟨hb10,hq1⟩ := phase63_second_one b
    ((c+exitCarry F.reverse 0)/10) hb hq hp hs
  subst b
  have he62 : Accept closing62 P (8::10::c::F) := by
    simpa only [hR] using h62
  have hc14 := phase62_prefix810_third_bound P F c he62
  have ht' : (c+1)%10+(c+exitCarry F.reverse 0)%10=x := by
    simpa using ht
  calc
    x = (c+1)%10+(c+exitCarry F.reverse 0)%10 := ht'.symm
    _ ≤10 := phase63_third_after_ten c (exitCarry F.reverse 0) hc14 hk hq1

/-- The same two edges restrict the third cell after18,10 to9,17,18.
The actual phase63 source is8,15,c,F, and the reverse-input0 carry of c::F is0. -/
theorem phase63_prefix1810_third_cases (P R T : List Nat) (x : Nat)
    (h62 : Accept closing62 P R)
    (h63 : Accept f5 R (18::10::x::T)) : x=9 ∨ x=17 ∨ x=18 := by
  obtain ⟨b,c,F,bF,hR,hb,hc,hk,hp,hs,ht⟩ :=
    phase63_prefix18_data R T 10 x h63
  have hq : (c+exitCarry F.reverse 0)/10≤1 := by omega
  obtain ⟨hb15,hq0⟩ := phase63_second_ten b
    ((c+exitCarry F.reverse 0)/10) hb hq hp hs
  subst b
  have he62 : Accept closing62 P (8::15::c::F) := by
    simpa only [hR] using h62
  have hc8 := phase62_prefix815_third_bound P F c he62
  have ht' : (c+1)%10+(c+exitCarry F.reverse 0)%10=x := by
    simpa using ht
  have hx := phase63_third_after_fifteen c (exitCarry F.reverse 0) hc8 hk hq0
  simpa only [ht'] using hx

/-- Each independent original lap uses its own phase62, phase63 and phase64
words. This interface requires no leading-pair condition or width bound. -/
theorem first228_phase64_eighteen_third_bounds (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat)
    (b x : Nat) (hb : b=1 ∨ b=10)
    (h64 : Q ((76*k.val+216)%228)=18::b::x::T) :
    (b=1 ∧ x≤10) ∨ (b=10 ∧ (x=9 ∨ x=17 ∨ x=18)) := by
  let s : Nat := (76*k.val+214)%228
  have hk : k.val<3 := k.isLt
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hs2 : s+2<228 := by dsimp [s]; omega
  have hm0 : s%76=62 := by dsimp [s]; omega
  have hm1 : (s+1)%76=63 := by dsimp [s]; omega
  have ha1 : s+1+1=s+2 := by omega
  have hr : (76*k.val+216)%228=s+2 := by dsimp [s]; omega
  have hy : Q (s+2)=18::b::x::T := by simpa only [hr] using h64
  have hl := (literal_first228_iff_original Q).mpr h
  have he62 : Accept closing62 (Q s) (Q (s+1)) := by
    simpa only [hm0,table62,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1] using hl s hs
  have he63 : Accept f5 (Q (s+1)) (18::b::x::T) := by
    simpa only [hm1,table63,Nat.mod_eq_of_lt hs1,ha1,Nat.mod_eq_of_lt hs2,hy]
      using hl (s+1) hs1
  rcases hb with rfl | rfl
  · exact Or.inl ⟨rfl,phase63_prefix181_third_bound (Q s) (Q (s+1)) T x he62 he63⟩
  · exact Or.inr ⟨rfl,phase63_prefix1810_third_cases (Q s) (Q (s+1)) T x he62 he63⟩

#print axioms phase63_prefix181_third_bound
#print axioms phase63_prefix1810_third_cases
#print axioms first228_phase64_eighteen_third_bounds
end N228ClosingPrefix85
