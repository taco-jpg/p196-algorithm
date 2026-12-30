import P196.ThreeLapSeamCycles.ClosingRootPrefixes.Prefix8_5.Phase63Source

namespace N228ClosingPrefix85
open N152CarrySeparation NeutralRunInverse NeutralEvenBarrier TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N228ClosingPrefix N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def closing62 : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame :=
  ⟨1,1,0,[0],[1],[],true,true,[1],[2],[],true,true,[],[5]⟩

theorem table62 : tableFrame 62=closing62 := rfl

private theorem source_two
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

private theorem prefix_two
    (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame)
    (a b x y : Nat) (A T : List Nat) (hf : f.targetLeft=[])
    (h : Accept f (a::b::A) (x::y::T)) :
    prefixFrame f [a,b] (exitCarry A.reverse f.highIn)=[x,y] := by
  have hp := take_window_prefix f [a,b] A
  have hw := h.2.2.1
  change frameWindow f ([a,b]++A)=f.targetLeft++(x::y::T)++f.targetRight at hw
  rw [hw] at hp
  simpa [hf] using hp.symm

private theorem formula62_two (a b k : Nat)
    (ha : a≤18) (hb : b≤18) (hk : k≤1) :
    prefixFrame closing62 [a,b] k =
      [(a+1)%10+(1+(a+(b+k)/10)/10),
       (b+(a+1)/10)%10+(a+(b+k)/10)%10] := by
  have hbq : (b+k)/10≤1 := by omega
  have haq : (a+(b+k)/10)/10=0 ∨ (a+(b+k)/10)/10=1 := by omega
  rcases haq with haq|haq <;>
    simp [prefixFrame,closing62,digits,exitCarry,haq]

private theorem formula63_two (a b k : Nat) :
    prefixFrame f5 [a,b] k =
      [(a+1)%10+(a+(b+k)/10)%10,
       (b+(a+1)/10)%10+(b+k)%10] := by
  simp [prefixFrame,f5,digits,exitCarry]

private theorem head62_cases (a p x : Nat)
    (ha : a≤18) (hp : p≤1)
    (hx : x=4 ∨ x=8 ∨ x=9)
    (h0 : (a+1)%10+(1+(a+p)/10)=x) :
    (x=4 ∧ (a=2 ∨ a=11)) ∨
      (x=8 ∧ (a=6 ∨ a=15)) ∨
      (x=9 ∧ (a=7 ∨ a=16)) := by
  have hq : (a+1)/10=0 ∨ (a+1)/10=1 := by omega
  have hg : (a+p)/10=0 ∨ (a+p)/10=1 := by omega
  have hl := Nat.mod_add_div (a+1) 10
  have hr := Nat.mod_add_div (a+p) 10
  rcases hx with rfl|rfl|rfl
  all_goals rcases hq with hq|hq
  all_goals rcases hg with hg|hg
  all_goals rw [hq] at hl
  all_goals rw [hg] at hr h0
  all_goals omega

private theorem pair62_bounds (a b k x y : Nat)
    (ha : a≤18) (hb : b≤18) (hk : k≤1)
    (hx : x=4 ∨ x=8 ∨ x=9)
    (h0 : (a+1)%10+(1+(a+(b+k)/10)/10)=x)
    (h1 : (b+(a+1)/10)%10+(a+(b+k)/10)%10=y) :
    (x=4 ∧ 1≤y) ∨ (x=8 ∧ y≤16) ∨ (x=9 ∧ 6≤y) := by
  have hp : (b+k)/10≤1 := by omega
  have hpc : (b+k)/10=0 ∨ (b+k)/10=1 := by omega
  have hm : (b+(a+1)/10)%10<10 := Nat.mod_lt _ (by decide)
  rcases head62_cases a ((b+k)/10) x ha hp hx h0 with
    ⟨rfl,haa⟩|⟨rfl,haa⟩|⟨rfl,haa⟩
  · apply Or.inl
    refine ⟨rfl,?_⟩
    rcases haa with rfl|rfl
    all_goals rcases hpc with hpc|hpc
    all_goals
      simp only [hpc,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] at h1 hm
      omega
  · apply Or.inr
    apply Or.inl
    refine ⟨rfl,?_⟩
    rcases haa with rfl|rfl
    all_goals rcases hpc with hpc|hpc
    all_goals
      simp only [hpc,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] at h1 hm
      omega
  · apply Or.inr
    apply Or.inr
    refine ⟨rfl,?_⟩
    rcases haa with rfl|rfl
    all_goals rcases hpc with hpc|hpc
    all_goals
      simp only [hpc,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] at h1 hm
      omega

/-- Necessary second-cell bounds at the actual phase62 output. The carry
comes from the same finite source remainder, including an empty remainder;
the complete phase62 border remains in the Accept hypothesis. -/
theorem phase62_pair_bounds (P T : List Nat) (x y : Nat)
    (hx : x=4 ∨ x=8 ∨ x=9)
    (h62 : Accept closing62 P (x::y::T)) :
    (x=4 ∧ 1≤y) ∨ (x=8 ∧ y≤16) ∨ (x=9 ∧ 6≤y) := by
  obtain ⟨a,b,F,rfl⟩ := source_two closing62 P T x y (by decide) h62
  have ha := h62.1 a (by simp)
  have hb := h62.1 b (by simp)
  have bF : bounded F := fun v hv => h62.1 v (by simp [hv])
  have hk : exitCarry F.reverse 1≤1 := exit_bound F.reverse 1 (by decide)
    (fun v hv => bF v (List.mem_reverse.mp hv))
  have hp := prefix_two closing62 a b x y F T rfl h62
  change prefixFrame closing62 [a,b] (exitCarry F.reverse 1)=[x,y] at hp
  rw [formula62_two a b _ ha hb hk] at hp
  simp only [List.cons.injEq] at hp
  exact pair62_bounds a b _ x y ha hb hk hx hp.1 hp.2.1

private theorem second63_nine_one (a b k : Nat)
    (ha : a=4 ∨ a=9) (hb : b≤18) (hk : k≤1)
    (hgate : (b+k)/10=0)
    (h1 : (b+(a+1)/10)%10+(b+k)%10=1) : b=0 := by
  have hb9 : b≤9 := by omega
  have hq : b/10=0 := by omega
  have hq1 : (b+1)/10=0 ∨ (b+1)/10=1 := by omega
  have hd0 := Nat.mod_add_div b 10
  have hd1 := Nat.mod_add_div (b+1) 10
  have hdk := Nat.mod_add_div (b+k) 10
  rw [hq] at hd0
  rw [hgate] at hdk
  rcases ha with rfl|rfl
  all_goals rcases hq1 with hq1|hq1
  all_goals rw [hq1] at hd1
  all_goals
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.add_zero] at h1
    omega

private theorem second63_eighteen_fourteen (b k : Nat)
    (hb : b≤18) (hk : k≤1) (hgate : (b+k)/10=1)
    (h1 : b%10+(b+k)%10=14) : b=17 := by
  have hq : b/10=0 ∨ b/10=1 := by omega
  have hd0 := Nat.mod_add_div b 10
  have hdk := Nat.mod_add_div (b+k) 10
  rw [hgate] at hdk
  rcases hq with hq|hq
  all_goals rw [hq] at hd0
  all_goals omega

/-- The same phase63 source of target9,1 would begin4,0 or9,0.
Its actual incoming phase62 edge excludes both prefixes. -/
theorem phases62_63_no_prefix91 (P R T : List Nat)
    (h62 : Accept closing62 P R)
    (h63 : Accept f5 R (9::1::T)) : False := by
  obtain ⟨a,b,F,rfl⟩ := source_two f5 R T 9 1 (by decide) h63
  have hb := h63.1 b (by simp)
  have bF : bounded F := fun v hv => h63.1 v (by simp [hv])
  have hk : exitCarry F.reverse 0≤1 := exit_bound F.reverse 0 (by decide)
    (fun v hv => bF v (List.mem_reverse.mp hv))
  have hp := prefix_two f5 a b 9 1 F T rfl h63
  change prefixFrame f5 [a,b] (exitCarry F.reverse 0)=[9,1] at hp
  rw [formula63_two] at hp
  simp only [List.cons.injEq] at hp
  obtain ⟨A,bA,hcarry,hcases⟩ :=
    phase63_head9_preimage (a::b::F) (1::T) h63
  have hshape : (a=4 ∨ a=9) ∧ b::F=A := by
    rcases hcases with h4|h9
    · simp only [List.cons.injEq] at h4
      exact ⟨Or.inl h4.1,h4.2⟩
    · simp only [List.cons.injEq] at h9
      exact ⟨Or.inr h9.1,h9.2⟩
  have hgate : (b+exitCarry F.reverse 0)/10=0 := by
    have hc := hcarry
    rw [← hshape.2,high_cons] at hc
    exact hc
  have hb0 := second63_nine_one a b _ hshape.1 hb hk hgate hp.2.1
  subst b
  rcases hshape.1 with rfl|rfl
  · have hh := phase62_pair_bounds P F 4 0 (Or.inl rfl) h62
    rcases hh with ⟨hx,hy⟩|⟨hx,hy⟩|⟨hx,hy⟩ <;> omega
  · have hh := phase62_pair_bounds P F 9 0 (Or.inr (Or.inr rfl)) h62
    rcases hh with ⟨hx,hy⟩|⟨hx,hy⟩|⟨hx,hy⟩ <;> omega

/-- The same phase63 source of target18,14 would begin8,17,
which violates its actual incoming phase62 second-cell upper bound. -/
theorem phases62_63_no_prefix1814 (P R T : List Nat)
    (h62 : Accept closing62 P R)
    (h63 : Accept f5 R (18::14::T)) : False := by
  obtain ⟨a,b,F,rfl⟩ := source_two f5 R T 18 14 (by decide) h63
  have hb := h63.1 b (by simp)
  have bF : bounded F := fun v hv => h63.1 v (by simp [hv])
  have hk : exitCarry F.reverse 0≤1 := exit_bound F.reverse 0 (by decide)
    (fun v hv => bF v (List.mem_reverse.mp hv))
  have hp := prefix_two f5 a b 18 14 F T rfl h63
  change prefixFrame f5 [a,b] (exitCarry F.reverse 0)=[18,14] at hp
  rw [formula63_two] at hp
  simp only [List.cons.injEq] at hp
  obtain ⟨A,bA,hR,hcarry⟩ :=
    phase63_head18_preimage (a::b::F) (14::T) h63
  simp only [List.cons.injEq] at hR
  obtain ⟨rfl,hA⟩ := hR
  have hgate : (b+exitCarry F.reverse 0)/10=1 := by
    have hc := hcarry
    rw [← hA,high_cons] at hc
    exact hc
  have hsecond : b%10+(b+exitCarry F.reverse 0)%10=14 := by
    simpa only [Nat.reduceAdd,Nat.reduceDiv,Nat.add_zero] using hp.2.1
  have hb17 := second63_eighteen_fourteen b _ hb hk hgate hsecond
  subst b
  have hh := phase62_pair_bounds P F 8 17 (Or.inr (Or.inl rfl)) h62
  rcases hh with ⟨hx,hy⟩|⟨hx,hy⟩|⟨hx,hy⟩ <;> omega

private theorem original62_63 (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) :
    Accept closing62 (Q ((76*k.val+214)%228)) (Q ((76*k.val+215)%228)) ∧
      Accept f5 (Q ((76*k.val+215)%228)) (Q ((76*k.val+216)%228)) := by
  let s : Nat := (76*k.val+214)%228
  have hk : k.val<3 := k.isLt
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hs2 : s+2<228 := by dsimp [s]; omega
  have hm0 : s%76=62 := by dsimp [s]; omega
  have hm1 : (s+1)%76=63 := by dsimp [s]; omega
  have hr1 : (76*k.val+215)%228=s+1 := by dsimp [s]; omega
  have hr2 : (76*k.val+216)%228=s+2 := by dsimp [s]; omega
  have hn : s+1+1=s+2 := by omega
  have hl := (literal_first228_iff_original Q).mpr h
  have h62 : Accept closing62 (Q s) (Q (s+1)) := by
    simpa only [hm0,table62,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1]
      using hl s hs
  have h63 : Accept f5 (Q (s+1)) (Q (s+2)) := by
    simpa only [hm1,table63,hn,Nat.mod_eq_of_lt hs1,Nat.mod_eq_of_lt hs2]
      using hl (s+1) hs1
  constructor
  · change Accept closing62 (Q s) (Q ((76*k.val+215)%228))
    rw [hr1]
    exact h62
  · rw [hr1,hr2]
    exact h63

/-- Every independent original lap excludes the phase64 prefix9,1.
No assumption on the leading pair or on a fixed word width is used. -/
theorem first228_phase64_no_prefix91 (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat)
    (h64 : Q ((76*k.val+216)%228)=9::1::T) : False := by
  obtain ⟨h62,h63⟩ := original62_63 Q h k
  have ht : Accept f5 (Q ((76*k.val+215)%228)) (9::1::T) := by
    simpa only [h64] using h63
  exact phases62_63_no_prefix91 (Q ((76*k.val+214)%228))
    (Q ((76*k.val+215)%228)) T h62 ht

/-- Every independent original lap excludes the phase64 prefix18,14,
using the same two actual source words and both complete border checks. -/
theorem first228_phase64_no_prefix1814 (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat)
    (h64 : Q ((76*k.val+216)%228)=18::14::T) : False := by
  obtain ⟨h62,h63⟩ := original62_63 Q h k
  have ht : Accept f5 (Q ((76*k.val+215)%228)) (18::14::T) := by
    simpa only [h64] using h63
  exact phases62_63_no_prefix1814 (Q ((76*k.val+214)%228))
    (Q ((76*k.val+215)%228)) T h62 ht

#print axioms phase62_pair_bounds
#print axioms phases62_63_no_prefix91
#print axioms phases62_63_no_prefix1814
#print axioms first228_phase64_no_prefix91
#print axioms first228_phase64_no_prefix1814
end N228ClosingPrefix85
