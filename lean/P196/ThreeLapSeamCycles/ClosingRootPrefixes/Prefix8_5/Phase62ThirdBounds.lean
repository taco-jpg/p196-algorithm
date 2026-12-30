import P196.ThreeLapSeamCycles.ClosingRootPrefixes.Prefix8_5.Phase62Exclusions

namespace N228ClosingPrefix85
open N152CarrySeparation NeutralRunInverse NeutralEvenBarrier TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N228ClosingPrefix N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem source_three (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame) (P T : List Nat) (x y z : Nat)
    (gf : Geometry f) (h : Accept f P (x::y::z::T)) :
    ∃ a b c A, P=a::b::c::A := by
  have hn := accepted_length f P (x::y::z::T) gf h
  cases P with
  | nil => simp at hn
  | cons a P =>
    cases P with
    | nil => simp at hn
    | cons b P =>
      cases P with
      | nil => simp at hn
      | cons c A => exact ⟨a,b,c,A,rfl⟩

private theorem prefix_three (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame) (a b c x y z : Nat) (A T : List Nat)
    (hf : f.targetLeft=[])
    (h : Accept f (a::b::c::A) (x::y::z::T)) :
    prefixFrame f [a,b,c] (exitCarry A.reverse f.highIn)=[x,y,z] := by
  have hp := take_window_prefix f [a,b,c] A
  have hw := h.2.2.1
  change frameWindow f ([a,b,c]++A)=f.targetLeft++(x::y::z::T)++f.targetRight at hw
  rw [hw] at hp
  simpa [hf] using hp.symm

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

private theorem formula62_three (a b c k : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hk : k≤1) :
    prefixFrame closing62 [a,b,c] k =
      [(a+1)%10+(1+(a+(b+(c+k)/10)/10)/10),
       (b+(a+1)/10)%10+(a+(b+(c+k)/10)/10)%10,
       (c+(b+(a+1)/10)/10)%10+(b+(c+k)/10)%10] := by
  have hcq : (c+k)/10≤1 := by omega
  have hbq : (b+(c+k)/10)/10≤1 := by omega
  have haq : (a+(b+(c+k)/10)/10)/10=0 ∨
      (a+(b+(c+k)/10)/10)/10=1 := by omega
  rcases haq with haq|haq <;>
    simp [prefixFrame,closing62,digits,exitCarry,haq]

private theorem second62_ten (a b q : Nat)
    (ha : a=6 ∨ a=15) (hb : b≤18) (hq : q≤1)
    (h1 : (b+(a+1)/10)%10+(a+(b+q)/10)%10=10) :
    b=4 ∨ b=13 := by
  have hp : (b+q)/10=0 ∨ (b+q)/10=1 := by omega
  have hb0 := Nat.mod_add_div b 10
  have hb1 := Nat.mod_add_div (b+1) 10
  have hbq := Nat.mod_add_div (b+q) 10
  rcases ha with rfl|rfl
  all_goals rcases hp with hp|hp
  all_goals
    simp only [hp,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] at h1
    omega

private theorem second62_fifteen (a b q : Nat)
    (ha : a=6 ∨ a=15) (hb : b≤18) (hq : q≤1)
    (h1 : (b+(a+1)/10)%10+(a+(b+q)/10)%10=15) :
    (a=6 ∧ b=9 ∧ q=0) ∨ b=18 := by
  have hp : (b+q)/10=0 ∨ (b+q)/10=1 := by omega
  have hb0 := Nat.mod_add_div b 10
  have hb1 := Nat.mod_add_div (b+1) 10
  have hbq := Nat.mod_add_div (b+q) 10
  rcases ha with rfl|rfl
  all_goals rcases hp with hp|hp
  all_goals
    simp only [hp,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] at h1
    omega

private theorem third62_upper (a b c k x : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hk : k≤1)
    (h0 : (a+1)%10+(1+(a+(b+(c+k)/10)/10)/10)=8)
    (h1 : (b+(a+1)/10)%10+(a+(b+(c+k)/10)/10)%10=10)
    (h2 : (c+(b+(a+1)/10)/10)%10+(b+(c+k)/10)%10=x) :
    x≤14 := by
  have hcq : (c+k)/10≤1 := by omega
  have hbq : (b+(c+k)/10)/10≤1 := by omega
  have hh := head62_cases a ((b+(c+k)/10)/10) 8
    ha hbq (Or.inr (Or.inl rfl)) h0
  have ha' : a=6 ∨ a=15 := by
    rcases hh with ⟨hx,haa⟩|⟨hx,haa⟩|⟨hx,haa⟩
    · omega
    · exact haa
    · omega
  have hb' := second62_ten a b ((c+k)/10) ha' hb hcq h1
  have hm : (c+(b+(a+1)/10)/10)%10<10 := Nat.mod_lt _ (by decide)
  have hqc : (c+k)/10=0 ∨ (c+k)/10=1 := by omega
  rcases hb' with rfl|rfl
  all_goals rcases hqc with hqc|hqc
  all_goals
    simp only [hqc,Nat.reduceAdd,Nat.reduceMod] at h2
    omega

private theorem third62_lower (a b c k x : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hk : k≤1)
    (h0 : (a+1)%10+(1+(a+(b+(c+k)/10)/10)/10)=8)
    (h1 : (b+(a+1)/10)%10+(a+(b+(c+k)/10)/10)%10=15)
    (h2 : (c+(b+(a+1)/10)/10)%10+(b+(c+k)/10)%10=x) :
    8≤x := by
  have hcq : (c+k)/10≤1 := by omega
  have hbq : (b+(c+k)/10)/10≤1 := by omega
  have hh := head62_cases a ((b+(c+k)/10)/10) 8
    ha hbq (Or.inr (Or.inl rfl)) h0
  have ha' : a=6 ∨ a=15 := by
    rcases hh with ⟨hx,haa⟩|⟨hx,haa⟩|⟨hx,haa⟩
    · omega
    · exact haa
    · omega
  have hb' := second62_fifteen a b ((c+k)/10) ha' hb hcq h1
  rcases hb' with ⟨rfl,rfl,hq0⟩|rfl
  · simp only [hq0,Nat.reduceAdd,Nat.reduceMod] at h2
    omega
  · have hqc : (c+k)/10=0 ∨ (c+k)/10=1 := by omega
    rcases hqc with hqc|hqc
    all_goals
      simp only [hqc,Nat.reduceAdd,Nat.reduceMod] at h2
      omega

/-- At an actual phase62 output8,10, the same third target coefficient
is at most14. The physical source remainder supplies reverse-input1 carry. -/
theorem phase62_prefix810_third_bound (P T : List Nat) (x : Nat)
    (h62 : Accept closing62 P (8::10::x::T)) : x≤14 := by
  obtain ⟨a,b,c,F,rfl⟩ := source_three closing62 P T 8 10 x (by decide) h62
  have ha := h62.1 a (by simp)
  have hb := h62.1 b (by simp)
  have hc := h62.1 c (by simp)
  have bF : bounded F := fun v hv => h62.1 v (by simp [hv])
  have hk : exitCarry F.reverse 1≤1 := exit_bound F.reverse 1 (by decide)
    (fun v hv => bF v (List.mem_reverse.mp hv))
  have hp := prefix_three closing62 a b c 8 10 x F T rfl h62
  change prefixFrame closing62 [a,b,c] (exitCarry F.reverse 1)=[8,10,x] at hp
  rw [formula62_three a b c _ ha hb hc hk] at hp
  simp only [List.cons.injEq] at hp
  exact third62_upper a b c _ x ha hb hc hk hp.1 hp.2.1 hp.2.2.1

/-- At an actual phase62 output8,15, the same third target coefficient
is at least8. The source-second18 alternative retains either head6 or15. -/
theorem phase62_prefix815_third_bound (P T : List Nat) (x : Nat)
    (h62 : Accept closing62 P (8::15::x::T)) : 8≤x := by
  obtain ⟨a,b,c,F,rfl⟩ := source_three closing62 P T 8 15 x (by decide) h62
  have ha := h62.1 a (by simp)
  have hb := h62.1 b (by simp)
  have hc := h62.1 c (by simp)
  have bF : bounded F := fun v hv => h62.1 v (by simp [hv])
  have hk : exitCarry F.reverse 1≤1 := exit_bound F.reverse 1 (by decide)
    (fun v hv => bF v (List.mem_reverse.mp hv))
  have hp := prefix_three closing62 a b c 8 15 x F T rfl h62
  change prefixFrame closing62 [a,b,c] (exitCarry F.reverse 1)=[8,15,x] at hp
  rw [formula62_three a b c _ ha hb hc hk] at hp
  simp only [List.cons.injEq] at hp
  exact third62_lower a b c _ x ha hb hc hk hp.1 hp.2.1 hp.2.2.1

/-- The two bounds hold at phase63 in every independent original lap,
with no leading-pair condition and no fixed-width assumption. -/
theorem first228_phase63_eight_third_bounds (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat)
    (b x : Nat) (hb : b=10 ∨ b=15)
    (h63 : Q ((76*k.val+215)%228)=8::b::x::T) :
    (b=10 ∧ x≤14) ∨ (b=15 ∧ 8≤x) := by
  let s : Nat := (76*k.val+214)%228
  have hk : k.val<3 := k.isLt
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hm : s%76=62 := by dsimp [s]; omega
  have hr : (76*k.val+215)%228=s+1 := by dsimp [s]; omega
  have hl := (literal_first228_iff_original Q).mpr h
  have he : Accept closing62 (Q s) (Q (s+1)) := by
    simpa only [hm,table62,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1]
      using hl s hs
  have ht : Accept closing62 (Q s) (8::b::x::T) := by
    rw [hr] at h63
    simpa only [h63] using he
  rcases hb with rfl|rfl
  · exact Or.inl ⟨rfl,phase62_prefix810_third_bound (Q s) T x ht⟩
  · exact Or.inr ⟨rfl,phase62_prefix815_third_bound (Q s) T x ht⟩

#print axioms phase62_prefix810_third_bound
#print axioms phase62_prefix815_third_bound
#print axioms first228_phase63_eight_third_bounds
end N228ClosingPrefix85
