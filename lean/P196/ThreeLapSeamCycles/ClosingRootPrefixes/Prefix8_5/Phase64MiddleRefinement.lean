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

private theorem second62_two (a b q : Nat)
    (ha : a=2 ∨ a=11) (hb : b≤18) (hq : q≤1)
    (h1 : (b+(a+1)/10)%10+(a+(b+q)/10)%10=2) :
    b=0 ∨ (a=11 ∧ b=9 ∧ q=1) := by
  have hp : (b+q)/10=0 ∨ (b+q)/10=1 := by omega
  have hu : b/10=0 ∨ b/10=1 := by omega
  have hv : (b+1)/10=0 ∨ (b+1)/10=1 := by omega
  have hb0 := Nat.mod_add_div b 10
  have hb1 := Nat.mod_add_div (b+1) 10
  have hbq := Nat.mod_add_div (b+q) 10
  rcases ha with rfl|rfl
  all_goals rcases hp with hp|hp
  all_goals rcases hu with hu|hu
  all_goals rcases hv with hv|hv
  all_goals rw [hu] at hb0
  all_goals rw [hv] at hb1
  all_goals rw [hp] at hbq
  all_goals
    simp only [hp,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] at h1
    omega

private theorem second62_twelve (a b q : Nat)
    (ha : a=6 ∨ a=15) (hb : b≤18) (hq : q≤1)
    (h1 : (b+(a+1)/10)%10+(a+(b+q)/10)%10=12) :
    b=6 ∨ b=15 := by
  have hp : (b+q)/10=0 ∨ (b+q)/10=1 := by omega
  have hu : b/10=0 ∨ b/10=1 := by omega
  have hv : (b+1)/10=0 ∨ (b+1)/10=1 := by omega
  have hb0 := Nat.mod_add_div b 10
  have hb1 := Nat.mod_add_div (b+1) 10
  have hbq := Nat.mod_add_div (b+q) 10
  rcases ha with rfl|rfl
  all_goals rcases hp with hp|hp
  all_goals rcases hu with hu|hu
  all_goals rcases hv with hv|hv
  all_goals rw [hu] at hb0
  all_goals rw [hv] at hb1
  all_goals rw [hp] at hbq
  all_goals
    simp only [hp,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] at h1
    omega

private theorem third62_after42 (a b c k x : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hk : k≤1)
    (h0 : (a+1)%10+(1+(a+(b+(c+k)/10)/10)/10)=4)
    (h1 : (b+(a+1)/10)%10+(a+(b+(c+k)/10)/10)%10=2)
    (h2 : (c+(b+(a+1)/10)/10)%10+(b+(c+k)/10)%10=x) :
    x≤10 := by
  have hcq : (c+k)/10≤1 := by omega
  have hbq : (b+(c+k)/10)/10≤1 := by omega
  have hh := head62_cases a ((b+(c+k)/10)/10) 4
    ha hbq (Or.inl rfl) h0
  have ha' : a=2 ∨ a=11 := by
    rcases hh with ⟨hx,haa⟩|⟨hx,haa⟩|⟨hx,haa⟩
    · exact haa
    · omega
    · omega
  have hb' := second62_two a b ((c+k)/10) ha' hb hcq h1
  have hm : (c+(b+(a+1)/10)/10)%10<10 := Nat.mod_lt _ (by decide)
  rcases hb' with rfl|⟨rfl,rfl,hq1⟩
  · have hqc : (c+k)/10=0 ∨ (c+k)/10=1 := by omega
    rcases hqc with hqc|hqc
    all_goals
      simp only [hqc,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
        Nat.zero_add,Nat.add_zero] at h2 hm
      omega
  · simp only [hq1,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] at h2 hm
    omega

private theorem third62_after812 (a b c k x : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hk : k≤1)
    (h0 : (a+1)%10+(1+(a+(b+(c+k)/10)/10)/10)=8)
    (h1 : (b+(a+1)/10)%10+(a+(b+(c+k)/10)/10)%10=12)
    (h2 : (c+(b+(a+1)/10)/10)%10+(b+(c+k)/10)%10=x) :
    x≤16 := by
  have hcq : (c+k)/10≤1 := by omega
  have hbq : (b+(c+k)/10)/10≤1 := by omega
  have hh := head62_cases a ((b+(c+k)/10)/10) 8
    ha hbq (Or.inr (Or.inl rfl)) h0
  have ha' : a=6 ∨ a=15 := by
    rcases hh with ⟨hx,haa⟩|⟨hx,haa⟩|⟨hx,haa⟩
    · omega
    · exact haa
    · omega
  have hb' := second62_twelve a b ((c+k)/10) ha' hb hcq h1
  have hm : (c+(b+(a+1)/10)/10)%10<10 := Nat.mod_lt _ (by decide)
  have hqc : (c+k)/10=0 ∨ (c+k)/10=1 := by omega
  rcases hb' with rfl|rfl
  all_goals rcases hqc with hqc|hqc
  all_goals
    simp only [hqc,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] at h2 hm
    omega

/-- The actual phase62 output4,2 has third coefficient at most10.
The same source remainder supplies its reverse-input1 carry. -/
theorem phase62_prefix42_third_bound (P T : List Nat) (x : Nat)
    (h62 : Accept closing62 P (4::2::x::T)) : x≤10 := by
  obtain ⟨a,b,c,F,rfl⟩ := source_three closing62 P T 4 2 x (by decide) h62
  have ha := h62.1 a (by simp)
  have hb := h62.1 b (by simp)
  have hc := h62.1 c (by simp)
  have bF : bounded F := fun v hv => h62.1 v (by simp [hv])
  have hk : exitCarry F.reverse 1≤1 := exit_bound F.reverse 1 (by decide)
    (fun v hv => bF v (List.mem_reverse.mp hv))
  have hp := prefix_three closing62 a b c 4 2 x F T rfl h62
  change prefixFrame closing62 [a,b,c] (exitCarry F.reverse 1)=[4,2,x] at hp
  rw [formula62_three a b c _ ha hb hc hk] at hp
  simp only [List.cons.injEq] at hp
  exact third62_after42 a b c _ x ha hb hc hk hp.1 hp.2.1 hp.2.2.1

/-- The actual phase62 output8,12 has third coefficient at most16.
Both full borders and the same physical remainder remain in Accept. -/
theorem phase62_prefix812_third_bound (P T : List Nat) (x : Nat)
    (h62 : Accept closing62 P (8::12::x::T)) : x≤16 := by
  obtain ⟨a,b,c,F,rfl⟩ := source_three closing62 P T 8 12 x (by decide) h62
  have ha := h62.1 a (by simp)
  have hb := h62.1 b (by simp)
  have hc := h62.1 c (by simp)
  have bF : bounded F := fun v hv => h62.1 v (by simp [hv])
  have hk : exitCarry F.reverse 1≤1 := exit_bound F.reverse 1 (by decide)
    (fun v hv => bF v (List.mem_reverse.mp hv))
  have hp := prefix_three closing62 a b c 8 12 x F T rfl h62
  change prefixFrame closing62 [a,b,c] (exitCarry F.reverse 1)=[8,12,x] at hp
  rw [formula62_three a b c _ ha hb hc hk] at hp
  simp only [List.cons.injEq] at hp
  exact third62_after812 a b c _ x ha hb hc hk hp.1 hp.2.1 hp.2.2.1

private theorem formula63_three (a b c k : Nat) :
    prefixFrame f5 [a,b,c] k =
      [(a+1)%10+(a+(b+(c+k)/10)/10)%10,
       (b+(a+1)/10)%10+(b+(c+k)/10)%10,
       (c+(b+(a+1)/10)/10)%10+(c+k)%10] := by
  simp [prefixFrame,f5,digits,exitCarry]

private theorem second63_nine_five (a b q : Nat)
    (ha : a=4 ∨ a=9) (hb : b≤18) (hq : q≤1)
    (hgate : (b+q)/10=0)
    (h1 : (b+(a+1)/10)%10+(b+q)%10=5) :
    (a=4 ∧ b=2 ∧ q=1) ∨ (a=9 ∧ b=2 ∧ q=0) := by
  have hb9 : b≤9 := by omega
  have hu : b/10=0 := by omega
  have hv : (b+1)/10=0 ∨ (b+1)/10=1 := by omega
  have hd0 := Nat.mod_add_div b 10
  have hd1 := Nat.mod_add_div (b+1) 10
  have hdq := Nat.mod_add_div (b+q) 10
  rw [hu] at hd0
  rw [hgate] at hdq
  rcases ha with rfl|rfl
  all_goals rcases hv with hv|hv
  all_goals rw [hv] at hd1
  all_goals
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.add_zero] at h1
    omega

private theorem second63_eighteen_five (b q : Nat)
    (hb : b≤18) (hq : q≤1) (hgate : (b+q)/10=1)
    (h1 : b%10+(b+q)%10=5) : b=12 ∧ q=1 := by
  have hu : b/10=0 ∨ b/10=1 := by omega
  have hd0 := Nat.mod_add_div b 10
  have hdq := Nat.mod_add_div (b+q) 10
  rw [hgate] at hdq
  rcases hu with hu|hu
  all_goals rw [hu] at hd0
  all_goals omega

private theorem third63_nine_targets (c k x : Nat)
    (hc : c≤18) (hk : k≤1) (hgate : (c+k)/10=1)
    (hx : x=8 ∨ x=17) (h2 : c%10+(c+k)%10=x) :
    (x=8 ∧ c=14 ∧ k=0) ∨ (x=17 ∧ c=18 ∧ k=1) := by
  have hu : c/10=0 ∨ c/10=1 := by omega
  have hd0 := Nat.mod_add_div c 10
  have hdk := Nat.mod_add_div (c+k) 10
  rw [hgate] at hdk
  rcases hu with hu|hu
  all_goals rw [hu] at hd0
  all_goals rcases hx with rfl|rfl
  all_goals omega

private theorem third63_eighteen_targets (c k x : Nat)
    (hc : c≤18) (hk : k≤1) (hgate : (c+k)/10=1)
    (hx : x=8 ∨ x=17) (h2 : (c+1)%10+(c+k)%10=x) :
    (x=8 ∧ c=13 ∧ k=1) ∨ (x=17 ∧ c=18 ∧ k=0) := by
  have hc9 : 9≤c := by omega
  have hu : (c+1)/10=1 := by omega
  have hd1 := Nat.mod_add_div (c+1) 10
  have hdk := Nat.mod_add_div (c+k) 10
  rw [hu] at hd1
  rw [hgate] at hdk
  rcases hx with rfl|rfl <;> omega

/-- Two actual consecutive edges exclude phase64 prefixes9,5,8 and9,5,17.
The phase63 source beginning9,2 fails the incoming second-cell bound;
the alternative4,2,14 or4,2,18 fails its incoming third-cell bound. -/
theorem phases62_63_no_prefix95_eight_or_seventeen
    (P R T : List Nat) (x : Nat) (hx : x=8 ∨ x=17)
    (h62 : Accept closing62 P R)
    (h63 : Accept f5 R (9::5::x::T)) : False := by
  obtain ⟨a,b,c,F,rfl⟩ := source_three f5 R T 9 5 x (by decide) h63
  have hb := h63.1 b (by simp)
  have hc := h63.1 c (by simp)
  have bF : bounded F := fun v hv => h63.1 v (by simp [hv])
  have hk : exitCarry F.reverse 0≤1 := exit_bound F.reverse 0 (by decide)
    (fun v hv => bF v (List.mem_reverse.mp hv))
  have hp := prefix_three f5 a b c 9 5 x F T rfl h63
  change prefixFrame f5 [a,b,c] (exitCarry F.reverse 0)=[9,5,x] at hp
  rw [formula63_three] at hp
  simp only [List.cons.injEq] at hp
  obtain ⟨A,bA,hcarry,hcases⟩ :=
    phase63_head9_preimage (a::b::c::F) (5::x::T) h63
  have hshape : (a=4 ∨ a=9) ∧ b::c::F=A := by
    rcases hcases with h4|h9
    · simp only [List.cons.injEq] at h4
      exact ⟨Or.inl h4.1,h4.2⟩
    · simp only [List.cons.injEq] at h9
      exact ⟨Or.inr h9.1,h9.2⟩
  have hgate : (b+(c+exitCarry F.reverse 0)/10)/10=0 := by
    have hh := hcarry
    rw [← hshape.2,high_cons,high_cons] at hh
    exact hh
  have hq : (c+exitCarry F.reverse 0)/10≤1 := by omega
  have hsecond := second63_nine_five a b _ hshape.1 hb hq hgate hp.2.1
  rcases hsecond with ⟨rfl,rfl,hq1⟩|⟨rfl,rfl,hq0⟩
  · have hthird : c%10+(c+exitCarry F.reverse 0)%10=x := by
      simpa only [Nat.reduceAdd,Nat.reduceDiv,Nat.add_zero] using hp.2.2.1
    have hcases := third63_nine_targets c _ x hc hk hq1 hx hthird
    have hbound := phase62_prefix42_third_bound P F c h62
    rcases hcases with ⟨hx,hc',hk'⟩|⟨hx,hc',hk'⟩ <;> omega
  · have hbound := phase62_pair_bounds P (c::F) 9 2
      (Or.inr (Or.inr rfl)) h62
    rcases hbound with ⟨hx,hy⟩|⟨hx,hy⟩|⟨hx,hy⟩ <;> omega

/-- Among phase64 prefixes18,5,8 and18,5,17, the same incoming edges
force18,5,8 and the actual phase63 source8,12,13 with its suffix carry1.
The conclusion does not assert that this surviving case exists. -/
theorem phases62_63_prefix185_source
    (P R T : List Nat) (x : Nat) (hx : x=8 ∨ x=17)
    (h62 : Accept closing62 P R)
    (h63 : Accept f5 R (18::5::x::T)) :
    x=8 ∧ ∃ F, bounded F ∧ R=8::12::13::F ∧
      exitCarry F.reverse 0=1 := by
  obtain ⟨a,b,c,F,rfl⟩ := source_three f5 R T 18 5 x (by decide) h63
  have hb := h63.1 b (by simp)
  have hc := h63.1 c (by simp)
  have bF : bounded F := fun v hv => h63.1 v (by simp [hv])
  have hk : exitCarry F.reverse 0≤1 := exit_bound F.reverse 0 (by decide)
    (fun v hv => bF v (List.mem_reverse.mp hv))
  have hp := prefix_three f5 a b c 18 5 x F T rfl h63
  change prefixFrame f5 [a,b,c] (exitCarry F.reverse 0)=[18,5,x] at hp
  rw [formula63_three] at hp
  simp only [List.cons.injEq] at hp
  obtain ⟨A,bA,hR,hcarry⟩ :=
    phase63_head18_preimage (a::b::c::F) (5::x::T) h63
  simp only [List.cons.injEq] at hR
  obtain ⟨rfl,hA⟩ := hR
  have hgate : (b+(c+exitCarry F.reverse 0)/10)/10=1 := by
    have hh := hcarry
    rw [← hA,high_cons,high_cons] at hh
    exact hh
  have hq : (c+exitCarry F.reverse 0)/10≤1 := by omega
  have hsecond : b%10+(b+(c+exitCarry F.reverse 0)/10)%10=5 := by
    simpa only [Nat.reduceAdd,Nat.reduceDiv,Nat.add_zero] using hp.2.1
  obtain ⟨rfl,hq1⟩ := second63_eighteen_five b _ hb hq hgate hsecond
  have hthird : (c+1)%10+(c+exitCarry F.reverse 0)%10=x := by
    simpa only [Nat.reduceAdd,Nat.reduceDiv,Nat.add_zero] using hp.2.2.1
  rcases third63_eighteen_targets c _ x hc hk hq1 hx hthird with
    ⟨rfl,rfl,hcarry1⟩|⟨rfl,rfl,hcarry0⟩
  · exact ⟨rfl,F,bF,rfl,hcarry1⟩
  · have hbound := phase62_prefix812_third_bound P F 18 h62
    omega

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

/-- The refinement holds for every independent original lap. Both edges
share the exact same phase63 word; no leading-pair or fixed-width premise
is used, and no existence claim is made for the remaining18,5,8 case. -/
theorem first228_phase64_middle_refinement (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (a x : Nat) (T : List Nat)
    (ha : a=9 ∨ a=18) (hx : x=8 ∨ x=17)
    (h64 : Q ((76*k.val+216)%228)=a::5::x::T) :
    a=18 ∧ x=8 ∧ ∃ F, bounded F ∧
      Q ((76*k.val+215)%228)=8::12::13::F ∧
      exitCarry F.reverse 0=1 := by
  obtain ⟨h62,h63⟩ := original62_63 Q h k
  have ht : Accept f5 (Q ((76*k.val+215)%228)) (a::5::x::T) := by
    simpa only [h64] using h63
  rcases ha with rfl|rfl
  · exact False.elim (phases62_63_no_prefix95_eight_or_seventeen
      (Q ((76*k.val+214)%228)) (Q ((76*k.val+215)%228)) T x hx h62 ht)
  · obtain ⟨hx8,F,bF,hsource,hcarry⟩ := phases62_63_prefix185_source
      (Q ((76*k.val+214)%228)) (Q ((76*k.val+215)%228)) T x hx h62 ht
    exact ⟨rfl,hx8,F,bF,hsource,hcarry⟩

#print axioms phase62_prefix42_third_bound
#print axioms phase62_prefix812_third_bound
#print axioms phases62_63_no_prefix95_eight_or_seventeen
#print axioms phases62_63_prefix185_source
#print axioms first228_phase64_middle_refinement
end N228ClosingPrefix85
