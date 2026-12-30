import P196.ThreeLapSeamCycles.ClosingRootPrefixes.Prefix8_5.Phase60Bounds

namespace N228ClosingPrefix85
open N152CarrySeparation NeutralRunInverse NeutralEvenBarrier TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N228ClosingPrefix N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

private theorem seventeen_two_formula (a b k : Nat)
    (ha : a≤18) (hb : b≤18) (hk : k≤1) :
    prefixFrame closing60 [a,b] k =
      [(a+1)%10+(5+(a+(b+k)/10)/10),
       (b+(a+1)/10)%10+(a+(b+k)/10)%10] := by
  have hq : (b+k)/10≤1 := by omega
  have hp : (a+(b+k)/10)/10=0 ∨ (a+(b+k)/10)/10=1 := by omega
  rcases hp with hp|hp <;> simp [prefixFrame,closing60,digits,exitCarry,hp]

private theorem seventeen_pair_scalar (a b k : Nat)
    (ha : a≤18) (hb : b≤18) (hk : k≤1)
    (h0 : (a+1)%10+(5+(a+(b+k)/10)/10)=5)
    (h1 : (b+(a+1)/10)%10+(a+(b+k)/10)%10=17) :
    a=9 ∧ b=7 := by
  have hq : (b+k)/10≤1 := by omega
  have hg : (a+(b+k)/10)/10=0 := by omega
  have hm : (a+1)%10=0 := by omega
  have had : (a+1)/10=0 ∨ (a+1)/10=1 := by omega
  have hda := Nat.mod_add_div (a+1) 10
  have ha9 : a=9 := by omega
  subst a
  have hp : (b+k)/10=0 := by omega
  have hb9 : b≤9 := by omega
  have hdb := Nat.mod_add_div (b+1) 10
  have hbd : (b+1)/10=0 ∨ (b+1)/10=1 := by omega
  simp only [hp,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] at h1
  exact ⟨rfl,by omega⟩

private theorem seventeen_four_formula (c d k : Nat)
    (hc : c≤18) (hd : d≤18) (hk : k≤1) :
    prefixFrame closing60 [9,7,c,d] k =
      [5,17,c%10+(7+(c+(d+k)/10)/10),
       (d+c/10)%10+(c+(d+k)/10)%10] := by
  have hr : (d+k)/10≤1 := by omega
  have hq : (c+(d+k)/10)/10=0 ∨ (c+(d+k)/10)/10=1 := by omega
  rcases hq with hq|hq <;>
    simp [prefixFrame,closing60,digits,exitCarry,hq]

private theorem seventeen_boundary_formula (c : Nat) (hc : c≤18) :
    frameWindow closing60 [9,7,c] =
      [5,17,c%10+(7+(c+1)/10),c/10+(c+1)%10] := by
  have hl : c/10=0 ∨ c/10=1 := by omega
  have hh : (c+1)/10=0 ∨ (c+1)/10=1 := by omega
  rcases hl with hl|hl <;> rcases hh with hh|hh <;>
    simp [frameWindow,closing60,N152CarrySeparation.window,digits,exitCarry,hl,hh]

private theorem seventeen_second_eleven (c r : Nat)
    (hc : c≤18) (hr : r≤1)
    (hy : c%10+(7+(c+r)/10)=11) : c=4 ∨ c=13 := by
  have hd := Nat.mod_add_div c 10
  have hl : c/10=0 ∨ c/10=1 := by omega
  have hh : (c+r)/10=0 ∨ (c+r)/10=1 := by omega
  rcases hl with hl|hl <;> rcases hh with hh|hh <;> omega

private theorem seventeen_second_twelve (c r : Nat)
    (hc : c≤18) (hr : r≤1)
    (hy : c%10+(7+(c+r)/10)=12) : c=5 ∨ c=14 := by
  have hd := Nat.mod_add_div c 10
  have hl : c/10=0 ∨ c/10=1 := by omega
  have hh : (c+r)/10=0 ∨ (c+r)/10=1 := by omega
  rcases hl with hl|hl <;> rcases hh with hh|hh <;> omega

private theorem seventeen_second_sixteen (c r : Nat)
    (hc : c≤18) (hr : r≤1)
    (hy : c%10+(7+(c+r)/10)=16) : (c=9 ∧ r=0) ∨ c=18 := by
  have hd := Nat.mod_add_div c 10
  have hl : c/10=0 ∨ c/10=1 := by omega
  have hh : (c+r)/10=0 ∨ (c+r)/10=1 := by omega
  rcases hl with hl|hl <;> rcases hh with hh|hh <;> omega

private theorem seventeen_boundary_eleven (c : Nat) (hc : c≤18)
    (hy : c%10+(7+(c+1)/10)=11) : c/10+(c+1)%10≤14 := by
  rcases seventeen_second_eleven c 1 hc (by decide) hy with rfl|rfl <;> omega

private theorem seventeen_boundary_twelve (c : Nat) (hc : c≤18)
    (hy : c%10+(7+(c+1)/10)=12) : c/10+(c+1)%10≤15 := by
  rcases seventeen_second_twelve c 1 hc (by decide) hy with rfl|rfl <;> omega

private theorem seventeen_boundary_sixteen (c : Nat) (hc : c≤18)
    (hy : c%10+(7+(c+1)/10)=16) : 8≤c/10+(c+1)%10 := by
  rcases seventeen_second_sixteen c 1 hc (by decide) hy with ⟨rfl,h0⟩|rfl <;> omega

private theorem seventeen_following_eleven (c d k : Nat)
    (hc : c≤18) (hd : d≤18) (hk : k≤1)
    (hy : c%10+(7+(c+(d+k)/10)/10)=11) :
    (d+c/10)%10+(c+(d+k)/10)%10≤14 := by
  have hr : (d+k)/10≤1 := by omega
  have hrc : (d+k)/10=0 ∨ (d+k)/10=1 := by omega
  have hm0 : d%10≤9 := by omega
  have hm1 : (d+1)%10≤9 := by omega
  rcases seventeen_second_eleven c _ hc hr hy with rfl|rfl <;>
    rcases hrc with hq|hq <;>
    simp only [hq,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] <;> omega

private theorem seventeen_following_twelve (c d k : Nat)
    (hc : c≤18) (hd : d≤18) (hk : k≤1)
    (hy : c%10+(7+(c+(d+k)/10)/10)=12) :
    (d+c/10)%10+(c+(d+k)/10)%10≤15 := by
  have hr : (d+k)/10≤1 := by omega
  have hrc : (d+k)/10=0 ∨ (d+k)/10=1 := by omega
  have hm0 : d%10≤9 := by omega
  have hm1 : (d+1)%10≤9 := by omega
  rcases seventeen_second_twelve c _ hc hr hy with rfl|rfl <;>
    rcases hrc with hq|hq <;>
    simp only [hq,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] <;> omega

private theorem seventeen_following_sixteen (c d k : Nat)
    (hc : c≤18) (hd : d≤18) (hk : k≤1)
    (hy : c%10+(7+(c+(d+k)/10)/10)=16) :
    8≤(d+c/10)%10+(c+(d+k)/10)%10 := by
  have hr : (d+k)/10≤1 := by omega
  have hrc : (d+k)/10=0 ∨ (d+k)/10=1 := by omega
  rcases seventeen_second_sixteen c _ hc hr hy with ⟨rfl,hq⟩|rfl
  · simp only [hq,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero]
    omega
  · rcases hrc with hq|hq <;>
      simp only [hq,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] <;> omega

private theorem seventeen_source_data (P T : List Nat) (y x : Nat)
    (h60 : Accept closing60 P (17::y::x::T)) :
    ∃ c F, P=9::7::c::F ∧ c≤18 ∧ bounded F := by
  obtain ⟨a,b,c,F,rfl⟩ : ∃ a b c F, P=a::b::c::F := by
    have hn := accepted_length closing60 P (17::y::x::T) (by decide) h60
    cases P with
    | nil => simp at hn
    | cons a P =>
      cases P with
      | nil => simp at hn
      | cons b P =>
        cases P with
        | nil => simp at hn
        | cons c F => exact ⟨a,b,c,F,rfl⟩
  have ha : a≤18 := h60.1 a (by simp)
  have hb : b≤18 := h60.1 b (by simp)
  have bcF : bounded (c::F) := fun v hv => h60.1 v (by simp [hv])
  have hk : exitCarry (c::F).reverse 1≤1 := exit_bound (c::F).reverse 1 (by decide)
    (fun v hv => bcF v (List.mem_reverse.mp hv))
  have hp := take_window_prefix closing60 [a,b] (c::F)
  have hw := h60.2.2.1
  change frameWindow closing60 ([a,b]++(c::F))=[5]++(17::y::x::T)++[] at hw
  rw [hw] at hp
  have hp' : prefixFrame closing60 [a,b] (exitCarry (c::F).reverse 1)=[5,17] := by
    simpa [closing60] using hp.symm
  rw [seventeen_two_formula a b _ ha hb hk] at hp'
  simp only [List.cons.injEq] at hp'
  obtain ⟨rfl,rfl⟩ := seventeen_pair_scalar a b _ ha hb hk hp'.1 hp'.2.1
  exact ⟨c,F,rfl,h60.1 c (by simp),fun v hv => h60.1 v (by simp [hv])⟩

private theorem seventeen_boundary_cells (c y x : Nat) (T : List Nat)
    (hc : c≤18) (h60 : Accept closing60 [9,7,c] (17::y::x::T)) :
    c%10+(7+(c+1)/10)=y ∧ c/10+(c+1)%10=x := by
  have hw := h60.2.2.1
  change frameWindow closing60 [9,7,c]=[5]++(17::y::x::T)++[] at hw
  rw [seventeen_boundary_formula c hc] at hw
  simp only [List.cons_append,List.nil_append,List.append_nil,List.cons.injEq] at hw
  exact ⟨hw.2.2.1,hw.2.2.2.1⟩

private theorem seventeen_following_cells (c d y x : Nat) (F T : List Nat)
    (h60 : Accept closing60 (9::7::c::d::F) (17::y::x::T)) :
    let k := exitCarry F.reverse 1
    k≤1 ∧ c%10+(7+(c+(d+k)/10)/10)=y ∧
      (d+c/10)%10+(c+(d+k)/10)%10=x := by
  let k := exitCarry F.reverse 1
  have hc : c≤18 := h60.1 c (by simp)
  have hd : d≤18 := h60.1 d (by simp)
  have bF : bounded F := fun v hv => h60.1 v (by simp [hv])
  have hk : k≤1 := exit_bound F.reverse 1 (by decide)
    (fun v hv => bF v (List.mem_reverse.mp hv))
  have hp := take_window_prefix closing60 [9,7,c,d] F
  have hw := h60.2.2.1
  change frameWindow closing60 ([9,7,c,d]++F)=[5]++(17::y::x::T)++[] at hw
  rw [hw] at hp
  have hp' : prefixFrame closing60 [9,7,c,d] k=[5,17,y,x] := by
    simpa [closing60,k] using hp.symm
  rw [seventeen_four_formula c d k hc hd hk] at hp'
  simp only [List.cons.injEq] at hp'
  exact ⟨hk,hp'.2.2.1,hp'.2.2.2.1⟩

/-- Actual phase60 output17,11,x has x at most14, including a width-three source. -/
theorem phase60_prefix1711_third_bound (P T : List Nat) (x : Nat)
    (h60 : Accept closing60 P (17::11::x::T)) : x≤14 := by
  obtain ⟨c,F,rfl,hc,hF⟩ := seventeen_source_data P T 11 x h60
  cases F with
  | nil =>
    obtain ⟨hy,hx⟩ := seventeen_boundary_cells c 11 x T hc h60
    simpa only [hx] using seventeen_boundary_eleven c hc hy
  | cons d F =>
    have hd : d≤18 := h60.1 d (by simp)
    obtain ⟨hk,hy,hx⟩ := seventeen_following_cells c d 11 x F T h60
    simpa only [hx] using seventeen_following_eleven c d _ hc hd hk hy

/-- Actual phase60 output17,12,x has x at most15, with the full finite border. -/
theorem phase60_prefix1712_third_bound (P T : List Nat) (x : Nat)
    (h60 : Accept closing60 P (17::12::x::T)) : x≤15 := by
  obtain ⟨c,F,rfl,hc,hF⟩ := seventeen_source_data P T 12 x h60
  cases F with
  | nil =>
    obtain ⟨hy,hx⟩ := seventeen_boundary_cells c 12 x T hc h60
    simpa only [hx] using seventeen_boundary_twelve c hc hy
  | cons d F =>
    have hd : d≤18 := h60.1 d (by simp)
    obtain ⟨hk,hy,hx⟩ := seventeen_following_cells c d 12 x F T h60
    simpa only [hx] using seventeen_following_twelve c d _ hc hd hk hy

/-- Actual phase60 output17,16,x has x at least8; the low-carry source9 case stays correlated. -/
theorem phase60_prefix1716_third_lower (P T : List Nat) (x : Nat)
    (h60 : Accept closing60 P (17::16::x::T)) : 8≤x := by
  obtain ⟨c,F,rfl,hc,hF⟩ := seventeen_source_data P T 16 x h60
  cases F with
  | nil =>
    obtain ⟨hy,hx⟩ := seventeen_boundary_cells c 16 x T hc h60
    simpa only [hx] using seventeen_boundary_sixteen c hc hy
  | cons d F =>
    have hd : d≤18 := h60.1 d (by simp)
    obtain ⟨hk,hy,hx⟩ := seventeen_following_cells c d 16 x F T h60
    simpa only [hx] using seventeen_following_sixteen c d _ hc hd hk hy

/-- Conditional phase61 third-cell bounds in each independent original lap.
No leading-pair or fixed-width premise is imposed. -/
theorem first228_phase61_head17_third_bounds
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T : List Nat) (y x : Nat)
    (hy : y=11 ∨ y=12 ∨ y=16)
    (h61 : Q ((76*k.val+213)%228)=17::y::x::T) :
    (y=11 ∧ x≤14) ∨ (y=12 ∧ x≤15) ∨ (y=16 ∧ 8≤x) := by
  let s : Nat := (76*k.val+212)%228
  have hk : k.val<3 := k.isLt
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hm : s%76=60 := by dsimp [s]; omega
  have hr : (76*k.val+213)%228=s+1 := by dsimp [s]; omega
  have hl := (literal_first228_iff_original Q).mpr h
  have he : Accept closing60 (Q s) (Q (s+1)) := by
    simpa only [hm,table60,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1] using hl s hs
  have ht : Q (s+1)=17::y::x::T := by simpa only [hr] using h61
  have ha : Accept closing60 (Q s) (17::y::x::T) := by
    simpa only [ht] using he
  rcases hy with rfl|rfl|rfl
  · exact Or.inl ⟨rfl,phase60_prefix1711_third_bound (Q s) T x ha⟩
  · exact Or.inr (Or.inl ⟨rfl,phase60_prefix1712_third_bound (Q s) T x ha⟩)
  · exact Or.inr (Or.inr ⟨rfl,phase60_prefix1716_third_lower (Q s) T x ha⟩)

#print axioms phase60_prefix1711_third_bound
#print axioms phase60_prefix1712_third_bound
#print axioms phase60_prefix1716_third_lower
#print axioms first228_phase61_head17_third_bounds
end N228ClosingPrefix85
