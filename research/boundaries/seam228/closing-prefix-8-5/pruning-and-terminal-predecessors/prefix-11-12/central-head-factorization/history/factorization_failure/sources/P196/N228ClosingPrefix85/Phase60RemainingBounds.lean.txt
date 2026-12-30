import P196.N228ClosingPrefix85.Phase60Bounds

namespace N228ClosingPrefix85
open N152CarrySeparation NeutralRunInverse NeutralEvenBarrier TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N228ClosingPrefix N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

private theorem remaining_two_formula (a b k : Nat)
    (ha : a≤18) (hb : b≤18) (hk : k≤1) :
    prefixFrame closing60 [a,b] k =
      [(a+1)%10+(5+(a+(b+k)/10)/10),
       (b+(a+1)/10)%10+(a+(b+k)/10)%10] := by
  have hq : (b+k)/10≤1 := by omega
  have hp : (a+(b+k)/10)/10=0 ∨ (a+(b+k)/10)/10=1 := by omega
  rcases hp with hp|hp <;> simp [prefixFrame,closing60,digits,exitCarry,hp]

private theorem remaining_pair_thirteen (a b k : Nat)
    (ha : a≤18) (hb : b≤18) (hk : k≤1)
    (h0 : (a+1)%10+(5+(a+(b+k)/10)/10)=5)
    (h1 : (b+(a+1)/10)%10+(a+(b+k)/10)%10=13) :
    a=9 ∧ b=3 := by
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

private theorem remaining_pair_seventeen (a b k : Nat)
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

private theorem remaining_three_seventeen (c k : Nat) (hc : c≤18) (hk : k≤1) :
    prefixFrame closing60 [9,7,c] k = [5,17,c%10+(7+(c+k)/10)] := by
  have hq : (c+k)/10=0 ∨ (c+k)/10=1 := by omega
  rcases hq with hq|hq <;> simp [prefixFrame,closing60,digits,exitCarry,hq]

private theorem remaining_four_thirteen (c d k : Nat)
    (hc : c≤18) (hd : d≤18) (hk : k≤1) :
    prefixFrame closing60 [9,3,c,d] k =
      [5,13,c%10+(3+(c+(d+k)/10)/10),
       (d+c/10)%10+(c+(d+k)/10)%10] := by
  have hr : (d+k)/10≤1 := by omega
  have hq : (c+(d+k)/10)/10=0 ∨ (c+(d+k)/10)/10=1 := by omega
  rcases hq with hq|hq <;>
    simp [prefixFrame,closing60,digits,exitCarry,hq]

private theorem remaining_four_seventeen (c d k : Nat)
    (hc : c≤18) (hd : d≤18) (hk : k≤1) :
    prefixFrame closing60 [9,7,c,d] k =
      [5,17,c%10+(7+(c+(d+k)/10)/10),
       (d+c/10)%10+(c+(d+k)/10)%10] := by
  have hr : (d+k)/10≤1 := by omega
  have hq : (c+(d+k)/10)/10=0 ∨ (c+(d+k)/10)/10=1 := by omega
  rcases hq with hq|hq <;>
    simp [prefixFrame,closing60,digits,exitCarry,hq]

private theorem remaining_boundary_thirteen (c : Nat) (hc : c≤18) :
    frameWindow closing60 [9,3,c] =
      [5,13,c%10+(3+(c+1)/10),c/10+(c+1)%10] := by
  have hl : c/10=0 ∨ c/10=1 := by omega
  have hh : (c+1)/10=0 ∨ (c+1)/10=1 := by omega
  rcases hl with hl|hl <;> rcases hh with hh|hh <;>
    simp [frameWindow,closing60,N152CarrySeparation.window,digits,exitCarry,hl,hh]

private theorem remaining_boundary_seventeen (c : Nat) (hc : c≤18) :
    frameWindow closing60 [9,7,c] =
      [5,17,c%10+(7+(c+1)/10),c/10+(c+1)%10] := by
  have hl : c/10=0 ∨ c/10=1 := by omega
  have hh : (c+1)/10=0 ∨ (c+1)/10=1 := by omega
  rcases hl with hl|hl <;> rcases hh with hh|hh <;>
    simp [frameWindow,closing60,N152CarrySeparation.window,digits,exitCarry,hl,hh]

private theorem remaining_second_six (c r : Nat)
    (hc : c≤18) (hr : r≤1)
    (hy : c%10+(3+(c+r)/10)=6) : c=3 ∨ c=12 := by
  have hd := Nat.mod_add_div c 10
  have hl : c/10=0 ∨ c/10=1 := by omega
  have hh : (c+r)/10=0 ∨ (c+r)/10=1 := by omega
  rcases hl with hl|hl <;> rcases hh with hh|hh <;> omega

private theorem remaining_second_seven (c r : Nat)
    (hc : c≤18) (hr : r≤1)
    (hy : c%10+(3+(c+r)/10)=7) : c=4 ∨ c=13 := by
  have hd := Nat.mod_add_div c 10
  have hl : c/10=0 ∨ c/10=1 := by omega
  have hh : (c+r)/10=0 ∨ (c+r)/10=1 := by omega
  rcases hl with hl|hl <;> rcases hh with hh|hh <;> omega

private theorem remaining_second_seventeen (c r : Nat)
    (hc : c≤18) (hr : r≤1)
    (hy : c%10+(7+(c+r)/10)=17) : c=9 ∧ r=1 := by
  have hd := Nat.mod_add_div c 10
  have hl : c/10=0 ∨ c/10=1 := by omega
  have hh : (c+r)/10=0 ∨ (c+r)/10=1 := by omega
  rcases hl with hl|hl <;> rcases hh with hh|hh <;> omega

private theorem remaining_boundary_six (c : Nat) (hc : c≤18)
    (hy : c%10+(3+(c+1)/10)=6) :
    2≤c/10+(c+1)%10 ∧ c/10+(c+1)%10≤13 := by
  rcases remaining_second_six c 1 hc (by decide) hy with rfl|rfl <;>
    constructor <;> omega

private theorem remaining_boundary_seven (c : Nat) (hc : c≤18)
    (hy : c%10+(3+(c+1)/10)=7) :
    3≤c/10+(c+1)%10 ∧ c/10+(c+1)%10≤14 := by
  rcases remaining_second_seven c 1 hc (by decide) hy with rfl|rfl <;>
    constructor <;> omega

private theorem remaining_boundary_seventeen_bound (c : Nat) (hc : c≤18)
    (hy : c%10+(7+(c+1)/10)=17) : c/10+(c+1)%10≤9 := by
  obtain ⟨rfl,hk⟩ := remaining_second_seventeen c 1 hc (by decide) hy
  omega

private theorem remaining_following_six (c d k : Nat)
    (hc : c≤18) (hd : d≤18) (hk : k≤1)
    (hy : c%10+(3+(c+(d+k)/10)/10)=6) :
    2≤(d+c/10)%10+(c+(d+k)/10)%10 ∧
      (d+c/10)%10+(c+(d+k)/10)%10≤13 := by
  have hr : (d+k)/10≤1 := by omega
  have hrc : (d+k)/10=0 ∨ (d+k)/10=1 := by omega
  have hm0 : d%10≤9 := by omega
  have hm1 : (d+1)%10≤9 := by omega
  rcases remaining_second_six c _ hc hr hy with rfl|rfl <;>
    rcases hrc with hq|hq <;>
    simp only [hq,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] <;>
    constructor <;> omega

private theorem remaining_following_seven (c d k : Nat)
    (hc : c≤18) (hd : d≤18) (hk : k≤1)
    (hy : c%10+(3+(c+(d+k)/10)/10)=7) :
    3≤(d+c/10)%10+(c+(d+k)/10)%10 ∧
      (d+c/10)%10+(c+(d+k)/10)%10≤14 := by
  have hr : (d+k)/10≤1 := by omega
  have hrc : (d+k)/10=0 ∨ (d+k)/10=1 := by omega
  have hm0 : d%10≤9 := by omega
  have hm1 : (d+1)%10≤9 := by omega
  rcases remaining_second_seven c _ hc hr hy with rfl|rfl <;>
    rcases hrc with hq|hq <;>
    simp only [hq,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] <;>
    constructor <;> omega

private theorem remaining_following_seventeen_bound (c d k : Nat)
    (hc : c≤18) (hd : d≤18) (hk : k≤1)
    (hy : c%10+(7+(c+(d+k)/10)/10)=17) :
    (d+c/10)%10+(c+(d+k)/10)%10≤9 := by
  have hr : (d+k)/10≤1 := by omega
  obtain ⟨rfl,hq⟩ := remaining_second_seventeen c _ hc hr hy
  simp only [hq,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero]
  omega

private theorem remaining_source_thirteen (P T : List Nat) (y x : Nat)
    (h60 : Accept closing60 P (13::y::x::T)) :
    ∃ c F, P=9::3::c::F ∧ c≤18 ∧ bounded F := by
  obtain ⟨a,b,c,F,rfl⟩ : ∃ a b c F, P=a::b::c::F := by
    have hn := accepted_length closing60 P (13::y::x::T) (by decide) h60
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
  change frameWindow closing60 ([a,b]++(c::F))=[5]++(13::y::x::T)++[] at hw
  rw [hw] at hp
  have hp' : prefixFrame closing60 [a,b] (exitCarry (c::F).reverse 1)=[5,13] := by
    simpa [closing60] using hp.symm
  rw [remaining_two_formula a b _ ha hb hk] at hp'
  simp only [List.cons.injEq] at hp'
  obtain ⟨rfl,rfl⟩ := remaining_pair_thirteen a b _ ha hb hk hp'.1 hp'.2.1
  exact ⟨c,F,rfl,h60.1 c (by simp),fun v hv => h60.1 v (by simp [hv])⟩

private theorem remaining_source_seventeen (P T : List Nat) (y x : Nat)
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
  rw [remaining_two_formula a b _ ha hb hk] at hp'
  simp only [List.cons.injEq] at hp'
  obtain ⟨rfl,rfl⟩ := remaining_pair_seventeen a b _ ha hb hk hp'.1 hp'.2.1
  exact ⟨c,F,rfl,h60.1 c (by simp),fun v hv => h60.1 v (by simp [hv])⟩

private theorem remaining_boundary_cells_thirteen (c y x : Nat) (T : List Nat)
    (hc : c≤18) (h60 : Accept closing60 [9,3,c] (13::y::x::T)) :
    c%10+(3+(c+1)/10)=y ∧ c/10+(c+1)%10=x := by
  have hw := h60.2.2.1
  change frameWindow closing60 [9,3,c]=[5]++(13::y::x::T)++[] at hw
  rw [remaining_boundary_thirteen c hc] at hw
  simp only [List.cons_append,List.nil_append,List.append_nil,List.cons.injEq] at hw
  exact ⟨hw.2.2.1,hw.2.2.2.1⟩

private theorem remaining_boundary_cells_seventeen (c y x : Nat) (T : List Nat)
    (hc : c≤18) (h60 : Accept closing60 [9,7,c] (17::y::x::T)) :
    c%10+(7+(c+1)/10)=y ∧ c/10+(c+1)%10=x := by
  have hw := h60.2.2.1
  change frameWindow closing60 [9,7,c]=[5]++(17::y::x::T)++[] at hw
  rw [remaining_boundary_seventeen c hc] at hw
  simp only [List.cons_append,List.nil_append,List.append_nil,List.cons.injEq] at hw
  exact ⟨hw.2.2.1,hw.2.2.2.1⟩

private theorem remaining_following_cells_thirteen (c d y x : Nat) (F T : List Nat)
    (h60 : Accept closing60 (9::3::c::d::F) (13::y::x::T)) :
    let k := exitCarry F.reverse 1
    k≤1 ∧ c%10+(3+(c+(d+k)/10)/10)=y ∧
      (d+c/10)%10+(c+(d+k)/10)%10=x := by
  let k := exitCarry F.reverse 1
  have hc : c≤18 := h60.1 c (by simp)
  have hd : d≤18 := h60.1 d (by simp)
  have bF : bounded F := fun v hv => h60.1 v (by simp [hv])
  have hk : k≤1 := exit_bound F.reverse 1 (by decide)
    (fun v hv => bF v (List.mem_reverse.mp hv))
  have hp := take_window_prefix closing60 [9,3,c,d] F
  have hw := h60.2.2.1
  change frameWindow closing60 ([9,3,c,d]++F)=[5]++(13::y::x::T)++[] at hw
  rw [hw] at hp
  have hp' : prefixFrame closing60 [9,3,c,d] k=[5,13,y,x] := by
    simpa [closing60,k] using hp.symm
  rw [remaining_four_thirteen c d k hc hd hk] at hp'
  simp only [List.cons.injEq] at hp'
  exact ⟨hk,hp'.2.2.1,hp'.2.2.2.1⟩

private theorem remaining_following_cells_seventeen (c d y x : Nat) (F T : List Nat)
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
  rw [remaining_four_seventeen c d k hc hd hk] at hp'
  simp only [List.cons.injEq] at hp'
  exact ⟨hk,hp'.2.2.1,hp'.2.2.2.1⟩

/-- Complete phase60 output13,6,x forces x in2..13, including source width3. -/
theorem phase60_prefix136_third_bounds (P T : List Nat) (x : Nat)
    (h60 : Accept closing60 P (13::6::x::T)) : 2≤x ∧ x≤13 := by
  obtain ⟨c,F,rfl,hc,hF⟩ := remaining_source_thirteen P T 6 x h60
  cases F with
  | nil =>
    obtain ⟨hy,hx⟩ := remaining_boundary_cells_thirteen c 6 x T hc h60
    simpa only [hx] using remaining_boundary_six c hc hy
  | cons d F =>
    have hd : d≤18 := h60.1 d (by simp)
    obtain ⟨hk,hy,hx⟩ := remaining_following_cells_thirteen c d 6 x F T h60
    simpa only [hx] using remaining_following_six c d _ hc hd hk hy

/-- Complete phase60 output13,7,x forces x in3..14 with the actual finite border. -/
theorem phase60_prefix137_third_bounds (P T : List Nat) (x : Nat)
    (h60 : Accept closing60 P (13::7::x::T)) : 3≤x ∧ x≤14 := by
  obtain ⟨c,F,rfl,hc,hF⟩ := remaining_source_thirteen P T 7 x h60
  cases F with
  | nil =>
    obtain ⟨hy,hx⟩ := remaining_boundary_cells_thirteen c 7 x T hc h60
    simpa only [hx] using remaining_boundary_seven c hc hy
  | cons d F =>
    have hd : d≤18 := h60.1 d (by simp)
    obtain ⟨hk,hy,hx⟩ := remaining_following_cells_thirteen c d 7 x F T h60
    simpa only [hx] using remaining_following_seven c d _ hc hd hk hy

/-- Output17,17 retains the same physical source9,7,9 and its remaining reverse-input1 carry1. -/
theorem phase60_prefix1717_source (P T : List Nat) (x : Nat)
    (h60 : Accept closing60 P (17::17::x::T)) :
    ∃ F, P=9::7::9::F ∧ bounded F ∧ exitCarry F.reverse 1=1 := by
  obtain ⟨c,F,rfl,hc,hF⟩ := remaining_source_seventeen P T 17 x h60
  have hk : exitCarry F.reverse 1≤1 := exit_bound F.reverse 1 (by decide)
    (fun v hv => hF v (List.mem_reverse.mp hv))
  have hp := take_window_prefix closing60 [9,7,c] F
  have hw := h60.2.2.1
  change frameWindow closing60 ([9,7,c]++F)=[5]++(17::17::x::T)++[] at hw
  rw [hw] at hp
  have hp' : prefixFrame closing60 [9,7,c] (exitCarry F.reverse 1)=[5,17,17] := by
    simpa [closing60] using hp.symm
  rw [remaining_three_seventeen c _ hc hk] at hp'
  simp only [List.cons.injEq] at hp'
  obtain ⟨rfl,hk1⟩ := remaining_second_seventeen c _ hc hk hp'.2.2.1
  exact ⟨F,rfl,hF,hk1⟩

/-- Complete phase60 output17,17,x has x at most9. The empty remainder gives its actual boundary. -/
theorem phase60_prefix1717_third_bound (P T : List Nat) (x : Nat)
    (h60 : Accept closing60 P (17::17::x::T)) : x≤9 := by
  obtain ⟨c,F,rfl,hc,hF⟩ := remaining_source_seventeen P T 17 x h60
  cases F with
  | nil =>
    obtain ⟨hy,hx⟩ := remaining_boundary_cells_seventeen c 17 x T hc h60
    simpa only [hx] using remaining_boundary_seventeen_bound c hc hy
  | cons d F =>
    have hd : d≤18 := h60.1 d (by simp)
    obtain ⟨hk,hy,hx⟩ := remaining_following_cells_seventeen c d 17 x F T h60
    simpa only [hx] using remaining_following_seventeen_bound c d _ hc hd hk hy

/-- The three further phase61 bounds hold at every independent original root. -/
theorem first228_phase61_remaining_third_bounds
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T : List Nat) (a y x : Nat)
    (hp : (a=13 ∧ y=6) ∨ (a=13 ∧ y=7) ∨ (a=17 ∧ y=17))
    (h61 : Q ((76*k.val+213)%228)=a::y::x::T) :
    (a=13 ∧ y=6 ∧ 2≤x ∧ x≤13) ∨
    (a=13 ∧ y=7 ∧ 3≤x ∧ x≤14) ∨ (a=17 ∧ y=17 ∧ x≤9) := by
  let s : Nat := (76*k.val+212)%228
  have hk : k.val<3 := k.isLt
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hm : s%76=60 := by dsimp [s]; omega
  have hr : (76*k.val+213)%228=s+1 := by dsimp [s]; omega
  have hl := (literal_first228_iff_original Q).mpr h
  have he : Accept closing60 (Q s) (Q (s+1)) := by
    simpa only [hm,table60,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1] using hl s hs
  have ht : Q (s+1)=a::y::x::T := by simpa only [hr] using h61
  have ha : Accept closing60 (Q s) (a::y::x::T) := by simpa only [ht] using he
  rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have hb := phase60_prefix136_third_bounds (Q s) T x ha
    exact Or.inl ⟨rfl,rfl,hb.1,hb.2⟩
  · have hb := phase60_prefix137_third_bounds (Q s) T x ha
    exact Or.inr (Or.inl ⟨rfl,rfl,hb.1,hb.2⟩)
  · exact Or.inr (Or.inr ⟨rfl,rfl,phase60_prefix1717_third_bound (Q s) T x ha⟩)

#print axioms phase60_prefix136_third_bounds
#print axioms phase60_prefix137_third_bounds
#print axioms phase60_prefix1717_source
#print axioms phase60_prefix1717_third_bound
#print axioms first228_phase61_remaining_third_bounds
end N228ClosingPrefix85
