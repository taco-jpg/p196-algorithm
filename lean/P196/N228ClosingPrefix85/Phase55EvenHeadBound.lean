import P196.N228ClosingPrefix85.Phase55HighBranchExclusions

namespace N228ClosingPrefix85
open N152CarrySeparation NeutralRunInverse TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 4000000

private theorem phase54_head_second_inequality (a r B x y : Nat)
    (ha : a≤18) (hr : r≤1) (hB : B≤9) (hx : 9≤x)
    (h0 : (a+1)%10+(8+(a+r)/10)=x)
    (h1 : B+(a+r)%10=y) : y≤x+1 := by
  have hl : (a+1)/10=0 ∨ (a+1)/10=1 := by omega
  have hh : (a+r)/10=0 ∨ (a+r)/10=1 := by omega
  have hdl := Nat.mod_add_div (a+1) 10
  have hdh := Nat.mod_add_div (a+r) 10
  have hml : (a+1)%10≤9 := by omega
  have hmh : (a+r)%10≤9 := by omega
  rcases hl with hl0|hl0 <;> rcases hh with hh0|hh0
  all_goals
    rw [hl0] at hdl
    rw [hh0] at hdh h0
    omega

/-- Every full phase54 edge with target head at least9 bounds its next
target cell by that same head plus1. The target may have exactly two cells. -/
theorem phase54_head_ge_nine_second_bound (P T : List Nat) (x y : Nat)
    (hx : 9≤x) (h54 : Accept closing54 P (x::y::T)) : y≤x+1 := by
  obtain ⟨a,b,F,rfl⟩ : ∃ a b F, P=a::b::F := by
    have hn := accepted_length closing54 P (x::y::T) (by decide) h54
    cases P with
    | nil => simp at hn
    | cons a P =>
      cases P with
      | nil => simp at hn
      | cons b F => exact ⟨a,b,F,rfl⟩
  have ha : a≤18 := h54.1 a (by simp)
  have hb : b≤18 := h54.1 b (by simp)
  have bF : bounded F := fun z hz => h54.1 z (by simp [hz])
  have hk : exitCarry F.reverse 1≤1 :=
    exit_bound _ 1 (by decide) (by simpa using bF)
  have hr : (b+exitCarry F.reverse 1)/10≤1 := by omega
  have he : (a+(b+exitCarry F.reverse 1)/10)/10=0 ∨
      (a+(b+exitCarry F.reverse 1)/10)/10=1 := by omega
  have hp := take_window_prefix closing54 [a,b] F
  have hw := h54.2.2.1
  change frameWindow closing54 ([a,b]++F)=[]++(x::y::T)++[2] at hw
  rw [hw] at hp
  have hp0 : prefixFrame closing54 [a,b] (exitCarry F.reverse 1)=[x,y] := by
    simpa [closing54] using hp.symm
  have hp1 :
      [(a+1)%10+(8+(a+(b+exitCarry F.reverse 1)/10)/10),
       (b+(a+1)/10)%10+(a+(b+exitCarry F.reverse 1)/10)%10]=[x,y] := by
    rcases he with he0|he0
    all_goals simpa [prefixFrame,closing54,digits,exitCarry,he0] using hp0
  simp only [List.cons.injEq] at hp1
  have hB : (b+(a+1)/10)%10≤9 := by omega
  exact phase54_head_second_inequality a ((b+exitCarry F.reverse 1)/10)
    ((b+(a+1)/10)%10) x y ha hr hB hx hp1.1 hp1.2.1

private theorem phase55_even_head_scalar (a b k x y : Nat)
    (ha : a≤18) (hb : b≤18) (hk : k≤1) (hprev : b≤a+1)
    (hg : (a+(b+k)/10)/10=1)
    (h0 : (a+1)%10+(a+(b+k)/10)%10=x)
    (h1 : (b+(a+1)/10)%10+(b+k)%10=y)
    (hx : x%2=0) : y≤x+2 := by
  have hr : (b+k)/10≤1 := by omega
  have ha9 : 9≤a := by omega
  have hl : (a+1)/10=1 := by omega
  have hda := Nat.mod_add_div (a+1) 10
  have hdr := Nat.mod_add_div (a+(b+k)/10) 10
  rw [hl] at hda
  rw [hg] at hdr
  have hr1 : (b+k)/10=1 := by
    have hrCases : (b+k)/10=0 ∨ (b+k)/10=1 := by omega
    rcases hrCases with hr0|hr0
    · rw [hr0] at hdr h0
      omega
    · exact hr0
  have hhead : x+18=2*a := by
    rw [hr1] at hdr h0
    omega
  have hb9 : 9≤b := by omega
  have hbl : (b+1)/10=1 := by omega
  have hdb := Nat.mod_add_div (b+1) 10
  have hdk := Nat.mod_add_div (b+k) 10
  rw [hbl] at hdb
  rw [hr1] at hdk
  rw [hl] at h1
  omega

/-- Consecutive complete phase54 and55 edges bound the second output cell
by an even first output cell plus2. The two edges share their actual middle
word; no carry is chosen independently and no width is fixed. -/
theorem phases54_55_even_head_second_bound (P R T : List Nat) (x y : Nat)
    (hx : x%2=0) (h54 : Accept closing54 P R)
    (h55 : Accept closing55 R (x::y::T)) : y≤x+2 := by
  obtain ⟨a,b,F,rfl⟩ : ∃ a b F, R=a::b::F := by
    have hn := accepted_length closing55 R (x::y::T) (by decide) h55
    cases R with
    | nil => simp at hn
    | cons a R =>
      cases R with
      | nil => simp at hn
      | cons b F => exact ⟨a,b,F,rfl⟩
  have ha : a≤18 := h55.1 a (by simp)
  have hb : b≤18 := h55.1 b (by simp)
  have bF : bounded F := fun z hz => h55.1 z (by simp [hz])
  have hk : exitCarry F.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (by simpa using bF)
  have hre : exitCarry (a::b::F).reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun x hx => h55.1 x (List.mem_reverse.mp hx))
  have hrne : exitCarry (a::b::F).reverse 0≠0 := by
    intro hz
    have hg0 := h55.2.1
    change (if exitCarry (a::b::F).reverse 0=0 then false else true)=true at hg0
    rw [hz] at hg0
    simp at hg0
  have hre1 : exitCarry (a::b::F).reverse 0=1 := by omega
  have hg : (a+(b+exitCarry F.reverse 0)/10)/10=1 := by
    simpa only [high_cons] using hre1
  have hr : (b+exitCarry F.reverse 0)/10≤1 := by omega
  have ha9 : 9≤a := by omega
  have hprev : b≤a+1 := phase54_head_ge_nine_second_bound P F a b ha9 h54
  have hp := take_window_prefix closing55 [a,b] F
  have hw := h55.2.2.1
  change frameWindow closing55 ([a,b]++F)=[]++(x::y::T)++[4] at hw
  rw [hw] at hp
  have hp0 : prefixFrame closing55 [a,b] (exitCarry F.reverse 0)=[x,y] := by
    simpa [closing55] using hp.symm
  have hp1 :
      [(a+1)%10+(a+(b+exitCarry F.reverse 0)/10)%10,
       (b+(a+1)/10)%10+(b+exitCarry F.reverse 0)%10]=[x,y] := by
    simpa [prefixFrame,closing55,digits,exitCarry] using hp0
  simp only [List.cons.injEq] at hp1
  exact phase55_even_head_scalar a b (exitCarry F.reverse 0) x y
    ha hb hk hprev hg hp1.1 hp1.2.1 hx

/-- The even-head bound uses each independent original lap's consecutive
actual phase54 and55 words. It does not identify the three lap roots. -/
theorem first228_phase56_even_head_second_bound
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T : List Nat) (x y : Nat) (hx : x%2=0)
    (h56 : Q ((76*k.val+208)%228)=x::y::T) : y≤x+2 := by
  let s : Nat := (76*k.val+206)%228
  have hk : k.val<3 := k.isLt
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hs2 : s+2<228 := by dsimp [s]; omega
  have hm0 : s%76=54 := by dsimp [s]; omega
  have hm1 : (s+1)%76=55 := by dsimp [s]; omega
  have hr2 : (76*k.val+208)%228=s+2 := by dsimp [s]; omega
  have hn1 : s+1+1=s+2 := by omega
  have hl := (literal_first228_iff_original Q).mpr h
  have he54 : Accept closing54 (Q s) (Q (s+1)) := by
    simpa only [hm0,table54,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1]
      using hl s hs
  have he55 : Accept closing55 (Q (s+1)) (Q (s+2)) := by
    simpa only [hm1,table55,hn1,Nat.mod_eq_of_lt hs1,Nat.mod_eq_of_lt hs2]
      using hl (s+1) hs1
  have ht : Q (s+2)=x::y::T := by simpa only [hr2] using h56
  have he : Accept closing55 (Q (s+1)) (x::y::T) := by
    simpa only [ht] using he55
  exact phases54_55_even_head_second_bound (Q s) (Q (s+1)) T x y hx he54 he

/-- Two predecessor pairs in the remaining low branches are impossible,
at every original lap, with no assumption about the remaining word. -/
theorem first228_phase56_no_prefix1016_or1217
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T : List Nat) :
    Q ((76*k.val+208)%228)≠10::16::T ∧
    Q ((76*k.val+208)%228)≠12::17::T := by
  constructor
  · intro ht
    have hb := first228_phase56_even_head_second_bound Q h k T 10 16
      (by decide) ht
    omega
  · intro ht
    have hb := first228_phase56_even_head_second_bound Q h k T 12 17
      (by decide) ht
    omega

#print axioms phase54_head_ge_nine_second_bound
#print axioms phases54_55_even_head_second_bound
#print axioms first228_phase56_even_head_second_bound
#print axioms first228_phase56_no_prefix1016_or1217
end N228ClosingPrefix85
