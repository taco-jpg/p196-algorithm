import P196.N228ClosingPrefix85.Phase53HeadLowerBound
import P196.N228ClosingPrefix85.Phase55HighBranchExclusions

namespace N228ClosingPrefix85
open N152CarrySeparation NeutralRunInverse TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 4000000

/-- If the actual phase54 source starts at least10, its first output cell
dominates its second. Both actual decimal quotients at the source head are1. -/
theorem phase54_source_head_ge_ten_second_le_head
    (S T : List Nat) (u x y : Nat) (hu : 10≤u)
    (h54 : Accept closing54 (u::S) (x::y::T)) : y≤x := by
  obtain ⟨b,F,rfl⟩ : ∃ b F, S=b::F := by
    have hn := accepted_length closing54 (u::S) (x::y::T) (by decide) h54
    cases S with
    | nil => simp at hn
    | cons b F => exact ⟨b,F,rfl⟩
  have hu18 : u≤18 := h54.1 u (by simp)
  have hb : b≤18 := h54.1 b (by simp)
  have bF : bounded F := fun z hz => h54.1 z (by simp [hz])
  have hk : exitCarry F.reverse 1≤1 :=
    exit_bound _ 1 (by decide) (by simpa using bF)
  have hr : (b+exitCarry F.reverse 1)/10≤1 := by omega
  have hlo : (u+1)/10=1 := by omega
  have hhi : (u+(b+exitCarry F.reverse 1)/10)/10=1 := by omega
  have hp := take_window_prefix closing54 [u,b] F
  have hw := h54.2.2.1
  change frameWindow closing54 ([u,b]++F)=[]++(x::y::T)++[2] at hw
  rw [hw] at hp
  have hp0 : prefixFrame closing54 [u,b] (exitCarry F.reverse 1)=[x,y] := by
    simpa [closing54] using hp.symm
  have hp1 :
      [(u+1)%10+9,
       (b+(u+1)/10)%10+(u+(b+exitCarry F.reverse 1)/10)%10]=[x,y] := by
    simpa [prefixFrame,closing54,digits,exitCarry,hhi] using hp0
  simp only [List.cons.injEq] at hp1
  have hdl := Nat.mod_add_div (u+1) 10
  have hdh := Nat.mod_add_div (u+(b+exitCarry F.reverse 1)/10) 10
  rw [hlo] at hdl
  rw [hhi] at hdh
  have hB : (b+(u+1)/10)%10≤9 := by omega
  omega

private theorem phase55_even_head_dominance_scalar (a b k x y : Nat)
    (ha : a≤18) (hb : b≤18) (hk : k≤1) (hprev : b≤a)
    (hg : (a+(b+k)/10)/10=1)
    (h0 : (a+1)%10+(a+(b+k)/10)%10=x)
    (h1 : (b+(a+1)/10)%10+(b+k)%10=y)
    (hx : x%2=0) : y≤x := by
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

/-- The complete consecutive52--55 edges force an even phase56 head to
dominate its next cell. All intermediate words and all frame borders are
the actual ones; no remainder carry is supplied independently. -/
theorem phases52_to55_even_head_second_le_head
    (A B P R T : List Nat) (x y : Nat) (hx : x%2=0)
    (h52 : Accept closing52 A B) (h53 : Accept closing53 B P)
    (h54 : Accept closing54 P R)
    (h55 : Accept closing55 R (x::y::T)) : y≤x := by
  obtain ⟨a,b,F,rfl⟩ : ∃ a b F, R=a::b::F := by
    have hn := accepted_length closing55 R (x::y::T) (by decide) h55
    cases R with
    | nil => simp at hn
    | cons a R =>
      cases R with
      | nil => simp at hn
      | cons b F => exact ⟨a,b,F,rfl⟩
  obtain ⟨u,S,rfl⟩ : ∃ u S, P=u::S := by
    have hn := accepted_length closing54 P (a::b::F) (by decide) h54
    cases P with
    | nil => simp at hn
    | cons u S => exact ⟨u,S,rfl⟩
  have hu : 10≤u := phases52_53_head_ge_ten A B S u h52 h53
  have hprev : b≤a :=
    phase54_source_head_ge_ten_second_le_head S F u a b hu h54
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
  exact phase55_even_head_dominance_scalar a b (exitCarry F.reverse 0) x y
    ha hb hk hprev hg hp1.1 hp1.2.1 hx

/-- Each independent original lap retains the four consecutive actual
predecessors. The bound is uniform in every finite word width. -/
theorem first228_phase56_even_head_second_le_head
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T : List Nat) (x y : Nat) (hx : x%2=0)
    (h56 : Q ((76*k.val+208)%228)=x::y::T) : y≤x := by
  let s : Nat := (76*k.val+204)%228
  have hk : k.val<3 := k.isLt
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hs2 : s+2<228 := by dsimp [s]; omega
  have hs3 : s+3<228 := by dsimp [s]; omega
  have hs4 : s+4<228 := by dsimp [s]; omega
  have hm0 : s%76=52 := by dsimp [s]; omega
  have hm1 : (s+1)%76=53 := by dsimp [s]; omega
  have hm2 : (s+2)%76=54 := by dsimp [s]; omega
  have hm3 : (s+3)%76=55 := by dsimp [s]; omega
  have hr4 : (76*k.val+208)%228=s+4 := by dsimp [s]; omega
  have hn1 : s+1+1=s+2 := by omega
  have hn2 : s+2+1=s+3 := by omega
  have hn3 : s+3+1=s+4 := by omega
  have hl := (literal_first228_iff_original Q).mpr h
  have he52 : Accept closing52 (Q s) (Q (s+1)) := by
    simpa only [hm0,table52,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1]
      using hl s hs
  have he53 : Accept closing53 (Q (s+1)) (Q (s+2)) := by
    simpa only [hm1,table53,hn1,Nat.mod_eq_of_lt hs1,Nat.mod_eq_of_lt hs2]
      using hl (s+1) hs1
  have he54 : Accept closing54 (Q (s+2)) (Q (s+3)) := by
    simpa only [hm2,table54,hn2,Nat.mod_eq_of_lt hs2,Nat.mod_eq_of_lt hs3]
      using hl (s+2) hs2
  have he55 : Accept closing55 (Q (s+3)) (Q (s+4)) := by
    simpa only [hm3,table55,hn3,Nat.mod_eq_of_lt hs3,Nat.mod_eq_of_lt hs4]
      using hl (s+3) hs3
  have ht : Q (s+4)=x::y::T := by simpa only [hr4] using h56
  have he : Accept closing55 (Q (s+3)) (x::y::T) := by
    simpa only [ht] using he55
  exact phases52_to55_even_head_second_le_head
    (Q s) (Q (s+1)) (Q (s+2)) (Q (s+3)) T x y hx he52 he53 he54 he

/-- The remaining even-head predecessor10,12 is impossible at phase56 of
every independent original lap, without any condition on its tail. -/
theorem first228_phase56_no_prefix1012
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T : List Nat) :
    Q ((76*k.val+208)%228)≠10::12::T := by
  intro ht
  have hb := first228_phase56_even_head_second_le_head Q h k T 10 12
    (by decide) ht
  omega

#print axioms phase54_source_head_ge_ten_second_le_head
#print axioms phases52_to55_even_head_second_le_head
#print axioms first228_phase56_even_head_second_le_head
#print axioms first228_phase56_no_prefix1012
end N228ClosingPrefix85
