import P196.ThreeLapSeamCycles.ClosingRootPrefixes.Prefix8_5_6.TwelveEdges.Core

namespace N228ClosingPrefix85
open N152CarrySeparation NeutralRunInverse NeutralEvenBarrier TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N228ClosingPrefix N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

def closing60 : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame :=
  ⟨1,1,1,[0],[5],[],true,true,[1],[6],[],true,true,[5],[]⟩

theorem table60 : tableFrame 60=closing60 := rfl

private theorem formula60_two (a b k : Nat)
    (ha : a≤18) (hb : b≤18) (hk : k≤1) :
    prefixFrame closing60 [a,b] k =
      [(a+1)%10+(5+(a+(b+k)/10)/10),
       (b+(a+1)/10)%10+(a+(b+k)/10)%10] := by
  have hq : (b+k)/10≤1 := by omega
  have hp : (a+(b+k)/10)/10=0 ∨ (a+(b+k)/10)/10=1 := by omega
  rcases hp with hp|hp <;> simp [prefixFrame,closing60,digits,exitCarry,hp]

private theorem phase60_pair_scalar (a b k : Nat)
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

private theorem formula60_known_three (c k : Nat) (hc : c≤18) (hk : k≤1) :
    prefixFrame closing60 [9,3,c] k = [5,13,c%10+(3+(c+k)/10)] := by
  have hq : (c+k)/10=0 ∨ (c+k)/10=1 := by omega
  rcases hq with hq|hq <;> simp [prefixFrame,closing60,digits,exitCarry,hq]

/-- The actual left-border5 phase60 edge cannot emit13 followed by0,1,2.
The width2 boundary case is retained explicitly rather than imposing a longer source. -/
theorem phase60_prefix13_second_lower (P T : List Nat) (y : Nat)
    (h60 : Accept closing60 P (13::y::T)) : 3≤y := by
  obtain ⟨a,b,F,rfl⟩ : ∃ a b F, P=a::b::F := by
    have hn := accepted_length closing60 P (13::y::T) (by decide) h60
    cases P with
    | nil => simp at hn
    | cons a P =>
      cases P with
      | nil => simp at hn
      | cons b F => exact ⟨a,b,F,rfl⟩
  have ha : a≤18 := h60.1 a (by simp)
  have hb : b≤18 := h60.1 b (by simp)
  have bF : bounded F := fun v hv => h60.1 v (by simp [hv])
  have hk : exitCarry F.reverse 1≤1 := exit_bound F.reverse 1 (by decide)
    (fun v hv => bF v (List.mem_reverse.mp hv))
  have hp := take_window_prefix closing60 [a,b] F
  have hw := h60.2.2.1
  change frameWindow closing60 ([a,b]++F)=[5]++(13::y::T)++[] at hw
  rw [hw] at hp
  have hp' : prefixFrame closing60 [a,b] (exitCarry F.reverse 1)=[5,13] := by
    simpa [closing60] using hp.symm
  rw [formula60_two a b _ ha hb hk] at hp'
  simp only [List.cons.injEq] at hp'
  obtain ⟨rfl,rfl⟩ := phase60_pair_scalar a b _ ha hb hk hp'.1 hp'.2.1
  cases F with
  | nil =>
    have hc : frameWindow closing60 [9,3]=[5,13,4] := by decide
    change frameWindow closing60 [9,3]=[5]++(13::y::T)++[] at hw
    rw [hc] at hw
    simp only [List.cons_append,List.nil_append,List.append_nil,List.cons.injEq] at hw
    have hy : 4=y := hw.2.2.1
    omega
  | cons c F =>
    have hc : c≤18 := bF c (by simp)
    have bF' : bounded F := fun v hv => bF v (by simp [hv])
    have hk3 : exitCarry F.reverse 1≤1 := exit_bound F.reverse 1 (by decide)
      (fun v hv => bF' v (List.mem_reverse.mp hv))
    have hp3 := take_window_prefix closing60 [9,3,c] F
    have hw3 := h60.2.2.1
    change frameWindow closing60 ([9,3,c]++F)=[5]++(13::y::T)++[] at hw3
    rw [hw3] at hp3
    have hp3' : prefixFrame closing60 [9,3,c] (exitCarry F.reverse 1)=[5,13,y] := by
      simpa [closing60] using hp3.symm
    rw [formula60_known_three c _ hc hk3] at hp3'
    simp only [List.cons.injEq] at hp3'
    have hy := hp3'.2.2.1
    omega

/-- The lower bound applies to phase61 in every independent original lap.
There is no leading-pair or fixed-width premise. -/
theorem first228_phase61_head13_second_lower
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T : List Nat) (y : Nat)
    (h61 : Q ((76*k.val+213)%228)=13::y::T) : 3≤y := by
  let s : Nat := (76*k.val+212)%228
  have hk : k.val<3 := k.isLt
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hm : s%76=60 := by dsimp [s]; omega
  have hr : (76*k.val+213)%228=s+1 := by dsimp [s]; omega
  have hl := (literal_first228_iff_original Q).mpr h
  have he : Accept closing60 (Q s) (Q (s+1)) := by
    simpa only [hm,table60,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1] using hl s hs
  have ht : Q (s+1)=13::y::T := by simpa only [hr] using h61
  apply phase60_prefix13_second_lower (Q s) T y
  simpa only [ht] using he

#print axioms phase60_prefix13_second_lower
#print axioms first228_phase61_head13_second_lower
end N228ClosingPrefix85
