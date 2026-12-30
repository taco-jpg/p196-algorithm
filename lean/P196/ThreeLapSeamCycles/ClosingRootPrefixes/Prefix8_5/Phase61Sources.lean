import P196.ThreeLapSeamCycles.ClosingRootPrefixes.Prefix8_5_6.SixEdges.Core
import P196.SeamPeriod76.LiteralCheckerBridge.PeriodicAdapter

namespace N228ClosingPrefix85
open N152CarrySeparation NeutralRunInverse NeutralEvenBarrier TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N228ClosingPrefix N76LiteralBridge N228ClosingPrefix856SixEdges
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-- Phase61 is exactly the already defined literal phase71 frame. -/
def closing61 : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame :=
  N228ClosingPrefix856SixEdges.closing71

theorem table61 : tableFrame 61=closing61 := rfl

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

private theorem formula61_two (a b k : Nat) :
    prefixFrame closing61 [a,b] k =
      [a%10+(a+(b+k)/10)%10,
       (b+a/10)%10+(b+k)%10] := by
  simp [prefixFrame,closing61,closing71,digits,exitCarry]

private theorem head61_six (a q : Nat)
    (ha : a≤18) (hq : q≤1) (hgate : (a+q)/10=1)
    (hs : a%10+(a+q)%10=6) : a=13 ∧ q=0 := by
  have hd := Nat.mod_add_div a 10
  have he := Nat.mod_add_div (a+q) 10
  rw [hgate] at he
  have hqa : a/10=0 ∨ a/10=1 := by omega
  rcases hqa with hqa|hqa <;> rw [hqa] at hd <;> omega

private theorem second61_four_six (b k y : Nat)
    (hb : b≤18) (hk : k≤1) (hgate : (b+k)/10=0)
    (hy : y=4 ∨ y=6)
    (hs : (b+1)%10+(b+k)%10=y) :
    (y=4 ∧ b=1 ∧ k=1) ∨ (y=6 ∧ b=2 ∧ k=1) := by
  have hb9 : b≤9 := by omega
  by_cases h9 : b=9
  · subst b
    have hk0 : k=0 := by omega
    subst k
    rcases hy with rfl|rfl <;> simp at hs
  · have hb8 : b≤8 := by omega
    have hq : (b+1)/10=0 := by omega
    have hd := Nat.mod_add_div (b+1) 10
    have he := Nat.mod_add_div (b+k) 10
    rw [hq] at hd
    rw [hgate] at he
    rcases hy with rfl|rfl <;> omega

private theorem phase61_pair_data (P T : List Nat) (y : Nat)
    (hy : y=4 ∨ y=6)
    (h61 : Accept closing61 P (6::y::T)) :
    ∃ F, bounded F ∧
      ((y=4 ∧ P=13::1::F ∧ exitCarry F.reverse 0=1) ∨
       (y=6 ∧ P=13::2::F ∧ exitCarry F.reverse 0=1)) := by
  obtain ⟨a,b,F,rfl⟩ := source_two closing61 P T 6 y (by decide) h61
  have ha : a≤18 := h61.1 a (by simp)
  have hb : b≤18 := h61.1 b (by simp)
  have bF : bounded F := fun v hv => h61.1 v (by simp [hv])
  have hk : exitCarry F.reverse 0≤1 := exit_bound F.reverse 0 (by decide)
    (fun v hv => bF v (List.mem_reverse.mp hv))
  have hfull := exit_bound (a::b::F).reverse 0 (by decide)
    (fun v hv => h61.1 v (List.mem_reverse.mp hv))
  have hne : exitCarry (a::b::F).reverse 0≠0 := by
    intro hz
    have hg := h61.2.1
    change (if exitCarry (a::b::F).reverse 0=0 then false else true)=true at hg
    rw [hz] at hg
    simp at hg
  have hg : exitCarry (a::b::F).reverse 0=1 := by omega
  rw [high_cons,high_cons] at hg
  have hp := prefix_two closing61 a b 6 y F T rfl h61
  change prefixFrame closing61 [a,b] (exitCarry F.reverse 0)=[6,y] at hp
  rw [formula61_two] at hp
  simp only [List.cons.injEq] at hp
  have hq : (b+exitCarry F.reverse 0)/10≤1 := by omega
  obtain ⟨rfl,hq0⟩ :=
    head61_six a ((b+exitCarry F.reverse 0)/10) ha hq hg hp.1
  have hs : (b+1)%10+(b+exitCarry F.reverse 0)%10=y := by
    simpa using hp.2.1
  have hc := second61_four_six b (exitCarry F.reverse 0) y hb hk hq0 hy hs
  refine ⟨F,bF,?_⟩
  rcases hc with ⟨rfl,rfl,hk1⟩|⟨rfl,rfl,hk1⟩
  · exact Or.inl ⟨rfl,rfl,hk1⟩
  · exact Or.inr ⟨rfl,rfl,hk1⟩

/-- The actual phase61 predecessor of6,4 has the physical prefix13,1.
Its same remaining tail has reverse-input0 carry1. -/
theorem phase61_prefix64_preimage (P T : List Nat)
    (h61 : Accept closing61 P (6::4::T)) :
    ∃ F, bounded F ∧ P=13::1::F ∧ exitCarry F.reverse 0=1 := by
  obtain ⟨F,bF,hc⟩ := phase61_pair_data P T 4 (Or.inl rfl) h61
  rcases hc with ⟨hy,hP,hk⟩|⟨hy,hP,hk⟩
  · exact ⟨F,bF,hP,hk⟩
  · omega

/-- The actual phase61 predecessor of6,6 has the physical prefix13,2,
with the same remaining-tail carry1 and the full right border10. -/
theorem phase61_prefix66_preimage (P T : List Nat)
    (h61 : Accept closing61 P (6::6::T)) :
    ∃ F, bounded F ∧ P=13::2::F ∧ exitCarry F.reverse 0=1 := by
  obtain ⟨F,bF,hc⟩ := phase61_pair_data P T 6 (Or.inr rfl) h61
  rcases hc with ⟨hy,hP,hk⟩|⟨hy,hP,hk⟩
  · omega
  · exact ⟨F,bF,hP,hk⟩

/-- These necessary predecessor constraints hold on each independent
original lap, with arbitrary finite tails and no leading85 premise. -/
theorem first228_phase62_six_pair_preimages (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat)
    (y : Nat) (hy : y=4 ∨ y=6)
    (h62 : Q ((76*k.val+214)%228)=6::y::T) :
    ∃ F, bounded F ∧
      ((y=4 ∧ Q ((76*k.val+213)%228)=13::1::F ∧ exitCarry F.reverse 0=1) ∨
       (y=6 ∧ Q ((76*k.val+213)%228)=13::2::F ∧ exitCarry F.reverse 0=1)) := by
  let s : Nat := (76*k.val+213)%228
  have hk : k.val<3 := k.isLt
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hm : s%76=61 := by dsimp [s]; omega
  have hr : (76*k.val+214)%228=s+1 := by dsimp [s]; omega
  have hy' : Q (s+1)=6::y::T := by simpa only [hr] using h62
  have hl := (literal_first228_iff_original Q).mpr h
  have he : Accept closing61 (Q s) (6::y::T) := by
    simpa only [hm,table61,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1,hy']
      using hl s hs
  exact phase61_pair_data (Q s) T y hy he

#print axioms phase61_prefix64_preimage
#print axioms phase61_prefix66_preimage
#print axioms first228_phase62_six_pair_preimages
end N228ClosingPrefix85
