import P196.ThreeLapSeamCycles.ClosingRootPrefixes.Prefix8_5.Phase61Sources

namespace N228ClosingPrefix85
open N152CarrySeparation NeutralRunInverse NeutralEvenBarrier TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N228ClosingPrefix N76LiteralBridge N228ClosingPrefix856SixEdges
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

private theorem formula61_three (a b c k : Nat) :
    prefixFrame closing61 [a,b,c] k =
      [a%10+(a+(b+(c+k)/10)/10)%10,
       (b+a/10)%10+(b+(c+k)/10)%10,
       (c+(b+a/10)/10)%10+(c+k)%10] := by
  simp [prefixFrame,closing61,closing71,digits,exitCarry]

private theorem head61_fifteen (a p : Nat)
    (ha : a≤18) (hp : p≤1) (hgate : (a+p)/10=1)
    (hs : a%10+(a+p)%10=15) : a=17 ∧ p=1 := by
  have hd := Nat.mod_add_div a 10
  have he := Nat.mod_add_div (a+p) 10
  rw [hgate] at he
  have hqa : a/10=0 ∨ a/10=1 := by omega
  rcases hqa with hqa|hqa <;> rw [hqa] at hd <;> omega

private theorem second61_four_thirteen_six (b q y : Nat)
    (hb : b≤18) (hq : q≤1) (hgate : (b+q)/10=1)
    (hy : y=4 ∨ y=13 ∨ y=6)
    (hs : (b+1)%10+(b+q)%10=y) :
    (y=4 ∧ b=11 ∧ q=1) ∨
      (y=13 ∧ b=16 ∧ q=0) ∨ (y=6 ∧ b=12 ∧ q=1) := by
  have hb9 : 9≤b := by omega
  by_cases hb10 : 10≤b
  · have hdiv : (b+1)/10=1 := by omega
    have hd := Nat.mod_add_div (b+1) 10
    have he := Nat.mod_add_div (b+q) 10
    rw [hdiv] at hd
    rw [hgate] at he
    rcases hy with rfl|rfl|rfl <;> omega
  · have hb' : b=9 := by omega
    subst b
    have hq' : q=1 := by omega
    subst q
    rcases hy with rfl|rfl|rfl <;> simp at hs

private theorem third61_high (c k z : Nat)
    (hc : c≤18) (hk : k≤1) (hgate : (c+k)/10=1)
    (hz : z=15 ∨ z=18 ∨ z=16)
    (hs : (c+1)%10+(c+k)%10=z) :
    (z=15 ∧ c=17 ∧ k=0) ∨
      (z=18 ∧ c=18 ∧ k=1) ∨ (z=16 ∧ c=17 ∧ k=1) := by
  have hc9 : 9≤c := by omega
  by_cases hc10 : 10≤c
  · have hdiv : (c+1)/10=1 := by omega
    have hd := Nat.mod_add_div (c+1) 10
    have he := Nat.mod_add_div (c+k) 10
    rw [hdiv] at hd
    rw [hgate] at he
    rcases hz with rfl|rfl|rfl <;> omega
  · have hc' : c=9 := by omega
    subst c
    have hk' : k=1 := by omega
    subst k
    rcases hz with rfl|rfl|rfl <;> simp at hs

private theorem third61_low (c k z : Nat)
    (hc : c≤18) (hk : k≤1) (hgate : (c+k)/10=0)
    (hz : z=6 ∨ z=15)
    (hs : (c+1)%10+(c+k)%10=z) :
    (z=6 ∧ c=2 ∧ k=1) ∨ (z=15 ∧ c=7 ∧ k=0) := by
  have hc9 : c≤9 := by omega
  by_cases hc' : c=9
  · subst c
    have hk' : k=0 := by omega
    subst k
    rcases hz with rfl|rfl <;> simp at hs
  · have hc8 : c≤8 := by omega
    have hdiv : (c+1)/10=0 := by omega
    have hd := Nat.mod_add_div (c+1) 10
    have he := Nat.mod_add_div (c+k) 10
    rw [hdiv] at hd
    rw [hgate] at he
    rcases hz with rfl|rfl <;> omega

private theorem phase61_target15_data (P T : List Nat) (B C : Nat)
    (h61 : Accept closing61 P (15::B::C::T)) :
    ∃ b c F, P=17::b::c::F ∧ bounded F ∧ b≤18 ∧ c≤18 ∧
      exitCarry F.reverse 0≤1 ∧ (b+(c+exitCarry F.reverse 0)/10)/10=1 ∧
      (b+1)%10+(b+(c+exitCarry F.reverse 0)/10)%10=B ∧
      (c+(b+1)/10)%10+(c+exitCarry F.reverse 0)%10=C := by
  obtain ⟨a,b,c,F,rfl⟩ := source_three closing61 P T 15 B C (by decide) h61
  have ha : a≤18 := h61.1 a (by simp)
  have hb : b≤18 := h61.1 b (by simp)
  have hc : c≤18 := h61.1 c (by simp)
  have bF : bounded F := fun v hv => h61.1 v (by simp [hv])
  have hk : exitCarry F.reverse 0≤1 := exit_bound F.reverse 0 (by decide)
    (fun v hv => bF v (List.mem_reverse.mp hv))
  have hfull := exit_bound (a::b::c::F).reverse 0 (by decide)
    (fun v hv => h61.1 v (List.mem_reverse.mp hv))
  have hne : exitCarry (a::b::c::F).reverse 0≠0 := by
    intro hz
    have hg := h61.2.1
    change (if exitCarry (a::b::c::F).reverse 0=0 then false else true)=true at hg
    rw [hz] at hg
    simp at hg
  have hg : exitCarry (a::b::c::F).reverse 0=1 := by omega
  rw [high_cons,high_cons,high_cons] at hg
  have hp := prefix_three closing61 a b c 15 B C F T rfl h61
  change prefixFrame closing61 [a,b,c] (exitCarry F.reverse 0)=[15,B,C] at hp
  rw [formula61_three] at hp
  simp only [List.cons.injEq] at hp
  have hq : (c+exitCarry F.reverse 0)/10≤1 := by omega
  have hbp : (b+(c+exitCarry F.reverse 0)/10)/10≤1 := by omega
  obtain ⟨rfl,hbp1⟩ :=
    head61_fifteen a ((b+(c+exitCarry F.reverse 0)/10)/10) ha hbp hg hp.1
  have hsecond : (b+1)%10+(b+(c+exitCarry F.reverse 0)/10)%10=B := by
    simpa only [Nat.reduceDiv] using hp.2.1
  have hthird : (c+(b+1)/10)%10+(c+exitCarry F.reverse 0)%10=C := by
    simpa only [Nat.reduceDiv] using hp.2.2.1
  exact ⟨b,c,F,rfl,bF,hb,hc,hk,hbp1,hsecond,hthird⟩

/-- The actual phase61 target15,4,15 requires source17,11,17
and reverse-input0 carry0 on the same finite remainder. -/
theorem phase61_prefix15415_preimage (P T : List Nat)
    (h61 : Accept closing61 P (15::4::15::T)) :
    ∃ F, bounded F ∧ P=17::11::17::F ∧ exitCarry F.reverse 0=0 := by
  obtain ⟨b,c,F,hP,bF,hb,hc,hk,hgate,h1,h2⟩ := phase61_target15_data P T 4 15 h61
  have hq : (c+exitCarry F.reverse 0)/10≤1 := by omega
  have hsecond := second61_four_thirteen_six b _ 4 hb hq hgate (Or.inl rfl) h1
  have hbq : b=11 ∧ (c+exitCarry F.reverse 0)/10=1 := by
    rcases hsecond with ⟨hy,hb,hq⟩|⟨hy,hb,hq⟩|⟨hy,hb,hq⟩ <;> omega
  obtain ⟨rfl,hq1⟩ := hbq
  have ht : (c+1)%10+(c+exitCarry F.reverse 0)%10=15 := by
    simpa only [Nat.reduceAdd,Nat.reduceDiv] using h2
  have hthird := third61_high c _ 15 hc hk hq1 (Or.inl rfl) ht
  have hck : c=17 ∧ exitCarry F.reverse 0=0 := by
    rcases hthird with ⟨hz,hc,hk⟩|⟨hz,hc,hk⟩|⟨hz,hc,hk⟩ <;> omega
  obtain ⟨rfl,hk0⟩ := hck
  exact ⟨F,bF,hP,hk0⟩

/-- The actual phase61 target15,4,18 requires source17,11,18,
with its same physical remainder supplying carry1. -/
theorem phase61_prefix15418_preimage (P T : List Nat)
    (h61 : Accept closing61 P (15::4::18::T)) :
    ∃ F, bounded F ∧ P=17::11::18::F ∧ exitCarry F.reverse 0=1 := by
  obtain ⟨b,c,F,hP,bF,hb,hc,hk,hgate,h1,h2⟩ := phase61_target15_data P T 4 18 h61
  have hq : (c+exitCarry F.reverse 0)/10≤1 := by omega
  have hsecond := second61_four_thirteen_six b _ 4 hb hq hgate (Or.inl rfl) h1
  have hbq : b=11 ∧ (c+exitCarry F.reverse 0)/10=1 := by
    rcases hsecond with ⟨hy,hb,hq⟩|⟨hy,hb,hq⟩|⟨hy,hb,hq⟩ <;> omega
  obtain ⟨rfl,hq1⟩ := hbq
  have ht : (c+1)%10+(c+exitCarry F.reverse 0)%10=18 := by
    simpa only [Nat.reduceAdd,Nat.reduceDiv] using h2
  have hthird := third61_high c _ 18 hc hk hq1 (Or.inr (Or.inl rfl)) ht
  have hck : c=18 ∧ exitCarry F.reverse 0=1 := by
    rcases hthird with ⟨hz,hc,hk⟩|⟨hz,hc,hk⟩|⟨hz,hc,hk⟩ <;> omega
  obtain ⟨rfl,hk1⟩ := hck
  exact ⟨F,bF,hP,hk1⟩

/-- The actual phase61 target15,13,6 requires source17,16,2
and carry1 on the same physical remainder. -/
theorem phase61_prefix15136_preimage (P T : List Nat)
    (h61 : Accept closing61 P (15::13::6::T)) :
    ∃ F, bounded F ∧ P=17::16::2::F ∧ exitCarry F.reverse 0=1 := by
  obtain ⟨b,c,F,hP,bF,hb,hc,hk,hgate,h1,h2⟩ := phase61_target15_data P T 13 6 h61
  have hq : (c+exitCarry F.reverse 0)/10≤1 := by omega
  have hsecond := second61_four_thirteen_six b _ 13 hb hq hgate (Or.inr (Or.inl rfl)) h1
  have hbq : b=16 ∧ (c+exitCarry F.reverse 0)/10=0 := by
    rcases hsecond with ⟨hy,hb,hq⟩|⟨hy,hb,hq⟩|⟨hy,hb,hq⟩ <;> omega
  obtain ⟨rfl,hq0⟩ := hbq
  have ht : (c+1)%10+(c+exitCarry F.reverse 0)%10=6 := by
    simpa only [Nat.reduceAdd,Nat.reduceDiv] using h2
  have hthird := third61_low c _ 6 hc hk hq0 (Or.inl rfl) ht
  have hck : c=2 ∧ exitCarry F.reverse 0=1 := by
    rcases hthird with ⟨hz,hc,hk⟩|⟨hz,hc,hk⟩ <;> omega
  obtain ⟨rfl,hk1⟩ := hck
  exact ⟨F,bF,hP,hk1⟩

/-- The actual phase61 target15,13,15 requires source17,16,7
and carry0 on the same physical remainder. -/
theorem phase61_prefix151315_preimage (P T : List Nat)
    (h61 : Accept closing61 P (15::13::15::T)) :
    ∃ F, bounded F ∧ P=17::16::7::F ∧ exitCarry F.reverse 0=0 := by
  obtain ⟨b,c,F,hP,bF,hb,hc,hk,hgate,h1,h2⟩ := phase61_target15_data P T 13 15 h61
  have hq : (c+exitCarry F.reverse 0)/10≤1 := by omega
  have hsecond := second61_four_thirteen_six b _ 13 hb hq hgate (Or.inr (Or.inl rfl)) h1
  have hbq : b=16 ∧ (c+exitCarry F.reverse 0)/10=0 := by
    rcases hsecond with ⟨hy,hb,hq⟩|⟨hy,hb,hq⟩|⟨hy,hb,hq⟩ <;> omega
  obtain ⟨rfl,hq0⟩ := hbq
  have ht : (c+1)%10+(c+exitCarry F.reverse 0)%10=15 := by
    simpa only [Nat.reduceAdd,Nat.reduceDiv] using h2
  have hthird := third61_low c _ 15 hc hk hq0 (Or.inr rfl) ht
  have hck : c=7 ∧ exitCarry F.reverse 0=0 := by
    rcases hthird with ⟨hz,hc,hk⟩|⟨hz,hc,hk⟩ <;> omega
  obtain ⟨rfl,hk0⟩ := hck
  exact ⟨F,bF,hP,hk0⟩

/-- The actual phase61 target15,6,16 requires source17,12,17
and carry1 on the same physical remainder. -/
theorem phase61_prefix15616_preimage (P T : List Nat)
    (h61 : Accept closing61 P (15::6::16::T)) :
    ∃ F, bounded F ∧ P=17::12::17::F ∧ exitCarry F.reverse 0=1 := by
  obtain ⟨b,c,F,hP,bF,hb,hc,hk,hgate,h1,h2⟩ := phase61_target15_data P T 6 16 h61
  have hq : (c+exitCarry F.reverse 0)/10≤1 := by omega
  have hsecond := second61_four_thirteen_six b _ 6 hb hq hgate (Or.inr (Or.inr rfl)) h1
  have hbq : b=12 ∧ (c+exitCarry F.reverse 0)/10=1 := by
    rcases hsecond with ⟨hy,hb,hq⟩|⟨hy,hb,hq⟩|⟨hy,hb,hq⟩ <;> omega
  obtain ⟨rfl,hq1⟩ := hbq
  have ht : (c+1)%10+(c+exitCarry F.reverse 0)%10=16 := by
    simpa only [Nat.reduceAdd,Nat.reduceDiv] using h2
  have hthird := third61_high c _ 16 hc hk hq1 (Or.inr (Or.inr rfl)) ht
  have hck : c=17 ∧ exitCarry F.reverse 0=1 := by
    rcases hthird with ⟨hz,hc,hk⟩|⟨hz,hc,hk⟩|⟨hz,hc,hk⟩ <;> omega
  obtain ⟨rfl,hk1⟩ := hck
  exact ⟨F,bF,hP,hk1⟩

#print axioms phase61_prefix15415_preimage
#print axioms phase61_prefix15418_preimage
#print axioms phase61_prefix15136_preimage
#print axioms phase61_prefix151315_preimage
#print axioms phase61_prefix15616_preimage
end N228ClosingPrefix85
