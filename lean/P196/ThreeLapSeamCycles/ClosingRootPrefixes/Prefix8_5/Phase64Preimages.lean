import P196.ThreeLapSeamCycles.ClosingRootPrefixes.Prefix8_5_6.TwelveEdges.Core

namespace N228ClosingPrefix85
open N152CarrySeparation NeutralRunInverse TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N228ClosingPrefix N76LiteralBridge
open N228ClosingPrefix856FourEdges N228ClosingPrefix856SixEdges
open N228ClosingPrefix856EightEdges N228ClosingPrefix856TenEdges
open N228ClosingPrefix856TwelveEdges
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem formula64_three (a b c k : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hk : k≤1) :
    prefixFrame closing64 [a,b,c] k =
      [a%10+(3+(a+(b+(c+k)/10)/10)/10),
       (b+a/10)%10+(a+(b+(c+k)/10)/10)%10,
       (c+(b+a/10)/10)%10+(b+(c+k)/10)%10] := by
  have hq : (c+k)/10≤1 := by omega
  have hp : (b+(c+k)/10)/10≤1 := by omega
  have hh : (a+(b+(c+k)/10)/10)/10=0 ∨
      (a+(b+(c+k)/10)/10)/10=1 := by omega
  rcases hh with hh | hh <;>
    simp [prefixFrame,closing64,digits,exitCarry,hh]

private theorem second64_ten (a b q : Nat)
    (ha : a=9 ∨ a=18) (hb : b≤18) (hq : q≤1)
    (hs : (b+a/10)%10+(a+(b+q)/10)%10=10) :
    (a=9 ∧ b=1 ∧ (b+q)/10=0) ∨
      (a=18 ∧ b=1 ∧ (b+q)/10=0) ∨
      (a=18 ∧ b=10 ∧ (b+q)/10=1) := by
  have hp : (b+q)/10=0 ∨ (b+q)/10=1 := by omega
  have hd0 := Nat.mod_add_div b 10
  have hd1 := Nat.mod_add_div (b+1) 10
  have hdq := Nat.mod_add_div (b+q) 10
  rcases ha with rfl|rfl
  all_goals rcases hp with hp|hp
  all_goals
    simp only [hp,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] at hs
    omega

private theorem second64_fourteen (a b q : Nat)
    (ha : a=9 ∨ a=18) (hb : b≤18) (hq : q≤1)
    (hs : (b+a/10)%10+(a+(b+q)/10)%10=14) :
    (a=9 ∧ b=5 ∧ (b+q)/10=0) ∨
      (a=18 ∧ b=5 ∧ (b+q)/10=0) ∨
      (a=18 ∧ b=14 ∧ (b+q)/10=1) := by
  have hp : (b+q)/10=0 ∨ (b+q)/10=1 := by omega
  have hd0 := Nat.mod_add_div b 10
  have hd1 := Nat.mod_add_div (b+1) 10
  have hdq := Nat.mod_add_div (b+q) 10
  rcases ha with rfl|rfl
  all_goals rcases hp with hp|hp
  all_goals
    simp only [hp,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] at hs
    omega

private theorem third64_three_eight (a b c k z : Nat)
    (hp : (a=9 ∧ b=1 ∧ (b+(c+k)/10)/10=0) ∨
      (a=18 ∧ b=1 ∧ (b+(c+k)/10)/10=0) ∨
      (a=18 ∧ b=10 ∧ (b+(c+k)/10)/10=1))
    (hc : c≤18) (hk : k≤1) (hz : z=3 ∨ z=8)
    (h2 : (c+(b+a/10)/10)%10+(b+(c+k)/10)%10=z) :
    (c=z-1 ∧ (c+k)/10=0) ∨ (c=z+8 ∧ (c+k)/10=1) := by
  have hq : (c+k)/10=0 ∨ (c+k)/10=1 := by omega
  have hd0 := Nat.mod_add_div c 10
  have hd1 := Nat.mod_add_div (c+1) 10
  have hdk := Nat.mod_add_div (c+k) 10
  rcases hp with ⟨rfl,rfl,hp⟩|⟨rfl,rfl,hp⟩|⟨rfl,rfl,hp⟩
  all_goals rcases hz with rfl|rfl
  all_goals rcases hq with hq|hq
  all_goals rw [hq] at hdk
  all_goals
    simp only [hq,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] at h2
    omega

private theorem third64_thirteen (a b c k : Nat)
    (hp : (a=9 ∧ b=5 ∧ (b+(c+k)/10)/10=0) ∨
      (a=18 ∧ b=5 ∧ (b+(c+k)/10)/10=0) ∨
      (a=18 ∧ b=14 ∧ (b+(c+k)/10)/10=1))
    (hc : c≤18) (hk : k≤1)
    (h2 : (c+(b+a/10)/10)%10+(b+(c+k)/10)%10=13) :
    (c=8 ∧ (c+k)/10=0) ∨ (c=17 ∧ (c+k)/10=1) := by
  have hq : (c+k)/10=0 ∨ (c+k)/10=1 := by omega
  have hd0 := Nat.mod_add_div c 10
  have hd1 := Nat.mod_add_div (c+1) 10
  have hdk := Nat.mod_add_div (c+k) 10
  rcases hp with ⟨rfl,rfl,hp⟩|⟨rfl,rfl,hp⟩|⟨rfl,rfl,hp⟩
  all_goals rcases hq with hq|hq
  all_goals rw [hq] at hdk
  all_goals
    simp only [hq,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] at h2
    omega

private theorem phase64_actual_three (P T : List Nat) (B C : Nat)
    (h64 : Accept closing64 P (12::B::C::T)) :
    ∃ a b c F, P=a::b::c::F ∧ bounded F ∧ a≤18 ∧ b≤18 ∧ c≤18 ∧
      exitCarry F.reverse 1≤1 ∧ (a=9 ∨ a=18) ∧
      (b+a/10)%10+(a+(b+(c+exitCarry F.reverse 1)/10)/10)%10=B ∧
      (c+(b+a/10)/10)%10+(b+(c+exitCarry F.reverse 1)/10)%10=C := by
  have hhead := phase64_head12_preimage P (B::C::T) h64
  obtain ⟨a,b,c,F,rfl⟩ : ∃ a b c F, P=a::b::c::F := by
    have hn := accepted_length closing64 P (12::B::C::T) (by decide) h64
    cases P with
    | nil => simp at hn
    | cons a P =>
      cases P with
      | nil => simp at hn
      | cons b P =>
        cases P with
        | nil => simp at hn
        | cons c F => exact ⟨a,b,c,F,rfl⟩
  have haa : a=9 ∨ a=18 := by
    rcases hhead with ⟨A,hP,hcarry⟩|⟨A,hP⟩
    · exact Or.inl (List.cons.inj hP).1
    · exact Or.inr (List.cons.inj hP).1
  have ha : a≤18 := h64.1 a (by simp)
  have hb : b≤18 := h64.1 b (by simp)
  have hc : c≤18 := h64.1 c (by simp)
  have bF : bounded F := fun v hv => h64.1 v (by simp [hv])
  have hk : exitCarry F.reverse 1≤1 := exit_bound F.reverse 1 (by decide)
    (fun v hv => bF v (List.mem_reverse.mp hv))
  have hp := take_window_prefix closing64 [a,b,c] F
  have hw := h64.2.2.1
  change frameWindow closing64 ([a,b,c]++F)=[]++(12::B::C::T)++[2] at hw
  rw [hw] at hp
  have hp' : prefixFrame closing64 [a,b,c] (exitCarry F.reverse 1)=[12,B,C] := by
    simpa [closing64] using hp.symm
  rw [formula64_three a b c _ ha hb hc hk] at hp'
  simp only [List.cons.injEq] at hp'
  exact ⟨a,b,c,F,rfl,bF,ha,hb,hc,hk,haa,hp'.2.1,hp'.2.2.1⟩

/-- Necessary preimages of the actual target12,10,3. Both returned carry
equalities belong to the same physical remainder; no carry is chosen. -/
theorem phase64_prefix12103_preimages (P T : List Nat)
    (h64 : Accept closing64 P (12::10::3::T)) :
    ∃ a b c F, P=a::b::c::F ∧ bounded F ∧ exitCarry F.reverse 1≤1 ∧
      ((a=9 ∧ b=1 ∧ exitCarry (b::c::F).reverse 1=0) ∨
       (a=18 ∧ b=1 ∧ exitCarry (b::c::F).reverse 1=0) ∨
       (a=18 ∧ b=10 ∧ exitCarry (b::c::F).reverse 1=1)) ∧
      ((c=2 ∧ exitCarry (c::F).reverse 1=0) ∨
       (c=11 ∧ exitCarry (c::F).reverse 1=1)) := by
  obtain ⟨a,b,c,F,hP,bF,ha,hb,hc,hk,haa,h1,h2⟩ :=
    phase64_actual_three P T 10 3 h64
  have hq : (c+exitCarry F.reverse 1)/10≤1 := by omega
  have hp := second64_ten a b ((c+exitCarry F.reverse 1)/10) haa hb hq h1
  have hthird := third64_three_eight a b c _ 3 hp hc hk (Or.inl rfl) h2
  change (c=2 ∧ (c+exitCarry F.reverse 1)/10=0) ∨
    (c=11 ∧ (c+exitCarry F.reverse 1)/10=1) at hthird
  exact ⟨a,b,c,F,hP,bF,hk,
    by simpa only [high_cons] using hp,
    by simpa only [high_cons] using hthird⟩

/-- Necessary preimages of the actual target12,10,8. Both returned carry
equalities belong to the same physical remainder; no carry is chosen. -/
theorem phase64_prefix12108_preimages (P T : List Nat)
    (h64 : Accept closing64 P (12::10::8::T)) :
    ∃ a b c F, P=a::b::c::F ∧ bounded F ∧ exitCarry F.reverse 1≤1 ∧
      ((a=9 ∧ b=1 ∧ exitCarry (b::c::F).reverse 1=0) ∨
       (a=18 ∧ b=1 ∧ exitCarry (b::c::F).reverse 1=0) ∨
       (a=18 ∧ b=10 ∧ exitCarry (b::c::F).reverse 1=1)) ∧
      ((c=7 ∧ exitCarry (c::F).reverse 1=0) ∨
       (c=16 ∧ exitCarry (c::F).reverse 1=1)) := by
  obtain ⟨a,b,c,F,hP,bF,ha,hb,hc,hk,haa,h1,h2⟩ :=
    phase64_actual_three P T 10 8 h64
  have hq : (c+exitCarry F.reverse 1)/10≤1 := by omega
  have hp := second64_ten a b ((c+exitCarry F.reverse 1)/10) haa hb hq h1
  have hthird := third64_three_eight a b c _ 8 hp hc hk (Or.inr rfl) h2
  change (c=7 ∧ (c+exitCarry F.reverse 1)/10=0) ∨
    (c=16 ∧ (c+exitCarry F.reverse 1)/10=1) at hthird
  exact ⟨a,b,c,F,hP,bF,hk,
    by simpa only [high_cons] using hp,
    by simpa only [high_cons] using hthird⟩

/-- Necessary preimages of the actual target12,14,13. Both returned carry
equalities belong to the same physical remainder; no carry is chosen. -/
theorem phase64_prefix121413_preimages (P T : List Nat)
    (h64 : Accept closing64 P (12::14::13::T)) :
    ∃ a b c F, P=a::b::c::F ∧ bounded F ∧ exitCarry F.reverse 1≤1 ∧
      ((a=9 ∧ b=5 ∧ exitCarry (b::c::F).reverse 1=0) ∨
       (a=18 ∧ b=5 ∧ exitCarry (b::c::F).reverse 1=0) ∨
       (a=18 ∧ b=14 ∧ exitCarry (b::c::F).reverse 1=1)) ∧
      ((c=8 ∧ exitCarry (c::F).reverse 1=0) ∨
       (c=17 ∧ exitCarry (c::F).reverse 1=1)) := by
  obtain ⟨a,b,c,F,hP,bF,ha,hb,hc,hk,haa,h1,h2⟩ :=
    phase64_actual_three P T 14 13 h64
  have hq : (c+exitCarry F.reverse 1)/10≤1 := by omega
  have hp := second64_fourteen a b ((c+exitCarry F.reverse 1)/10) haa hb hq h1
  have hthird := third64_thirteen a b c _ hp hc hk h2
  change (c=8 ∧ (c+exitCarry F.reverse 1)/10=0) ∨
    (c=17 ∧ (c+exitCarry F.reverse 1)/10=1) at hthird
  exact ⟨a,b,c,F,hP,bF,hk,
    by simpa only [high_cons] using hp,
    by simpa only [high_cons] using hthird⟩

#print axioms phase64_prefix12103_preimages
#print axioms phase64_prefix12108_preimages
#print axioms phase64_prefix121413_preimages
end N228ClosingPrefix85
