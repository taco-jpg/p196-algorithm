import P196.ThreeLapSeamCycles.ClosingRootPrefixes.Prefix8_5.Phase64Preimages
import P196.ThreeLapSeamCycles.ClosingRootPrefixes.Prefix8_5.Phase64EighteenBounds

namespace N228ClosingPrefix85
open N152CarrySeparation NeutralRunInverse NeutralEvenBarrier TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N228ClosingPrefix856TwelveEdges
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

private theorem reduce_ten_preimages
    (P R : List Nat) (a b c lo hi : Nat) (F : List Nat)
    (h62 : Accept closing62 P R)
    (h63 : Accept f5 R (a::b::c::F))
    (hlo : lo=2 ∨ lo=7) (hhi : hi=11 ∨ hi=16)
    (hp : (a=9 ∧ b=1 ∧ exitCarry (b::c::F).reverse 1=0) ∨
      (a=18 ∧ b=1 ∧ exitCarry (b::c::F).reverse 1=0) ∨
      (a=18 ∧ b=10 ∧ exitCarry (b::c::F).reverse 1=1))
    (hq : (c=lo ∧ exitCarry (c::F).reverse 1=0) ∨
      (c=hi ∧ exitCarry (c::F).reverse 1=1)) :
    a=18 ∧ b=1 ∧ c=lo ∧
      exitCarry (b::c::F).reverse 1=0 ∧ exitCarry (c::F).reverse 1=0 := by
  rcases hp with ⟨rfl,rfl,hp⟩ | ⟨rfl,rfl,hp⟩ | ⟨rfl,rfl,hp⟩
  · exact False.elim (phases62_63_no_prefix91 P R (c::F) h62 h63)
  · have hc := phase63_prefix181_third_bound P R F c h62 h63
    rcases hq with ⟨hclo,hq0⟩ | ⟨hchi,hq1⟩
    · exact ⟨rfl,rfl,hclo,hp,hq0⟩
    · omega
  · have hc := phase63_prefix1810_third_cases P R F c h62 h63
    rcases hq with ⟨hclo,hq0⟩ | ⟨hchi,hq1⟩ <;> omega

/-- Three consecutive actual edges force a unique phase64 prefix for
the phase65 target12,10,3, retaining both nested source-remainder carries. -/
theorem phases62_64_prefix12103_source (P R S T : List Nat)
    (h62 : Accept closing62 P R) (h63 : Accept f5 R S)
    (h64 : Accept closing64 S (12::10::3::T)) :
    ∃ F, bounded F ∧ S=18::1::2::F ∧
      exitCarry (1::2::F).reverse 1=0 ∧ exitCarry (2::F).reverse 1=0 := by
  obtain ⟨a,b,c,F,hS,bF,hk,hp,hq⟩ := phase64_prefix12103_preimages S T h64
  have ht : Accept f5 R (a::b::c::F) := by simpa only [hS] using h63
  obtain ⟨rfl,rfl,rfl,hp0,hq0⟩ :=
    reduce_ten_preimages P R a b c 2 11 F h62 ht (Or.inl rfl) (Or.inl rfl) hp hq
  exact ⟨F,bF,hS,hp0,hq0⟩

/-- The corresponding phase65 target12,10,8 forces phase64 prefix18,1,7.
The arbitrary remaining source word is not replaced or truncated. -/
theorem phases62_64_prefix12108_source (P R S T : List Nat)
    (h62 : Accept closing62 P R) (h63 : Accept f5 R S)
    (h64 : Accept closing64 S (12::10::8::T)) :
    ∃ F, bounded F ∧ S=18::1::7::F ∧
      exitCarry (1::7::F).reverse 1=0 ∧ exitCarry (7::F).reverse 1=0 := by
  obtain ⟨a,b,c,F,hS,bF,hk,hp,hq⟩ := phase64_prefix12108_preimages S T h64
  have ht : Accept f5 R (a::b::c::F) := by simpa only [hS] using h63
  obtain ⟨rfl,rfl,rfl,hp0,hq0⟩ :=
    reduce_ten_preimages P R a b c 7 16 F h62 ht (Or.inr rfl) (Or.inr rfl) hp hq
  exact ⟨F,bF,hS,hp0,hq0⟩

#print axioms phases62_64_prefix12103_source
#print axioms phases62_64_prefix12108_source
end N228ClosingPrefix85
