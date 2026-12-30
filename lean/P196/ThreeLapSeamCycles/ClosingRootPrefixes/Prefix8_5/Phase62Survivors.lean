import P196.ThreeLapSeamCycles.ClosingRootPrefixes.Prefix8_5.Phase64Survivors
import P196.ThreeLapSeamCycles.ClosingRootPrefixes.Prefix8_5.Phase62Preimages
import P196.ThreeLapSeamCycles.ClosingRootPrefixes.Prefix8_5.Phase61Exclusions

namespace N228ClosingPrefix85
open N152CarrySeparation NeutralRunInverse TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N228ClosingPrefix N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

private theorem refine_phase62_middle
    (Q : Nat → List Nat) (h : N228Construction.First228 Q) (k : Fin 3)
    (a b c lo hi : Nat) (F : List Nat)
    (hlo : lo=4 ∨ lo=6) (ha : a=6 ∨ a=15)
    (hQ : Q ((76*k.val+214)%228)=a::b::c::F)
    (hp : (b=lo ∧ exitCarry (b::c::F).reverse 1=0) ∨
      (b=hi ∧ exitCarry (b::c::F).reverse 1=1)) :
    (a=15 ∧ b=lo ∧ exitCarry (b::c::F).reverse 1=0) ∨
      (b=hi ∧ exitCarry (b::c::F).reverse 1=1) := by
  rcases hp with ⟨rfl,hp⟩ | ⟨rfl,hp⟩
  · rcases ha with rfl|ha15
    · exact False.elim (first228_no_phase62_prefix64_or66 Q h k (c::F) b hlo hQ)
    · exact Or.inl ⟨ha15,rfl,hp⟩
  · exact Or.inr ⟨rfl,hp⟩

/-- The three necessary phase63 families of a leading8,5 root retain their
actual phase62 predecessors. The earlier phase60/61 edges remove6,4 and6,6
without choosing a replacement tail or mixing independent laps. -/
theorem first228_prefix85_phase62_63_survivors (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat)
    (hroot : Q (76*k.val)=8::5::T) :
    ∃ a b c F62 F63, bounded F62 ∧ bounded F63 ∧
      Q ((76*k.val+214)%228)=a::b::c::F62 ∧ exitCarry F62.reverse 1≤1 ∧
      (a=6 ∨ a=15) ∧
      ((Q ((76*k.val+215)%228)=8::10::10::F63 ∧ exitCarry F63.reverse 0=1 ∧
        ((a=15 ∧ b=4 ∧ exitCarry (b::c::F62).reverse 1=0) ∨
         (b=13 ∧ exitCarry (b::c::F62).reverse 1=1)) ∧
        ((c=6 ∧ exitCarry (c::F62).reverse 1=0) ∨
         (c=15 ∧ exitCarry (c::F62).reverse 1=1))) ∨
       (Q ((76*k.val+215)%228)=8::10::13::F63 ∧ exitCarry F63.reverse 0=0 ∧
        ((a=15 ∧ b=4 ∧ exitCarry (b::c::F62).reverse 1=0) ∨
         (b=13 ∧ exitCarry (b::c::F62).reverse 1=1)) ∧
        ((b=4 ∧ c=9 ∧ exitCarry F62.reverse 1=0 ∧
            exitCarry (c::F62).reverse 1=0) ∨
         (c=18 ∧ exitCarry (c::F62).reverse 1=1))) ∨
       (Q ((76*k.val+215)%228)=8::12::13::F63 ∧ exitCarry F63.reverse 0=1 ∧
        ((a=15 ∧ b=6 ∧ exitCarry (b::c::F62).reverse 1=0) ∨
         (b=15 ∧ exitCarry (b::c::F62).reverse 1=1)) ∧
        ((c=7 ∧ exitCarry (c::F62).reverse 1=0) ∨
         (c=16 ∧ exitCarry (c::F62).reverse 1=1)))) := by
  obtain ⟨F63,F64,F65,F66,F67,b63,b64,b65,b66,b67,h67,hc67,hcases⟩ :=
    first228_prefix85_phase63_67_survivors Q h k T hroot
  let s : Nat := (76*k.val+214)%228
  have hk : k.val<3 := k.isLt
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hm : s%76=62 := by dsimp [s]; omega
  have hr : (76*k.val+215)%228=s+1 := by dsimp [s]; omega
  have hl := (literal_first228_iff_original Q).mpr h
  have he0 : Accept closing62 (Q s) (Q (s+1)) := by
    simpa only [hm,table62,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1] using hl s hs
  have he : Accept closing62 (Q ((76*k.val+214)%228))
      (Q ((76*k.val+215)%228)) := by
    simpa only [hr] using he0
  rcases hcases with h1|h2|h3
  · rcases h1 with ⟨h63,h64,h65,h66,hc65,hc63,hp64,hq64⟩
    have ht : Accept closing62 (Q ((76*k.val+214)%228)) (8::10::10::F63) := by
      simpa only [h63] using he
    obtain ⟨a,b,c,F62,hQ,b62,hcarry62,ha,hp,hthird⟩ :=
      phase62_prefix81010_preimages (Q ((76*k.val+214)%228)) F63 ht
    have hp' := refine_phase62_middle Q h k a b c 4 13 F62 (Or.inl rfl) ha hQ hp
    exact ⟨a,b,c,F62,F63,b62,b63,hQ,hcarry62,ha,
      Or.inl ⟨h63,hc63,hp',hthird⟩⟩
  · rcases h2 with ⟨h63,h64,h65,h66,hc65,hc63,hp64,hq64⟩
    have ht : Accept closing62 (Q ((76*k.val+214)%228)) (8::10::13::F63) := by
      simpa only [h63] using he
    obtain ⟨a,b,c,F62,hQ,b62,hcarry62,ha,hp,hthird⟩ :=
      phase62_prefix81013_preimages (Q ((76*k.val+214)%228)) F63 ht
    have hp' := refine_phase62_middle Q h k a b c 4 13 F62 (Or.inl rfl) ha hQ hp
    exact ⟨a,b,c,F62,F63,b62,b63,hQ,hcarry62,ha,
      Or.inr (Or.inl ⟨h63,hc63,hp',hthird⟩)⟩
  · rcases h3 with ⟨h63,h64,h65,h66,hc65,hc63,hp64,hq64⟩
    have ht : Accept closing62 (Q ((76*k.val+214)%228)) (8::12::13::F63) := by
      simpa only [h63] using he
    obtain ⟨a,b,c,F62,hQ,b62,hcarry62,ha,hp,hthird⟩ :=
      phase62_prefix81213_preimages (Q ((76*k.val+214)%228)) F63 ht
    have hp' := refine_phase62_middle Q h k a b c 6 15 F62 (Or.inr rfl) ha hQ hp
    exact ⟨a,b,c,F62,F63,b62,b63,hQ,hcarry62,ha,
      Or.inr (Or.inr ⟨h63,hc63,hp',hthird⟩)⟩

#print axioms first228_prefix85_phase62_63_survivors
end N228ClosingPrefix85
