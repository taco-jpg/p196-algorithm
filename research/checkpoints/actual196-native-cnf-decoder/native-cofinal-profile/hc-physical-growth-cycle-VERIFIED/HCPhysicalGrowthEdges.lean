import HCPhysicalGrowthFamilies
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph FoldedDecimal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2500
set_option maxHeartbeats 5000000

/-- Both source parities and every cutoff, with endpoint parity forced
    by true original pair-width growth; one-state observer is trivial. -/
theorem rowOnly_family_tail (U V : Nat → Word) (x y : FinalCell HCStates)
    (a : Nat) (hf : H3RFamily U V x y)
    (hlen : ∀ n, (U n).pairs.length=a+n) (r : Fin 2) (B : Nat) :
    ActionTailEdge rowOnly B (x,r,0) (y,cellParity r x.2 y.2,0) := by
  obtain ⟨n,hn,hr⟩ := parikh_shift_residue 2 a r.val B (by decide) r.isLt
  obtain ⟨hl,hx,huc,hy,hvc⟩ := hf n
  have hlen' : B≤(U n).pairs.length := by rw [hlen]; omega
  have hmod : (U n).pairs.length%2=r.val := by rwa [hlen]
  have ht := link_mod_delta hl 2 r.val hmod
  rw [huc,hvc] at ht
  exact ⟨U n,V n,hl,hlen',Nat.le_trans hlen' (link_pairs_mono hl),
    hx,huc,hy,hvc,hmod,ht,Subsingleton.elim _ _,Subsingleton.elim _ _⟩

/-- A cofinal PHYSICAL cycle: not an assertion of cofinal actual edges
    and not a single sequence of literal successors. -/
theorem growthPhysical0 (r : Fin 2) (B : Nat) :
    ActionTailEdge rowOnly B (growthCell0,r,0) (growthCell1,cellParity r growthCell0.2 growthCell1.2,0) :=
  rowOnly_family_tail _ _ _ _ 2 gc0Family gc0Len r B
theorem growthPhysical1 (r : Fin 2) (B : Nat) :
    ActionTailEdge rowOnly B (growthCell1,r,0) (growthCell2,cellParity r growthCell1.2 growthCell2.2,0) :=
  rowOnly_family_tail _ _ _ _ 4 gc1Family gc1Len r B
theorem growthPhysical2 (r : Fin 2) (B : Nat) :
    ActionTailEdge rowOnly B (growthCell2,r,0) (growthCell3,cellParity r growthCell2.2 growthCell3.2,0) :=
  rowOnly_family_tail _ _ _ _ 4 gc2Family gc2Len r B
theorem growthPhysical3 (r : Fin 2) (B : Nat) :
    ActionTailEdge rowOnly B (growthCell3,r,0) (growthCell4,cellParity r growthCell3.2 growthCell4.2,0) :=
  rowOnly_family_tail _ _ _ _ 8 gc3Family gc3Len r B
theorem growthPhysical4 (r : Fin 2) (B : Nat) :
    ActionTailEdge rowOnly B (growthCell4,r,0) (growthCell0,cellParity r growthCell4.2 growthCell0.2,0) :=
  rowOnly_family_tail _ _ _ _ 4 gc4Family gc4Len r B

#print axioms rowOnly_family_tail
#print axioms growthPhysical0
#print axioms growthPhysical1
#print axioms growthPhysical2
#print axioms growthPhysical3
#print axioms growthPhysical4
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
