import HCPhysicalGrowthFamilies
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph FoldedDecimal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2500
set_option maxHeartbeats 5000000

/-- Unit paired pump families realize every source residue for every
    positive modulus, beyond every cutoff, with exact original Link. -/
theorem unit_family_cofinal_residue (U V : Nat → Word) (x y : FinalCell HCStates)
    (a : Nat) (hf : H3RFamily U V x y)
    (hlen : ∀ n, (U n).pairs.length=a+n) (p r : Nat) (hp : 0<p) (hr : r<p) :
    CofinalBetweenRes hcProfile hcProfile x y p r := by
  intro B
  obtain ⟨n,hn,hmod⟩ := parikh_shift_residue p a r B hp hr
  obtain ⟨hl,hx,huc,hy,hvc⟩ := hf n
  have hB : B≤(U n).pairs.length := by rw [hlen]; omega
  exact ⟨U n,V n,hl,hB,Nat.le_trans hB (link_pairs_mono hl),hx,huc,hy,hvc,by rwa [hlen]⟩

theorem growthMod0 (p r : Nat) (hp : 0<p) (hr : r<p) :
    CofinalBetweenRes hcProfile hcProfile growthCell0 growthCell1 p r :=
  unit_family_cofinal_residue _ _ _ _ 2 gc0Family gc0Len p r hp hr
theorem growthMod1 (p r : Nat) (hp : 0<p) (hr : r<p) :
    CofinalBetweenRes hcProfile hcProfile growthCell1 growthCell2 p r :=
  unit_family_cofinal_residue _ _ _ _ 4 gc1Family gc1Len p r hp hr
theorem growthMod2 (p r : Nat) (hp : 0<p) (hr : r<p) :
    CofinalBetweenRes hcProfile hcProfile growthCell2 growthCell3 p r :=
  unit_family_cofinal_residue _ _ _ _ 4 gc2Family gc2Len p r hp hr
theorem growthMod3 (p r : Nat) (hp : 0<p) (hr : r<p) :
    CofinalBetweenRes hcProfile hcProfile growthCell3 growthCell4 p r :=
  unit_family_cofinal_residue _ _ _ _ 8 gc3Family gc3Len p r hp hr
theorem growthMod4 (p r : Nat) (hp : 0<p) (hr : r<p) :
    CofinalBetweenRes hcProfile hcProfile growthCell4 growthCell0 p r :=
  unit_family_cofinal_residue _ _ _ _ 4 gc4Family gc4Len p r hp hr

/-- The positive-growth cycle survives every finite length-modulus
    refinement: after one traversal, residue advances by one, and
    after p traversals it returns to itself with p total pair growth.
    The proof never enumerates p or treats parity as determined by an
    odd modulus. In particular choose 2*p to retain parity. -/
theorem no_hc_modulus_growth_potential (p : Nat) (hp : 0<p) :
    ¬ ∃ P : FinalCell HCStates → Nat → Nat,
      ∀ x y r, r<p → allowed hcProfile x=true → allowed hcProfile y=true →
        CofinalBetweenRes hcProfile hcProfile x y p r →
        P y ((r+linkPairDelta (slotCenter x.2.val) (slotCenter y.2.val))%p)+
          linkPairDelta (slotCenter x.2.val) (slotCenter y.2.val)≤P x r := by
  rintro ⟨P,hP⟩
  have hcycle : ∀ r, r<p → P growthCell0 ((r+1)%p)+1≤P growthCell0 r := by
    intro r hr
    let s := (r+1)%p
    have hs : s<p := Nat.mod_lt _ hp
    have h0 := hP _ _ r hr growthAllowed0 growthAllowed1 (growthMod0 p r hp hr)
    have h1 := hP _ _ s hs growthAllowed1 growthAllowed2 (growthMod1 p s hp hs)
    have h2 := hP _ _ s hs growthAllowed2 growthAllowed3 (growthMod2 p s hp hs)
    have h3 := hP _ _ s hs growthAllowed3 growthAllowed4 (growthMod3 p s hp hs)
    have h4 := hP _ _ s hs growthAllowed4 growthAllowed0 (growthMod4 p s hp hs)
    change P growthCell1 s+1≤P growthCell0 r at h0
    change P growthCell2 ((s+0)%p)+0≤P growthCell1 s at h1
    change P growthCell3 ((s+0)%p)+0≤P growthCell2 s at h2
    change P growthCell4 ((s+0)%p)+0≤P growthCell3 s at h3
    change P growthCell0 ((s+0)%p)+0≤P growthCell4 s at h4
    simp only [Nat.add_zero,Nat.mod_eq_of_lt hs] at h1 h2 h3 h4
    change P growthCell0 s+1≤P growthCell0 r
    omega
  have hstep : ∀ n, P growthCell0 (n%p)+n≤P growthCell0 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hh := hcycle (n%p) (Nat.mod_lt _ hp)
      have he : (n%p+1)%p=(n+1)%p := by
        rw [Nat.mod_add_mod]
      rw [he] at hh
      omega
  have hh := hstep p
  rw [Nat.mod_self] at hh
  omega

#print axioms unit_family_cofinal_residue
#print axioms growthMod0
#print axioms growthMod1
#print axioms growthMod2
#print axioms growthMod3
#print axioms growthMod4
#print axioms no_hc_modulus_growth_potential
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
