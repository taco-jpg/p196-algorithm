import P196.Direct196Nongrowth.PreviousNineOutputObstructions

set_option autoImplicit false
set_option Elab.async false
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
namespace P196.Direct196Nongrowth.PreviousNineOutputObstructionsImportedAudit

theorem audited_two_five_zero_back_nine_impossible
    (m k u : Nat → Nat) (N i : Nat)
    (hm : Admissible N m) (hk : Admissible (N+1) k)
    (hNext : i+1<N) (hMGrow : carry m N=1)
    (hMK : ∀ r, r<N+1 → nextColumns m N r=k r)
    (hMNine : m i=9) (hMBack : backCarry m N i=0)
    (hMLowNext : carry m (i+1)=1)
    (hKNG : carry k (N+1)=0)
    (hKU : nextColumns k (N+1) i=u i)
    (hKTwo : k i=2) (hUFive : u i=5)
    (hKLow : carry k i=1) :
    False := by
  exact P196.Direct196Nongrowth.PreviousNineOutputObstructions.two_five_zero_back_nine_impossible m k u N i hm hk hNext hMGrow hMK hMNine hMBack hMLowNext hKNG hKU hKTwo hUFive hKLow

#print axioms P196.Direct196Nongrowth.PreviousNineOutputObstructions.two_five_zero_back_nine_impossible

theorem audited_sixteen_fourteen_one_back_nine_impossible
    (q s v : Nat → Nat) (N i : Nat)
    (hq : Admissible N q) (hs : Admissible (N+1) s)
    (hNext : i+1<N) (hQGrow : carry q N=1)
    (hQS : ∀ r, r<N → nextColumns q N r=s r)
    (hQNine : q i=9) (hQBack : backCarry q N i=1)
    (hQLowNext : carry q (i+1)=0)
    (hSNG : carry s (N+1)=0)
    (hSV : nextColumns s (N+1) i=v i)
    (hSSixteen : s i=16) (hVFourteen : v i=14) :
    False := by
  exact P196.Direct196Nongrowth.PreviousNineOutputObstructions.sixteen_fourteen_one_back_nine_impossible q s v N i hq hs hNext hQGrow hQS hQNine hQBack hQLowNext hSNG hSV hSSixteen hVFourteen

#print axioms P196.Direct196Nongrowth.PreviousNineOutputObstructions.sixteen_fourteen_one_back_nine_impossible

end P196.Direct196Nongrowth.PreviousNineOutputObstructionsImportedAudit
