import P196.TemporalCarry.Mask

namespace P196.TemporalCarry

open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open DecimalWidthGrowth NormalizationBridge

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000

example (k L : Nat) (f g : Nat → Nat)
    (hf : ∀ i, i < L → f i = 0 ∨ f i = 11)
    (hg : ∀ i, i < L → g i = 0 ∨ g i = 11)
    (he : value f L % 2^k = value g L % 2^k) :
    ∀ i, i < k → i < L → f i = g i :=
  prefix_injective k L f g hf hg he
#print axioms prefix_injective

example (k L : Nat) (f g : Nat → Nat)
    (hw : L ≤ 2*k) (hf : Mask f L) (hg : Mask g L)
    (he : value f L % 2^k = value g L % 2^k) :
    ∀ i, i < L → f i = g i :=
  mask_injective k L f g hw hf hg he
#print axioms mask_injective

example (L k r : Nat) (f g : Nat → Nat) (hw : L ≤ 2*k)
    (hf : Fits L k r f) (hg : Fits L k r g) :
    ∀ i, i < L → f i = g i :=
  fits_unique L k r f g hw hf hg
#print axioms fits_unique

example (n W L N k : Nat) (d e : Nat → Nat)
    (hc : Canonical n d W) (ht : Canonical (orbit n N) e L)
    (hN : 2*k+2 ≤ N) (ho : carry (columnSum e L) L = 1)
    (hp : Palindrome (orbit n (N+1))) :
    Fits L k (key k (columnSum d W) W N) (columnSum e L) :=
  growing_fits n W L N k d e hc ht hN ho hp
#print axioms growing_fits

example (n m W V L N P k : Nat) (d f e g : Nat → Nat)
    (hn : Canonical n d W) (hm : Canonical m f V)
    (he : Canonical (orbit n N) e L) (hg : Canonical (orbit m P) g L)
    (hN : 2*k+2 ≤ N) (hP : 2*k+2 ≤ P) (hw : L ≤ 2*k)
    (hoe : carry (columnSum e L) L = 1) (hog : carry (columnSum g L) L = 1)
    (hpe : Palindrome (orbit n (N+1))) (hpg : Palindrome (orbit m (P+1)))
    (heq : key k (columnSum d W) W N = key k (columnSum f V) V P) :
    (∀ i, i < L → columnSum e L i = columnSum g L i) ∧
      orbit n (N+1) = orbit m (P+1) :=
  growing_unique n m W V L N P k d f e g hn hm he hg hN hP hw hoe hog hpe hpg heq
#print axioms growing_unique

end P196.TemporalCarry
