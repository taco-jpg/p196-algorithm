import P196.OriginalMotifScalarCoreFixedCaps
open DecimalDigits FoldedDecimal DecimalQuantitativeMass
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalMotifCertificate
open P196.OriginalMotifScalarCoreProjection
open P196.OriginalArithmeticGuard (V)
set_option autoImplicit false
set_option Elab.async false

example :
  ∀ {f g : Frame} (e : MotifEdge (scalarCore f) g)
      (q h : Nat) (hq : q = 6 ∨ q = 12)
      (hm : f.motif = [q]) (hh : h ≤ 1),
      let L := f.left.length
      let c := (scalarCore f).center.toList.length
      let b := q/10
      let d := q-9*b
      let T := value (fun i => f.left.getD i 0) L
      let R := value (fun i => f.left.reverse.getD i 0) f.left.reverse.length
      let H := 10^(L+1)
      let x := T + (q-10*b)*10^L
      let y := if h = 0 then 10*(R+b)+d else R+b
      ∀ k : Nat,
        V ((scalarCore f).word k) =
          x + H * (d*((10^(2*k+c+h)-1)/9) + 10^(2*k+c+h)*y) :=
  P196.OriginalMotifScalarCoreFixedCaps.scalar_core_cap_packing

example :
  ∀ {f g : Frame} (e : MotifEdge (scalarCore f) g)
      (q : Nat) (hq : q = 6 ∨ q = 12) (hm : f.motif = [q]),
      let L := f.left.length
      let S := L+1
      let c := (scalarCore f).center.toList.length
      let h := e.overflow
      let b := q/10
      let d := q-9*b
      let T := value (fun i => f.left.getD i 0) L
      let R := value (fun i => f.left.reverse.getD i 0) f.left.reverse.length
      let H := 10^S
      let x := T+(q-10*b)*10^L
      let y := if h=0 then 10*(R+b)+d else R+b
      0 < S ∧ x < H ∧ (d = 6 ∨ d = 3) ∧
        ∀ k : Nat,
          let ell := 2*k+c+h
          let n := V ((scalarCore f).word k)
          let W := decimalLength n
          W = 2*S+ell ∧
          n = x+H*(d*((10^ell-1)/9)+10^ell*y) ∧
          n%H = x ∧ n/10^(W-S) = y ∧
          0 < y ∧ 10^(S-1) ≤ y ∧ y < H :=
  P196.OriginalMotifScalarCoreFixedCaps.scalar_core_fixed_caps

#print axioms P196.OriginalMotifScalarCoreFixedCaps.scalar_core_cap_packing
#print axioms P196.OriginalMotifScalarCoreFixedCaps.scalar_core_fixed_caps
