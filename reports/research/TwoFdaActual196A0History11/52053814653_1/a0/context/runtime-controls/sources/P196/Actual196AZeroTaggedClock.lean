import P196.Actual196AZeroSixClockGapBound
import P196.Actual196AZeroEarlierInverse

/-!
# Same-witness restrictions on the three earlier inverse branches

The six-row clock and the three genuine older predecessors are joined
through the same canonical oldest row. The middle-growth tag is
incompatible with the required nine run and return16. The oldest-growth
tag requires m <= 4. The all-nongrowth older tag remains.

The finite certificates are connected to all nine full row identities.
They do not replace canonical digits with independent local models.
The previous m <= 6 theorem and its source are unchanged.
Source-only: independent review and strict compilation are pending.
-/

namespace Actual196AZeroTaggedClock

open Lychrel196 DecimalDigits FoldedDecimal DecimalWidthGrowth
open OverflowCarryNormalization NormalizationBridge CarryHistory
open SevenColumnProjection Direct196Overflow
open Actual196AZeroEarlierClock Actual196AZeroEarlierInverse

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/- The following local physical helpers reuse the exact six-clock
argument. The data width is relaxed from13 to8 because tag1 stops
at column4; tag2 supplies its stronger bound at column8. -/
namespace Base
open Actual196AZeroSixClockGapBound

structure SixRows (L : Nat) (p v1 v2 v3 v4 u w : Nat → Nat) : Prop where
  width : 8 ≤ L
  aw : Admissible (L - 2) w
  au : Admissible (L - 1) u
  a4 : Admissible L v4
  a3 : Admissible L v3
  a2 : Admissible L v2
  a1 : Admissible L v1
  cw : carry w (L - 2) = 1
  cu : carry u (L - 1) = 1
  c4 : carry v4 L = 0
  c3 : carry v3 L = 0
  c2 : carry v2 L = 0
  c1 : carry v1 L = 0
  hw : w 0 = 9
  hu : u 0 = 10
  h4 : v4 0 = 1
  h3 : v3 0 = 2
  h2 : v2 0 = 4
  h1 : v1 0 = 8
  hp : p 0 = 16
  wu : ∀ i, i < L - 1 → nextColumns w (L - 2) i = u i
  u4 : ∀ i, i < L → nextColumns u (L - 1) i = v4 i
  v43 : ∀ i, i < L → nextColumns v4 L i = v3 i
  v32 : ∀ i, i < L → nextColumns v3 L i = v2 i
  v21 : ∀ i, i < L → nextColumns v2 L i = v1 i
  v1p : ∀ i, i < L → nextColumns v1 L i = p i

private theorem reverse_choice (q : Nat → Nat) (N i : Nat)
    (ha : Admissible N q) (hi : i < N) :
    carry q (N-i) = q i / 10 ∨ carry q (N-i) = (q i + 1) / 10 := by
  have h := (folded_carry_transition q N i hi ha.2.2.2.1).2
  have hb := carry_bounded q N ha.2.2.1 (N-1-i) (by omega)
  have hcases : carry q (N-1-i) = 0 ∨ carry q (N-1-i) = 1 := by omega
  rcases hcases with hz | ho
  · rw [hz,Nat.add_zero] at h
    exact Or.inl h
  · rw [ho] at h
    exact Or.inr h

private theorem overflow_adjacent_digits (q : Nat → Nat) (N i : Nat)
    (ha : Admissible N q) (hc : carry q N = 1)
    (hi0 : 0 < i) (hi : i < N) :
    nextColumns q N i =
      (q i + carry q i) % 10 + (q (i-1) + carry q (N-i)) % 10 := by
  have hd := folded_delay_update q N (i-1) (by omega) ha.2.2.2.1
  rw [show i-1+1=i by omega,
    show N-1-(i-1)=N-i by omega] at hd
  rw [folded_emission_overflow q N i hi hc,hd]

private theorem preceding_reverse (q : Nat → Nat) (N i : Nat)
    (ha : Admissible N q) (hi0 : 0 < i) (hi : i < N) :
    carry q (N-i+1) = (q (i-1) + carry q (N-i)) / 10 := by
  have h := (folded_carry_transition q N (i-1) (by omega) ha.2.2.2.1).2
  simpa only [show N-(i-1)=N-i+1 by omega,
    show N-1-(i-1)=N-i by omega] using h

private theorem zero_initial_ports (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hc : carry q L = 0)
    (hsmall : q 0 ≤ 8) (hout : nextColumns q L 0 = 2 * q 0) :
    carry q 1 = 0 ∧ carry q (L-1) = 0 := by
  have hlow : carry q 1 = 0 := by
    change (q 0 + 0) / 10 = 0
    omega
  have hz : carry q 0 = 0 := rfl
  have he := next_column_no_overflow q L 0 ha.1 ha.2.2.2.1 hc
  simp only [Nat.zero_add,Nat.add_zero,Nat.sub_zero,hout,hlow,hc,hz] at he
  exact ⟨hlow,by omega⟩

private theorem physical_initial (L : Nat) (p v1 v2 v3 v4 u w : Nat → Nat)
    (h : SixRows L p v1 v2 v3 v4 u w) :
    physicalFrame L 1 v1 v2 v3 v4 u w = initial := by
  have hL := h.width
  have hwlow : carry w 1 = 0 := by
    change (w 0 + 0) / 10 = 0
    rw [h.hw]
  have hulow : carry u 1 = 1 := by
    change (u 0 + 0) / 10 = 1
    rw [h.hu]
  have hp4 := zero_initial_ports v4 L h.a4 h.c4 (by have hh := h.h4; omega)
    (by rw [h.v43 0 (by omega),h.h3,h.h4])
  have hp3 := zero_initial_ports v3 L h.a3 h.c3 (by have hh := h.h3; omega)
    (by rw [h.v32 0 (by omega),h.h2,h.h3])
  have hp2 := zero_initial_ports v2 L h.a2 h.c2 (by have hh := h.h2; omega)
    (by rw [h.v21 0 (by omega),h.h1,h.h2])
  have hp1 := zero_initial_ports v1 L h.a1 h.c1 (by have hh := h.h1; omega)
    (by rw [h.v1p 0 (by omega),h.hp,h.h1])
  simp only [physicalFrame,initial,Nat.reduceSub,
    show L-2-1+1=L-2 by omega,show L-1-1+1=L-1 by omega,
    h.hw,h.hu,hwlow,hulow,h.cw,h.cu,
    hp4.1,hp4.2,hp3.1,hp3.2,hp2.1,hp2.2,hp1.1,hp1.2]

private theorem actual_step (wanted L i : Nat) (p v1 v2 v3 v4 u w : Nat → Nat)
    (h : SixRows L p v1 v2 v3 v4 u w)
    (hi0 : 0 < i) (hi : i < L-2) (hemitted : p i = wanted) :
    step wanted (physicalFrame L i v1 v2 v3 v4 u w)
      (w i) (carry w (L-2-i)) (carry u (L-1-i))
      (carry v4 (L-1-i)) (carry v3 (L-1-i))
      (carry v2 (L-1-i)) (carry v1 (L-1-i)) =
    some (physicalFrame L (i+1) v1 v2 v3 v4 u w) := by
  have hwemit := overflow_adjacent_digits w (L-2) i h.aw h.cw hi0 hi
  rw [h.wu i (by omega)] at hwemit
  have huemit := overflow_adjacent_digits u (L-1) i h.au h.cu hi0 (by omega)
  rw [h.u4 i (by omega)] at huemit
  have h4emit := folded_emission_no_overflow v4 L i (by omega) h.a4.2.2.2.1 h.c4
  rw [h.v43 i (by omega)] at h4emit
  have h3emit := folded_emission_no_overflow v3 L i (by omega) h.a3.2.2.2.1 h.c3
  rw [h.v32 i (by omega)] at h3emit
  have h2emit := folded_emission_no_overflow v2 L i (by omega) h.a2.2.2.2.1 h.c2
  rw [h.v21 i (by omega)] at h2emit
  have h1emit := folded_emission_no_overflow v1 L i (by omega) h.a1.2.2.2.1 h.c1
  rw [h.v1p i (by omega)] at h1emit
  have hwback := preceding_reverse w (L-2) i h.aw hi0 hi
  have huback := preceding_reverse u (L-1) i h.au hi0 (by omega)
  have hwchoice := reverse_choice w (L-2) i h.aw hi
  have huchoice := reverse_choice u (L-1) i h.au (by omega)
  have h4back := (folded_carry_transition v4 L i (by omega) h.a4.2.2.2.1).2
  have h3back := (folded_carry_transition v3 L i (by omega) h.a3.2.2.2.1).2
  have h2back := (folded_carry_transition v2 L i (by omega) h.a2.2.2.2.1).2
  have h1back := (folded_carry_transition v1 L i (by omega) h.a1.2.2.2.1).2
  have hguard :
      carry w (L-2-i+1) = (w (i-1) + carry w (L-2-i)) / 10 ∧
      (carry w (L-2-i) = w i / 10 ∨
        carry w (L-2-i) = (w i+1) / 10) ∧
      carry u (L-1-i+1) = (u (i-1) + carry u (L-1-i)) / 10 ∧
      (carry u (L-1-i) = u i / 10 ∨
        carry u (L-1-i) = (u i+1) / 10) ∧
      u i ≤ 18 ∧ v4 i ≤ 18 ∧
      carry v4 (L-i) = (v4 i + carry v4 (L-1-i)) / 10 ∧
      carry v3 (L-i) = (v3 i + carry v3 (L-1-i)) / 10 ∧
      carry v2 (L-i) = (v2 i + carry v2 (L-1-i)) / 10 ∧
      carry v1 (L-i) = (v1 i + carry v1 (L-1-i)) / 10 ∧ p i = wanted :=
    ⟨hwback,hwchoice,huback,huchoice,h.au.2.2.1 i (by omega),
      h.a4.2.2.1 i (by omega),h4back,h3back,h2back,h1back,hemitted⟩
  dsimp only [Actual196AZeroSixClockGapBound.step,physicalFrame]
  rw [←hwemit,←huemit,←h4emit,←h3emit,←h2emit,←h1emit]
  rw [if_pos hguard]
  have hnext (q : Nat → Nat) :
      carry q (i+1) = (q i + carry q i) / 10 := rfl
  simp only [show i+1-1=i by omega,
    show L-2-(i+1)+1=L-2-i by omega,
    show L-1-(i+1)+1=L-1-i by omega,
    show L-(i+1)=L-1-i by omega,hnext]

end Base

structure UpperFrame where
  xp : Nat
  xl : Nat
  xh : Nat
  yp : Nat
  yl : Nat
  yh : Nat
  zl : Nat
  zh : Nat
  deriving DecidableEq

structure Frame where
  upper : UpperFrame
  base : Actual196AZeroSixClockGapBound.Frame
  deriving DecidableEq

def PrefixGuard (j i x y z : Nat) : Prop :=
  if i = 1 then
    if j = 0 then x = 2 ∧ y = 4 ∧ z = 9
    else if j = 1 then x = 12 ∧ y = 5 ∧ z = 9
    else x = 5 ∧ y = 7 ∧ z = 14
  else if i = 2 then
    if j = 0 then x = 8 ∧ y = 17 ∧ z = 15
    else if j = 1 then x = 14 ∧ y = 9 ∧ z = 15
    else (x = 2 ∨ x = 11) ∧ y = 7 ∧ z = 15
  else True

/-- Only the three oldest physical rows are evaluated here. The
remaining six use the unchanged imported step with the emitted w. -/
local instance prefixGuardDecidable (j i x y z : Nat) :
    Decidable (PrefixGuard j i x y z) := by
  unfold PrefixGuard
  infer_instance

def upperStep (j i : Nat) (s : UpperFrame) (x a b c : Nat) :
    Option (Nat × UpperFrame) :=
  let xp := if ninthGrowth j = 1 then s.xp else x
  let y := (x+s.xl)%10 + (xp+a)%10
  let yp := if eighthGrowth j = 1 then s.yp else y
  let z := (y+s.yl)%10 + (yp+b)%10
  let w := (z+s.zl)%10 + (z+c)%10
  if s.xh = (xp+a)/10 ∧
      (ninthGrowth j = 0 ∨ a=x/10 ∨ a=(x+1)/10) ∧
      s.yh = (yp+b)/10 ∧
      (eighthGrowth j = 0 ∨ b=y/10 ∨ b=(y+1)/10) ∧
      s.zh = (z+c)/10 ∧ y≤18 ∧ z≤18 ∧ w≤18 ∧
      PrefixGuard j i x y z
  then some (w,⟨if ninthGrowth j=1 then x else 0,(x+s.xl)/10,a,
    if eighthGrowth j=1 then y else 0,(y+s.yl)/10,b,(z+s.zl)/10,c⟩)
  else none

def step (j i wanted : Nat) (s : Frame)
    (x a b c bw bu z4 z3 z2 z1 : Nat) : Option Frame :=
  match upperStep j i s.upper x a b c with
  | none => none
  | some (w,t) =>
    match Actual196AZeroSixClockGapBound.step wanted s.base w bw bu z4 z3 z2 z1 with
    | none => none
    | some q => some ⟨t,q⟩

def Next (j i wanted : Nat) (s t : Frame) : Prop :=
  ∃ x : Fin 19, ∃ a b c bw bu z4 z3 z2 z1 : Fin 2,
    step j i wanted s x.val a.val b.val c.val bw.val bu.val
      z4.val z3.val z2.val z1.val = some t

/-- The upper guard is evaluated before the last six finite bit
quantifiers. No impossible upper branch incurs a lower enumeration. -/
def Certificate (j i wanted : Nat) (s : Frame) (next : List Frame) : Prop :=
  ∀ x : Fin 19, ∀ a b c : Fin 2,
    match upperStep j i s.upper x.val a.val b.val c.val with
    | none => True
    | some (w,t) =>
      ∀ bw bu z4 z3 z2 z1 : Fin 2,
        match Actual196AZeroSixClockGapBound.step wanted s.base w
          bw.val bu.val z4.val z3.val z2.val z1.val with
        | none => True
        | some q => (⟨t,q⟩ : Frame) ∈ next

local instance certificateDecidable (j i wanted : Nat) (s : Frame)
    (next : List Frame) : Decidable (Certificate j i wanted s next) := by
  unfold Certificate
  refine @Nat.decidableForallFin 19 _ (fun x => ?_)
  refine @Nat.decidableForallFin 2 _ (fun a => ?_)
  refine @Nat.decidableForallFin 2 _ (fun b => ?_)
  refine @Nat.decidableForallFin 2 _ (fun c => ?_)
  cases upperStep j i s.upper x.val a.val b.val c.val with
  | none => infer_instance
  | some pair =>
      rcases pair with ⟨w,t⟩
      refine @Nat.decidableForallFin 2 _ (fun bw => ?_)
      refine @Nat.decidableForallFin 2 _ (fun bu => ?_)
      refine @Nat.decidableForallFin 2 _ (fun z4 => ?_)
      refine @Nat.decidableForallFin 2 _ (fun z3 => ?_)
      refine @Nat.decidableForallFin 2 _ (fun z2 => ?_)
      refine @Nat.decidableForallFin 2 _ (fun z1 => ?_)
      cases Actual196AZeroSixClockGapBound.step wanted s.base w
        bw.val bu.val z4.val z3.val z2.val z1.val <;> infer_instance

def initial (j : Nat) : Frame :=
  if j=0 then
    ⟨⟨0,0,0,0,0,0,0,1⟩,Actual196AZeroSixClockGapBound.initial⟩
  else if j=1 then
    ⟨⟨0,0,1,13,1,1,0,1⟩,Actual196AZeroSixClockGapBound.initial⟩
  else
    ⟨⟨11,1,1,0,0,0,0,1⟩,Actual196AZeroSixClockGapBound.initial⟩

private theorem certificate_next (j i wanted : Nat) (s t : Frame)
    (xs : List Frame) (hc : Certificate j i wanted s xs)
    (hn : Next j i wanted s t) : t ∈ xs := by
  obtain ⟨x,a,b,c,bw,bu,z4,z3,z2,z1,hn⟩ := hn
  have hh := hc x a b c
  cases hu : upperStep j i s.upper x.val a.val b.val c.val with
  | none =>
      simp only [step,hu] at hn
      cases hn
  | some u =>
      obtain ⟨w,r⟩ := u
      simp only [hu] at hh
      have hl := hh bw bu z4 z3 z2 z1
      cases hb : Actual196AZeroSixClockGapBound.step wanted s.base w
          bw.val bu.val z4.val z3.val z2.val z1.val with
      | none =>
          simp only [step,hu,hb] at hn
          cases hn
      | some q =>
          have ht : (⟨r,q⟩ : Frame) = t :=
            Option.some.inj (by simpa only [step,hu,hb] using hn)
          simp only [hb] at hl
          exact ht ▸ hl

attribute [local irreducible] Certificate

def level : Nat → Nat → List Frame
  | 1, 0 => [⟨⟨0,0,1,13,1,1,0,1⟩,⟨9,0,1,10,1,1,0,0,0,0,0,0,0,0⟩⟩]
  | 1, 1 => [⟨⟨0,1,1,5,0,0,0,1⟩,⟨9,0,1,9,1,0,0,1,0,0,0,0,0,1⟩⟩]
  | 1, 2 => [⟨⟨0,1,0,9,0,1,1,1⟩,⟨11,1,1,1,0,0,1,1,0,1,0,0,1,1⟩⟩,
    ⟨⟨0,1,0,9,0,1,1,1⟩,⟨11,1,1,1,0,0,1,0,0,0,0,1,0,1⟩⟩]
  | 1, 3 => [⟨⟨0,0,0,9,0,1,1,1⟩,⟨0,0,0,2,0,0,0,1,0,1,1,0,1,1⟩⟩,
    ⟨⟨0,0,0,9,0,1,1,1⟩,⟨0,0,0,2,0,0,0,0,0,0,1,1,0,1⟩⟩,
    ⟨⟨0,1,0,9,0,1,1,1⟩,⟨0,0,0,2,0,0,0,1,0,1,1,0,1,1⟩⟩,
    ⟨⟨0,1,0,9,0,1,1,1⟩,⟨0,0,0,2,0,0,0,0,0,0,1,1,0,1⟩⟩]
  | 2, 0 => [⟨⟨11,1,1,0,0,0,0,1⟩,⟨9,0,1,10,1,1,0,0,0,0,0,0,0,0⟩⟩]
  | 2, 1 => [⟨⟨5,0,0,0,0,0,1,1⟩,⟨9,0,1,9,1,0,0,1,0,0,0,0,0,1⟩⟩]
  | 2, 2 => [⟨⟨2,0,0,0,0,1,1,0⟩,⟨11,1,1,1,0,0,1,1,0,1,0,0,1,1⟩⟩,
    ⟨⟨2,0,0,0,0,1,1,0⟩,⟨11,1,1,1,0,0,1,0,0,0,0,1,0,1⟩⟩,
    ⟨⟨11,1,1,0,0,1,1,0⟩,⟨11,1,1,1,0,0,1,1,0,1,0,0,1,1⟩⟩,
    ⟨⟨11,1,1,0,0,1,1,0⟩,⟨11,1,1,1,0,0,1,0,0,0,0,1,0,1⟩⟩]
  | 2, 3 => [⟨⟨7,0,0,0,0,1,1,0⟩,⟨9,1,1,2,0,0,0,1,0,1,1,0,1,1⟩⟩,
    ⟨⟨7,0,0,0,0,1,1,0⟩,⟨9,1,1,2,0,0,0,0,0,0,1,1,0,1⟩⟩,
    ⟨⟨9,0,1,0,1,0,0,0⟩,⟨9,1,1,2,0,0,0,1,0,1,1,0,1,1⟩⟩,
    ⟨⟨9,0,1,0,1,0,0,0⟩,⟨9,1,1,2,0,0,0,0,0,0,1,1,0,1⟩⟩,
    ⟨⟨16,1,1,0,0,1,1,0⟩,⟨9,1,1,2,0,0,0,1,0,1,1,0,1,1⟩⟩,
    ⟨⟨16,1,1,0,0,1,1,0⟩,⟨9,1,1,2,0,0,0,0,0,0,1,1,0,1⟩⟩]
  | 2, 4 => [⟨⟨5,0,0,0,1,0,0,1⟩,⟨10,1,1,1,0,0,0,1,0,0,1,0,0,1⟩⟩,
    ⟨⟨5,0,0,0,1,1,0,0⟩,⟨11,1,1,2,0,0,0,0,0,0,1,1,1,1⟩⟩,
    ⟨⟨14,1,1,0,1,0,0,1⟩,⟨10,1,1,1,0,0,0,1,0,0,1,0,0,1⟩⟩,
    ⟨⟨14,1,1,0,1,1,0,0⟩,⟨11,1,1,2,0,0,0,0,0,0,1,1,1,1⟩⟩,
    ⟨⟨12,1,1,0,0,0,0,0⟩,⟨10,1,1,1,0,0,0,1,0,0,1,0,0,1⟩⟩,
    ⟨⟨12,1,1,0,0,0,0,1⟩,⟨11,1,1,2,0,0,0,0,0,0,1,1,1,1⟩⟩]
  | 2, 5 => [⟨⟨1,0,0,0,0,1,1,0⟩,⟨8,0,0,9,0,1,1,0,0,0,0,0,0,1⟩⟩,
    ⟨⟨1,0,0,0,0,1,1,0⟩,⟨8,0,0,9,0,1,1,1,0,0,0,1,1,1⟩⟩,
    ⟨⟨3,0,0,0,0,1,1,1⟩,⟨17,1,1,9,0,1,1,0,0,0,0,0,0,1⟩⟩,
    ⟨⟨3,0,0,0,0,1,1,1⟩,⟨17,1,1,9,0,1,1,1,0,0,0,1,1,1⟩⟩,
    ⟨⟨10,1,1,0,0,1,1,0⟩,⟨8,0,0,9,0,1,1,0,0,0,0,0,0,1⟩⟩,
    ⟨⟨10,1,1,0,0,1,1,0⟩,⟨8,0,0,9,0,1,1,1,0,0,0,1,1,1⟩⟩,
    ⟨⟨12,1,1,0,0,1,1,1⟩,⟨17,1,1,9,0,1,1,0,0,0,0,0,0,1⟩⟩,
    ⟨⟨12,1,1,0,0,1,1,1⟩,⟨17,1,1,9,0,1,1,1,0,0,0,1,1,1⟩⟩,
    ⟨⟨4,0,0,0,1,1,0,0⟩,⟨0,0,0,2,0,0,0,0,0,0,1,1,1,0⟩⟩,
    ⟨⟨6,0,0,0,1,1,0,1⟩,⟨9,1,1,2,0,0,0,0,0,0,1,1,1,0⟩⟩,
    ⟨⟨9,0,0,0,1,0,0,0⟩,⟨18,1,1,11,1,1,0,0,0,0,1,1,1,0⟩⟩,
    ⟨⟨13,1,1,0,1,1,0,0⟩,⟨0,0,0,2,0,0,0,0,0,0,1,1,1,0⟩⟩,
    ⟨⟨15,1,1,0,1,1,0,1⟩,⟨9,1,1,2,0,0,0,0,0,0,1,1,1,0⟩⟩,
    ⟨⟨18,1,1,0,1,0,0,0⟩,⟨18,1,1,11,1,1,0,0,0,0,1,1,1,0⟩⟩,
    ⟨⟨1,0,0,0,0,0,0,1⟩,⟨17,1,1,9,0,1,1,0,0,0,0,0,0,1⟩⟩,
    ⟨⟨1,0,0,0,0,0,0,1⟩,⟨17,1,1,9,0,1,1,1,0,0,0,1,1,1⟩⟩,
    ⟨⟨9,1,0,0,0,0,0,0⟩,⟨8,0,0,9,0,1,1,0,0,0,0,0,0,1⟩⟩,
    ⟨⟨9,1,0,0,0,0,0,0⟩,⟨8,0,0,9,0,1,1,1,0,0,0,1,1,1⟩⟩,
    ⟨⟨10,1,1,0,0,0,0,1⟩,⟨17,1,1,9,0,1,1,0,0,0,0,0,0,1⟩⟩,
    ⟨⟨10,1,1,0,0,0,0,1⟩,⟨17,1,1,9,0,1,1,1,0,0,0,1,1,1⟩⟩,
    ⟨⟨1,0,0,0,0,1,0,1⟩,⟨9,1,1,2,0,0,0,0,0,0,1,1,1,0⟩⟩,
    ⟨⟨2,0,0,0,0,0,1,0⟩,⟨0,0,0,2,0,0,0,0,0,0,1,1,1,0⟩⟩,
    ⟨⟨4,0,0,0,0,0,1,1⟩,⟨9,1,1,2,0,0,0,0,0,0,1,1,1,0⟩⟩,
    ⟨⟨10,1,1,0,0,1,0,1⟩,⟨9,1,1,2,0,0,0,0,0,0,1,1,1,0⟩⟩,
    ⟨⟨11,1,1,0,0,0,1,0⟩,⟨0,0,0,2,0,0,0,0,0,0,1,1,1,0⟩⟩,
    ⟨⟨13,1,1,0,0,0,1,1⟩,⟨9,1,1,2,0,0,0,0,0,0,1,1,1,0⟩⟩]
  | 2, 6 => [⟨⟨9,0,0,0,1,0,0,1⟩,⟨2,0,0,10,1,1,0,1,0,0,0,1,0,1⟩⟩,
    ⟨⟨9,0,0,0,1,1,0,0⟩,⟨3,0,0,11,1,1,0,0,0,1,0,0,1,1⟩⟩,
    ⟨⟨18,1,1,0,1,0,0,1⟩,⟨2,0,0,10,1,1,0,1,0,0,0,1,0,1⟩⟩,
    ⟨⟨18,1,1,0,1,1,0,0⟩,⟨3,0,0,11,1,1,0,0,0,1,0,0,1,1⟩⟩,
    ⟨⟨5,0,0,0,1,1,0,0⟩,⟨0,0,0,0,0,0,0,1,0,1,1,1,0,0⟩⟩,
    ⟨⟨5,0,0,0,1,1,0,1⟩,⟨1,0,0,1,0,0,0,1,0,0,1,0,1,0⟩⟩,
    ⟨⟨7,0,0,0,1,1,0,1⟩,⟨9,0,1,10,1,1,0,1,0,0,1,0,1,0⟩⟩,
    ⟨⟨8,0,0,0,1,0,0,0⟩,⟨10,1,1,1,0,0,0,1,0,0,1,0,1,0⟩⟩,
    ⟨⟨14,1,1,0,1,1,0,0⟩,⟨0,0,0,0,0,0,0,1,0,1,1,1,0,0⟩⟩,
    ⟨⟨14,1,1,0,1,1,0,1⟩,⟨1,0,0,1,0,0,0,1,0,0,1,0,1,0⟩⟩,
    ⟨⟨16,1,1,0,1,1,0,1⟩,⟨9,0,1,10,1,1,0,1,0,0,1,0,1,0⟩⟩,
    ⟨⟨17,1,1,0,1,0,0,0⟩,⟨10,1,1,1,0,0,0,1,0,0,1,0,1,0⟩⟩,
    ⟨⟨8,0,0,0,1,0,0,1⟩,⟨9,1,1,0,0,0,0,1,0,1,1,1,0,0⟩⟩,
    ⟨⟨9,0,1,0,1,1,1,1⟩,⟨9,1,1,0,0,0,0,1,0,1,1,1,0,0⟩⟩,
    ⟨⟨17,1,1,0,1,0,0,1⟩,⟨9,1,1,0,0,0,0,1,0,1,1,1,0,0⟩⟩,
    ⟨⟨4,0,0,0,0,1,1,0⟩,⟨2,0,0,10,1,1,0,1,0,0,0,1,0,1⟩⟩,
    ⟨⟨4,0,0,0,0,1,1,1⟩,⟨3,0,0,11,1,1,0,0,0,1,0,0,1,1⟩⟩,
    ⟨⟨6,0,0,0,0,1,1,1⟩,⟨11,1,1,10,1,1,0,1,0,0,0,1,0,1⟩⟩,
    ⟨⟨7,0,0,0,0,0,1,0⟩,⟨12,1,1,11,1,1,0,0,0,1,0,0,1,1⟩⟩,
    ⟨⟨13,1,1,0,0,1,1,0⟩,⟨2,0,0,10,1,1,0,1,0,0,0,1,0,1⟩⟩,
    ⟨⟨13,1,1,0,0,1,1,1⟩,⟨3,0,0,11,1,1,0,0,0,1,0,0,1,1⟩⟩,
    ⟨⟨15,1,1,0,0,1,1,1⟩,⟨11,1,1,10,1,1,0,1,0,0,0,1,0,1⟩⟩,
    ⟨⟨16,1,1,0,0,0,1,0⟩,⟨12,1,1,11,1,1,0,0,0,1,0,0,1,1⟩⟩,
    ⟨⟨8,0,0,0,0,1,0,1⟩,⟨9,1,1,0,0,0,0,1,0,1,1,1,0,0⟩⟩,
    ⟨⟨17,1,1,0,0,1,0,1⟩,⟨9,1,1,0,0,0,0,1,0,1,1,1,0,0⟩⟩,
    ⟨⟨0,0,0,0,0,0,0,0⟩,⟨9,0,1,10,1,1,0,1,0,0,1,0,1,0⟩⟩,
    ⟨⟨0,0,0,0,0,0,0,1⟩,⟨10,1,1,1,0,0,0,1,0,0,1,0,1,0⟩⟩,
    ⟨⟨2,0,0,0,0,1,1,0⟩,⟨9,0,1,10,1,1,0,1,0,0,1,0,1,0⟩⟩,
    ⟨⟨11,1,1,0,0,1,1,0⟩,⟨9,0,1,10,1,1,0,1,0,0,1,0,1,0⟩⟩,
    ⟨⟨3,0,0,0,0,0,1,0⟩,⟨9,1,1,0,0,0,0,1,0,1,1,1,0,0⟩⟩,
    ⟨⟨3,0,0,0,0,0,1,1⟩,⟨10,1,1,1,0,0,0,1,0,0,1,0,1,0⟩⟩,
    ⟨⟨12,1,1,0,0,0,1,0⟩,⟨9,1,1,0,0,0,0,1,0,1,1,1,0,0⟩⟩,
    ⟨⟨12,1,1,0,0,0,1,1⟩,⟨10,1,1,1,0,0,0,1,0,0,1,0,1,0⟩⟩,
    ⟨⟨9,1,1,0,0,0,0,0⟩,⟨9,0,1,10,1,1,0,1,0,0,1,0,1,0⟩⟩,
    ⟨⟨9,1,1,0,0,0,0,1⟩,⟨10,1,1,1,0,0,0,1,0,0,1,0,1,0⟩⟩]
  | 2, 7 => [⟨⟨0,0,0,0,1,1,0,1⟩,⟨1,0,0,4,0,0,0,1,1,1,0,0,1,0⟩⟩,
    ⟨⟨2,0,0,0,1,1,0,1⟩,⟨9,0,1,13,1,1,0,1,1,1,0,0,1,0⟩⟩,
    ⟨⟨3,0,0,0,1,0,0,0⟩,⟨10,1,1,4,0,0,0,1,1,1,0,0,1,0⟩⟩,
    ⟨⟨9,1,1,0,1,1,0,1⟩,⟨1,0,0,4,0,0,0,1,1,1,0,0,1,0⟩⟩,
    ⟨⟨11,1,1,0,1,1,0,1⟩,⟨9,0,1,13,1,1,0,1,1,1,0,0,1,0⟩⟩,
    ⟨⟨12,1,1,0,1,0,0,0⟩,⟨10,1,1,4,0,0,0,1,1,1,0,0,1,0⟩⟩,
    ⟨⟨7,0,0,0,0,0,1,0⟩,⟨8,0,0,9,0,0,1,0,0,1,0,1,0,0⟩⟩,
    ⟨⟨7,0,0,0,0,0,1,0⟩,⟨8,0,0,9,0,1,1,0,0,0,0,0,1,0⟩⟩,
    ⟨⟨9,0,0,0,0,0,1,1⟩,⟨17,1,1,9,0,0,1,0,0,1,0,1,0,0⟩⟩,
    ⟨⟨9,0,0,0,0,0,1,1⟩,⟨17,1,1,9,0,1,1,0,0,0,0,0,1,0⟩⟩,
    ⟨⟨16,1,1,0,0,0,1,0⟩,⟨8,0,0,9,0,0,1,0,0,1,0,1,0,0⟩⟩,
    ⟨⟨16,1,1,0,0,0,1,0⟩,⟨8,0,0,9,0,1,1,0,0,0,0,0,1,0⟩⟩,
    ⟨⟨18,1,1,0,0,0,1,1⟩,⟨17,1,1,9,0,0,1,0,0,1,0,1,0,0⟩⟩,
    ⟨⟨18,1,1,0,0,0,1,1⟩,⟨17,1,1,9,0,1,1,0,0,0,0,0,1,0⟩⟩,
    ⟨⟨3,0,0,0,0,1,1,1⟩,⟨8,0,0,9,0,0,1,0,0,1,0,1,0,0⟩⟩,
    ⟨⟨3,0,0,0,0,1,1,1⟩,⟨8,0,0,9,0,1,1,0,0,0,0,0,1,0⟩⟩,
    ⟨⟨6,0,0,0,0,0,1,0⟩,⟨17,1,1,9,0,0,1,0,0,1,0,1,0,0⟩⟩,
    ⟨⟨6,0,0,0,0,0,1,0⟩,⟨17,1,1,9,0,1,1,0,0,0,0,0,1,0⟩⟩,
    ⟨⟨12,1,1,0,0,1,1,1⟩,⟨8,0,0,9,0,0,1,0,0,1,0,1,0,0⟩⟩,
    ⟨⟨12,1,1,0,0,1,1,1⟩,⟨8,0,0,9,0,1,1,0,0,0,0,0,1,0⟩⟩,
    ⟨⟨15,1,1,0,0,0,1,0⟩,⟨17,1,1,9,0,0,1,0,0,1,0,1,0,0⟩⟩,
    ⟨⟨15,1,1,0,0,0,1,0⟩,⟨17,1,1,9,0,1,1,0,0,0,0,0,1,0⟩⟩]
  | _, _ => []

private theorem row_1_0_0 :
    Certificate 1 1 9 (⟨⟨0,0,1,13,1,1,0,1⟩,⟨9,0,1,10,1,1,0,0,0,0,0,0,0,0⟩⟩) (level 1 1) := by
  decide +kernel

private theorem row_1_1_0 :
    Certificate 1 2 9 (⟨⟨0,1,1,5,0,0,0,1⟩,⟨9,0,1,9,1,0,0,1,0,0,0,0,0,1⟩⟩) (level 1 2) := by
  decide +kernel

private theorem row_1_2_0 :
    Certificate 1 3 9 (⟨⟨0,1,0,9,0,1,1,1⟩,⟨11,1,1,1,0,0,1,1,0,1,0,0,1,1⟩⟩) (level 1 3) := by
  decide +kernel

private theorem row_1_2_1 :
    Certificate 1 3 9 (⟨⟨0,1,0,9,0,1,1,1⟩,⟨11,1,1,1,0,0,1,0,0,0,0,1,0,1⟩⟩) (level 1 3) := by
  decide +kernel

private theorem row_1_3_0 :
    Certificate 1 4 9 (⟨⟨0,0,0,9,0,1,1,1⟩,⟨0,0,0,2,0,0,0,1,0,1,1,0,1,1⟩⟩) (level 1 4) := by
  decide +kernel

private theorem row_1_3_1 :
    Certificate 1 4 9 (⟨⟨0,0,0,9,0,1,1,1⟩,⟨0,0,0,2,0,0,0,0,0,0,1,1,0,1⟩⟩) (level 1 4) := by
  decide +kernel

private theorem row_1_3_2 :
    Certificate 1 4 9 (⟨⟨0,1,0,9,0,1,1,1⟩,⟨0,0,0,2,0,0,0,1,0,1,1,0,1,1⟩⟩) (level 1 4) := by
  decide +kernel

private theorem row_1_3_3 :
    Certificate 1 4 9 (⟨⟨0,1,0,9,0,1,1,1⟩,⟨0,0,0,2,0,0,0,0,0,0,1,1,0,1⟩⟩) (level 1 4) := by
  decide +kernel

private theorem return_1_0 :
    Certificate 1 4 16 (⟨⟨0,0,0,9,0,1,1,1⟩,⟨0,0,0,2,0,0,0,1,0,1,1,0,1,1⟩⟩) [] := by
  decide +kernel

private theorem return_1_1 :
    Certificate 1 4 16 (⟨⟨0,0,0,9,0,1,1,1⟩,⟨0,0,0,2,0,0,0,0,0,0,1,1,0,1⟩⟩) [] := by
  decide +kernel

private theorem return_1_2 :
    Certificate 1 4 16 (⟨⟨0,1,0,9,0,1,1,1⟩,⟨0,0,0,2,0,0,0,1,0,1,1,0,1,1⟩⟩) [] := by
  decide +kernel

private theorem return_1_3 :
    Certificate 1 4 16 (⟨⟨0,1,0,9,0,1,1,1⟩,⟨0,0,0,2,0,0,0,0,0,0,1,1,0,1⟩⟩) [] := by
  decide +kernel

private theorem level_step_1 (n : Nat) (hn : n < 4) (s : Frame)
    (hs : s ∈ level 1 n) : Certificate 1 (n+1) 9 s (level 1 (n+1)) := by
  have cases_n : n=0 ∨ n=1 ∨ n=2 ∨ n=3 := by omega
  rcases cases_n with rfl | rfl | rfl | rfl
  · simp only [level,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact row_1_0_0
  · simp only [level,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact row_1_1_0
  · simp only [level,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact row_1_2_0
    · exact row_1_2_1
  · simp only [level,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact row_1_3_0
    · exact row_1_3_1
    · exact row_1_3_2
    · exact row_1_3_3

private theorem return_step_1 (s : Frame) (hs : s ∈ level 1 3) :
    Certificate 1 4 16 s [] := by
  simp only [level,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact return_1_0
  · exact return_1_1
  · exact return_1_2
  · exact return_1_3

private theorem no_step_1 (f : Nat → Frame)
    (h0 : f 0 = initial 1)
    (hnext : ∀ n, n < 3 → Next 1 (n+1) 9 (f n) (f (n+1)))
    (htail : Next 1 4 9 (f 3) (f 4) ∨
      Next 1 4 16 (f 3) (f 4)) : False := by
  have hmem : ∀ n, n ≤ 3 → f n ∈ level 1 n := by
    intro n
    induction n with
    | zero =>
        intro _hn
        rw [h0]
        decide +kernel
    | succ n ih =>
        intro hn
        exact certificate_next 1 (n+1) 9 (f n) (f (n+1)) _
          (level_step_1 n (by omega) (f n) (ih (by omega)))
          (hnext n (by omega))
  rcases htail with h9 | h16
  · have hbad := certificate_next 1 4 9 (f 3) (f 4) _
      (level_step_1 3 (by decide) (f 3) (hmem 3 (by decide))) h9
    simp only [level,List.not_mem_nil] at hbad
  · have hbad := certificate_next 1 4 16 (f 3) (f 4) _
      (return_step_1 (f 3) (hmem 3 (by decide))) h16
    exact List.not_mem_nil hbad

private theorem row_2_0_0 :
    Certificate 2 1 9 (⟨⟨11,1,1,0,0,0,0,1⟩,⟨9,0,1,10,1,1,0,0,0,0,0,0,0,0⟩⟩) (level 2 1) := by
  decide +kernel

private theorem row_2_1_0 :
    Certificate 2 2 9 (⟨⟨5,0,0,0,0,0,1,1⟩,⟨9,0,1,9,1,0,0,1,0,0,0,0,0,1⟩⟩) (level 2 2) := by
  decide +kernel

private theorem row_2_2_0 :
    Certificate 2 3 9 (⟨⟨2,0,0,0,0,1,1,0⟩,⟨11,1,1,1,0,0,1,1,0,1,0,0,1,1⟩⟩) (level 2 3) := by
  decide +kernel

private theorem row_2_2_1 :
    Certificate 2 3 9 (⟨⟨2,0,0,0,0,1,1,0⟩,⟨11,1,1,1,0,0,1,0,0,0,0,1,0,1⟩⟩) (level 2 3) := by
  decide +kernel

private theorem row_2_2_2 :
    Certificate 2 3 9 (⟨⟨11,1,1,0,0,1,1,0⟩,⟨11,1,1,1,0,0,1,1,0,1,0,0,1,1⟩⟩) (level 2 3) := by
  decide +kernel

private theorem row_2_2_3 :
    Certificate 2 3 9 (⟨⟨11,1,1,0,0,1,1,0⟩,⟨11,1,1,1,0,0,1,0,0,0,0,1,0,1⟩⟩) (level 2 3) := by
  decide +kernel

private theorem row_2_3_0 :
    Certificate 2 4 9 (⟨⟨7,0,0,0,0,1,1,0⟩,⟨9,1,1,2,0,0,0,1,0,1,1,0,1,1⟩⟩) (level 2 4) := by
  decide +kernel

private theorem row_2_3_1 :
    Certificate 2 4 9 (⟨⟨7,0,0,0,0,1,1,0⟩,⟨9,1,1,2,0,0,0,0,0,0,1,1,0,1⟩⟩) (level 2 4) := by
  decide +kernel

private theorem row_2_3_2 :
    Certificate 2 4 9 (⟨⟨9,0,1,0,1,0,0,0⟩,⟨9,1,1,2,0,0,0,1,0,1,1,0,1,1⟩⟩) (level 2 4) := by
  decide +kernel

private theorem row_2_3_3 :
    Certificate 2 4 9 (⟨⟨9,0,1,0,1,0,0,0⟩,⟨9,1,1,2,0,0,0,0,0,0,1,1,0,1⟩⟩) (level 2 4) := by
  decide +kernel

private theorem row_2_3_4 :
    Certificate 2 4 9 (⟨⟨16,1,1,0,0,1,1,0⟩,⟨9,1,1,2,0,0,0,1,0,1,1,0,1,1⟩⟩) (level 2 4) := by
  decide +kernel

private theorem row_2_3_5 :
    Certificate 2 4 9 (⟨⟨16,1,1,0,0,1,1,0⟩,⟨9,1,1,2,0,0,0,0,0,0,1,1,0,1⟩⟩) (level 2 4) := by
  decide +kernel

private theorem row_2_4_0 :
    Certificate 2 5 9 (⟨⟨5,0,0,0,1,0,0,1⟩,⟨10,1,1,1,0,0,0,1,0,0,1,0,0,1⟩⟩) (level 2 5) := by
  decide +kernel

private theorem row_2_4_1 :
    Certificate 2 5 9 (⟨⟨5,0,0,0,1,1,0,0⟩,⟨11,1,1,2,0,0,0,0,0,0,1,1,1,1⟩⟩) (level 2 5) := by
  decide +kernel

private theorem row_2_4_2 :
    Certificate 2 5 9 (⟨⟨14,1,1,0,1,0,0,1⟩,⟨10,1,1,1,0,0,0,1,0,0,1,0,0,1⟩⟩) (level 2 5) := by
  decide +kernel

private theorem row_2_4_3 :
    Certificate 2 5 9 (⟨⟨14,1,1,0,1,1,0,0⟩,⟨11,1,1,2,0,0,0,0,0,0,1,1,1,1⟩⟩) (level 2 5) := by
  decide +kernel

private theorem row_2_4_4 :
    Certificate 2 5 9 (⟨⟨12,1,1,0,0,0,0,0⟩,⟨10,1,1,1,0,0,0,1,0,0,1,0,0,1⟩⟩) (level 2 5) := by
  decide +kernel

private theorem row_2_4_5 :
    Certificate 2 5 9 (⟨⟨12,1,1,0,0,0,0,1⟩,⟨11,1,1,2,0,0,0,0,0,0,1,1,1,1⟩⟩) (level 2 5) := by
  decide +kernel

private theorem row_2_5_0 :
    Certificate 2 6 9 (⟨⟨1,0,0,0,0,1,1,0⟩,⟨8,0,0,9,0,1,1,0,0,0,0,0,0,1⟩⟩) (level 2 6) := by
  decide +kernel

private theorem row_2_5_1 :
    Certificate 2 6 9 (⟨⟨1,0,0,0,0,1,1,0⟩,⟨8,0,0,9,0,1,1,1,0,0,0,1,1,1⟩⟩) (level 2 6) := by
  decide +kernel

private theorem row_2_5_2 :
    Certificate 2 6 9 (⟨⟨3,0,0,0,0,1,1,1⟩,⟨17,1,1,9,0,1,1,0,0,0,0,0,0,1⟩⟩) (level 2 6) := by
  decide +kernel

private theorem row_2_5_3 :
    Certificate 2 6 9 (⟨⟨3,0,0,0,0,1,1,1⟩,⟨17,1,1,9,0,1,1,1,0,0,0,1,1,1⟩⟩) (level 2 6) := by
  decide +kernel

private theorem row_2_5_4 :
    Certificate 2 6 9 (⟨⟨10,1,1,0,0,1,1,0⟩,⟨8,0,0,9,0,1,1,0,0,0,0,0,0,1⟩⟩) (level 2 6) := by
  decide +kernel

private theorem row_2_5_5 :
    Certificate 2 6 9 (⟨⟨10,1,1,0,0,1,1,0⟩,⟨8,0,0,9,0,1,1,1,0,0,0,1,1,1⟩⟩) (level 2 6) := by
  decide +kernel

private theorem row_2_5_6 :
    Certificate 2 6 9 (⟨⟨12,1,1,0,0,1,1,1⟩,⟨17,1,1,9,0,1,1,0,0,0,0,0,0,1⟩⟩) (level 2 6) := by
  decide +kernel

private theorem row_2_5_7 :
    Certificate 2 6 9 (⟨⟨12,1,1,0,0,1,1,1⟩,⟨17,1,1,9,0,1,1,1,0,0,0,1,1,1⟩⟩) (level 2 6) := by
  decide +kernel

private theorem row_2_5_8 :
    Certificate 2 6 9 (⟨⟨4,0,0,0,1,1,0,0⟩,⟨0,0,0,2,0,0,0,0,0,0,1,1,1,0⟩⟩) (level 2 6) := by
  decide +kernel

private theorem row_2_5_9 :
    Certificate 2 6 9 (⟨⟨6,0,0,0,1,1,0,1⟩,⟨9,1,1,2,0,0,0,0,0,0,1,1,1,0⟩⟩) (level 2 6) := by
  decide +kernel

private theorem row_2_5_10 :
    Certificate 2 6 9 (⟨⟨9,0,0,0,1,0,0,0⟩,⟨18,1,1,11,1,1,0,0,0,0,1,1,1,0⟩⟩) (level 2 6) := by
  decide +kernel

private theorem row_2_5_11 :
    Certificate 2 6 9 (⟨⟨13,1,1,0,1,1,0,0⟩,⟨0,0,0,2,0,0,0,0,0,0,1,1,1,0⟩⟩) (level 2 6) := by
  decide +kernel

private theorem row_2_5_12 :
    Certificate 2 6 9 (⟨⟨15,1,1,0,1,1,0,1⟩,⟨9,1,1,2,0,0,0,0,0,0,1,1,1,0⟩⟩) (level 2 6) := by
  decide +kernel

private theorem row_2_5_13 :
    Certificate 2 6 9 (⟨⟨18,1,1,0,1,0,0,0⟩,⟨18,1,1,11,1,1,0,0,0,0,1,1,1,0⟩⟩) (level 2 6) := by
  decide +kernel

private theorem row_2_5_14 :
    Certificate 2 6 9 (⟨⟨1,0,0,0,0,0,0,1⟩,⟨17,1,1,9,0,1,1,0,0,0,0,0,0,1⟩⟩) (level 2 6) := by
  decide +kernel

private theorem row_2_5_15 :
    Certificate 2 6 9 (⟨⟨1,0,0,0,0,0,0,1⟩,⟨17,1,1,9,0,1,1,1,0,0,0,1,1,1⟩⟩) (level 2 6) := by
  decide +kernel

private theorem row_2_5_16 :
    Certificate 2 6 9 (⟨⟨9,1,0,0,0,0,0,0⟩,⟨8,0,0,9,0,1,1,0,0,0,0,0,0,1⟩⟩) (level 2 6) := by
  decide +kernel

private theorem row_2_5_17 :
    Certificate 2 6 9 (⟨⟨9,1,0,0,0,0,0,0⟩,⟨8,0,0,9,0,1,1,1,0,0,0,1,1,1⟩⟩) (level 2 6) := by
  decide +kernel

private theorem row_2_5_18 :
    Certificate 2 6 9 (⟨⟨10,1,1,0,0,0,0,1⟩,⟨17,1,1,9,0,1,1,0,0,0,0,0,0,1⟩⟩) (level 2 6) := by
  decide +kernel

private theorem row_2_5_19 :
    Certificate 2 6 9 (⟨⟨10,1,1,0,0,0,0,1⟩,⟨17,1,1,9,0,1,1,1,0,0,0,1,1,1⟩⟩) (level 2 6) := by
  decide +kernel

private theorem row_2_5_20 :
    Certificate 2 6 9 (⟨⟨1,0,0,0,0,1,0,1⟩,⟨9,1,1,2,0,0,0,0,0,0,1,1,1,0⟩⟩) (level 2 6) := by
  decide +kernel

private theorem row_2_5_21 :
    Certificate 2 6 9 (⟨⟨2,0,0,0,0,0,1,0⟩,⟨0,0,0,2,0,0,0,0,0,0,1,1,1,0⟩⟩) (level 2 6) := by
  decide +kernel

private theorem row_2_5_22 :
    Certificate 2 6 9 (⟨⟨4,0,0,0,0,0,1,1⟩,⟨9,1,1,2,0,0,0,0,0,0,1,1,1,0⟩⟩) (level 2 6) := by
  decide +kernel

private theorem row_2_5_23 :
    Certificate 2 6 9 (⟨⟨10,1,1,0,0,1,0,1⟩,⟨9,1,1,2,0,0,0,0,0,0,1,1,1,0⟩⟩) (level 2 6) := by
  decide +kernel

private theorem row_2_5_24 :
    Certificate 2 6 9 (⟨⟨11,1,1,0,0,0,1,0⟩,⟨0,0,0,2,0,0,0,0,0,0,1,1,1,0⟩⟩) (level 2 6) := by
  decide +kernel

private theorem row_2_5_25 :
    Certificate 2 6 9 (⟨⟨13,1,1,0,0,0,1,1⟩,⟨9,1,1,2,0,0,0,0,0,0,1,1,1,0⟩⟩) (level 2 6) := by
  decide +kernel

private theorem row_2_6_0 :
    Certificate 2 7 9 (⟨⟨9,0,0,0,1,0,0,1⟩,⟨2,0,0,10,1,1,0,1,0,0,0,1,0,1⟩⟩) (level 2 7) := by
  decide +kernel

private theorem row_2_6_1 :
    Certificate 2 7 9 (⟨⟨9,0,0,0,1,1,0,0⟩,⟨3,0,0,11,1,1,0,0,0,1,0,0,1,1⟩⟩) (level 2 7) := by
  decide +kernel

private theorem row_2_6_2 :
    Certificate 2 7 9 (⟨⟨18,1,1,0,1,0,0,1⟩,⟨2,0,0,10,1,1,0,1,0,0,0,1,0,1⟩⟩) (level 2 7) := by
  decide +kernel

private theorem row_2_6_3 :
    Certificate 2 7 9 (⟨⟨18,1,1,0,1,1,0,0⟩,⟨3,0,0,11,1,1,0,0,0,1,0,0,1,1⟩⟩) (level 2 7) := by
  decide +kernel

private theorem row_2_6_4 :
    Certificate 2 7 9 (⟨⟨5,0,0,0,1,1,0,0⟩,⟨0,0,0,0,0,0,0,1,0,1,1,1,0,0⟩⟩) (level 2 7) := by
  decide +kernel

private theorem row_2_6_5 :
    Certificate 2 7 9 (⟨⟨5,0,0,0,1,1,0,1⟩,⟨1,0,0,1,0,0,0,1,0,0,1,0,1,0⟩⟩) (level 2 7) := by
  decide +kernel

private theorem row_2_6_6 :
    Certificate 2 7 9 (⟨⟨7,0,0,0,1,1,0,1⟩,⟨9,0,1,10,1,1,0,1,0,0,1,0,1,0⟩⟩) (level 2 7) := by
  decide +kernel

private theorem row_2_6_7 :
    Certificate 2 7 9 (⟨⟨8,0,0,0,1,0,0,0⟩,⟨10,1,1,1,0,0,0,1,0,0,1,0,1,0⟩⟩) (level 2 7) := by
  decide +kernel

private theorem row_2_6_8 :
    Certificate 2 7 9 (⟨⟨14,1,1,0,1,1,0,0⟩,⟨0,0,0,0,0,0,0,1,0,1,1,1,0,0⟩⟩) (level 2 7) := by
  decide +kernel

private theorem row_2_6_9 :
    Certificate 2 7 9 (⟨⟨14,1,1,0,1,1,0,1⟩,⟨1,0,0,1,0,0,0,1,0,0,1,0,1,0⟩⟩) (level 2 7) := by
  decide +kernel

private theorem row_2_6_10 :
    Certificate 2 7 9 (⟨⟨16,1,1,0,1,1,0,1⟩,⟨9,0,1,10,1,1,0,1,0,0,1,0,1,0⟩⟩) (level 2 7) := by
  decide +kernel

private theorem row_2_6_11 :
    Certificate 2 7 9 (⟨⟨17,1,1,0,1,0,0,0⟩,⟨10,1,1,1,0,0,0,1,0,0,1,0,1,0⟩⟩) (level 2 7) := by
  decide +kernel

private theorem row_2_6_12 :
    Certificate 2 7 9 (⟨⟨8,0,0,0,1,0,0,1⟩,⟨9,1,1,0,0,0,0,1,0,1,1,1,0,0⟩⟩) (level 2 7) := by
  decide +kernel

private theorem row_2_6_13 :
    Certificate 2 7 9 (⟨⟨9,0,1,0,1,1,1,1⟩,⟨9,1,1,0,0,0,0,1,0,1,1,1,0,0⟩⟩) (level 2 7) := by
  decide +kernel

private theorem row_2_6_14 :
    Certificate 2 7 9 (⟨⟨17,1,1,0,1,0,0,1⟩,⟨9,1,1,0,0,0,0,1,0,1,1,1,0,0⟩⟩) (level 2 7) := by
  decide +kernel

private theorem row_2_6_15 :
    Certificate 2 7 9 (⟨⟨4,0,0,0,0,1,1,0⟩,⟨2,0,0,10,1,1,0,1,0,0,0,1,0,1⟩⟩) (level 2 7) := by
  decide +kernel

private theorem row_2_6_16 :
    Certificate 2 7 9 (⟨⟨4,0,0,0,0,1,1,1⟩,⟨3,0,0,11,1,1,0,0,0,1,0,0,1,1⟩⟩) (level 2 7) := by
  decide +kernel

private theorem row_2_6_17 :
    Certificate 2 7 9 (⟨⟨6,0,0,0,0,1,1,1⟩,⟨11,1,1,10,1,1,0,1,0,0,0,1,0,1⟩⟩) (level 2 7) := by
  decide +kernel

private theorem row_2_6_18 :
    Certificate 2 7 9 (⟨⟨7,0,0,0,0,0,1,0⟩,⟨12,1,1,11,1,1,0,0,0,1,0,0,1,1⟩⟩) (level 2 7) := by
  decide +kernel

private theorem row_2_6_19 :
    Certificate 2 7 9 (⟨⟨13,1,1,0,0,1,1,0⟩,⟨2,0,0,10,1,1,0,1,0,0,0,1,0,1⟩⟩) (level 2 7) := by
  decide +kernel

private theorem row_2_6_20 :
    Certificate 2 7 9 (⟨⟨13,1,1,0,0,1,1,1⟩,⟨3,0,0,11,1,1,0,0,0,1,0,0,1,1⟩⟩) (level 2 7) := by
  decide +kernel

private theorem row_2_6_21 :
    Certificate 2 7 9 (⟨⟨15,1,1,0,0,1,1,1⟩,⟨11,1,1,10,1,1,0,1,0,0,0,1,0,1⟩⟩) (level 2 7) := by
  decide +kernel

private theorem row_2_6_22 :
    Certificate 2 7 9 (⟨⟨16,1,1,0,0,0,1,0⟩,⟨12,1,1,11,1,1,0,0,0,1,0,0,1,1⟩⟩) (level 2 7) := by
  decide +kernel

private theorem row_2_6_23 :
    Certificate 2 7 9 (⟨⟨8,0,0,0,0,1,0,1⟩,⟨9,1,1,0,0,0,0,1,0,1,1,1,0,0⟩⟩) (level 2 7) := by
  decide +kernel

private theorem row_2_6_24 :
    Certificate 2 7 9 (⟨⟨17,1,1,0,0,1,0,1⟩,⟨9,1,1,0,0,0,0,1,0,1,1,1,0,0⟩⟩) (level 2 7) := by
  decide +kernel

private theorem row_2_6_25 :
    Certificate 2 7 9 (⟨⟨0,0,0,0,0,0,0,0⟩,⟨9,0,1,10,1,1,0,1,0,0,1,0,1,0⟩⟩) (level 2 7) := by
  decide +kernel

private theorem row_2_6_26 :
    Certificate 2 7 9 (⟨⟨0,0,0,0,0,0,0,1⟩,⟨10,1,1,1,0,0,0,1,0,0,1,0,1,0⟩⟩) (level 2 7) := by
  decide +kernel

private theorem row_2_6_27 :
    Certificate 2 7 9 (⟨⟨2,0,0,0,0,1,1,0⟩,⟨9,0,1,10,1,1,0,1,0,0,1,0,1,0⟩⟩) (level 2 7) := by
  decide +kernel

private theorem row_2_6_28 :
    Certificate 2 7 9 (⟨⟨11,1,1,0,0,1,1,0⟩,⟨9,0,1,10,1,1,0,1,0,0,1,0,1,0⟩⟩) (level 2 7) := by
  decide +kernel

private theorem row_2_6_29 :
    Certificate 2 7 9 (⟨⟨3,0,0,0,0,0,1,0⟩,⟨9,1,1,0,0,0,0,1,0,1,1,1,0,0⟩⟩) (level 2 7) := by
  decide +kernel

private theorem row_2_6_30 :
    Certificate 2 7 9 (⟨⟨3,0,0,0,0,0,1,1⟩,⟨10,1,1,1,0,0,0,1,0,0,1,0,1,0⟩⟩) (level 2 7) := by
  decide +kernel

private theorem row_2_6_31 :
    Certificate 2 7 9 (⟨⟨12,1,1,0,0,0,1,0⟩,⟨9,1,1,0,0,0,0,1,0,1,1,1,0,0⟩⟩) (level 2 7) := by
  decide +kernel

private theorem row_2_6_32 :
    Certificate 2 7 9 (⟨⟨12,1,1,0,0,0,1,1⟩,⟨10,1,1,1,0,0,0,1,0,0,1,0,1,0⟩⟩) (level 2 7) := by
  decide +kernel

private theorem row_2_6_33 :
    Certificate 2 7 9 (⟨⟨9,1,1,0,0,0,0,0⟩,⟨9,0,1,10,1,1,0,1,0,0,1,0,1,0⟩⟩) (level 2 7) := by
  decide +kernel

private theorem row_2_6_34 :
    Certificate 2 7 9 (⟨⟨9,1,1,0,0,0,0,1⟩,⟨10,1,1,1,0,0,0,1,0,0,1,0,1,0⟩⟩) (level 2 7) := by
  decide +kernel

private theorem row_2_7_0 :
    Certificate 2 8 9 (⟨⟨0,0,0,0,1,1,0,1⟩,⟨1,0,0,4,0,0,0,1,1,1,0,0,1,0⟩⟩) (level 2 8) := by
  decide +kernel

private theorem row_2_7_1 :
    Certificate 2 8 9 (⟨⟨2,0,0,0,1,1,0,1⟩,⟨9,0,1,13,1,1,0,1,1,1,0,0,1,0⟩⟩) (level 2 8) := by
  decide +kernel

private theorem row_2_7_2 :
    Certificate 2 8 9 (⟨⟨3,0,0,0,1,0,0,0⟩,⟨10,1,1,4,0,0,0,1,1,1,0,0,1,0⟩⟩) (level 2 8) := by
  decide +kernel

private theorem row_2_7_3 :
    Certificate 2 8 9 (⟨⟨9,1,1,0,1,1,0,1⟩,⟨1,0,0,4,0,0,0,1,1,1,0,0,1,0⟩⟩) (level 2 8) := by
  decide +kernel

private theorem row_2_7_4 :
    Certificate 2 8 9 (⟨⟨11,1,1,0,1,1,0,1⟩,⟨9,0,1,13,1,1,0,1,1,1,0,0,1,0⟩⟩) (level 2 8) := by
  decide +kernel

private theorem row_2_7_5 :
    Certificate 2 8 9 (⟨⟨12,1,1,0,1,0,0,0⟩,⟨10,1,1,4,0,0,0,1,1,1,0,0,1,0⟩⟩) (level 2 8) := by
  decide +kernel

private theorem row_2_7_6 :
    Certificate 2 8 9 (⟨⟨7,0,0,0,0,0,1,0⟩,⟨8,0,0,9,0,0,1,0,0,1,0,1,0,0⟩⟩) (level 2 8) := by
  decide +kernel

private theorem row_2_7_7 :
    Certificate 2 8 9 (⟨⟨7,0,0,0,0,0,1,0⟩,⟨8,0,0,9,0,1,1,0,0,0,0,0,1,0⟩⟩) (level 2 8) := by
  decide +kernel

private theorem row_2_7_8 :
    Certificate 2 8 9 (⟨⟨9,0,0,0,0,0,1,1⟩,⟨17,1,1,9,0,0,1,0,0,1,0,1,0,0⟩⟩) (level 2 8) := by
  decide +kernel

private theorem row_2_7_9 :
    Certificate 2 8 9 (⟨⟨9,0,0,0,0,0,1,1⟩,⟨17,1,1,9,0,1,1,0,0,0,0,0,1,0⟩⟩) (level 2 8) := by
  decide +kernel

private theorem row_2_7_10 :
    Certificate 2 8 9 (⟨⟨16,1,1,0,0,0,1,0⟩,⟨8,0,0,9,0,0,1,0,0,1,0,1,0,0⟩⟩) (level 2 8) := by
  decide +kernel

private theorem row_2_7_11 :
    Certificate 2 8 9 (⟨⟨16,1,1,0,0,0,1,0⟩,⟨8,0,0,9,0,1,1,0,0,0,0,0,1,0⟩⟩) (level 2 8) := by
  decide +kernel

private theorem row_2_7_12 :
    Certificate 2 8 9 (⟨⟨18,1,1,0,0,0,1,1⟩,⟨17,1,1,9,0,0,1,0,0,1,0,1,0,0⟩⟩) (level 2 8) := by
  decide +kernel

private theorem row_2_7_13 :
    Certificate 2 8 9 (⟨⟨18,1,1,0,0,0,1,1⟩,⟨17,1,1,9,0,1,1,0,0,0,0,0,1,0⟩⟩) (level 2 8) := by
  decide +kernel

private theorem row_2_7_14 :
    Certificate 2 8 9 (⟨⟨3,0,0,0,0,1,1,1⟩,⟨8,0,0,9,0,0,1,0,0,1,0,1,0,0⟩⟩) (level 2 8) := by
  decide +kernel

private theorem row_2_7_15 :
    Certificate 2 8 9 (⟨⟨3,0,0,0,0,1,1,1⟩,⟨8,0,0,9,0,1,1,0,0,0,0,0,1,0⟩⟩) (level 2 8) := by
  decide +kernel

private theorem row_2_7_16 :
    Certificate 2 8 9 (⟨⟨6,0,0,0,0,0,1,0⟩,⟨17,1,1,9,0,0,1,0,0,1,0,1,0,0⟩⟩) (level 2 8) := by
  decide +kernel

private theorem row_2_7_17 :
    Certificate 2 8 9 (⟨⟨6,0,0,0,0,0,1,0⟩,⟨17,1,1,9,0,1,1,0,0,0,0,0,1,0⟩⟩) (level 2 8) := by
  decide +kernel

private theorem row_2_7_18 :
    Certificate 2 8 9 (⟨⟨12,1,1,0,0,1,1,1⟩,⟨8,0,0,9,0,0,1,0,0,1,0,1,0,0⟩⟩) (level 2 8) := by
  decide +kernel

private theorem row_2_7_19 :
    Certificate 2 8 9 (⟨⟨12,1,1,0,0,1,1,1⟩,⟨8,0,0,9,0,1,1,0,0,0,0,0,1,0⟩⟩) (level 2 8) := by
  decide +kernel

private theorem row_2_7_20 :
    Certificate 2 8 9 (⟨⟨15,1,1,0,0,0,1,0⟩,⟨17,1,1,9,0,0,1,0,0,1,0,1,0,0⟩⟩) (level 2 8) := by
  decide +kernel

private theorem row_2_7_21 :
    Certificate 2 8 9 (⟨⟨15,1,1,0,0,0,1,0⟩,⟨17,1,1,9,0,1,1,0,0,0,0,0,1,0⟩⟩) (level 2 8) := by
  decide +kernel

private theorem return_2_0 :
    Certificate 2 8 16 (⟨⟨0,0,0,0,1,1,0,1⟩,⟨1,0,0,4,0,0,0,1,1,1,0,0,1,0⟩⟩) [] := by
  decide +kernel

private theorem return_2_1 :
    Certificate 2 8 16 (⟨⟨2,0,0,0,1,1,0,1⟩,⟨9,0,1,13,1,1,0,1,1,1,0,0,1,0⟩⟩) [] := by
  decide +kernel

private theorem return_2_2 :
    Certificate 2 8 16 (⟨⟨3,0,0,0,1,0,0,0⟩,⟨10,1,1,4,0,0,0,1,1,1,0,0,1,0⟩⟩) [] := by
  decide +kernel

private theorem return_2_3 :
    Certificate 2 8 16 (⟨⟨9,1,1,0,1,1,0,1⟩,⟨1,0,0,4,0,0,0,1,1,1,0,0,1,0⟩⟩) [] := by
  decide +kernel

private theorem return_2_4 :
    Certificate 2 8 16 (⟨⟨11,1,1,0,1,1,0,1⟩,⟨9,0,1,13,1,1,0,1,1,1,0,0,1,0⟩⟩) [] := by
  decide +kernel

private theorem return_2_5 :
    Certificate 2 8 16 (⟨⟨12,1,1,0,1,0,0,0⟩,⟨10,1,1,4,0,0,0,1,1,1,0,0,1,0⟩⟩) [] := by
  decide +kernel

private theorem return_2_6 :
    Certificate 2 8 16 (⟨⟨7,0,0,0,0,0,1,0⟩,⟨8,0,0,9,0,0,1,0,0,1,0,1,0,0⟩⟩) [] := by
  decide +kernel

private theorem return_2_7 :
    Certificate 2 8 16 (⟨⟨7,0,0,0,0,0,1,0⟩,⟨8,0,0,9,0,1,1,0,0,0,0,0,1,0⟩⟩) [] := by
  decide +kernel

private theorem return_2_8 :
    Certificate 2 8 16 (⟨⟨9,0,0,0,0,0,1,1⟩,⟨17,1,1,9,0,0,1,0,0,1,0,1,0,0⟩⟩) [] := by
  decide +kernel

private theorem return_2_9 :
    Certificate 2 8 16 (⟨⟨9,0,0,0,0,0,1,1⟩,⟨17,1,1,9,0,1,1,0,0,0,0,0,1,0⟩⟩) [] := by
  decide +kernel

private theorem return_2_10 :
    Certificate 2 8 16 (⟨⟨16,1,1,0,0,0,1,0⟩,⟨8,0,0,9,0,0,1,0,0,1,0,1,0,0⟩⟩) [] := by
  decide +kernel

private theorem return_2_11 :
    Certificate 2 8 16 (⟨⟨16,1,1,0,0,0,1,0⟩,⟨8,0,0,9,0,1,1,0,0,0,0,0,1,0⟩⟩) [] := by
  decide +kernel

private theorem return_2_12 :
    Certificate 2 8 16 (⟨⟨18,1,1,0,0,0,1,1⟩,⟨17,1,1,9,0,0,1,0,0,1,0,1,0,0⟩⟩) [] := by
  decide +kernel

private theorem return_2_13 :
    Certificate 2 8 16 (⟨⟨18,1,1,0,0,0,1,1⟩,⟨17,1,1,9,0,1,1,0,0,0,0,0,1,0⟩⟩) [] := by
  decide +kernel

private theorem return_2_14 :
    Certificate 2 8 16 (⟨⟨3,0,0,0,0,1,1,1⟩,⟨8,0,0,9,0,0,1,0,0,1,0,1,0,0⟩⟩) [] := by
  decide +kernel

private theorem return_2_15 :
    Certificate 2 8 16 (⟨⟨3,0,0,0,0,1,1,1⟩,⟨8,0,0,9,0,1,1,0,0,0,0,0,1,0⟩⟩) [] := by
  decide +kernel

private theorem return_2_16 :
    Certificate 2 8 16 (⟨⟨6,0,0,0,0,0,1,0⟩,⟨17,1,1,9,0,0,1,0,0,1,0,1,0,0⟩⟩) [] := by
  decide +kernel

private theorem return_2_17 :
    Certificate 2 8 16 (⟨⟨6,0,0,0,0,0,1,0⟩,⟨17,1,1,9,0,1,1,0,0,0,0,0,1,0⟩⟩) [] := by
  decide +kernel

private theorem return_2_18 :
    Certificate 2 8 16 (⟨⟨12,1,1,0,0,1,1,1⟩,⟨8,0,0,9,0,0,1,0,0,1,0,1,0,0⟩⟩) [] := by
  decide +kernel

private theorem return_2_19 :
    Certificate 2 8 16 (⟨⟨12,1,1,0,0,1,1,1⟩,⟨8,0,0,9,0,1,1,0,0,0,0,0,1,0⟩⟩) [] := by
  decide +kernel

private theorem return_2_20 :
    Certificate 2 8 16 (⟨⟨15,1,1,0,0,0,1,0⟩,⟨17,1,1,9,0,0,1,0,0,1,0,1,0,0⟩⟩) [] := by
  decide +kernel

private theorem return_2_21 :
    Certificate 2 8 16 (⟨⟨15,1,1,0,0,0,1,0⟩,⟨17,1,1,9,0,1,1,0,0,0,0,0,1,0⟩⟩) [] := by
  decide +kernel

private theorem level_step_2 (n : Nat) (hn : n < 8) (s : Frame)
    (hs : s ∈ level 2 n) : Certificate 2 (n+1) 9 s (level 2 (n+1)) := by
  have cases_n : n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 := by omega
  rcases cases_n with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [level,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact row_2_0_0
  · simp only [level,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact row_2_1_0
  · simp only [level,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact row_2_2_0
    · exact row_2_2_1
    · exact row_2_2_2
    · exact row_2_2_3
  · simp only [level,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
    · exact row_2_3_0
    · exact row_2_3_1
    · exact row_2_3_2
    · exact row_2_3_3
    · exact row_2_3_4
    · exact row_2_3_5
  · simp only [level,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
    · exact row_2_4_0
    · exact row_2_4_1
    · exact row_2_4_2
    · exact row_2_4_3
    · exact row_2_4_4
    · exact row_2_4_5
  · simp only [level,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact row_2_5_0
    · exact row_2_5_1
    · exact row_2_5_2
    · exact row_2_5_3
    · exact row_2_5_4
    · exact row_2_5_5
    · exact row_2_5_6
    · exact row_2_5_7
    · exact row_2_5_8
    · exact row_2_5_9
    · exact row_2_5_10
    · exact row_2_5_11
    · exact row_2_5_12
    · exact row_2_5_13
    · exact row_2_5_14
    · exact row_2_5_15
    · exact row_2_5_16
    · exact row_2_5_17
    · exact row_2_5_18
    · exact row_2_5_19
    · exact row_2_5_20
    · exact row_2_5_21
    · exact row_2_5_22
    · exact row_2_5_23
    · exact row_2_5_24
    · exact row_2_5_25
  · simp only [level,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact row_2_6_0
    · exact row_2_6_1
    · exact row_2_6_2
    · exact row_2_6_3
    · exact row_2_6_4
    · exact row_2_6_5
    · exact row_2_6_6
    · exact row_2_6_7
    · exact row_2_6_8
    · exact row_2_6_9
    · exact row_2_6_10
    · exact row_2_6_11
    · exact row_2_6_12
    · exact row_2_6_13
    · exact row_2_6_14
    · exact row_2_6_15
    · exact row_2_6_16
    · exact row_2_6_17
    · exact row_2_6_18
    · exact row_2_6_19
    · exact row_2_6_20
    · exact row_2_6_21
    · exact row_2_6_22
    · exact row_2_6_23
    · exact row_2_6_24
    · exact row_2_6_25
    · exact row_2_6_26
    · exact row_2_6_27
    · exact row_2_6_28
    · exact row_2_6_29
    · exact row_2_6_30
    · exact row_2_6_31
    · exact row_2_6_32
    · exact row_2_6_33
    · exact row_2_6_34
  · simp only [level,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact row_2_7_0
    · exact row_2_7_1
    · exact row_2_7_2
    · exact row_2_7_3
    · exact row_2_7_4
    · exact row_2_7_5
    · exact row_2_7_6
    · exact row_2_7_7
    · exact row_2_7_8
    · exact row_2_7_9
    · exact row_2_7_10
    · exact row_2_7_11
    · exact row_2_7_12
    · exact row_2_7_13
    · exact row_2_7_14
    · exact row_2_7_15
    · exact row_2_7_16
    · exact row_2_7_17
    · exact row_2_7_18
    · exact row_2_7_19
    · exact row_2_7_20
    · exact row_2_7_21

private theorem return_step_2 (s : Frame) (hs : s ∈ level 2 7) :
    Certificate 2 8 16 s [] := by
  simp only [level,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact return_2_0
  · exact return_2_1
  · exact return_2_2
  · exact return_2_3
  · exact return_2_4
  · exact return_2_5
  · exact return_2_6
  · exact return_2_7
  · exact return_2_8
  · exact return_2_9
  · exact return_2_10
  · exact return_2_11
  · exact return_2_12
  · exact return_2_13
  · exact return_2_14
  · exact return_2_15
  · exact return_2_16
  · exact return_2_17
  · exact return_2_18
  · exact return_2_19
  · exact return_2_20
  · exact return_2_21

private theorem no_step_2 (f : Nat → Frame)
    (h0 : f 0 = initial 2)
    (hnext : ∀ n, n < 7 → Next 2 (n+1) 9 (f n) (f (n+1)))
    (htail : Next 2 8 9 (f 7) (f 8) ∨
      Next 2 8 16 (f 7) (f 8)) : False := by
  have hmem : ∀ n, n ≤ 7 → f n ∈ level 2 n := by
    intro n
    induction n with
    | zero =>
        intro _hn
        rw [h0]
        decide +kernel
    | succ n ih =>
        intro hn
        exact certificate_next 2 (n+1) 9 (f n) (f (n+1)) _
          (level_step_2 n (by omega) (f n) (ih (by omega)))
          (hnext n (by omega))
  rcases htail with h9 | h16
  · have hbad := certificate_next 2 8 9 (f 7) (f 8) _
      (level_step_2 7 (by decide) (f 7) (hmem 7 (by decide))) h9
    simp only [level,List.not_mem_nil] at hbad
  · have hbad := certificate_next 2 8 16 (f 7) (f 8) _
      (return_step_2 (f 7) (hmem 7 (by decide))) h16
    exact List.not_mem_nil hbad


/-- The three older rows are coupled to the same w in the six-row
clock. All growth values belong to these exact additions. -/
structure UpperRows (j L : Nat) (w z y x : Nat → Nat) : Prop where
  tag : j≤2
  ax : Admissible (L-2-eighthGrowth j-ninthGrowth j) x
  ay : Admissible (L-2-eighthGrowth j) y
  az : Admissible (L-2) z
  aw : Admissible (L-2) w
  cx : carry x (L-2-eighthGrowth j-ninthGrowth j) = ninthGrowth j
  cy : carry y (L-2-eighthGrowth j) = eighthGrowth j
  cz : carry z (L-2) = 0
  px : NinthPrefix j x
  py : EighthPrefix j y
  pz : SeventhPorts z (L-2)
  second : z 1 = seventhSecond j
  xy : ∀ i, i < L-2-eighthGrowth j →
    nextColumns x (L-2-eighthGrowth j-ninthGrowth j) i = y i
  yz : ∀ i, i < L-2 →
    nextColumns y (L-2-eighthGrowth j) i = z i
  zw : ∀ i, i < L-2 → nextColumns z (L-2) i = w i

/-- A compositional physical interface. The same oldest x supplies
the exact input of step; no existential input is substituted. -/
structure NineRows (j L : Nat) (p v1 v2 v3 v4 u w z y x : Nat → Nat) : Prop where
  base : Base.SixRows L p v1 v2 v3 v4 u w
  upper : UpperRows j L w z y x

def physicalUpper (j L i : Nat) (z y x : Nat → Nat) : UpperFrame :=
  ⟨if ninthGrowth j=1 then x (i-1) else 0,
    carry x i,carry x (L-2-eighthGrowth j-ninthGrowth j+ninthGrowth j-i),
    if eighthGrowth j=1 then y (i-1) else 0,
    carry y i,carry y (L-2-eighthGrowth j+eighthGrowth j-i),
    carry z i,carry z (L-2-i)⟩

def physicalFrame (j L i : Nat) (v1 v2 v3 v4 u w z y x : Nat → Nat) : Frame :=
  ⟨physicalUpper j L i z y x,
    Actual196AZeroSixClockGapBound.physicalFrame L i v1 v2 v3 v4 u w⟩

private theorem growth_information (j : Nat) (hj : j≤2) :
    eighthGrowth j ≤ 1 ∧ ninthGrowth j ≤ 1 ∧
      eighthGrowth j+ninthGrowth j≤1 := by
  have cases_j : j=0 ∨ j=1 ∨ j=2 := by omega
  rcases cases_j with rfl | rfl | rfl <;> decide +kernel

private theorem mixed_emission (q : Nat → Nat) (N g i : Nat)
    (ha : Admissible N q) (hg : g ≤ 1) (hc : carry q N=g)
    (hi0 : 0<i) (hi : i<N) :
    nextColumns q N i = (q i+carry q i)%10 +
      ((if g=1 then q (i-1) else q i)+carry q (N+g-1-i))%10 := by
  have cases_g : g=0 ∨ g=1 := by omega
  rcases cases_g with rfl | rfl
  · simpa only [show (0:Nat) ≠ 1 by decide,if_false,Nat.add_zero] using
      folded_emission_no_overflow q N i hi ha.2.2.2.1 hc
  · have h := Base.overflow_adjacent_digits q N i ha hc hi0 hi
    simpa only [if_true,show N+1-1-i=N-i by omega] using h

private theorem mixed_reverse (q : Nat → Nat) (N g i : Nat)
    (ha : Admissible N q) (hg : g ≤ 1) (hi0 : 0<i) (hi : i<N) :
    carry q (N+g-i) =
      ((if g=1 then q (i-1) else q i)+carry q (N+g-1-i))/10 := by
  have cases_g : g=0 ∨ g=1 := by omega
  rcases cases_g with rfl | rfl
  · simpa only [show (0:Nat) ≠ 1 by decide,if_false,Nat.add_zero] using
      (folded_carry_transition q N i hi ha.2.2.2.1).2
  · have h := Base.preceding_reverse q N i ha hi0 hi
    simpa only [if_true,show N+1-i=N-i+1 by omega,
      show N+1-1-i=N-i by omega] using h

private theorem mixed_choice (q : Nat → Nat) (N g i : Nat)
    (ha : Admissible N q) (hg : g ≤ 1) (hi : i<N) :
    g=0 ∨ carry q (N+g-1-i)=q i/10 ∨
      carry q (N+g-1-i)=(q i+1)/10 := by
  by_cases hz : g=0
  · exact Or.inl hz
  · have hone : g=1 := by omega
    right
    simpa only [hone,show N+1-1-i=N-i by omega] using
      Base.reverse_choice q N i ha hi

private theorem physical_prefix (j L i : Nat) (w z y x : Nat → Nat)
    (h : UpperRows j L w z y x) :
    PrefixGuard j i (x i) (y i) (z i) := by
  have cases_j : j=0 ∨ j=1 ∨ j=2 := by have := h.tag; omega
  rcases cases_j with hj | hj | hj
  · subst j
    have px := h.px
    have py := h.py
    have pz := h.pz
    have ps := h.second
    change x 0=1 ∧ x 1=2 ∧ x 2=8 at px
    change y 0=2 ∧ y 1=4 ∧ y 2=17 at py
    change z 1=9 at ps
    by_cases hi1 : i=1
    · subst i
      exact ⟨px.2.1,py.2.1,ps⟩
    · by_cases hi2 : i=2
      · subst i
        exact ⟨px.2.2,py.2.2,pz.2.1⟩
      · simp only [PrefixGuard,hi1,hi2,if_false]
  · subst j
    have px := h.px
    have py := h.py
    have pz := h.pz
    have ps := h.second
    change x 0=6 ∧ x 1=12 ∧ x 2=14 at px
    change y 0=13 ∧ y 1=5 ∧ y 2=9 at py
    change z 1=9 at ps
    by_cases hi1 : i=1
    · subst i
      exact ⟨px.2.1,py.2.1,ps⟩
    · by_cases hi2 : i=2
      · subst i
        exact ⟨px.2.2,py.2.2,pz.2.1⟩
      · simp only [PrefixGuard,hi1,hi2,if_false]
  · subst j
    have px := h.px
    have py := h.py
    have pz := h.pz
    have ps := h.second
    change x 0=11 ∧ x 1=5 ∧ (x 2=2 ∨ x 2=11) at px
    change y 0=2 ∧ y 1=7 ∧ y 2=7 at py
    change z 1=14 at ps
    by_cases hi1 : i=1
    · subst i
      exact ⟨px.2.1,py.2.1,ps⟩
    · by_cases hi2 : i=2
      · subst i
        exact ⟨px.2.2,py.2.2,pz.2.1⟩
      · simp only [PrefixGuard,hi1,hi2,if_false]

private theorem physical_upper_step (j L i : Nat) (w z y x : Nat → Nat)
    (h : UpperRows j L w z y x)
    (hi0 : 0<i) (hi : i<L-2-eighthGrowth j-ninthGrowth j) :
    upperStep j i (physicalUpper j L i z y x)
      (x i) (carry x (L-2-eighthGrowth j-ninthGrowth j+ninthGrowth j-1-i))
      (carry y (L-2-eighthGrowth j+eighthGrowth j-1-i))
      (carry z (L-2-1-i)) =
      some (w i,physicalUpper j L (i+1) z y x) := by
  let X := L-2-eighthGrowth j-ninthGrowth j
  let Y := L-2-eighthGrowth j
  let Z := L-2
  have gg := growth_information j h.tag
  have hxle : X ≤ Y := Nat.sub_le _ _
  have hyle : Y ≤ Z := Nat.sub_le _ _
  change i<X at hi
  have ex := mixed_emission x X (ninthGrowth j) i h.ax gg.2.1 h.cx hi0 hi
  rw [h.xy i (by omega)] at ex
  have ey := mixed_emission y Y (eighthGrowth j) i h.ay gg.1 h.cy hi0 (by omega)
  rw [h.yz i (by omega)] at ey
  have ez := folded_emission_no_overflow z Z i (by omega) h.az.2.2.2.1 h.cz
  rw [h.zw i (by omega)] at ez
  have bx := mixed_reverse x X (ninthGrowth j) i h.ax gg.2.1 hi0 hi
  have by_ := mixed_reverse y Y (eighthGrowth j) i h.ay gg.1 hi0 (by omega)
  have bz := (folded_carry_transition z Z i (by omega) h.az.2.2.2.1).2
  have qx := mixed_choice x X (ninthGrowth j) i h.ax gg.2.1 hi
  have qy := mixed_choice y Y (eighthGrowth j) i h.ay gg.1 (by omega)
  have hg :
      carry x (X+ninthGrowth j-i) =
        ((if ninthGrowth j=1 then x (i-1) else x i)+
          carry x (X+ninthGrowth j-1-i))/10 ∧
      (ninthGrowth j=0 ∨ carry x (X+ninthGrowth j-1-i)=x i/10 ∨
        carry x (X+ninthGrowth j-1-i)=(x i+1)/10) ∧
      carry y (Y+eighthGrowth j-i) =
        ((if eighthGrowth j=1 then y (i-1) else y i)+
          carry y (Y+eighthGrowth j-1-i))/10 ∧
      (eighthGrowth j=0 ∨ carry y (Y+eighthGrowth j-1-i)=y i/10 ∨
        carry y (Y+eighthGrowth j-1-i)=(y i+1)/10) ∧
      carry z (Z-i)=(z i+carry z (Z-1-i))/10 ∧
      y i≤18 ∧ z i≤18 ∧ w i≤18 ∧ PrefixGuard j i (x i) (y i) (z i) :=
    ⟨bx,qx,by_,qy,bz,h.ay.2.2.1 i (by omega),h.az.2.2.1 i (by omega),
      h.aw.2.2.1 i (by omega),physical_prefix j L i w z y x h⟩
  change upperStep j i
      ⟨if ninthGrowth j=1 then x (i-1) else 0,carry x i,carry x (X+ninthGrowth j-i),
       if eighthGrowth j=1 then y (i-1) else 0,carry y i,carry y (Y+eighthGrowth j-i),
       carry z i,carry z (Z-i)⟩
      (x i) (carry x (X+ninthGrowth j-1-i))
      (carry y (Y+eighthGrowth j-1-i)) (carry z (Z-1-i)) =
    some (w i,⟨if ninthGrowth j=1 then x ((i+1)-1) else 0,
      carry x (i+1),carry x (X+ninthGrowth j-(i+1)),
      if eighthGrowth j=1 then y ((i+1)-1) else 0,
      carry y (i+1),carry y (Y+eighthGrowth j-(i+1)),
      carry z (i+1),carry z (Z-(i+1))⟩)
  rw [show i+1-1=i by omega,
    show X+ninthGrowth j-(i+1)=X+ninthGrowth j-1-i by omega,
    show Y+eighthGrowth j-(i+1)=Y+eighthGrowth j-1-i by omega,
    show Z-(i+1)=Z-1-i by omega]
  have hnext (q : Nat → Nat) :
      carry q (i+1) = (q i + carry q i) / 10 := rfl
  by_cases hx : ninthGrowth j=1 <;> by_cases hy : eighthGrowth j=1
  all_goals
    simp only [upperStep,hx,hy,if_true,if_false] at ex ey hg ⊢
    rw [←ex,←ey,←ez]
    rw [if_pos hg]
    simp only [hx,hy,if_true,if_false,hnext]

/-- Exact-input physical step for further earlier-row composition.
Every argument is the actual carry of the named same-row witness. -/
theorem physical_step_eq (j wanted L i : Nat)
    (p v1 v2 v3 v4 u w z y x : Nat → Nat)
    (h : NineRows j L p v1 v2 v3 v4 u w z y x)
    (hi0 : 0<i) (hi : i<L-2-eighthGrowth j-ninthGrowth j)
    (hemitted : p i=wanted) :
    step j i wanted (physicalFrame j L i v1 v2 v3 v4 u w z y x)
      (x i) (carry x (L-2-eighthGrowth j-ninthGrowth j+ninthGrowth j-1-i))
      (carry y (L-2-eighthGrowth j+eighthGrowth j-1-i))
      (carry z (L-2-1-i)) (carry w (L-2-i)) (carry u (L-1-i))
      (carry v4 (L-1-i)) (carry v3 (L-1-i))
      (carry v2 (L-1-i)) (carry v1 (L-1-i)) =
    some (physicalFrame j L (i+1) v1 v2 v3 v4 u w z y x) := by
  have hxle : L-2-eighthGrowth j-ninthGrowth j ≤ L-2-eighthGrowth j :=
    Nat.sub_le _ _
  have hyle : L-2-eighthGrowth j ≤ L-2 := Nat.sub_le _ _
  have ht := physical_upper_step j L i w z y x h.upper hi0 hi
  have hs := Base.actual_step wanted L i p v1 v2 v3 v4 u w h.base
    hi0 (by omega) hemitted
  dsimp only [step,physicalFrame]
  rw [ht]
  dsimp only
  rw [hs]

private theorem physical_step (j wanted L i : Nat)
    (p v1 v2 v3 v4 u w z y x : Nat → Nat)
    (hb : Base.SixRows L p v1 v2 v3 v4 u w)
    (hu : UpperRows j L w z y x)
    (hi0 : 0<i) (hi : i<L-2-eighthGrowth j-ninthGrowth j)
    (hemitted : p i=wanted) :
    Next j i wanted (physicalFrame j L i v1 v2 v3 v4 u w z y x)
      (physicalFrame j L (i+1) v1 v2 v3 v4 u w z y x) := by
  let X := L-2-eighthGrowth j-ninthGrowth j
  let Y := L-2-eighthGrowth j
  let Z := L-2
  have gg := growth_information j hu.tag
  have hxle : X ≤ Y := Nat.sub_le _ _
  have hyle : Y ≤ Z := Nat.sub_le _ _
  change i<X at hi
  have bx := carry_bounded x X hu.ax.2.2.1 (X+ninthGrowth j-1-i) (by omega)
  have by_ := carry_bounded y Y hu.ay.2.2.1 (Y+eighthGrowth j-1-i) (by omega)
  have bz := carry_bounded z Z hu.az.2.2.1 (Z-1-i) (by omega)
  have bw := carry_bounded w Z hb.aw.2.2.1 (Z-i) (by omega)
  have bu := carry_bounded u (L-1) hb.au.2.2.1 (L-1-i) (by omega)
  have b4 := carry_bounded v4 L hb.a4.2.2.1 (L-1-i) (by omega)
  have b3 := carry_bounded v3 L hb.a3.2.2.1 (L-1-i) (by omega)
  have b2 := carry_bounded v2 L hb.a2.2.2.1 (L-1-i) (by omega)
  have b1 := carry_bounded v1 L hb.a1.2.2.1 (L-1-i) (by omega)
  have xv := hu.ax.2.2.1 i hi
  refine ⟨⟨x i,by omega⟩,⟨carry x (X+ninthGrowth j-1-i),by omega⟩,
    ⟨carry y (Y+eighthGrowth j-1-i),by omega⟩,⟨carry z (Z-1-i),by omega⟩,
    ⟨carry w (Z-i),by omega⟩,⟨carry u (L-1-i),by omega⟩,
    ⟨carry v4 (L-1-i),by omega⟩,⟨carry v3 (L-1-i),by omega⟩,
    ⟨carry v2 (L-1-i),by omega⟩,⟨carry v1 (L-1-i),by omega⟩,?_⟩
  exact physical_step_eq j wanted L i p v1 v2 v3 v4 u w z y x
    ⟨hb,hu⟩ hi0 hi hemitted


private theorem small_head_ports (q : Nat → Nat) (N a b : Nat)
    (ha : Admissible N q) (hc : carry q N=0)
    (hsmall : a≤8) (hq : q 0=a) (he : nextColumns q N 0=b) :
    carry q 1=0 ∧ 2*a+carry q (N-1)=b := by
  have hlow : carry q 1=0 := by
    change (q 0+0)/10=0
    rw [hq]
    omega
  have hzero : carry q 0=0 := rfl
  have hr := next_column_no_overflow q N 0 ha.1 ha.2.2.2.1 hc
  simp only [Nat.zero_add,Nat.sub_zero,Nat.add_zero,hq,he,hc,hlow,hzero] at hr
  exact ⟨hlow,by omega⟩

private theorem physical_upper_initial (j L : Nat) (w z y x : Nat → Nat)
    (hL : 8≤L) (h : UpperRows j L w z y x) :
    physicalUpper j L 1 z y x =
      if j=0 then (⟨0,0,0,0,0,0,0,1⟩ : UpperFrame)
      else if j=1 then (⟨0,0,1,13,1,1,0,1⟩ : UpperFrame)
      else (⟨11,1,1,0,0,0,0,1⟩ : UpperFrame) := by
  have zl : carry z 1=0 := h.pz.2.2.1
  have zh : carry z (L-2-1)=1 := h.pz.2.2.2.2.1
  have cases_j : j=0 ∨ j=1 ∨ j=2 := by have := h.tag; omega
  rcases cases_j with hj | hj | hj
  · subst j
    have hX : L-2-eighthGrowth 0-ninthGrowth 0=L-2 := by
      change L-2-0-0=L-2
      omega
    have hY : L-2-eighthGrowth 0=L-2 := by
      change L-2-0=L-2
      omega
    have ax : Admissible (L-2) x := by simpa only [hX] using h.ax
    have ay : Admissible (L-2) y := by simpa only [hY] using h.ay
    have cx : carry x (L-2)=0 := by simpa only [hX] using h.cx
    have cy : carry y (L-2)=0 := by simpa only [hY] using h.cy
    have x0 : x 0=1 := h.px.1
    have y0 : y 0=2 := h.py.1
    have z0 : z 0=4 := h.pz.1
    have xout : nextColumns x (L-2) 0=2 := by
      have hh := h.xy 0 (by have := growth_information 0 h.tag; omega)
      simpa only [hX,y0] using hh
    have yout : nextColumns y (L-2) 0=4 := by
      have hh := h.yz 0 (by omega)
      simpa only [hY,z0] using hh
    have xp := small_head_ports x (L-2) 1 2 ax cx (by decide) x0 xout
    have yp := small_head_ports y (L-2) 2 4 ay cy (by decide) y0 yout
    have xh : carry x (L-2-1)=0 := by omega
    have yh : carry y (L-2-1)=0 := by omega
    simp only [physicalUpper,hX,hY,
      show ninthGrowth 0=0 by decide,show eighthGrowth 0=0 by decide,
      show (0:Nat) ≠ 1 by decide,if_false,if_true,Nat.add_zero,
      Nat.reduceSub,xp.1,xh,yp.1,yh,zl,zh]
    simp only [Nat.sub_zero,xh,yh]
  · subst j
    have hX : L-2-eighthGrowth 1-ninthGrowth 1=L-3 := by
      change L-2-1-0=L-3
      omega
    have hY : L-2-eighthGrowth 1=L-3 := by
      change L-2-1=L-3
      omega
    have ax : Admissible (L-3) x := by simpa only [hX] using h.ax
    have cx : carry x (L-3)=0 := by simpa only [hX] using h.cx
    have cy : carry y (L-3)=1 := by simpa only [hY] using h.cy
    have x0 : x 0=6 := h.px.1
    have y0 : y 0=13 := h.py.1
    have xout : nextColumns x (L-3) 0=13 := by
      have hh := h.xy 0 (by have := growth_information 1 h.tag; omega)
      simpa only [hX,y0] using hh
    have xp := small_head_ports x (L-3) 6 13 ax cx (by decide) x0 xout
    have xh : carry x (L-3-1)=1 := by omega
    have yl : carry y 1=1 := by
      change (y 0+0)/10=1
      rw [y0]
    simp only [physicalUpper,hX,hY,
      show ninthGrowth 1=0 by decide,show eighthGrowth 1=1 by decide,
      show (0:Nat) ≠ 1 by decide,show (1:Nat) ≠ 0 by decide,
      if_false,if_true,Nat.add_zero,Nat.reduceSub,Nat.add_sub_cancel,xp.1,xh,y0,yl,cy,zl,zh]
    simp only [Nat.sub_zero,show L-2-1=L-3 by omega,xh,cy]
  · subst j
    have hX : L-2-eighthGrowth 2-ninthGrowth 2=L-3 := by
      change L-2-0-1=L-3
      omega
    have hY : L-2-eighthGrowth 2=L-2 := by
      change L-2-0=L-2
      omega
    have ay : Admissible (L-2) y := by simpa only [hY] using h.ay
    have cx : carry x (L-3)=1 := by simpa only [hX] using h.cx
    have cy : carry y (L-2)=0 := by simpa only [hY] using h.cy
    have x0 : x 0=11 := h.px.1
    have y0 : y 0=2 := h.py.1
    have z0 : z 0=4 := h.pz.1
    have yout : nextColumns y (L-2) 0=4 := by
      have hh := h.yz 0 (by omega)
      simpa only [hY,z0] using hh
    have yp := small_head_ports y (L-2) 2 4 ay cy (by decide) y0 yout
    have yh : carry y (L-2-1)=0 := by omega
    have xl : carry x 1=1 := by
      change (x 0+0)/10=1
      rw [x0]
    simp only [physicalUpper,hX,hY,
      show ninthGrowth 2=1 by decide,show eighthGrowth 2=0 by decide,
      show (0:Nat) ≠ 1 by decide,show (2:Nat) ≠ 0 by decide,
      show (2:Nat) ≠ 1 by decide,
      if_false,if_true,Nat.add_zero,Nat.reduceSub,Nat.add_sub_cancel,
      x0,xl,cx,yp.1,yh,zl,zh]
    simp only [Nat.sub_zero,yh]
    rw [show L-2-1=L-3 by omega,cx]

/-- Initial frame of the same nine physical rows, for every allowed tag. -/
theorem physical_initial (j L : Nat)
    (p v1 v2 v3 v4 u w z y x : Nat → Nat)
    (h : NineRows j L p v1 v2 v3 v4 u w z y x) :
    physicalFrame j L 1 v1 v2 v3 v4 u w z y x = initial j := by
  have hp := physical_upper_initial j L w z y x h.base.width h.upper
  have hb0 := Base.physical_initial L p v1 v2 v3 v4 u w h.base
  have cases_j : j=0 ∨ j=1 ∨ j=2 := by have := h.upper.tag; omega
  rcases cases_j with hj | hj | hj
  · subst j
    simpa only [physicalFrame,initial,if_true,hb0] using
      congrArg (fun a : UpperFrame =>
        (⟨a,Actual196AZeroSixClockGapBound.initial⟩ : Frame)) hp
  · subst j
    simpa only [physicalFrame,initial,show (1:Nat) ≠ 0 by decide,
      if_false,if_true,hb0] using
      congrArg (fun a : UpperFrame =>
        (⟨a,Actual196AZeroSixClockGapBound.initial⟩ : Frame)) hp
  · subst j
    simpa only [physicalFrame,initial,show (2:Nat) ≠ 0 by decide,
      show (2:Nat) ≠ 1 by decide,if_false,hb0] using
      congrArg (fun a : UpperFrame =>
        (⟨a,Actual196AZeroSixClockGapBound.initial⟩ : Frame)) hp

/-- Tag1 cannot supply three initial nines followed by either9 or16.
The assertion uses all nine actual row identities in hb and hu. -/
theorem middle_growth_no_fourth (L : Nat)
    (p v1 v2 v3 v4 u w z y x : Nat → Nat)
    (hb : Base.SixRows L p v1 v2 v3 v4 u w)
    (hu : UpperRows 1 L w z y x)
    (hnines : ∀ i, 1≤i → i≤3 → p i=9)
    (htail : p 4=9 ∨ p 4=16) : False := by
  have gg := growth_information 1 hu.tag
  have hL := hb.width
  apply no_step_1 (fun n => physicalFrame 1 L (n+1) v1 v2 v3 v4 u w z y x)
  · exact physical_initial 1 L p v1 v2 v3 v4 u w z y x ⟨hb,hu⟩
  · intro n hn
    exact physical_step 1 9 L (n+1) p v1 v2 v3 v4 u w z y x hb hu
      (by omega) (by omega) (hnines (n+1) (by omega) (by omega))
  · rcases htail with h9 | h16
    · exact Or.inl (physical_step 1 9 L 4 p v1 v2 v3 v4 u w z y x hb hu
        (by decide) (by omega) h9)
    · exact Or.inr (physical_step 1 16 L 4 p v1 v2 v3 v4 u w z y x hb hu
        (by decide) (by omega) h16)

/-- Tag2 cannot supply seven initial nines followed by either9 or16.
No restriction on unobserved centre digits is substituted for the
same canonical predecessors. -/
theorem oldest_growth_no_eighth (L : Nat)
    (p v1 v2 v3 v4 u w z y x : Nat → Nat)
    (hL : 12≤L)
    (hb : Base.SixRows L p v1 v2 v3 v4 u w)
    (hu : UpperRows 2 L w z y x)
    (hnines : ∀ i, 1≤i → i≤7 → p i=9)
    (htail : p 8=9 ∨ p 8=16) : False := by
  have gg := growth_information 2 hu.tag
  apply no_step_2 (fun n => physicalFrame 2 L (n+1) v1 v2 v3 v4 u w z y x)
  · exact physical_initial 2 L p v1 v2 v3 v4 u w z y x ⟨hb,hu⟩
  · intro n hn
    exact physical_step 2 9 L (n+1) p v1 v2 v3 v4 u w z y x hb hu
      (by omega) (by omega) (hnines (n+1) (by omega) (by omega))
  · rcases htail with h9 | h16
    · exact Or.inl (physical_step 2 9 L 8 p v1 v2 v3 v4 u w z y x hb hu
        (by decide) (by omega) h9)
    · exact Or.inr (physical_step 2 16 L 8 p v1 v2 v3 v4 u w z y x hb hu
        (by decide) (by omega) h16)


def SixWitness (t L : Nat) (d e1 e2 e3 e4 e5 e6 : Nat → Nat) : Prop :=
    Canonical (orbit 196 (t - 1)) e1 L ∧
    Canonical (orbit 196 (t - 2)) e2 L ∧
    Canonical (orbit 196 (t - 3)) e3 L ∧
    Canonical (orbit 196 (t - 4)) e4 L ∧
    Canonical (orbit 196 (t - 5)) e5 (L - 1) ∧
    Canonical (orbit 196 (t - 6)) e6 (L - 2) ∧
    DecimalDigits.carry (columnSum e1 L) L = 0 ∧
    DecimalDigits.carry (columnSum e2 L) L = 0 ∧
    DecimalDigits.carry (columnSum e3 L) L = 0 ∧
    DecimalDigits.carry (columnSum e4 L) L = 0 ∧
    DecimalDigits.carry (columnSum e5 (L - 1)) (L - 1) = 1 ∧
    DecimalDigits.carry (columnSum e6 (L - 2)) (L - 2) = 1 ∧
    StagePrefix 1 (columnSum e1 L) ∧
    StagePrefix 2 (columnSum e2 L) ∧
    StagePrefix 3 (columnSum e3 L) ∧
    StagePrefix 4 (columnSum e4 L) ∧
    StagePrefix 5 (columnSum e5 (L - 1)) ∧
    StagePrefix 6 (columnSum e6 (L - 2)) ∧
    (∀ i, i < L → nextColumns (columnSum e1 L) L i = columnSum d L i) ∧
    (∀ i, i < L → nextColumns (columnSum e2 L) L i = columnSum e1 L i) ∧
    (∀ i, i < L → nextColumns (columnSum e3 L) L i = columnSum e2 L i) ∧
    (∀ i, i < L → nextColumns (columnSum e4 L) L i = columnSum e3 L i) ∧
    (∀ i, i < L →
      nextColumns (columnSum e5 (L - 1)) (L - 1) i = columnSum e4 L i) ∧
    (∀ i, i < L - 1 →
      nextColumns (columnSum e6 (L - 2)) (L - 2) i = columnSum e5 (L - 1) i)

def ThreeWitness (t L j : Nat) (d e1 e2 e3 : Nat → Nat) : Prop :=
  j ≤ 2 ∧
    Canonical (orbit 196 (t - 1)) e1 L ∧
    Canonical (orbit 196 (t - 2)) e2 (L - eighthGrowth j) ∧
    Canonical (orbit 196 (t - 3)) e3
      (L - eighthGrowth j - ninthGrowth j) ∧
    DecimalDigits.carry (columnSum e1 L) L = 0 ∧
    SeventhPorts (columnSum e1 L) L ∧
    columnSum e1 L 1 = seventhSecond j ∧
    DecimalDigits.carry (columnSum e2 (L - eighthGrowth j))
      (L - eighthGrowth j) = eighthGrowth j ∧
    EighthPrefix j (columnSum e2 (L - eighthGrowth j)) ∧
    DecimalDigits.carry
      (columnSum e3 (L - eighthGrowth j - ninthGrowth j))
      (L - eighthGrowth j - ninthGrowth j) = ninthGrowth j ∧
    NinthPrefix j (columnSum e3 (L - eighthGrowth j - ninthGrowth j)) ∧
    (∀ i, i < L → nextColumns (columnSum e1 L) L i = columnSum d L i) ∧
    (∀ i, i < L →
      nextColumns (columnSum e2 (L - eighthGrowth j))
        (L - eighthGrowth j) i = columnSum e1 L i) ∧
    (∀ i, i < L - eighthGrowth j →
      nextColumns (columnSum e3 (L - eighthGrowth j - ninthGrowth j))
        (L - eighthGrowth j - ninthGrowth j) i =
          columnSum e2 (L - eighthGrowth j) i)

/-- The oldest row of SixWitness is literally the input of
ThreeWitness. This conjunction does not introduce a second choice of
canonical digits for that intermediate row. -/
def JoinedNine (t L j : Nat) (d e1 e2 e3 e4 e5 e6 e7 e8 e9 : Nat → Nat) : Prop :=
  SixWitness t L d e1 e2 e3 e4 e5 e6 ∧
    ThreeWitness (t-6) (L-2) j e6 e7 e8 e9

/-- The canonical witnesses of JoinedNine give the public physical
row interface. Its oldest input is exactly columnSum e9 at the
tag-correlated width; all nine addition identities are retained. -/
theorem joined_rows (t L j : Nat)
    (d e1 e2 e3 e4 e5 e6 e7 e8 e9 : Nat → Nat)
    (hjoined : JoinedNine t L j d e1 e2 e3 e4 e5 e6 e7 e8 e9)
    (hL : 8≤L) (hhead : columnSum d L 0=16) :
    NineRows j L
      (columnSum d L) (columnSum e1 L) (columnSum e2 L)
      (columnSum e3 L) (columnSum e4 L)
      (columnSum e5 (L-1)) (columnSum e6 (L-2))
      (columnSum e7 (L-2)) (columnSum e8 (L-2-eighthGrowth j))
      (columnSum e9 (L-2-eighthGrowth j-ninthGrowth j)) := by
  obtain ⟨he1,he2,he3,he4,he5,he6,
    hc1,hc2,hc3,hc4,hc5,hc6,hp1,hp2,hp3,hp4,hp5,hp6,
    hs1,hs2,hs3,hs4,hs5,hs6⟩ := hjoined.1
  obtain ⟨hj,he7,he8,he9,hc7,hp7,hsecond,hc8,hp8,hc9,hp9,
    hs7,hs8,hs9⟩ := hjoined.2
  let p := columnSum d L
  let v1 := columnSum e1 L
  let v2 := columnSum e2 L
  let v3 := columnSum e3 L
  let v4 := columnSum e4 L
  let u := columnSum e5 (L-1)
  let w := columnSum e6 (L-2)
  let z := columnSum e7 (L-2)
  let y := columnSum e8 (L-2-eighthGrowth j)
  let x := columnSum e9 (L-2-eighthGrowth j-ninthGrowth j)
  have hb : Base.SixRows L p v1 v2 v3 v4 u w := {
    width := hL
    aw := canonical_admissible _ _ _ he6
    au := canonical_admissible _ _ _ he5
    a4 := canonical_admissible _ _ _ he4
    a3 := canonical_admissible _ _ _ he3
    a2 := canonical_admissible _ _ _ he2
    a1 := canonical_admissible _ _ _ he1
    cw := hc6
    cu := hc5
    c4 := hc4
    c3 := hc3
    c2 := hc2
    c1 := hc1
    hw := hp6.1
    hu := hp5.1
    h4 := hp4.1
    h3 := hp3.1
    h2 := hp2.1
    h1 := hp1.1
    hp := hhead
    wu := hs6
    u4 := hs5
    v43 := hs4
    v32 := hs3
    v21 := hs2
    v1p := hs1
  }
  have upper : UpperRows j L w z y x := {
    tag := hj
    ax := canonical_admissible _ _ _ he9
    ay := canonical_admissible _ _ _ he8
    az := canonical_admissible _ _ _ he7
    aw := hb.aw
    cx := hc9
    cy := hc8
    cz := hc7
    px := hp9
    py := hp8
    pz := hp7
    second := hsecond
    xy := hs9
    yz := hs8
    zw := hs7
  }
  exact ⟨hb,upper⟩

/-- Only tag0 remains for m>=5; for the smaller gaps tag2 remains
possible. Tag1 is incompatible with every positive A0 gap. The
conclusion is necessary, not a canonical existence claim. -/
theorem joined_tag_restriction (t L m j : Nat)
    (d e1 e2 e3 e4 e5 e6 e7 e8 e9 : Nat → Nat)
    (hjoined : JoinedNine t L j d e1 e2 e3 e4 e5 e6 e7 e8 e9)
    (hm : 1≤m) (hwide : 2*m+7≤L)
    (hhead : columnSum d L 0=16)
    (hnines : ∀ i, 1≤i → i<m+3 → columnSum d L i=9)
    (htail : columnSum d L (m+3)=16) :
    j=0 ∨ (j=2 ∧ m≤4) := by
  let p := columnSum d L
  let v1 := columnSum e1 L
  let v2 := columnSum e2 L
  let v3 := columnSum e3 L
  let v4 := columnSum e4 L
  let u := columnSum e5 (L-1)
  let w := columnSum e6 (L-2)
  let z := columnSum e7 (L-2)
  let y := columnSum e8 (L-2-eighthGrowth j)
  let x := columnSum e9 (L-2-eighthGrowth j-ninthGrowth j)
  have rows := joined_rows t L j d e1 e2 e3 e4 e5 e6 e7 e8 e9
    hjoined (by omega) hhead
  have hb : Base.SixRows L p v1 v2 v3 v4 u w := rows.base
  have hu : UpperRows j L w z y x := rows.upper
  have hj := hu.tag
  have jcases : j=0 ∨ j=1 ∨ j=2 := by omega
  rcases jcases with hz | hone | htwo
  · exact Or.inl hz
  · subst j
    have hlast : p 4=9 ∨ p 4=16 := by
      by_cases hm1 : m=1
      · right
        simpa only [hm1,Nat.reduceAdd] using htail
      · exact Or.inl (hnines 4 (by decide) (by omega))
    exact False.elim (middle_growth_no_fourth L p v1 v2 v3 v4 u w z y x
      hb hu
      (fun i hi hi3 => hnines i hi (by omega)) hlast)
  · right
    refine ⟨htwo,?_⟩
    subst j
    apply Classical.byContradiction
    intro hmnot
    have hm5 : 5≤m := by omega
    have hlast : p 8=9 ∨ p 8=16 := by
      by_cases hm_eq : m=5
      · right
        simpa only [hm_eq,Nat.reduceAdd] using htail
      · exact Or.inl (hnines 8 (by decide) (by omega))
    exact oldest_growth_no_eighth L p v1 v2 v3 v4 u w z y x
      (by omega) hb hu
      (fun i hi hi7 => hnines i hi (by omega)) hlast


/-- The same actual A0 history supplies all thirteen predecessor
links. The three oldest additions are all nongrowing when m is5 or6.
The case m<=4 still retains tag0 or tag2; neither is declared reachable
or excluded. No first-hit or temporal-return hypothesis is invented. -/
theorem actual_A0_tagged_earlier (t L m : Nat) (d : Nat → Nat)
    (ht : 113 ≤ t) (hm : 1 ≤ m) (hwide : 2 * m + 9 ≤ L)
    (hcan : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) (m + 5) = ZeroGapA.target m 0) :
    ∃ e f g h : Nat → Nat,
      Canonical (orbit 196 (t - 1)) e L ∧
      Canonical (orbit 196 (t - 2)) f (L - 1) ∧
      Canonical (orbit 196 (t - 3)) g (L - 1) ∧
      Canonical (orbit 196 (t - 4)) h (L - 2) ∧
      DecimalDigits.carry (columnSum e L) L = 0 ∧
      DecimalDigits.carry (columnSum f (L - 1)) (L - 1) = 1 ∧
      DecimalDigits.carry (columnSum g (L - 1)) (L - 1) = 0 ∧
      DecimalDigits.carry (columnSum h (L - 2)) (L - 2) = 1 ∧
      wordPrefix (columnSum e L) (m + 5) = ZeroGapA.source m 10 ∧
      wordPrefix (columnSum f (L - 1)) (m + 5) =
        Actual196AZeroNineRun.middleRow m 14 14 ∧
      columnSum h (L - 2) 0 = 16 ∧
      (∀ i, 1 ≤ i → i < m + 3 →
        columnSum h (L - 2) i = 9 ∧
        DecimalDigits.carry (columnSum h (L - 2)) (i + 1) = 1 ∧
        DecimalDigits.carry (columnSum h (L - 2)) (L - 2 - i) = 1 ∧
        DecimalDigits.carry (columnSum h (L - 2)) (L - 2 - 1 - i) = 1) ∧
      columnSum h (L - 2) (m + 3) = 16 ∧
      (∀ i, i < L → nextColumns (columnSum e L) L i = columnSum d L i) ∧
      (∀ i, i < L →
        nextColumns (columnSum f (L - 1)) (L - 1) i = columnSum e L i) ∧
      (∀ i, i < L - 1 →
        nextColumns (columnSum g (L - 1)) (L - 1) i = columnSum f (L - 1) i) ∧
      (∀ i, i < L - 1 →
        nextColumns (columnSum h (L - 2)) (L - 2) i = columnSum g (L - 1) i) ∧
      ∃ j : Nat, ∃ e1 e2 e3 e4 e5 e6 e7 e8 e9 : Nat → Nat,
        JoinedNine (t-4) (L-2) j h e1 e2 e3 e4 e5 e6 e7 e8 e9 ∧
        (j=0 ∨ (j=2 ∧ m≤4)) ∧ m≤6 := by
  obtain ⟨e,f,g,h,he,hf,hg,hh,hce,hcf,hcg,hch,
    hsource,hrow,hh0,hrun,hreturn,hse,hsf,hsg,hsh,hclock⟩ :=
    actual_A0_earlier_clock t L m d (by omega) hm hwide hcan hp
  obtain ⟨e1,e2,e3,e4,e5,e6,he1,he2,he3,he4,he5,he6,
    hc1,hc2,hc3,hc4,hc5,hc6,hp1,hp2,hp3,hp4,hp5,hp6,
    hs1,hs2,hs3,hs4,hs5,hs6⟩ := hclock
  have hprefix : wordPrefix (columnSum e6 (L-2-2)) 3=[9,9,11] := by
    rw [wordPrefix_eq_range_map]
    change [columnSum e6 (L-2-2) 0,columnSum e6 (L-2-2) 1,
      columnSum e6 (L-2-2) 2]=[9,9,11]
    rw [hp6.1,hp6.2.1,hp6.2.2]
    rfl
  have hthree := actual_three_before_nine_nine (t-4-6) (L-2-2) e6
    (by omega) (by omega) he6 hprefix
  obtain ⟨j,e7,e8,e9,hj,he7,he8,he9,hc7,hp7,hsecond,hc8,hp8,hc9,hp9,
    hs7,hs8,hs9⟩ := hthree
  have hjoined : JoinedNine (t-4) (L-2) j h e1 e2 e3 e4 e5 e6 e7 e8 e9 := by
    exact ⟨⟨he1,he2,he3,he4,he5,he6,hc1,hc2,hc3,hc4,hc5,hc6,
      hp1,hp2,hp3,hp4,hp5,hp6,hs1,hs2,hs3,hs4,hs5,hs6⟩,
      ⟨hj,he7,he8,he9,hc7,hp7,hsecond,hc8,hp8,hc9,hp9,hs7,hs8,hs9⟩⟩
  have htags := joined_tag_restriction (t-4) (L-2) m j
    h e1 e2 e3 e4 e5 e6 e7 e8 e9 hjoined hm (by omega) hh0
    (fun i hi him => (hrun i hi him).1) hreturn
  have hm6 := Actual196AZeroSixClockGapBound.actual_A0_gap_le_six
    t L m d (by omega) hm hwide hcan hp
  exact ⟨e,f,g,h,he,hf,hg,hh,hce,hcf,hcg,hch,hsource,hrow,hh0,hrun,hreturn,
    hse,hsf,hsg,hsh,j,e1,e2,e3,e4,e5,e6,e7,e8,e9,hjoined,htags,hm6⟩

#print axioms joined_tag_restriction
#print axioms actual_A0_tagged_earlier

end Actual196AZeroTaggedClock
