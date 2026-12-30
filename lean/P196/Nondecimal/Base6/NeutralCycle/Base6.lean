import P196.Nondecimal.PowerOfTwo.NeutralBandCalibration.Certificate

/-!
# Base 6: a twelve-step neutral-band cycle (Hughes's base-6 family in the Agent 120 format)

T. B. Hughes (2026, https://mathdiscoveries.org/results/lychrel-base-6-families) found base-6 families
x(m) = 133535 5^m M 0^m 003443 with T^12 x(m) = x(m+3).  Their pair words are neutral-band templates
`tmpl 6 B C g` (exterior of 4-6 coefficients, a wire of pair sum 5, a centre of 97-101 coefficients).
This file re-derives the cycle with the repository's mirror (`calculation/bands/neutral/neutral_band_search.py`) and checks it
with the repository's own checker `cycleOK`, so `lychrel_of_cycle` gives base-6 Lychrel numbers.
Exterior period 4 (overflow word 0101, carry stream 0101); the centre needs 12 steps = 6 periods of the stream.
No statement about base 10 or 196.  All coefficient lists are LSD-first.
-/

namespace Base6Hughes

open Agent120.Neutral

set_option maxRecDepth 100000

def ext0 : List Nat := [4, 7, 7, 8, 3]
def ctr0 : List Nat := [6, 2, 2, 5, 8, 6, 6, 6, 4, 3, 3, 4, 4, 1, 2, 3, 3, 4, 5, 9, 1, 5, 6, 7, 6, 6, 9, 10, 6, 4, 5, 7, 4, 10, 7, 8, 4, 6, 4, 9, 5, 2, 3, 1, 5, 7, 3, 3, 3, 3, 3, 3, 7, 5, 1, 3, 2, 5, 9, 4, 6, 4, 8, 7, 10, 4, 7, 5, 4, 6, 10, 9, 6, 6, 7, 6, 5, 1, 9, 5, 4, 3, 3, 2, 1, 4, 4, 3, 3, 4, 6, 6, 6, 8, 5, 2, 2, 6]
def ext1 : List Nat := [9, 3, 4, 5, 8]
def ctr1 : List Nat := [0, 5, 5, 5, 5, 2, 2, 1, 9, 6, 6, 8, 8, 2, 4, 6, 6, 9, 5, 6, 4, 5, 1, 4, 2, 2, 8, 10, 1, 10, 5, 2, 10, 9, 4, 5, 10, 0, 10, 6, 5, 5, 6, 3, 5, 2, 7, 6, 6, 6, 6, 7, 2, 5, 3, 6, 5, 5, 6, 10, 0, 10, 5, 4, 9, 10, 2, 5, 10, 1, 10, 8, 2, 2, 4, 1, 5, 4, 6, 5, 9, 6, 6, 4, 2, 8, 8, 6, 6, 9, 1, 2, 2, 5, 5, 5, 5, 0]
def ext2 : List Nat := [4, 7, 7, 10, 2, 2]
def ctr2 : List Nat := [6, 5, 10, 10, 10, 7, 4, 3, 5, 5, 2, 4, 6, 5, 6, 5, 2, 5, 4, 1, 5, 9, 6, 5, 6, 4, 5, 8, 6, 6, 4, 8, 7, 9, 8, 10, 4, 5, 5, 6, 1, 0, 1, 4, 8, 7, 4, 3, 2, 2, 2, 3, 4, 7, 8, 4, 1, 0, 1, 6, 5, 5, 4, 10, 8, 9, 7, 8, 4, 6, 6, 8, 5, 4, 6, 5, 6, 9, 5, 1, 4, 5, 2, 5, 6, 5, 6, 4, 2, 5, 5, 3, 4, 7, 10, 10, 10, 5, 6]
def ext3 : List Nat := [9, 3, 4, 9]
def ctr3 : List Nat := [1, 0, 10, 10, 10, 3, 9, 6, 10, 10, 4, 9, 1, 0, 1, 5, 5, 10, 8, 3, 5, 7, 2, 0, 1, 10, 5, 5, 2, 1, 10, 5, 4, 8, 6, 9, 10, 5, 5, 0, 3, 0, 2, 9, 5, 3, 9, 6, 4, 4, 4, 6, 9, 3, 5, 9, 2, 0, 3, 0, 5, 5, 10, 9, 6, 8, 4, 5, 10, 1, 2, 5, 5, 10, 1, 0, 2, 7, 5, 3, 8, 10, 5, 5, 1, 0, 1, 9, 4, 10, 10, 6, 9, 3, 10, 10, 10, 0, 1]
def ctr4 : List Nat := [7, 1, 5, 10, 10, 8, 7, 5, 6, 10, 9, 8, 5, 1, 1, 7, 5, 4, 8, 6, 9, 1, 4, 2, 1, 6, 4, 5, 8, 3, 6, 4, 10, 7, 4, 5, 9, 4, 5, 6, 3, 3, 2, 6, 3, 9, 7, 5, 5, 8, 8, 5, 5, 7, 9, 3, 6, 2, 3, 3, 6, 5, 4, 9, 5, 4, 7, 10, 4, 6, 3, 8, 5, 4, 6, 1, 2, 4, 1, 9, 6, 8, 4, 5, 7, 1, 1, 5, 8, 9, 10, 6, 5, 7, 8, 10, 10, 5, 1, 7]
def ctr5 : List Nat := [2, 4, 5, 9, 10, 6, 4, 0, 2, 10, 8, 5, 5, 3, 3, 2, 5, 10, 5, 2, 7, 3, 8, 4, 3, 0, 10, 5, 4, 8, 0, 10, 9, 3, 10, 5, 6, 10, 5, 0, 7, 6, 5, 0, 8, 7, 4, 0, 0, 6, 6, 0, 0, 4, 7, 8, 0, 5, 6, 7, 0, 5, 10, 6, 5, 10, 3, 9, 10, 0, 8, 4, 5, 10, 0, 3, 4, 8, 3, 7, 2, 5, 10, 5, 2, 3, 3, 5, 5, 8, 10, 2, 0, 4, 6, 10, 9, 5, 4, 2]
def ctr6 : List Nat := [8, 6, 10, 3, 9, 6, 5, 4, 2, 7, 8, 2, 5, 9, 6, 5, 8, 4, 4, 8, 4, 5, 6, 7, 7, 3, 5, 4, 10, 7, 3, 5, 9, 7, 8, 5, 1, 6, 4, 6, 2, 3, 0, 6, 3, 5, 6, 4, 0, 1, 2, 1, 0, 4, 6, 5, 3, 6, 0, 3, 2, 6, 4, 6, 1, 5, 8, 7, 9, 5, 3, 7, 10, 4, 5, 3, 7, 7, 6, 5, 4, 8, 4, 4, 8, 5, 6, 9, 5, 2, 8, 7, 2, 4, 5, 6, 9, 3, 10, 6, 8]
def ctr7 : List Nat := [2, 9, 8, 7, 1, 5, 9, 5, 3, 5, 6, 5, 7, 2, 0, 5, 9, 9, 4, 10, 5, 1, 4, 3, 7, 10, 9, 9, 3, 8, 5, 7, 4, 5, 5, 4, 0, 10, 0, 5, 6, 1, 0, 8, 5, 0, 9, 0, 2, 4, 2, 0, 9, 0, 5, 8, 0, 1, 6, 5, 0, 10, 0, 4, 5, 5, 4, 7, 5, 8, 3, 9, 9, 10, 7, 3, 4, 1, 5, 10, 4, 9, 9, 5, 0, 2, 7, 5, 6, 5, 3, 5, 9, 5, 1, 7, 8, 9, 2]
def ctr8 : List Nat := [8, 6, 7, 5, 3, 7, 3, 3, 9, 9, 0, 1, 2, 4, 2, 6, 3, 8, 8, 9, 4, 7, 5, 7, 5, 7, 9, 8, 7, 6, 3, 2, 6, 9, 10, 9, 4, 5, 5, 6, 0, 2, 1, 3, 2, 6, 4, 4, 2, 6, 6, 2, 4, 4, 6, 2, 3, 1, 2, 0, 6, 5, 5, 4, 9, 10, 9, 6, 2, 3, 6, 7, 8, 9, 7, 5, 7, 5, 7, 4, 9, 8, 8, 3, 6, 2, 4, 2, 1, 0, 9, 9, 3, 3, 7, 3, 5, 7, 6, 8]
def ctr9 : List Nat := [2, 3, 5, 8, 2, 7, 7, 7, 7, 1, 2, 4, 8, 5, 0, 8, 5, 6, 7, 10, 3, 0, 4, 0, 4, 8, 6, 4, 1, 7, 5, 1, 8, 10, 7, 10, 5, 5, 0, 1, 4, 2, 6, 5, 0, 9, 8, 5, 1, 1, 5, 8, 9, 0, 5, 6, 2, 4, 1, 0, 5, 5, 10, 7, 10, 8, 1, 5, 7, 1, 4, 6, 8, 4, 0, 4, 0, 3, 10, 7, 6, 5, 8, 0, 5, 8, 4, 2, 1, 7, 7, 7, 7, 2, 8, 5, 3, 2]
def ctr10 : List Nat := [8, 5, 9, 2, 5, 4, 4, 4, 4, 3, 3, 6, 7, 2, 6, 3, 3, 1, 3, 7, 8, 3, 4, 4, 4, 7, 4, 5, 5, 3, 1, 7, 4, 8, 7, 7, 4, 5, 6, 1, 5, 6, 3, 0, 6, 4, 7, 2, 7, 2, 7, 2, 7, 4, 6, 0, 3, 6, 5, 1, 6, 5, 4, 7, 7, 8, 4, 7, 1, 3, 5, 5, 4, 7, 4, 4, 4, 3, 8, 7, 3, 1, 3, 3, 6, 2, 7, 6, 3, 3, 4, 4, 4, 4, 5, 2, 9, 5, 8]
def ctr11 : List Nat := [0, 7, 5, 10, 8, 8, 8, 8, 6, 7, 1, 3, 6, 0, 7, 6, 2, 7, 3, 5, 7, 8, 8, 9, 2, 9, 10, 10, 6, 3, 2, 10, 5, 4, 3, 10, 5, 0, 4, 5, 0, 7, 1, 0, 10, 2, 6, 2, 6, 2, 6, 2, 10, 0, 1, 7, 0, 5, 4, 0, 5, 10, 3, 4, 5, 10, 2, 3, 6, 10, 10, 9, 2, 9, 8, 8, 7, 5, 3, 7, 2, 6, 7, 0, 6, 3, 1, 7, 6, 8, 8, 8, 8, 10, 5, 7, 0]

def cert6 : List Edge :=
  [⟨ext0, ctr0, ext1, ctr1, 0, 0⟩,
   ⟨ext1, ctr1, ext2, ctr2, 0, 0⟩,
   ⟨ext2, ctr2, ext3, ctr3, 2, 0⟩,
   ⟨ext3, ctr3, ext0, ctr4, 0, 0⟩,
   ⟨ext0, ctr4, ext1, ctr5, 0, 0⟩,
   ⟨ext1, ctr5, ext2, ctr6, 0, 0⟩,
   ⟨ext2, ctr6, ext3, ctr7, 2, 1⟩,
   ⟨ext3, ctr7, ext0, ctr8, 0, 0⟩,
   ⟨ext0, ctr8, ext1, ctr9, 0, 1⟩,
   ⟨ext1, ctr9, ext2, ctr10, 0, 0⟩,
   ⟨ext2, ctr10, ext3, ctr11, 2, 1⟩,
   ⟨ext3, ctr11, ext0, ctr0, 0, 0⟩]

theorem cert6_ok : cycleOK 6 cert6 ext0 ctr0 = true := by decide +kernel
theorem cert6_overflows : sumGam 6 cert6 = 6 := by decide +kernel
theorem cert6_gain : sumGain cert6 = 9 := by decide +kernel

theorem lychrel6_template (g : Nat) (hg : 8 ≤ g) :
    Lychrel 6 (val 6 (tmpl 6 ext0 ctr0 g)) :=
  lychrel_of_cycle 6 cert6 ext0 ctr0 cert6_ok g
    (by rw [cert6_overflows]; exact hg)

def seed6 : Nat := val 6 (tmpl 6 ext0 ctr0 8)

theorem lychrel6_seed : Lychrel 6 seed6 :=
  lychrel6_template 8 (Nat.le_refl 8)

theorem exists_lychrel6 : ∃ n, Lychrel 6 n := ⟨seed6, lychrel6_seed⟩

end Base6Hughes
