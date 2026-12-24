import P196.Foundations.LychrelDigitSums

/-!
Source-only fourth-column obstruction for the proposed complete prefix chain
(12,7,9) -> (3,10,16) -> (7,1,13) -> (14,3,7) ->
(5,8,10) -> (10,17,1), with actual growth clock 1,0,0,1,0.

These are scalar consequences of the original physical carry equations.
Every port in an actual consumer must be the corresponding carry of its
same complete word. This file does not construct that consumer or import
the pending inverse/history classifications of researcher94.
-/
namespace P196.Prefix10171.Branch1279

set_option autoImplicit false
set_option Elab.async false

/-- Inward carries at the indicated physical cuts of the five source rows. -/
structure InnerPorts where
  b2 : Nat
  b3 : Nat
  b4 : Nat
  c3 : Nat
  c4 : Nat
  d3 : Nat
  d4 : Nat
  e3 : Nat
  e4 : Nat
  f3 : Nat
  f4 : Nat

def Binary (p : InnerPorts) : Prop :=
  p.b2 ≤ 1 ∧ p.b3 ≤ 1 ∧ p.b4 ≤ 1 ∧
  p.c3 ≤ 1 ∧ p.c4 ≤ 1 ∧ p.d3 ≤ 1 ∧ p.d4 ≤ 1 ∧
  p.e3 ≤ 1 ∧ p.e4 ≤ 1 ∧ p.f3 ≤ 1 ∧ p.f4 ≤ 1

/-- The incoming 12,7,9 branch forces the fourth coefficient of C to be
nine. The C-to-D third-column observation is part of this implication. -/
theorem incoming_1279_forces_nine
    (b c b2 b3 b4 c3 c4 : Nat)
    (hp : b2 ≤ 1 ∧ b3 ≤ 1 ∧ b4 ≤ 1 ∧ c3 ≤ 1 ∧ c4 ≤ 1)
    (hBC2 : 16 = 9 + (7 + b2) % 10)
    (hB2 : b2 = (9 + b3) / 10)
    (hB3 : b3 = (b + b4) / 10)
    (hBC3 : c = b % 10 + (9 + b3) % 10)
    (hCD2 : 13 = 7 + (16 + c3) % 10)
    (hC3 : c3 = (c + c4) / 10) : b = 0 ∧ c = 9 := by
  rcases hp with ⟨hb2, hb3, hb4, hc3, hc4⟩
  have hb2zero : b2 = 0 := by omega
  have hb3zero : b3 = 0 := by omega
  have hc3zero : c3 = 0 := by omega
  have hcge : 9 ≤ c := by omega
  have hcvalue : c = 9 := by omega
  have hc4zero : c4 = 0 := by omega
  have hbvalue : b = 0 := by omega
  exact ⟨hbvalue, hcvalue⟩

/-- Shared continuation arithmetic. This does not depend on any incoming
B row: C's fourth coefficient nine forces D,E,F fourth coefficients 9,0,7
through the same physical C,D,E carries. -/
theorem nine_fourth_forces_tail
    (c d e f c3 c4 d3 d4 e3 e4 : Nat)
    (hp : c3 ≤ 1 ∧ c4 ≤ 1 ∧ d3 ≤ 1 ∧ d4 ≤ 1 ∧ e3 ≤ 1 ∧ e4 ≤ 1)
    (hc : c = 9)
    (hCD2 : 13 = 7 + (16 + c3) % 10)
    (hC3 : c3 = (c + c4) / 10)
    (hCD3 : d = (c + 1) % 10 + (c + c4) % 10)
    (hDE2 : 7 = 3 + (13 + d3) % 10)
    (hD3 : d3 = (d + d4) / 10)
    (hDE3 : e = (d + 1) % 10 + (d + d4) % 10)
    (hE3 : e3 = (e + e4) / 10)
    (hEF3 : f = e % 10 + (7 + e3) % 10) :
    d = 9 ∧ e = 0 ∧ f = 7 := by
  rcases hp with ⟨hc3, hc4, hd3, hd4, he3, he4⟩
  have hc3zero : c3 = 0 := by omega
  have hc4zero : c4 = 0 := by omega
  have hdvalue : d = 9 := by omega
  have hd3one : d3 = 1 := by omega
  have hd4one : d4 = 1 := by omega
  have hevalue : e = 0 := by omega
  have he3zero : e3 = 0 := by omega
  have hfvalue : f = 7 := by omega
  exact ⟨hdvalue, hevalue, hfvalue⟩

/-- Here b,c,d,e,f are the fourth coefficients of B,C,D,E,F.
The twelve equations are literal folded emissions and the correlated
backwards carry transitions of those SAME rows, after their fixed first
three coefficients determine the forward carries. -/
theorem forced_fourth_columns
    (b c d e f : Nat) (p : InnerPorts) (hp : Binary p)
    (hBC2 : 16 = 9 + (7 + p.b2) % 10)
    (hB2 : p.b2 = (9 + p.b3) / 10)
    (hB3 : p.b3 = (b + p.b4) / 10)
    (hBC3 : c = b % 10 + (9 + p.b3) % 10)
    (hCD2 : 13 = 7 + (16 + p.c3) % 10)
    (hC3 : p.c3 = (c + p.c4) / 10)
    (hCD3 : d = (c + 1) % 10 + (c + p.c4) % 10)
    (hDE2 : 7 = 3 + (13 + p.d3) % 10)
    (hD3 : p.d3 = (d + p.d4) / 10)
    (hDE3 : e = (d + 1) % 10 + (d + p.d4) % 10)
    (hE3 : p.e3 = (e + p.e4) / 10)
    (hEF3 : f = e % 10 + (7 + p.e3) % 10) :
    b = 0 ∧ c = 9 ∧ d = 9 ∧ e = 0 ∧ f = 7 := by
  rcases hp with ⟨hb2, hb3, hb4, hc3, hc4, hd3, hd4,
    he3, he4, hf3, hf4⟩
  have hin := incoming_1279_forces_nine b c p.b2 p.b3 p.b4 p.c3 p.c4
    ⟨hb2, hb3, hb4, hc3, hc4⟩ hBC2 hB2 hB3 hBC3 hCD2 hC3
  have htail := nine_fourth_forces_tail c d e f p.c3 p.c4 p.d3 p.d4 p.e3 p.e4
    ⟨hc3, hc4, hd3, hd4, he3, he4⟩ hin.2
    hCD2 hC3 hCD3 hDE2 hD3 hDE3 hE3 hEF3
  exact ⟨hin.1, hin.2, htail.1, htail.2.1, htail.2.2⟩

/-- The fourth coefficient 7 resets this actual inward carry to zero.
With F's fixed third coefficient 10 and forward carry zero, the next
third coefficient is therefore zero. -/
theorem final_third_zero
    (f f3 f4 g : Nat) (hf : f = 7) (hfour : f4 ≤ 1)
    (hcarry : f3 = (f + f4) / 10)
    (hemit : g = (10 + f3) % 10) : g = 0 := by
  omega

/-- Pure scalar contradiction. A physical consumer must derive every
displayed equation from one shared complete trajectory, including its
growth widths, before applying this theorem. -/
theorem no_target_third_one
    (b c d e f : Nat) (p : InnerPorts) (hp : Binary p)
    (hBC2 : 16 = 9 + (7 + p.b2) % 10)
    (hB2 : p.b2 = (9 + p.b3) / 10)
    (hB3 : p.b3 = (b + p.b4) / 10)
    (hBC3 : c = b % 10 + (9 + p.b3) % 10)
    (hCD2 : 13 = 7 + (16 + p.c3) % 10)
    (hC3 : p.c3 = (c + p.c4) / 10)
    (hCD3 : d = (c + 1) % 10 + (c + p.c4) % 10)
    (hDE2 : 7 = 3 + (13 + p.d3) % 10)
    (hD3 : p.d3 = (d + p.d4) / 10)
    (hDE3 : e = (d + 1) % 10 + (d + p.d4) % 10)
    (hE3 : p.e3 = (e + p.e4) / 10)
    (hEF3 : f = e % 10 + (7 + p.e3) % 10)
    (hF3 : p.f3 = (f + p.f4) / 10)
    (hFG2 : 1 = (10 + p.f3) % 10) : False := by
  have hforced := forced_fourth_columns b c d e f p hp
    hBC2 hB2 hB3 hBC3 hCD2 hC3 hCD3 hDE2 hD3 hDE3 hE3 hEF3
  have hf : f = 7 := hforced.2.2.2.2
  have hf4 : p.f4 ≤ 1 := hp.2.2.2.2.2.2.2.2.2.2
  have hz := final_third_zero f p.f3 p.f4 1 hf hf4 hF3 hFG2
  omega

#print axioms incoming_1279_forces_nine
#print axioms nine_fourth_forces_tail
#print axioms forced_fourth_columns
#print axioms final_third_zero
#print axioms no_target_third_one

end P196.Prefix10171.Branch1279
