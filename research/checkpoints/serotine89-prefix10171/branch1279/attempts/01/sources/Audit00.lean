import P196.Prefix10171.Branch1279.Scalar

namespace P196.Prefix10171.Branch1279

set_option autoImplicit false

set_option Elab.async false

example :
∀ (b c b2 b3 b4 c3 c4 : Nat)
    (hp : b2 ≤ 1 ∧ b3 ≤ 1 ∧ b4 ≤ 1 ∧ c3 ≤ 1 ∧ c4 ≤ 1)
    (hBC2 : 16 = 9 + (7 + b2) % 10)
    (hB2 : b2 = (9 + b3) / 10)
    (hB3 : b3 = (b + b4) / 10)
    (hBC3 : c = b % 10 + (9 + b3) % 10)
    (hCD2 : 13 = 7 + (16 + c3) % 10)
    (hC3 : c3 = (c + c4) / 10),
b = 0 ∧ c = 9
:= @P196.Prefix10171.Branch1279.incoming_1279_forces_nine

#check @P196.Prefix10171.Branch1279.incoming_1279_forces_nine

#print axioms P196.Prefix10171.Branch1279.incoming_1279_forces_nine

example :
∀ (c d e f c3 c4 d3 d4 e3 e4 : Nat)
    (hp : c3 ≤ 1 ∧ c4 ≤ 1 ∧ d3 ≤ 1 ∧ d4 ≤ 1 ∧ e3 ≤ 1 ∧ e4 ≤ 1)
    (hc : c = 9)
    (hCD2 : 13 = 7 + (16 + c3) % 10)
    (hC3 : c3 = (c + c4) / 10)
    (hCD3 : d = (c + 1) % 10 + (c + c4) % 10)
    (hDE2 : 7 = 3 + (13 + d3) % 10)
    (hD3 : d3 = (d + d4) / 10)
    (hDE3 : e = (d + 1) % 10 + (d + d4) % 10)
    (hE3 : e3 = (e + e4) / 10)
    (hEF3 : f = e % 10 + (7 + e3) % 10),
d = 9 ∧ e = 0 ∧ f = 7
:= @P196.Prefix10171.Branch1279.nine_fourth_forces_tail

#check @P196.Prefix10171.Branch1279.nine_fourth_forces_tail

#print axioms P196.Prefix10171.Branch1279.nine_fourth_forces_tail

example :
∀ (b c d e f : Nat) (p : InnerPorts) (hp : Binary p)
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
    (hEF3 : f = e % 10 + (7 + p.e3) % 10),
b = 0 ∧ c = 9 ∧ d = 9 ∧ e = 0 ∧ f = 7
:= @P196.Prefix10171.Branch1279.forced_fourth_columns

#check @P196.Prefix10171.Branch1279.forced_fourth_columns

#print axioms P196.Prefix10171.Branch1279.forced_fourth_columns

example :
∀ (f f3 f4 g : Nat) (hf : f = 7) (hfour : f4 ≤ 1)
    (hcarry : f3 = (f + f4) / 10)
    (hemit : g = (10 + f3) % 10),
g = 0
:= @P196.Prefix10171.Branch1279.final_third_zero

#check @P196.Prefix10171.Branch1279.final_third_zero

#print axioms P196.Prefix10171.Branch1279.final_third_zero

example :
∀ (b c d e f : Nat) (p : InnerPorts) (hp : Binary p)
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
    (hFG2 : 1 = (10 + p.f3) % 10),
False
:= @P196.Prefix10171.Branch1279.no_target_third_one

#check @P196.Prefix10171.Branch1279.no_target_third_one

#print axioms P196.Prefix10171.Branch1279.no_target_third_one

end P196.Prefix10171.Branch1279
