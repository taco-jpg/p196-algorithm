# Arithmetic proof repair from actual native failure

The first native attempt failed in twelve terminal omega calls. The original unexpanded proof and original compiler diagnostics are preserved in 475ef84c0f0dd46bdff8ce6039c486a11e039f93. No target object was produced.

The public theorem statement, all thirteen Nat variables, twenty-five hypotheses, thirteen-pair conclusion, import, options and complete imported audit are unchanged. Only derived local facts are inserted before the original proof.

From hc2, hx2 and hb2, both (x2+1)/10 and (x2+b2)/10 equal 1. The analogous two quotients at x4 equal 1; (x5+b5)/10 equals 1. Nat.div_eq_of_lt_le proves these exact equalities from the original lower and upper bounds. Four remaining x1/x3 quotients are explicitly less than 2 using Nat.div_lt_iff_lt_mul.

The original Lean4.19.0 Nat.mod_add_div identities retain the remainder/divisor coupling rather than leaving quotient atoms unconstrained. They derive x3+19=2*x2+b2, x5+19=2*x4+b4, and x6+10+10*(x5/10)=2*x5+b5. Consequently x4>=14 follows from hc5 and binary b4/b5. The original five initial-value cases and endpoint cases then use omega with these explicit linear constraints.

The only new finite diagnostic evaluates the exact arithmetic statement's 5 initial values and 64 carry words. Of 320 inputs, 52 satisfy every original premise, giving precisely the thirteen stated pairs and no counterexample. This is proof-debug evidence only, not native Lean acceptance and not a repeated inverse/orbit search.

The actual Std signatures were read in leanprover/lean4 v4.19.0 src/Init/Data/Nat/Div/Basic.lean:
Nat.div_eq_of_lt_le (lo : k*n<=m) (hi : m<(k+1)*n) : m/n=k
Nat.div_lt_iff_lt_mul (Hk : 0<k) : x/k<y <-> x<y*k
Nat.mod_add_div (m k : Nat) : m%k+k*(m/k)=m

The repair remains UNCOMPILED. Independent source/API review and a new exact native attempt must pass before acceptance. No sorry/admit/custom axiom or weakened hypothesis is introduced.
