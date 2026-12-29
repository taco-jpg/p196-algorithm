# Native790 SingletonHorizon (checked)

Lean4.19.0 strict -j1 source compilation and official same-object lean4checker replay both exit0. 17 printed theorem axiom endpoints, permitted axioms only. Imports Native790 SingletonDFAConverse 597e3bbe66a6dc8e19140752b4a845ac6bae15c0 and exact #610 normalized singleton arithmetic providers including 464f322efc8574b39d16eb9565ada37b9375ad39 and 4982df820e16c60126b8cb6afdae4ac4c6356773. No cofinal recurrence or numerical scanning used to obtain the bound.

Explicit formula for eventual bound M, target/defect cutoff B, singleton uniqueness cutoff B0, long-run threshold L0:
L=max(L0,1); R=24(13M+1)+25; U=(R+1)L; Q=40·20^{2(U+1)}; W=max(R+1,2Q+L+1); A=max(B+6,B0)+10(U+W+1); E=max(3+A,2U+2); D=10(U+E+1); H=A+D+Q. Use B0=B for three-parameter horizon.

Proof: true actual width grows at least a pair each ten steps. Beyond A the unique large stable run has length≥W and exterior≤U. If all such runs through A+D were extreme 0/18, paired mirror intervals imply full nonextreme count≤2U+1, and original finite extreme-bound recurrence bounds extreme runs≤E (initial width≤3+A). Actual half-width at A+D is >U+E, contradiction. Thus genuine 6/12 run at some t≤A+D. Exact actual canonical cap, exponent≥2Q+L+1. Every first Q normalized phase has enough remaining core≥L for the singleton exterior bound and belongs to catalogue of size≤Q (closed numerical bound). Pigeonhole supplies true original return and actual entry within t+Q≤H. Thus checkActualPrefix(H) passes iff numerical Lychrel conditional on exact hypotheses, true yields passing cycle and entry checks and named executable original Closed/Safe seed DFA, false yields first positive palindrome ≤H. No claim arithmetic hypotheses hold, no actual cycle, palindrome or Lychrel outcome, no feasible practical numeric bound implied. No huge catalogue evaluated.

Source SHA256 8c90d7fb623192cc6794391020cdbe52ec0d81514223c2296a6e05f51f2ea998; object 3e453bdedd6728725a4a8890de1f83bd2b91ac6a523e1e3c6ea0489b0beff660; gzip c1aeb3f6b64f8fe52dfa228042e42f818afc50baecbe1fe8f7f57aa6ac954867. Same-object official checker, not independent replay of all dependencies.

Axioms:
```
'Native790.SingletonHorizon.flatMap_constant_length' depends on axioms: [propext]
'Native790.SingletonHorizon.listsUpTo_bound' depends on axioms: [propext, Quot.sound]
'Native790.SingletonHorizon.wordsUpTo_length' depends on axioms: [propext]
'Native790.SingletonHorizon.catalogue_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.SingletonHorizon.long_max_of_width' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.SingletonHorizon.nonextreme_exterior_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.SingletonHorizon.folded_extreme_run_le' depends on axioms: [propext, Quot.sound]
'Native790.SingletonHorizon.finite_extreme_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.SingletonHorizon.late_large_max' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.SingletonHorizon.positive_core_in_window' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.SingletonHorizon.bounded_time_six_or_twelve_generic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Native790.SingletonHorizon.bounded_time_six_or_twelve' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.SingletonHorizon.actual_positive_cap' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.SingletonHorizon.actual_cap_short_return' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.SingletonHorizon.singleton_explicit_return' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.SingletonHorizon.singleton_explicit_decision' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.SingletonHorizon.three_parameter_decision' depends on axioms: [propext, Classical.choice, Quot.sound]
```
