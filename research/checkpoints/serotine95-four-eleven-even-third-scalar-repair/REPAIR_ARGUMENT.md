# FourEven growing third-column proof repair

## Native obstruction

The exact original first compile at run52048545179/job160933830881/attempt1 failed with four omega goals at line183. The original result, failed source 和 complete log remain at retirement3c1aaafa4fa306a2e9e934c23a83dcfa1cfcd989. No module from that run is accepted. A failed compiler diagnostic containing sorryAx is not valid proof evidence.

## Changed proof

Only the body of private growing_four_even_third changes. Existing bounds already give v≤1 和 t≤1, so each variable is 0 or1. The previous tactic split b,c,u but left v symbolic in the reflected remainder. The repaired proof additionally splits v,t, simplifies constant numeral arithmetic, then applies omega to the resulting linear modular constraints. No assumption, result, declaration name, public binder, predecessor witness, or audit type changes. No scalar census is repeated.

For b=0, the output equation forces c=1. The surviving cases are (u,v,x,l)=(0,0,0,0), (1,0,0,0), or (1,1,9,1), with t=1 in the last case. For b=1, b≤u forces u=1, and the scalar equations give x=1+2*c+9*v and l=v. These are precisely the already stated alternatives. This paragraph is a proof explanation; native acceptance remains pending.

## Verification boundary

The static delta checker verifies all17 declaration types unchanged, sixteen whole declarations unchanged, one private-body replacement, unchanged full2911-byte public/audit types, all13 explicit caller hypotheses, unchanged Foundation-only import closure, and exact actual source/audit readbacks. Its59 checks are source/API checks. R134 must review the changed proof; a distinct native run must compile the revised source, replay the same object with the official checker, and audit the complete imported type and axioms before any result is established.
