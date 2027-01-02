# Affine uniform-centre rec0 renewal — 2027-01-02 Pacific

**UNRESOLVED.** Parameter-uniform conditional constructive reduction allowing a growing true centre as well as growing reserve. No accepted affine cycle, no unconditional Lychrel witness, no fresh kernel verification.

## Recovery and scope

Main README blob 883cd9f73b9cb847899faca442af6a76dc0c1275 and current state blob 84940e5e202cce56bedcf0ad3828ee99536b03e6 (reviewed snapshot e879d8e8ca113534f8f0ad56649d1719d42c3b74) explicitly report no accepted decimal certificate. Issue 506 remains open. Requested adaptive branch README blob ef2c7ef41bc16eebf53f9f28aa21c4b6161d2f89, adaptive_reference.py and rec0.tbl inspected. Previous two-clock arbitrary-gain checkpoint 6a203bbd4aeb33d7abd26b64132795568913605c inspected. Public search corroborates the open status. Serotine status authenticated, registration attempt returned AGENT_LIMIT (409); no private messages accessible, no impersonation or other agent stopped. This lane is deliberately different from repeating the finite-centre return search: retain an independently growing central length. No exhaustive historical novelty assertion.

## Exact symbolic family and proof

Write the symmetric raw coefficient centre as C = H c^n reverse(H), where H is a finite cap, 0<=c<=18, n>=82, and P(t,q,C) is the original rec0 template with q>=1. This is not a padded decimal reversal: its physical centre has length 2|H|+n. The original table and reference one-step identity are reused. Raw coefficients are normalized in least-significant-first order before folding. Normalizing H from the known carry A_t yields (u,h). Put k=floor((c+h)/10), x=(c+h)%10, y=(c+k)%10. For h in {0,1}, c in [0,18], floor((c+k)/10)=k (all 38 cases, also immediate by splitting at c=9). Thus the entire run normalizes to x y^(n-1), with exact outlet k independent of n.

Normalize reverse(H) from k to (v,h3), then normalize reverse(W_t) from h3 to w. In the original reduced one-step computation the pre-fold digits are exactly

    U y^(n-1) V
    U = L_t ++ u ++ [x]
    V = v ++ w ++ M_t.

Here |U|-|V|=1-G_t, G_t in {0,1} is the actual width growth. If G_t=1, zip U with reverse(V) by addition to get the new half-cap K; the new uniform run has coefficient 2y and length n-1. If G_t=0, zip U except its last entry with reverse(V), then append last(U)+y; the new uniform run length is n-2. Reflection gives the other half exactly; both parities and all true central digits are included.

Canonicalize by moving trailing 2y entries of K into the run (two entries per cap entry), then strip full matching W_(t+1) tiles from the two ends. If a tile straddles the run boundary, strip the cap and the needed equal entries from the run. Because every W is nonconstant and n>=82, at most one such straddling strip occurs; afterwards no entire W can lie in the uniform run. Minimum run after a single step is at least 42. Let d be the resulting signed run-length change, ktiles the number of pairs stripped and g=ktiles-1 the signed reserve change. We have the exact symbolic edge for all n>=82 and q>=1:

    P(t,q,H c^n rev H) -> P(t+1,q+g,H' (2y)^(n+d) rev H').

For continued use require q+g>=1 and the chosen next input length >=82. The strip decision depends only on t,H,c, not n. In every edge, length accounting gives 2(|H'|-|H|)+d+40g=G_t. The normalized physical outer digits are distinct at all eight phases for q>=1, independently checked from the original table.

## Conditional all-time affine criterion

If the symbolic triple (t,H,c) returns to itself after T>0 actual ordinary edges, let D=sum(d), E=sum(g). If D>=0 and E>=0, choose finite initial n0>=82-min(0,prefix sums d) and q0>=1-min(0,prefix sums g). Every block and every intermediate ordinary time then has n>=82 and q>=1 by induction. The literal positive seed is the normalized original P(t,q0,H c^n0 rev H). All physical states are nonpalindromic by outer safety. At cycle closure 40E+D=T/2 because T is a multiple of 8. In particular both increments cannot vanish. This extends the constant-centre rec0 criterion: E=0,D>0 is allowed, or both may grow. This is a conditional paper proof, not an actual witness.

The bulk coefficient after the first step is even. Its exact autonomous dynamics thereafter are 0 and 18 fixed, 6<->12, and 2->4->8->16->14->10->2. Thus a returning cap in the last sector must have T divisible by 24; in other sectors T divisible by 8 suffices as a necessary phase/bulk condition only. In the last sector with D=0, E must be divisible by 3.

## Executed results

- 2,736 exact symbolic-to-full-centre controls passed at lengths 82,83,160; 912 independent BigInt ordinary reverse-and-add checks (and initial nonpalindrome checks) passed at length 82 and reserve 4.
- All 38 stationary carry cases and all 8 original outer safety/tile nonconstancy controls passed.
- 8,888 initial symbolic triples: all phases and uniform coefficients with empty or one-element nonuniform caps, plus 6,000 reproducible pseudorandom starts. Cap limit 220, horizon 360. All 8,888 exited the cap limit, longest trajectory 314. No symbolic cycle, no unconditional seed. Maximum observed cumulative reserve gain 0, maximum observed cumulative run-length gain +6; these maxima need not occur at the same state. The random LCG sampling is not unbiased or exhaustive. The affine checks are exact, but search failure is not an all-width or all-time exclusion.
- A retained 80-clock state had cumulative reserve change 0, run-length change -66, cap length 64. Not a return.

Reproduce from repository root:

    node research/checkpoints/rec0-affine-uniform-centre-20270102/affine_uniform.js
    node research/checkpoints/rec0-affine-uniform-centre-20270102/outer_controls.js

Actual execution outputs are run.json and outer_controls.json. Source commits ac91d118a952a69f550ab1da210944b19ba53afe, ae4fc69cfa85cab4e9641f59069d4a34b47973fb; logs 1da802c202adf1f89140a5ac01bc627cbc8365d8 and ba14b9c1dd9632c333605477ff41e89e02b2f097.

## Lean qualification

Local command lookup for lean/lake, ~/.elan/bin and filesystem search for lean found no executable; direct git network lookup could not resolve github.com. Connected GitHub access succeeded. AffineUniformDraft.lean at a5b71c623858310e2b8545c407057a4a6b7f2ffd contains an uncompiled local normalization and abstract affine induction draft, not a verified adapter to original definitions. No proof placeholders, nonstandard axioms or fresh kernel claim. Main and accepted records untouched by this run.

Next mathematical target: replace the single uniform run by a palindromic periodic central block with independent phase, permitting the cap to absorb and emit nonuniform tiles. A physical parameter-uniform return with both nonnegative drifts is still required.
