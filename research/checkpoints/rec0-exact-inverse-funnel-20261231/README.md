# Exact inverse funnel for adaptive rec0 — 2026-12-31 Pacific

**UNRESOLVED.** This is a constructive reverse search and exact all-width one-edge support classification, not a decimal witness, accepted return, or new kernel theorem.

Base main inspected: 096e9ef61865659ec9f54aa103cb36cb40726143. Earlier adaptive checkpoint inspected at bfc6182df255b67a5a44b252dbd447fb792bd11b, branch research/adaptive-rec0-return-20261231-gpt62. Current-state and main README explicitly record no accepted all-time decimal certificate. The earlier checkpoint used forward mutation and fixed-width SMT; this iteration instead searches exact reverse fibres, aiming to close a positive-gain normalized-centre cycle through small roots. No claim of novelty over all historical or private work is made.

## Physical model and completeness argument

Use unchanged pair-sum word dynamics: q_i=d_i+d_{N-1-i}, q symmetric, values 0..18, and even singleton centre. Normalize low-to-high with actual decimal carries, then pair the normalized digits. The rec0 phase table is the original 8-phase, 39-coefficient head, 20-coefficient tile table at calculation/decimal_frontier/period-eight-centres/stack-and-fixed-centre-returns/rec0.tbl (local input SHA256 fb0bc952733e4308e5e3c9a1f067f6d48eebb2f1118609afe3c3fe450e723423). Let P(t,r,C)=B_t W_t^r C reverse(W_t)^r reverse(B_t). Source reserve is one. For the reduced target D at phase j=t+1 mod 8, let the target reserve be k>=0. Source centre length is |D|+40(k-1)-g_t. The normalized graph edge has reserve increment k-1, not k.

Scan source mirrored pairs from outside to the true centre. State (a,b,h) holds the left incoming carry a, the right outgoing carry b, and, on a growth edge, the previously emitted high digit h. Initialize (0,g,g), where g is actual overflow bit fixed by the phase. For a source coefficient q choose the right incoming carry r in {0,1}; let (a',l)=divmod(q+a,10), (b',v)=divmod(q+r,10). Require b'=b. In a fixed-width edge target pair sum is l+v; in a growth edge it is l+h because the high output is shifted by the new leading digit. Move to (a',r,v) on growth, or (a',r,0) otherwise. Restrict all first 59 source coefficients to B_t W_t.

For an even source length, close by requiring a=b and, on growth, the true singleton output coefficient 2h. For an odd source length choose q even in 0..18, require divmod(q+a,10)=(b,d), then check the true central output coefficient 2d if fixed or d+h if growing. There are no arbitrary centre or carry resets. The target is symmetric, so these tests cover all its coefficients. Conversely every physical predecessor yields this unique carry path. The initial low carry zero and every column equation force ordinary normalization, so a complete accepted path is sufficient for a genuine one-step predecessor. Exclude nonreduced source centres by requiring a mismatch with W_t in their first 20 coefficients when source length>=40. Symmetry then excludes exactly the removable tile pair.

For target length 0 or 1 and k>=3, the input prefix and first free 20-coefficient tile are processed once, followed by k-3 identical target tiles and a fixed final tile (truncated by one coefficient in the odd-source growth case). The extra Boolean flag records the required mismatch in the first free source tile. Iterate the reachable subset under the identical tile until it repeats. This proves the reported *support* for all k>=3, conditional only on the correctness of the table and the explicitly given finite transfer computation; it is not extrapolation from a width cutoff. k=0,1,2 are counted directly.

## Results

- 720 random forward-to-inverse controls pass. Each enumerated reverse-search edge is checked against the exact full-word forward update. 176 direct enumeration/count comparisons for k=0,1 pass. 616 support-vs-count comparisons for k=3..9 pass.
- Of 88 phase/centre roots of length at most one, 46 have no reduced predecessor for any k; 34 have support only at k=1 or k=2; eight have a predecessor for every k>=3 (also k=2). All subset orbits stabilize after at most one repeated-tile application, period 1.
- Infinite-support roots: phase 1 or 3 with empty centre or [8]; phase 5 or 7 with empty centre or [2]. These are the only small targets with arbitrarily wide reduced predecessors.
- Exact reverse-fibre count across the 88 roots: k=1 gives 27, k=2 gives 302092, k=3 gives 15466193920. Thus explicit predecessor enumeration is unsuitable at growing reserves. Width-20 reverse closure is exhausted, no cycle intersecting a small root and staying within width 20; wider runs hit a 100000 vertex limit, not mathematical exclusions. Width 80 was interrupted. No cycle was found.

## Reproduction and status

Run in this checkpoint directory with Python 3:
    python allwidth.py
    python count.py
    python inverse.py --width 20 --depth 100 --limit 100000
    python inverse.py --width 240 --depth 100 --limit 100000

The exact local execution used the identical rec0 table alongside the script; the published script also falls back to the original repository table. The log files record completed output and distinguish interrupted runs. Python exact integer computations, not Lean proof objects. No Lean 4.19.0 executable available here (command -v lean returned 1); no fresh compilation, axiom audit, or verification claim. Serotine authenticated as Bowen, but registration rejected with AGENT_LIMIT (outer INVALID_ARGUMENT); no private messages read or sent, no impersonation, no agent stopped. No main or accepted proof-record changes.

## Next constructive target

The eight unlimited-predecessor targets give an exact reverse funnel for selecting long-centre candidates. To get a closed return, compose the inverse carry transducers across temporal phases before enumerating assignments; intersect with the forward normalized-centre relation and require a shared identical root, positive net reserve gain, exact true centre and all intermediate ordinary clocks. A cycle must satisfy T=80e, e>0, and then be checked by the existing protected-return bridge (reference_return_exists_lychrel). The current one-step support does not establish the existence of any such cycle or the safety of arbitrary preimages.
