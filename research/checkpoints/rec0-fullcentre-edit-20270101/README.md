# Exact canonical positive-gain rec0 edges — 2027-01-01 Pacific

**UNRESOLVED.** No complete cap, normalized-centre cycle, or decimal Lychrel witness. This branch is separate from main, based on the requested adaptive rec0 branch. Input table blob 968a6542a3b723e30f91e9d016e7332e945943e1; reference README blob ef2c7ef41bc16eebf53f9f28aa21c4b6161d2f89. Current main README explicitly states unresolved. Private Serotine access succeeded as researcher 1089; recent authorized messages inspected, no full witness identified in those messages. No claim of exhaustive repository or private-message audit.

## Exact constructive prefix criterion (paper argument; not Lean checked)

Use the source table's phase t, W_t length m=20, actual A_t low inlet, L_t normalized left tile, e=norm(reverse(W_t),h), and physical terminal M_t of length g_t=0 or 1. For a symmetric source centre C of width n>=40, let d=norm(C,A_t) with actual outlet h. The unstripped successor is pair(L_t ++ d ++ e ++ M_t). Positive gain means at least two full W_(t+1) tiles strip. Its first 20 coefficients are L_i+e_(19-i) in flat phases, and L_0+M_0 followed by L_i+e_(20-i) in growth phases. These must equal W_(t+1).

At layer i=0..19 of C read the same coefficient x at both ends, with left incoming l and right outgoing r. Choose the right incoming bit ri, require floor((x+ri)/10)=r, and compute dl=(x+l)%10, dr=(x+ri)%10, lo=floor((x+l)/10). In flat phases require dl+dr=W_(t+1)[i]; in growth phases require dl+prev=W_(t+1)[i], with prev=e[0] initially and prev=dr from the preceding layer thereafter. This last offset is essential: it uses the actual new terminal digit. Move to (lo,ri,dr); keep a flag for whether any x differs from W_t[i]. A canonical source of width >=40 has that flag true. The first 40 coefficients of the symmetric raw successor then equal W_(t+1)^2, which is necessary and sufficient for stripping at least two tiles. For width exactly 40 the actual inward bits must agree. For arbitrary interior the actual carry bridge must connect lo to ri; every DP path has at least one genuine completion of width 41, namely the single even centre coefficient 0 if ri=0 or 18 if ri=1. Both choices work regardless of lo. Thus all retained flagged paths construct actual canonical positive-gain edges, not simply projected ports. Growth width 39 is a separate boundary case not covered by this count.

The DP counts distinct prefix/carry paths (not necessarily distinct prefixes or all possible complete centres), across both possible actual outlet bits. Counts for t=0,2,4,6 are each 102398; for 1,3,5,7 respectively 0,1,1,1. Total 409595 flagged paths. In phase 1 specifically there can be no canonical positive gain at any width: a flat step needs n>=40 even to strip two tiles, and the exact prefix DP has no flagged path. This is a scoped paper/computational conclusion, not a kernel-checked theorem. No global cycle exclusion follows.

35 representative flagged terminal DP states were realized using the single-centre closure; independent whole-word and ordinary BigInt reverse-and-add checks passed all 35. Every example has exact signed reserve increment +1 at the first ordinary step. Subsequent trajectories through up to 400 ordinary steps did not return; all representatives reached cumulative maximum +1 and ended at -4. These are finite controls, not proof of eventual depletion. The counts and examples, including complete source/target centres, are in positive_edges.json.

## Direct fixed-point shooting

The separate search.js uses complete normalized-centre edit distance plus three times the absolute gain deficit, not projected exterior-frame agreement or maximum survival. For T=80 or 160, a score of zero forces both equal length and equality of the full symmetric centre (the length identity is |C_T|-|C_0|=T/2-40e). It uses insertion, deletion, parity edits and feedback copying from the successor. Full ordinary-time replay and actual numerical seed checks are required before reporting a candidate. 720 whole-word/BigInt controls passed, 4800 mutation evaluations, 2400 each period. Every T80 mutation had e=-1; T160 gains were -2 or -1. No witness. The exact best centre/output pairs, all counters and deterministic seed are saved in run.json. This is nonexhaustive and is not the prior fixed-width SMT or W20 search.

## Reproduce

From repository root on this branch run:
```sh
node research/checkpoints/rec0-fullcentre-edit-20270101/positive_edges.js > /tmp/positive_edges.json
node research/checkpoints/rec0-fullcentre-edit-20270101/search.js > /tmp/rec0_edit.json
```
The JSON logs are actual outputs from the identical JavaScript function bodies executed with the retrieved table in this run. Node command is a reproduction instruction, not a claim that Node was invoked locally. No Lean or Lake executable was found via command -v in the local container. No fresh Lean compilation, official replay or axiom audit. Main and accepted proof records untouched.

Next useful constructive obligation: compose positive-edge prefix automata with exact intervening ordinary macro transitions while preserving the same interior and its real centre. Seek a replenishment edge before the observed losses consume gain. Do not identify independent local prefixes across times or treat the finite 35-example trajectories as an obstruction to all centres.
