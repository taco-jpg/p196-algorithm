# Joint five-layer carry DP for the complete regular-r6 family

Status: COMPUTATIONAL EVIDENCE ONLY. No Lean source was compiled, no official replay was invoked, no native theorem acceptance is claimed, 和 no ref or active controller changed. EntryParity stays at its separately reviewed 3/3/8 scope.

## Exact deliverables

- Reproduction source: 32c0a874d62ed11a2814446e74a4a039aea6d803, 17,719 bytes.
- Complete results: dd877c373be4bec345da53705f58d1cc27038f2e, 930,648 bytes.
- Compact results, paths 和 full base witnesses: 558fe086e274bcd83f2c9680aebba1a3143105ae, 27,076 bytes.
- Original256-case comparison: 96c4fb5e53cfbf5617b45b064538c6eb0d914244, 42,805 bytes.
- Bounded source/ownership lookup: 7f6fae2f328add5d55520e6d64ba1f85417f224f.
- Preserved first engine: a8fa3e4d6a218e9a90dd30c7e465e174f0a7f3ad.
- Original explicit baseline: 567e54ec41a7032ac3e84bd24c1504c0b7778928.
- Original census: 5ffa0ed6b926836562a638e583a11fefb17dbbca.

All saved artifacts receive exact immutable Git readbacks. The program has no compiler, shell, filesystem, network, artifact, cache, workflow or ref operation. Its computational entry is runRegularR6JointExperiment(JSON.parse(originalCensusText),256). The return value is JSON-compatible; path counts use BigInt and decimal-string serialization.

## Fixed domain

For j>=3, mask bits[A,B,D,E,F] are LSB-first. The target width is W=2*j+13. Its left half, including the centre, is

[18,0,9^(j-2),14,3+9*A,4+9*B,1+9*D,8+9*E,5+9*F,6].

The right half is its exact reflection, excluding the centre. The model asks for five complete forward edges with clock[1,0,0,0,0]. The first source has even width W-1; the following four sources and the target have odd width W. Every row is symmetric with positive outer coefficient, coefficients0..18, and even middle coefficient when its width is odd. These are the finite conditions in the retained Foundation Admissible definition.

Rows and carries remain correlated. Coefficient9 retains every actual carry alternative. No complete final-low-row premise is present: the target starts with18. No actual196 occurrence, first-hit conclusion, or earlier orbit branch is asserted.

## State and cells

The four NG pairs are ordered from the row immediately preceding the target backwards toward the growth output. Before column i an NG pair is(carry row i,carry row(W-i)). The G pair uses its DIFFERENT source width L=W-1: (carry G i,carry G(L-i)). At i>0 the extra delayed digit is the actual normalized G digit at L-i, obtained at the preceding column.

Each pair is encoded l+2*h. Four NG pairs occupy bits0..7; the G pair occupies bits8..9. The state is those ten bits plus1024*delay, giving10,240 possible states.

For an NG cell choose x in0..18 and z in{0,1}, then require:
u=floor((x+l)/10);
h=floor((x+z)/10);
y=(x+l)%10+(x+z)%10.
The next pair is(u,z). The selected source coefficient x is the next inverse layer's target coefficient at this SAME position. Four NG cells feed one G cell.

The interior G cell requires h=floor((x+z)/10) and y=(x+l)%10+oldDelay. Its update is pair(u,z), delay(x+z)%10. At the outer G cell the emission is x%10+1, initial pair(0,1), old delay unused. The four NG initial pairs are(0,0). Every outer x is positive.

Equal resulting states are merged with exact multiplicity. A state count represents all distinct partial coefficient choices reaching the SAME carry cuts. One representative column path is retained separately, so full-word paths are not exponentially stored.

The cells match Foundation folded_carry_transition, folded_emission_no_overflow, folded_emission_overflow, nextWidth and nextColumns in blob8a865176625283648a8a20dd2411ed77670eb0a2. Final witness checks use a separate direct full-word carry-and-reflect loop.

## Odd target centre

Write W=2*k+1. At i=k, each NG source requires x even, z=l, and u=h. The equalities use W-1-k=k and W-k=k+1. Each central x feeds the next inverse layer.

The G source has even width2*k and is already specified through index k-1. No fictitious G central coefficient is introduced. Its remaining cuts require l=h, and the earliest NG central coefficient equals2*delay, the actual two equal normalized middle digits of the growth output.

Each retained witness is reflected into all five sources, then checked against all five COMPLETE forward outputs, including every source cut and terminal carry.

## Original baseline

All256 distinct cases j3..10/mask0..31 match the supplied census. The sole positive is j9/mask10 with480 histories.

The original explicit code was also rerun only on that existing positive case:59 four-NG chains,480 distinct complete growth-plus-four-NG histories. The DP representative is in that exact original set. This checks multiplicity and actual coefficient9 branches. No larger full-word enumeration was performed.

## Extended selected branches

The separate current_gaps mod11 work supplies odd j -> mask10=(0,1,0,1,0), even j -> mask21=(1,0,1,0,1). That arithmetic proof is not duplicated here.

| j | mask | histories |
|---|---|---:|
| 3 through8 | selected parity mask | 0 |
| 9 | 10 | 480 |
| 10 | 21 | 0 |
| 11 | 10 | 2480 |
| 12 | 21 | 624 |
| 13 | 10 | 9680 |
| 14 | 21 | 3264 |
| 15 | 10 | 250320 |
| 16 | 21 | 12816 |
| 17 | 10 | 1948240 |
| 18 | 21 | 56208 |

All254 selected cases through j256 are retained, with exact BigInt counts. There are247 positives: every tested odd j>=9 and even j>=12.

## Reachable-nine graph

After labels18,0, the exact four states are1156,2692,388,1924, each count1. Their closure under label9 has862 nodes and2003 aggregated directed edges.

There are421 strongly connected components. Exactly one is cyclic:442 nodes,1144 internal edges, period2. All remaining components are singletons without self-loops.

The Boolean support has429 states at j22 and429 different states at j23. The certificate checks T9(S22)=S23 and T9(S23)=S22 exactly. Their disjoint union has858 states; the four remaining graph states are the initial states. This is a finite closure check, not count extrapolation.

Only six prefix states complete the selected suffixes. For C_s(j), the weighted prefix count after18,0 and j-2 nines:
H10(j)=24*(C5577+C6345)+16*(C7113+C7881);
H21(j)=24*(C7605+C9141).
Every other reachable prefix state has zero completions for the corresponding mask.

## Explicit two-symbol loops

For mask10 a shortest accepting base path at j9 enters state153: NG pairs(1,0),(0,1),(1,0),(0,1), G pair(0,0), delay0. Its loop is153 ->9369 ->153.

For mask21 a shortest accepting base path at j12 enters state106: NG pairs(0,1),(0,1),(0,1),(1,0), G pair(0,0), delay0. Its loop is106 ->9322 ->106.

Both first edges have five inverse coefficients[9,9,9,9,9]; both second edges have[9,9,9,9,0]. Four NG rows receive two9 coefficients in their left halves; the G source receives9,0. All carry pairs return unchanged and delay follows0 ->9 ->0.

Saved certificates include the complete initial path, loop, final nine path, selected suffix and central completion. Inserting n loops produces j=9+2*n for mask10 or j=12+2*n for mask21.

For n=0,1,2,4,16,64 in each branch,60 complete forward-edge checks passed. Full six-row witnesses are retained for n0,1,2. Larger samples retain widths, clock, complete target value and mod11=0. This is a constructive model certificate; Lean soundness/gluing remains pending.

## Source/ownership check

Default-branch searches for the two exact baseline entry names found no exact exported implementation. The latest38 comments on issue481 and the exact R90 coordination comment were read. R90 explicitly owns the complete regular-r6/four-SAME-predecessor investigation in comment8045203297, updated2026-12-25T08:42:52Z. No separate exact five-layer owner was identified in that bounded read.

Older issue458 is a different T1 four-edge zero-overflow trim census, explicitly unverified; it supplies no accepted five-layer regular-r6 theorem. Foundation supplies the required actual cell equations. The retained accepted-source set has no identified exact joint-state/centre-gluing endpoint. This is bounded evidence, not a global novelty claim.

## Suggested formalization, pending root allocation

Take the SAME five supplied source rows, complete finite successor equalities, Admissible conditions, widths, clock1/0/0/0/0, and complete regular-r6 target. After the separate mod11 branch lemma, the computational necessary bound is:

9<=j and (j%2=0 ->12<=j).

A proof needs a sound actual-state embedding plus finite rejection of the short selected cases. It needs no broad inverse table or new orbit invariant. The closed carry pairs and G delayed digit must remain explicit. Once accepted, SmallPrefixDescent can provide its existing NG outer entries without reproducing their proofs.

A separate constructive proof could validate the two initial/loop/final paths and lift the two-symbol loops by induction. It would establish local histories for the two progressions without claiming actual196 reachability or final-low closure.

No Lean source for either proposal is authored in this package. Root retains new proof allocation and all native gates.

## Reproduction limits

The final JavaScript reproduces the256 comparisons, selected j3..256 counts, graph, SCC periods, exact Boolean support cycle, six terminal-prefix states, pumping paths and sample checks. Counts use exact BigInt; coefficients and state codes remain small exact integers.

The original census is comparison evidence, not source-semantic authority. Direct full checks validate positive witnesses. Absence and all-width existence remain computational until model soundness/completeness and path certificates pass Lean under the unchanged official workflow.
