# Unbounded-width physical B0 family

Status: SOURCE_ONLY_NOT_RUN. The two Lean sources and both complete audits are frozen. No compiler, replay, axiom audit, or native performance claim is made.

## Exact claim

For each natural parameter n, the source constructs eight admissible words and seven exact physical steps:

c -> b -> a -> u -> v -> w -> q -> r.

The widths are n+21, n+21, n+21, n+22, n+22, n+23, n+23, n+23. The modes are nongrowing, nongrowing, growing, nongrowing, growing, nongrowing, nongrowing. The whole accepted NineNineElevenEarlierFiveFourthData is obtained on the identical u,v,w,q,r words. The B0 guards q(3)=9 and carry(v,LV-2)=0 hold. In addition, c is nongrowing, a's reflected first carry is1, b(3)=9, and r begins[9,9,11,9].

The family therefore witnesses arbitrarily large widths in the retained NG A1/nine physical branch. A width lower bound alone cannot exclude this local caller. This is a finite seven-edge family, not an infinite orbit, not an actual196 occurrence, and not a proof about the remaining actual196 branch.

## Word construction

Write P ++ [18]^m ++ reverse(P) for the symmetric word with left prefix P and central block length m. The Lean definition uses Nat indices and width2*length(P)+m.

| Word | Left prefix P | Central block m |
|---|---|---|
| c | [3,14,0,4] | n+13 |
| b | [7,8,1,9,17] | n+11 |
| a | [14,16,3,9,15,18] | n+9 |
| u | [5,12,10,13,5,15,18] | n+8 |
| v | [11,5,2,7,12,11,18,18] | n+6 |
| w | [2,7,7,9,10,5,11,18,18] | n+5 |
| q | [4,14,15,9,0,12,3,18,18,18] | n+3 |
| r | [9,9,11,9,2,4,8,17,18,18,18] | n+1 |

The displayed central blocks are not asserted to be maximal. Some prefixes themselves end in18. This representation intentionally keeps a uniform prefix-extension rule.

## General carry induction

For a prefix p of length k, let lo(0)=0 and
lo(i+1)=(p(i)+lo(i))/10.
Let hi(0)=1 and
hi(j+1)=(p(k-1-j)+hi(j))/10.
The full CarryProfile hypothesis retains both recurrences and lo(k)<=1.

For m>0, the source proves three pointwise statements by induction:
1. At every cut i<=k, the actual carry equals lo(i).
2. At every cut k<i<=k+m, the actual carry equals1.
3. At every cut k+m+j with j<=k, the actual carry equals hi(j).

The central induction uses (18+e)/10=1 for e<=1, then (18+1)/10=1. The right induction starts from the actual central carry1 and uses the same reflected prefix. This establishes all cuts for every m; no parameter samples are used.

## Nongrowing transfer

Assume m>=3 and hi(k)=0. For i<k, the target left coefficient is

(p(i)+lo(i)) mod10 + (p(i)+hi(k-1-i)) mod10.

The next coefficient is17+lo(k). The remaining represented central block has length m-2. The source uses the accepted folded_emission_no_overflow formula, fits both central carry indices, and obtains the right half from exact column-sum symmetry. The target width remains2*k+m.

## Growing transfer

Assume k>0, m>=3 and hi(k)=1. The target head is
(p(0)+lo(0)) mod10+1.
For0<i<k the target coefficient is

(p(i)+lo(i)) mod10 + (p(i-1)+hi(k-i)) mod10.

At i=k it is8+lo(k)+(p(k-1)+1) mod10. The remaining central block has length m-1, and the width increases by1.

The positive-k guard is explicit. The source reuses folded_emission_overflow and folded_delay_update on the same padded word, including the shifted high index. No independent reflected word or carry is selected.

## Concrete seven-edge application

Every concrete finite prefix and low/high table is supplied literally. Closed Fin goals check only those fixed template entries. The general carry theorem and transition theorems handle the arbitrary parameter; the code does not decide a finite range of parameter values.

The central offsets13,11,9,8,6,5,3,1 are positive throughout. Every source offset is at least3. Each word is admissible because its prefix is bounded by18, its head is positive, it is symmetric, and any central coefficient is18.

The final source calls the already accepted physical_nine_nine_eleven_earlier_five_fourth with the exact same four terminal maps. It retains all eight admissibility statements, all seven physical maps, the whole returned history, and the branch guards.

The public unbounded endpoint chooses n=B for an arbitrary requested width bound B. A separate endpoint chooses n=2*B+1, showing that arbitrarily large even oldest widths also occur in the physical family.

## Additional actual-orbit compatibility boundaries

These calculations are recorded in this argument, not asserted as additional Lean endpoints in the selected pair.

For even n, the oldest word has odd width. Its alternating coefficient sum is
2*(3-14+0-4)+18=-12, hence residue10 modulo11.
For odd n, c,b,a,w,q,r have even widths, so the accepted even_symmetric_value_dvd11 API applies. The two odd-width rows u,v have alternating sums-22 and22. Thus the odd-n subfamily is compatible with the single modulo11 condition.

However, the coefficient sum of c is42+18*(n+13), hence its value is6 modulo9 for every n and is divisible by3. The accepted actual step_mod9 recurrence keeps actual196 residues equal to7*2^t modulo9, never divisible by3. Consequently this particular physical family still fails a necessary actual196 condition, including its modulo11-compatible parity subfamily. PI owns the separate exact canonical/clock bridge; this packet adds no duplicate actual196 theorem.

This limitation does not weaken the width-only conclusion: the physical caller, even at arbitrarily large widths, still admits the B0 branch. It also does not exclude arbitrary B0 words whose full-word residues differ from this chosen construction.

## Reuse and custody

The nineteen original dependency records are copied byte-for-byte from the accepted-source closure in the root fixed-witness contract. The fixed-width countermodel itself is not imported or reconstructed. The only fresh modules are the generic Nat-index padding adapter and this family. The resulting graph has21 project nodes and33 project edges, with Std as the sole external edge.

The bounded reuse check inspected Foundation's centered-output helpers, PaperLowCenters.CentralAncestry, and PaperSignedPadding.Carry. Those APIs concern scalar centered encodings, maximal-run ancestry, or list normalization; none supplies this Nat-index seven-edge family. The generic adapter is a representation-specific proof using the existing Foundation emission and symmetry APIs, not a claim of novelty for constant-block carry stabilization.

All current native cohorts, refs, endpoints and original objects remain untouched.
