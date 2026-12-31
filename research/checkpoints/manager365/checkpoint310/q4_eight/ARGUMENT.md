# SAME q3 = 10 / q4 = 8: a new incoming restriction and its first-exit consequence

Status: COMPLETE SOURCE AND AUDIT SPECIFICATION, UNCOMPILED. No native execution, new provider proof, finite word search, table enlargement, or actual occurrence is claimed.

## Selected statement

The raw module proves eight_entry_not_fifteen, eight_entry_fifth_cases, eight_entry_existing_exit, and eight_entry_first_exit_data under EightEntrySystem. The actual module retains the complete previous ActualTenBoundaryHistory and all nine original caller inputs. Its new field is conditional on the same selected q4 = 8 branch.

The new conclusions are:
- The same u5 is not 15; hence 16 <= u5 <= 18.
- u5 = 16 or u5 = 18 supplies a genuine GrowingCoupledLowExit at column 5.
- u5 = 17 forces q5 = 10, h5 = p5 = g5 = h6 = p6 = g6 = 9, the complete growing nine states at 5 and 6, and the two correlated q6 alternatives 8/17.
- For any supplied first exit j = 3+k with k >= 1 and the full supplied before-states, either k = 2 and u5 is 16/18, or k >= 4 and u5 = 17. In particular k = 3 is excluded.

This does not exclude q4 = 8 itself. The disjunctions are necessary conditions, not existence certificates.

## Exact same history

Use q = columnSum w W. The existing actual result supplies:
- w at t-5, v at t-6, u at t-7, r at t-8, a at t-9;
- their canonical records, actual step equalities, complete digit or coefficient maps, and original FwdW3 memberships;
- q prefix [12,1,17,10,8], v prefix [6,0,18,14,13], u prefix [3,0,9,7,6], r prefix [1,10,9,3,3];
- a prefix [10,18,0] or [10,18,9], with the full GrowingTenJoin alternatives;
- the same growing q-to-h map, two nongrowing h-to-p-to-g maps, the entire SourceGuard for g, and the same nine state at column 4.

The relation a -> r grows from L to W = L+1; r -> u -> v -> q stays at W. The existing q -> h map has P = W+1. No ancestor is replaced or independently allocated.

Write c_x(i) for carry x i and beta_x(i) for carry x(width-i). The complete nongrowing equation is

  y_i + 10*(c_x(i+1)+beta_x(i))
    = 2*x_i + c_x(i)+beta_x(i+1).

The growing equation is

  y_i + 10*(c_x(i+1)+beta_x(i-1))
    = x_i+x_(i-1)+c_x(i)+beta_x(i).

Both reflected and forward recurrences are retained. They are not replaced by independently bounded inlet variables.

## Upper ports at column 5

The actual h prefix [3,4,9,9,9], the same h-to-p map, and p3 = p4 = g4 = 9 imply

  c_h(5)=0, beta_h(5)=1, c_p(5)=0, beta_p(5)=1.

The proof obtains p0=6, p1=9, p2=9 from the same map and admissibility, then computes the low p carry. This prevents an unsupported choice of upper-row port orientation.

## Why u5 = 15 is impossible

EarlierTenPorts gives r5 = 7 and beta_r(6)=1. The same u/v/q maps force q5=1, beta_u(6)=beta_v(6)=0, and h5=p5=g5=9. At column 6 the genuine growing equation and the h/p reflected ports force q6=8 or17.

If q6=8, the same three nongrowing maps give v6=3, u6=1, r6=10 and c_r(7)=beta_r(7)=1. The retained GrowingTenJoin alternatives for a5, followed by the true a-to-r equations at 6 and 7, imply r7<=13. But a nongrowing column with both r inlets equal to1 and a nonnegative output requires r7>=14. This is a contradiction.

If q6=17, those maps give v6=8, u6=3, r6=11, c_r(7)=beta_r(7)=1, and beta_u(7)=1. The r-to-u equation with both r inlets1 gives u7<=8. The actual reflected u recurrence with beta_u(7)=1 requires u7>=9. This is a contradiction.

Only the already retained a/r/u/v/q words are used.

## The surviving fifth-column alternatives

The a-to-r equation and the retained a5 low/high alternatives imply r5 <= r6+1. This is the useful upstream constraint at the next cut.

For u5=16, it forces beta_u(6)=1. The complete maps and full SourceGuard then give:

| q5 | h5 | p5 | g5 | retained correlation |
|---|---|---|---|---|
| 7 | 15 | 10+beta_h(6) | 2*beta_h(6)+beta_p(6) | g5<=3 |
| 8 | 16 | 12 | 4 | beta_h(6)=beta_p(6)=0 |

The theorem leaves both necessary subcases explicit; it does not assert that either has a complete actual realization.

For u5=18, the same bound forces beta_u(6)=beta_v(6)=1. Thus q5=16, h5=15, p5=10+beta_h(6), and g5=2*beta_h(6)+beta_p(6)<=3.

For u5=17, the initial scalar alternatives are q5=9 or10. The q5=9 option would have h5=17, beta_h(6)=0 and beta_q(6)=0. The next true growing equation would then force q6=0, which is incompatible with the same v-to-q cell whose low inlet is1 and reflected inlet is0. Therefore q5=10. The exact growing equation at 6 and the same h/p ports force h6=p6=g6=9 and q6=8/17 with their actual outgoing/reflected bits.

The SourceGuard step supplies the complete low-exit or continued-nine predicates. It is used at the actual indices 4->5 and, in the continued case, 5->6.

## The supplied first exit is unchanged

The first-exit theorem takes the existing k, existing GrowingCoupledLowExit at 3+k, and every existing before-state. It does not introduce a replacement least index.

The known nine at 4 excludes k=1. A low exit at 5 excludes k>2 because before would give g5=9. In the u5=17 case, the nines at 5 and6 exclude k=2 and3. Every physical reflected port, first-return endpoint, and conditional PostReturn clause in the old result remains retained.

## Original caller and room

The final endpoint has exactly the original nine arguments:
t, P, d, p, g, ht, old, fourth, start.

The pointwise helper reads Output349Digits d P from that same returned result. It is not an added original caller hypothesis.

The raw interior room 8<L is proved internally from the retained L>=7, W=L+1, P=W+1 and the genuine nine state at 4. L=7 or8 would place that state at the two forbidden physical centers. The actual age, all widths, and all same-canonical witnesses are unchanged. No artificial age is substituted.

## Remaining mathematical obligation

The whole q4=8 branch remains open. Its current necessary alternatives are:
1. a first low exit at 5 with u5=16 or18;
2. u5=17 with the nine band still present at6, q5=10, q6=8/17, and a first exit at7 or later.

Neither the earlier a/r cut nor this new restriction determines a contradiction at the later least return. In particular, the retained inner reflected carries and the actual return/center ports have not been forced to an inconsistent joint value. No monotonicity, periodic reset, additional seed membership, or independent inlet is assumed. The original chronological/FwdW3 hypotheses are retained, but no new seed-specific exclusion from them is claimed.

## Verification boundary

All Lean proof bodies and complete public/imported audit requests are present. The audit has 188 declarations, 1422 ordered arguments, and 103 full definition-body checks, including the literal inherited 172/1272/95 specification. These are source requests, not executed Lean outputs.

The exact published restriction-only drafts are preserved. The only failed custody comparison was an inverse-assembler omission of one separating newline; the selected source never changed in response. It is corrected in inverse metadata and retained in the history.
