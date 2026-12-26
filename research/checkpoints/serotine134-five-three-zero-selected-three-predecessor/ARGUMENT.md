# Selected third columns on the existing actual [5,3,0] history

## Public result

The new full1 theorem `P196.Actual196NongrowthAdjacency.FiveThreeZeroSelectedThreePredecessorProfile.actual196_five_three_zero_selected_three_predecessor_profile` keeps the original
nine callers of R126's actual-history composition. The clock premise remains
`3 ≤ k`, the supplied canonical width premise remains `5 ≤ W`,
and the supplied actual prefix remains [5,3,0].

The conclusion derives W>=7 and V>=6. It preserves the same three canonical
ancestors, their admissibility, growth modes, next widths and all complete
column joins. It extends the middle q prefix to [1,5,9], fixes its actual
third carry to0, and extends both q carry arrays to four entries. For the
same oldest growing v it retains the original second-column disjunction
literally, then supplies the full selected a/c/h third-column profile and
the V=6 reflected-cut equality.

No new predecessor is constructed. The old history provider is called
once and the selected-third provider is called once. No scalar theorem,
enumeration, accepted proof body or additional history premise is added.

## Exact same history

| Row | Canonical orbit time | Width | Mode | Complete outgoing join |
|---|---|---|---|---|
| r | k-1 | W | nongrowing | nextColumns of columnSum r W equals columnSum d W at every i<W |
| q | k-2 | W | nongrowing | nextColumns of columnSum q W equals columnSum r W at every i<W |
| v | k-3 | V | growing | nextColumns of columnSum v V equals columnSum q W at every i<W |

The old provider returns V+1=W and V=W-1. Both identities remain explicit.
The new consumer performs no subtraction rewrite or canonical re-selection;
it returns the canonical facts exactly as supplied.

The complete r prefix remains [2,11,9], with low carries [0,0,1,1] and
reflected carries [0,1,1,1]. This row is a necessary actual ancestor supplied
by the earlier theorem. Its prefix is not assumed impossible.

The q prefix is strengthened from [1,5] to [1,5,9]. Its low array is
strengthened from [0,0,0] to [0,0,0,0], and its reflected array from [0,0,1]
to [0,0,1,1]. Each earlier coordinate remains the corresponding prefix of
the longer equality. The explicit q third-carry equality is also returned.

The original v disjunction, covering [10,4] and [10,13] together with its
complete original carry facts, is retained byte-for-byte in the new public
type. The appended selected profile returns witnesses a,c,h<=1,
v prefix [10,4+9*a,5+9*c], low [0,1,a,c], reflected [1,a,c,h], and
V=6 implies h=c. No value of a or c is silently selected.

## Applying the generic selected theorem

The first public application is:

```text
actual196_five_three_zero_three_predecessor_profile
  k W d hk hcanon hW h0 h1 h2
```

The selected-third application uses these exact functions and widths:

```text
v_generic = columnSum v V
q_generic = columnSum q W
V_generic = V
Q_generic = W
```

Its admissibility premises are the returned hva and hqa. Its growing
next-width premise and complete v-to-q join are the returned hvwidth and
hvcols. No isolated prefix equality is substituted for that full join.

To supply the three emitted values, the new proof projects 2,11,9 from
the SAME r prefix and composes each equality with hqcols at indices0,1,2.
These are equality transports through the existing q-to-r join, not new
digit recurrences. The original returned W>=6 makes all three indices
valid.

The selected provider asks for `4 ≤ nextWidth (columnSum q W) W`.
The returned q next-width equality rewrites this goal to 4<=W.
The explicit proof uses the closed inequality4<=6 followed by the already
returned hW6. It adds no caller guard.

The selected provider then returns V>=6, W>=7 and the complete selected
third-column data. The consumer combines those stronger data with the
unchanged original canonical history. The full constructor contains34
output predicates and7 existential witnesses. Here the complete retained
old growing disjunction counts as one predicate; neither of its alternatives
is flattened away.

## Complete field accounting

HISTORY_FIELD_TRANSPORT.json maps all26 original history predicates.
Only two lower bounds are strengthened, three arrays gain their next
coordinate, and the selected q-carry equality and seven selected-tail
predicates are added. All other original fields, including the complete
growing disjunction, are unchanged.

SELECTED_FIELD_TRANSPORT.json maps all19 generic selected predicates to
their exact instantiated actual-history fields. The only textual binder
normalization in that comparison is the explicit Nat annotation on the
existing universal index. Actual functions, widths and reflected indices
are not changed.

PUBLIC_APPLICATIONS.json records the complete9- and12-argument applications,
the three r-prefix coordinate projections, the complete q-to-r join and
the explicit width-guard proof. TYPE_EXTENSION_DELTA.json stores all six
full forward/inverse interface frames. This is a new consumer statement;
the provider's old public type and source are not edited.

## Provider review and native limits

The original actual-history provider is paired at
`ba57343d1da0411e2595abb09625d5c8b70e302f`. Its complete source and audit
were read and authenticated. R126 reports that only the paired source and
inline author checks are complete; its full documentation and genuine
source review were unfinished when this packet was prepared. Incoming is
assigned that review, but the measured OneSeven binder repair takes
priority. No completed provider approval is inferred.

The selected-third provider is paired at
`526ccd39e20c07d135dcb949436f17a146cfc176`. Root's actual genuine review
is `ef3d44c4171e210dcc3f68acb1384f964d0ccf1d`, sealed at
`3dfcb2eebe490ca6c08b84b4f0d7feaec21fa0f8`. Its full report was read and
hash-authenticated at that final snapshot. It reports source/API PASS and
native pending. R134 authored that provider; the independent review is
Root's, not this author packet.

Both direct providers and the new consumer remain native pending.
The transitive ZeroGapTwoElevenIncomingClock has historical acceptance,
but its portable original object custody remains unresolved. Root owns
that custody request. This packet proposes no original acquisition,
rebuild, intake or validator invocation.

The new source is outside the native cohorts. It does not change current
or planned selections, accepted-module exclusions, archives, intake state
or refs.

## Verification record

The source and audit contain the same full2746-byte raw type and the same
nine ordered callers. The trimmed type is2740 bytes. The exact public
maps, hash aliases and paired origins are in API_BINDINGS.json.

The author checker records236 static passes and zero static failures.
The portable reproducer repeats only those text, hash, interface and
field-transport checks. Its initial run had one false metadata failure:
the current Root report uses git_blob_sha1 while the initial checker
read only git_blob. CHECKER_CORRECTION.json preserves the original result
and exact reversible helper correction. The correction accepts either
documented alias and rejects conflicting dual aliases. No candidate
source, public type or audit changed.

The source has no private declarations. There are zero new scalar proofs
or enumerations, accepted-proof executions, native commands, original
endpoint requests, binary reads, production intakes, validators or ref
actions. The unfinished provider review and custody/native prerequisites
remain separate dependency blockers despite the passing static checks.
