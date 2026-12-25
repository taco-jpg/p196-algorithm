# Marker seven: complete-source mod11 和 nearest-centre exclusion

Status: complete Lean source, independently reviewed interfaces pending the final peer report, UNCOMPILED in this task. No native/compiler/replay/audit was launched by this author. No original196 resolution or membership assertion follows from this module.

## Immutable source 和 scope

Final combined source: 104395815bdcad96007a27c03b308a7acdd13b57 (24,098 UTF8 bytes; 618 split lines).
Module: P196.Actual196NongrowthAdjacency.ZeroGapSevenMarkerNearestCentre.

Ordered imports:
1. P196.Actual196NongrowthAdjacency.ZeroGapMarkerCentre
2. P196.Actual196NongrowthAdjacency.ZeroGapNonemptyMarkerFourSeven

Ordered public endpoints, also the only two #print axioms commands:
1. seven_centre_middle_mod11
2. physical_seven_marker_centre_bound

The first endpoint is root-authored block a65112637c2405e4b7f2e6514d5a3998dff8aff9, included byte-exact. The second endpoint 和 its private actual-carry lemmas are authored in the coordinated child lane. The original block 725dbfff4182e4393aca6306d72bb0b209ae8950 和 combined96ea44ba516e23e0634a000fdc653a27825ed5a9 remain preserved. The final delta changes only the proof line
  have hrev : 2*j+3-1-i = k := by dsimp [k]; omega
to
  have hrev : 2*j+3-1-i = k := by dsimp [k] <;> omega
because dsimp can close the reflexive index equality. No statement, import, other proof, table, option, or audit changed.

Earlier actual source checkpoints:
- e3878b84da36b7547f2dc12cc6148d841a46e853: formula definitions 和 complete actual four-column transition.
- 57e1b30a235bec9363b9e129074c6b39addfbd57: complete four/five-column transitions 和 both three-nongrowth contradictions.
- f249932ccf02261108c224a8dcb1af0310959e5b: adds both exact source/growth centre bridges.

## Public mathematical claims

seven_centre_middle_mod11:
For an admissible complete word q of width L=2*j+3, j>=6, prefix q0=q1=q3=9, q2=10, q_i=9 for 4<=i<j, marker q_j=7, 和 11 divides value(q,L), the original middle coefficient satisfies q_(j+1)=5 or16. Admissible odd-centre parity can further eliminate5; the endpoint deliberately exposes the complete-value residue statement.

physical_seven_marker_centre_bound:
For an admissible q with that prefix, j>=6, j<L-4, first low marker q_j<=8 with q_j=7, 和 11 divides the COMPLETE value(q,L), define the SAME successive rows
  g=nextColumns q L, W=nextWidth q L,
  e=nextColumns g W, N=nextWidth g W,
  h=nextColumns e N, k=nextColumns h N, m=nextColumns k N.
Assume the actual terminal carries of e,h,k at N are0 和 every coefficient m_i for i<N is at most9. Then 2*j+4<=L.

The width/clock facts of the first two growths come from the accepted first-marker API. Every later carry belongs to these literal rows. No independent local-edge witnesses, selected extra neighbour, canonical seed, orbit time, or actual196 assumption is inserted.

## Complete-source modulo argument

Write A=q_(j+1). Symmetry specifies the full word from the given left prefix 和 middle triple [7,A,7]. Pointwise on the complete width,
  q + 2*delta_j + 2*delta_(j+2) + 9*delta_(j+1)
    = all9 + delta_2 + delta_(2*j) + A*delta_(j+1).
The Lean proof establishes this identity at every i<L, including the mirrored right prefix. value_congr 和 value_add turn it into an equality of complete polynomial values.

The old accepted utilities for a single coefficient spike, the constant-nine value, 和 10^n modulo11 are reused as short renamed private bodies. The power residue is derived from accepted AstraModular.ten_pow_mod99 through11|99; no absorption/orbit theorem is reproved. The two parity cases of j reduce the complete equality modulo11 to A%11=5. The admissible bound A<=18 yields A=5 or16.

The explicit finite-word proof differs from the accepted single-low-marker centre lemma: this new word has a middle triple [7,A,7] 和 two modified marker coefficients. Divisibility is never inferred from a truncated centre alone.

## Reuse 和 the two remaining widths

Accepted ZeroGapMarkerCentre.first_low_marker_before_centre (source098c0489bfa9c7c5b1a9d36127313806b0f762fb) already supplies2*j+2<=L under the complete-value divisibility premise. The new proof calls it directly.

Accepted ZeroGapMarkerSecondGrowth.first_marker_two_step_output (source da26c656778f0fb9840d203bbe777bd7e12ba71f) supplies the actual widths W=L+1,N=L+2, terminal growth carries1, source low carry c_q(j)=1, g low carry c_g(j)=0, e_j=7, 和 the required e-prefix/nine collar.

Accepted ZeroGapMarkerOutput.first_marker_output_strip supplies g_j=q_j+10=17. Accepted ZeroGapNonemptyMarkerFourSeven.physical_marker_ports (108bac9e49fa6aa22a7d59642bb020e2c28b2934) supplies the SAME e/h/k low carries at j:1,0,0. Its complete port premise is discharged from the same widths, rows, admissibility, clocks 和 final-small assumption.

Only L=2*j+2 和 L=2*j+3 remain to exclude.

### L=2*j+2

The source centre is [7,7]. The actual source carry at j is1; its next carry is0 和 its RIGHT middle output is7. Foundation even_center_overflow gives the grown odd middle g_(j+1)=14. Symmetry 和 the actual g low carry0 then give:
  g centre [17,14,17], with carries after the first 和 middle columns both1.
The actual second growth has
  e centre [7,13,13,7].

The three literal nongrowth rows, using actual starting low carries1,0,0, are
  [7,13,13,7] -> [16,7,7,16]
               -> [12,15,15,12] -> [5,12,12,5].
Thus m_(j+1)=12, contradicting the global final bound.

### L=2*j+3

The new modulo endpoint gives A=5 or16. Admissibility at the original odd centre forces A even, hence A=16. The actual source quotient recurrence at the central coefficient gives the reflected outputs used by first growth; both grown middle coefficients equal14. Therefore
  g centre [17,14,14,17],
  e centre [7,13,10,13,7].

The same three nongrowth rows have central profiles
  [7,13,10,13,7] -> [16,7,2,7,16]
                  -> [12,15,4,15,12] -> [5,11,10,11,5].
Thus m_(j+1)=11, again contradicting the global bound.

## Actual transition formulas, without an independent-edge abstraction

For an admissible even-width row with four central coefficients [A,C,C,A] 和 actual incoming low carry a, define
  p=(A+a)/10, d=(C+p)/10, b=(C+d)/10.
The actual outer/inner outputs are
  (A+a)%10+(A+b)%10,
  (C+p)%10+(C+d)%10.
The proof obtains b by continuing the SAME forward carry through the equal reflected middle coefficient.

For an admissible odd-width row with five central coefficients [A,C,D,C,A],
  p=(A+a)/10, d=(C+p)/10,
  f=(D+d)/10, b=(C+f)/10.
The actual three distinct outputs are
  (A+a)%10+(A+b)%10,
  (C+p)%10+(C+f)%10,
  2*((D+d)%10).
The centre expression calls Foundation odd_center_no_overflow. Every high inlet is identified with an actual forward carry by reflection. No bit is existentially selected.

## Verification boundaries 和 remaining acceptance

All formulas 和 literal branch values were inspected against the original Foundation definitions. The source uses no sorry, admit, native_decide, custom axiom, or unverified dependency. Literal values reduce by ordinary definitional computation; no new finite-state census/table/search was performed. Small scalar/index facts use isolated Omega contexts. All output names are fully qualified DecimalDigits.output to avoid the previously diagnosed imported output-name collision.

This is a source checkpoint, not a kernel acceptance receipt. The canonical one-module/two-endpoint build, first official replay, dependency-identity checks, 和 both axiom audits remain root-owned. Any actual compiler error must be repaired against the preserved exact diagnostic without weakening these public statements.
