# Actual one-five maximal-third bounds and positive-fourth selection

SOURCE_ONLY_UNCOMPILED. P196 remains undecided. This packet contains four complete Lean statements 和 an expanded imported audit; no native execution is claimed.

## Mathematical statements

For an admissible physical input of width at least4 whose next columns begin [1,5], the next third column is at most14. If that third column equals14, the fourth column is at most9. The actual-orbit lift applies these same bounds to the supplied Canonical row of orbit196 at width at least5.

For an actual row [2,11,9,U] with U>0, the complete predecessor theorem retains the SAME canonical predecessor p at clock k-1 和 width W. It is nongrowing, has prefix [1,5,9,x], has low carries [0,0,0,0,a] 和 reflected carries [0,0,1,1,b], 和 retains the entire nextWidth equality, pointwise nextColumns join, strict clock inequality, bounds 和 quotient equations:
a=x/10, 1=(x+b)/10, U+10(a+1)=2x+b.

For target fourth U=1+7u with u<=1, the same actual predecessor has fourth10+4u, low fourth carry1, 和 reflected fourth carry1-u. Both u=0 和 u=1 are retained: target1 gives source10 with reflected carry1; target8 gives source14 with reflected carry0.

## Proof structure

Incoming outer1 forces the growing width branch. Its source head is10 with low carry1. Writing the reflected second bit as a, the second source column is4+9a 和 the low third carry is a. The third emission is
(x+a)%10+(4+9a+b)%10.
Each remainder is bounded directly, giving the universal upper bound14. Equality14, together with the retained reflected quotient b=(x+c)/10, forces a=0,b=1,x=9,c=1. The reflected contribution to the fourth emission is then (9+1)%10=0, so the fourth emission is at most9.

The Task19 parent retains both predecessor third columns9+5s. The positive-fourth proof applies the new actual bound to that SAME p, without selecting a new witness. If s=1, its third is14, so its fourth x<=9. The retained equation1=(x+b)/10 forces x=9,b=1; a=(x+s)/10 gives a=1. The retained fourth emission then gives U=0, contradicting the explicit U>0 hypothesis. Thus s=0. The zero-fourth s=1 boundary remains present in the scalar evidence 和 is not excluded by this result.

The exact U=1/8 specialization uses the same fourth quotient equations, yielding x=10+4u,a=1,b=1-u. No assumption identifies the distinct clocks of earlier conditional return ports.

## Provenance and verification

Nine private utilities are literal reuse from OneSixHighThirdIncomingBound. The one-five second scalar is literal reuse from Root's OneFiveNineGrowingIncoming. The imported Task19 source is the minimally corrected Std-only source2d06f1e02e00d5baf74dbf5e2ee0f155f152b2e9; its five public statements 和 audit are unchanged. The correction replaces unavailable norm_num with omega at the closed central contradiction.

The author checker passes53/0, including complete source/audit types, callers, exact dependencies, same-witness transport 和 finite scalar checks of the displayed equations. This count is separate from genuine review 和 native compilation. There is no graph or orbit census.

The13889-byte source was recovered exactly after a shared runtime reset. Its whole pre-reset SHA256/Git blob pins matched before it was published. All earlier sealed checkpoints remain unchanged.

## Remaining obligations

The full corrected NG-F return history leading to each conditional port is not supplied by this packet. Neither [2,11,9,1] nor [2,11,9,8] is globally excluded. The complete B alternatives remain unresolved, 和 no induction closure or proof of P196 is claimed.
