# Ordinary-nine exits near center

Status: SOURCE_ONLY_UNCOMPILED. P196 remains UNRESOLVED.

The public theorem retains a single admissible row q, its actual forward carry function, a growth step followed by two nongrowth steps, the ordinary-nine entry cuts, uniform smallness of the third emitted row, 和 the supplied exit index i. It introduces no independently selectable carry trace or actual-orbit hypothesis.

Let S = nextColumns q L, Z = nextColumns S (L+1), W = nextColumns Z (L+1), beta = carry S (L+1-(i+1)), gamma = carry Z (L+1-(i+1)). The accepted NineTailStep theorem supplies the exit-2 cuts beta=gamma=0 和 the exit-4 cuts beta=1, gamma=0.

The previous backward q cut is derived internally: reflection at i-1, q(i-1)=9, 和 carry q(L-i)=0 imply carry q(L-(i-1))=(9+0)/10=0. No extra public cut premise is added.

For q(i) <= 4, the actual emission equations give:
- carry q(i+1)=0;
- S(i)=q(i)+10, carry S(i+1)=1;
- Z(i)=2q(i)+beta;
- carry Z(i+1)=(2q(i)+beta+1)/10, with beta<=1.

Under 2i+1<=L, failure of 2i+3<=L forces L=2i+1 or L=2i+2.

At L=2i+1, admissible-center parity excludes exit1. The actual index identity L+1-(i+1)=i+1 makes beta=carry S(i+1)=1, excluding exit2. Exit4 forces beta=1, hence carry Z(i+1)=1, contradicting gamma=0 at that SAME index.

At L=2i+2, reflection gives q(i+1)=q(i). The accepted even-growth center equation gives S(i+1)=2q(i). Both subsequent rows have odd width L+1. Their center equations are Z(i+1)=2*((S(i+1)+carry S(i+1))%10) 和 W(i+1)=2*((Z(i+1)+carry Z(i+1))%10).
- Exit1 gives Z(i+1)=6, carry Z(i+1)=0, then W(i+1)=12, contradicting uniform smallness.
- Exit2 gives Z(i+1)=10, carry Z(i+1)=0, hence carry Z(i+2)=1. The actual index identity L+1-(i+1)=i+2 contradicts gamma=0.
- Exit4 gives S(i+1)=8, carry S(i+1)=1, hence carry S(i+2)=0, contradicting beta=1 at that SAME index.

Exit0 is retained explicitly. The conclusion is q(i)=0 or 2i+3<=L. This does not exclude arbitrary distant exits, establish actual196 occurrence, or resolve P196.
