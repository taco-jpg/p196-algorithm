# The (10,0,12) incoming fourth-coordinate restriction

The public theorem retains bounded(E,X,Y,Z,c20,c21), movingCompatible on those same six inputs, and the exact coordinate premises V=10, K=0, x=12. Its conclusion is y in [0,1,2,9]. It imports only the frozen TwoEdgeArithmetic source.

## Symbolic reductions

1. Boundedness gives h2=(Z+c20)/10<=1 and h1=(Y+h2)/10<=1. For E=6 or15, the defining V equation with V=10 forces X=4 or13.
2. The coordinate definitions give a<=18 and d<=18, hence H=(d+c21)/10<=1. V=10 gives ell=1. K=0 forces a+H<=9; x=12 excludes a=9, so 2a+1+H=12. Therefore a=5 and H=1.
3. Substituting E in {6,15} and X in {4,13} into the defining a equation forces Y=1 or10. The original lower carry l1=(X+E/10)/10 is at most1.
4. For Y=1, l2=0 and d=Z%10+1+h2. H=1 restricts d to9,10,11. Values9 and10 give y=9 or0/1. Value11 gives y=2, except c21=1 would give3. That exceptional case forces Z=9 and c20=1; l3=0, so the original third movingCompatible conjunct forbids it.
5. For Y=10, l2=1 and d=(Z+1)%10+h2. H=1 forces d=9 or10, giving y=9 or0/1.

The source expresses these arguments as four small arithmetic helpers and one public composition. It performs no saved-image enumeration, transition-model evaluation or native invocation. The saved image f9e52 is background provenance only and is not imported, evaluated or required by the proof.

Status: NOT_INVOKED. No compiled object or axiom result is claimed. The frozen finite40 and active Native103 sources are unchanged.
