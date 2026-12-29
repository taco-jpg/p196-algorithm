# Immediate-zero positive trace

Status: SOURCE_ONLY; independent review and native Lean verification are pending.

The source preserves the entire generic22 and original18 parent contracts. It specializes the existing finite positive-exit witness, retaining its finish index, positive base, every transient state and every recorded edge.

At each predecessor i, matched base0 gives carry U(i+1)=0; upper mismatch gives carry U(i+1)=1. The three reachable transitions have next U values0,10,9 and outgoing carries0,1,1. Both lower-source transitions contradict the retained phase.

At the same positive endpoint e, a matched0 predecessor gives U(e)=base with incoming carry0; an upper predecessor gives U(e)+1=base with incoming carry1. Thus U(e)+carry U(e)=base<=9, forcing carry U(e+1)=0. The missing downstream future ports and complete corridor return remain unresolved.

Accepted197 source is retained for deduplication. Its reflected high-carry exports are reused. No accepted provider compile or replay occurs here.
