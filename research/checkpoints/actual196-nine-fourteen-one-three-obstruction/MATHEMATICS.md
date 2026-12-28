# Exact [9,14,1,3] actual-orbit exclusion — Lean source pending

The source proves six statements, subject to actual Lean compilation. It ends with the carry cut a=1 or v=1 for an actual canonical row [9,14,1+9a,3+9v], a,v<=1, width>=5. This removes only the a=v=0 branch of the preceding terminal-family cover.

For [9,14,1,3], a growing predecessor would begin [18,5+9b,...]. Its third emitted column cannot equal1. The nongrowing predecessor is exactly [4,17,0,1]. Growing into that row is impossible because outer13 limits the second emitted column to13. Its nongrowing predecessor is [2,8,10,0]. A growing predecessor for that row begins [11,6+9b,4+9c], making the fourth emitted column positive. The nongrowing predecessor is [1,4,5,0].

The final row has no admissible incoming word. Nongrowing forces outer0, contradicting Admissible positivity. Growing forces [10,3+9b,2+9c] in the first three predecessor columns, making the fourth emission positive. Every new growing scalar splits all bounded carry bits before using omega, avoiding the symbolic carry-alias issue measured in the earlier two-eleven native failure.

The actual-orbit lifts retain the SAME canonical predecessor at each clock k-1; no separately chosen physical word is substituted. Nongrowing preserves width, so the width>=5 and positive-clock hypotheses remain available at every step. Exact low/high carry vectors are retained in the private profiles and in CHAIN.json.

The two accepted 9/14 source modules supply literal private proof templates only. Their public targets have fourth columns2+9w or2 and are not used as theorems about fourth3. The new module imports only the accepted LychrelDigitSums foundation. Task52 and the terminal-family source are not imports.

No native call or numerical scalar census has been performed for this packet. Source review, compiled theorem acceptance, and resolution of original196 remain distinct.
