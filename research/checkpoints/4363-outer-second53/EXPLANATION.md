# Original53..57 joint-trace arithmetic

Current status: the [canonical report](../../../reports/W20ScalarT240OuterSecondDomains.md) and separate [integration receipt](../../../reports/research/W20ScalarT240OuterSecondDomains/integration-verification.json) record the completed publication follow-through. The active [finite proof](../../../lean/P196/W20ScalarT240/OuterSecond53Finite.lean) and [actual-cap consumer](../../../lean/P196/W20ScalarT240/OuterSecond53.lean) own the statements below.

Historical first-gate observation, retained: Lean-verified mathematics: source6a38fd47827958cdb56e84e84193ee3860acf9be, run51577645546,3fresh official replays and9endpoint audits. Publication maintenance is being repaired separately. This is not a cap or P196 certificate. The argument applies separately at offsets80 and160, using equal original ports, without equating actual cap rows.

For observed prefixes \([12,y]\to[5,v]\to[7,w]\to[14,z]\to[8]\), let \(c_0,\ldots,c_3\) be the actual inward carries. Original partialEdgeB and required heads imply
\[
\left\lfloor(y+c_0)/10\right\rfloor=1,\quad
v=(y+1)\bmod10+(y+c_0)\bmod10,
\]
\[
w=v\bmod10+5+\left\lfloor(v+c_1)/10\right\rfloor,\quad
\left\lfloor(w+c_2)/10\right\rfloor=0,\quad z=2w+c_2,
\]
\[
(z+1)\bmod10+4+\left\lfloor(z+c_3)/10\right\rfloor=8.
\]
The moving consumed coefficient at56 remains8. Since \(w\ge5\), the actual coefficient bounds give \(10\le z\le18\). Thus the last quotient is1, independently of \(c_3\), and the last equation gives \(z=12\). Hence \(w=6,c_2=0\).

The54 equation with \(0\le v\le18\) now gives exactly \(v=1\) or10, with either binary \(c_1\) permitted. At53 the boundary \(y=9,c_0=1\) gives \(v=0\), so is excluded. Otherwise \(10\le y\le18\) and \(v=2y+c_0-19\), forcing \((y,c_0)=(10,0)\) or \((14,1)\).

Consequently the actual prefixes at55 and56 are[7,6] and[14,12], and the actual inward carry at55 is0. The four-edge relaxation leaves54/56 inlets independently free. The endpoint two_relaxed_witnesses checks both branches for every binary choice of those two inlets. It does not construct complete caps.

The saved diagnostic merges by(root,prefix); its displayed carries are representatives, not uniqueness evidence. The rejected all-three-zero draft is preserved, and no false clause was emitted.

The arithmetic above corresponds to `trace_domain_four_edges`, `middle_prefixes_four_edges`, `two_relaxed_witnesses` and `caps_second_trace`; `caps_second_domain` is the registered projection. This source has no remaining Lean gap for those stated conditional consequences. External diagnostic equivalence and numerical run counts remain separately recorded in the [checkpoint](CHECKPOINT.md).
