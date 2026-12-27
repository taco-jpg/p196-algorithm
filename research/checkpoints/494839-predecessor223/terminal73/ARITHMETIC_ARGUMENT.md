# Terminal73 arithmetic argument

Lean source: cf44b9b81c4762be6350d3f1994fa0436f9ca074. Native verification remains pending.

Fix the SAME witness capsB width rows=true, width≥2, b∈{0,80,160}.
Known heads at73–77 are11,4,10,1,3. Write the actual pairs at73–76
as[11,x],[4,y],[10,z],[1,w], with x,y,z,w∈{0,…,18}.
Let e_s be the actual omitted suffix carry
(norm ((rows.getD (b+s) []).drop 2).reverse (scalarCarry (b+s))).2.
The accepted partial-edge theorem gives e_s∈{0,1}.

The actual edges imply

    floor((x+e73)/10)=1,
    y=(x+1) mod10+(x+e73) mod10,
    z=y mod10+4+floor((y+e74)/10),
    floor((z+e75)/10)=1,
    w=(z+1) mod10+(z+e75) mod10,
    w mod10+floor((w+e76)/10)=2.

The first three edges consume no cell. Phase76 consumes one cell and
leaves the nonempty observed singleton[3] at77.

The phase74 equation gives4≤z≤14. The phase75 head forces z+e75≥10.
At z=9, e75=1 和 w=0. Otherwise10≤z≤14 and w=2z+e75−19.
Hence0≤w≤10. The last equation forces w=2: for w≤8 its quotient
is0; at w=9 its left side is9 or10; at w=10 its left side is1.

Thus z=9 is excluded, and2z+e75=21 gives z=10,e75=1.
Next y mod10+floor((y+e74)/10)=6. For y≤8 the quotient is0,
forcing y=6; at y=9 the left side is9 or10; for y≥10 the quotient
is1, forcing y=15.

Finally x+e73≥10. The case x=9,e73=1 gives y=0, impossible.
For x≥10, y=2x+e73−19. Thus y=6 gives x=12,e73=1,
while y=15 gives x=17,e73=0.

| Phase | Actual pair |
|---|---|
|73|[11,12] or[11,17]|
|74|[4,6] or[4,15]|
|75|[10,10]|
|76|[1,2]|

The actual depth-two inlet at73 is1 in the first alternative 和0 in the
second. At75 it is1. No canonical53-entry assumption is needed.

## Failed shortcut

Without earlier-row information, the final equation also permits w=11:
partialEdgeB76[1,11][3]0=true. The old singleton backward certificate
was false over all19 second coefficients. Source834cc is retained as
FAILED_SOURCE_SPECIFICATION, never compiled.

The repair keeps weak76={2,11} 和 weak75={10,15}, derives the phase74
domain, then follows the SAME actual74 和75 edges forward to recover
strong75/76. singleton76_counterexample records the failed local shortcut;
it does not assert a complete caps cycle.

The one-time finite result7711c48ad4491c09bb14aab83efd6c0b52ffe4d0
agrees with these alternatives. Exact Lean compilation 和 eight printed
axiom audits remain pending. P196 和 caps-cycle existence remain unresolved.
