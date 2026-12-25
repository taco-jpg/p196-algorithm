# Nine-to-nine fifth7 obstruction

Status: complete raw Lean source; native verification pending. P196 unresolved.

The SAME original nine-clock history with initial fourth9 and row6 fourth9
forces X3=18,X4=16,X5=14 and B4=B5=1. No initial fifth, extra width,
table membership or realization assumption is introduced.

Assume Y6=7. The row5 nongrowth fifth equation with B5=1 forces
Y5=13,C5=0. The preceding nongrowth equation forces Y4=16,C4=0.
The growth equation before that leaves Y3=7 or16. Hence the SAME sixth
growth equation gives Z4>=6: its second residue is7+C3 or6+C3.

Actual C4=0 bounds Z4+E4<10. The row4 sixth nongrowth equation has low
fifth carry1. Actual C5=0 also bounds Z5+E5<10, forcing Z5=9,E5=0.
The next sixth nongrowth equation gives Z6=9.

Under Y6=7, actual B6=0 yields1199->2199 and Y7=17; actual B7=1 then
yields2199->4399. Both future low-fourth carries are0. Their fifth
emissions and the complete terminal-row bound force C7=0.
But the SAME row6 sixth growth gives Z7=9+(7+C6)>=16, contradicting
its actual high cut C7=0.

The physical adapter must derive these future prefix equations inside the
Y6=7 contradiction. The raw21Nat/28-premise source retains actual C4/C5/C7
and all used exact emissions. Eight private helpers have at most4 natural
parameters; the public composition has zero omega calls.

This explains four savedaf24 removed tuples:(9,2,9,7),(9,4,9,7),
(9,6,9,7),(9,8,9,7). The Lean proof does not assume those records.
No enumeration was repeated. Independent review, strict compile, official
same-object replay, full imported audit and physical bridge remain pending.
