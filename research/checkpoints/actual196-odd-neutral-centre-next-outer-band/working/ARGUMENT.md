# Odd neutral centre: next actual band

Status: PAPER_ARGUMENT_AND_LEAN_SOURCE_ONLY; native compile/replay/audit NOT_RUN. The complete original parent conclusion remains FIRST in both actual endpoints. No additional width, room, clock or occurrence premise is added.

Assume the original NonfullBActualHistory, L=2h+1, E(h)=0, O(h)=10. Receiver's source61b213 gives G(h)=14, G(h-1)=10, lowG(h-1)=1 and U(h)=7/lowU(h)=0 or U(h)=16/lowU(h)=1, with U width2h. Both central U alternatives remain.

At h-2 the SAME three whole nongrowing maps and global D alphabet give exactly:
- D0, E10, O5, G12, ordinary E/O/G cuts0/0/0;
- D11, E15, O7, G13, ordinary E/O/G cuts1/1/0.

If the first arm holds, reflection of those SAME rows fixes the next inward high cuts at h+3 to1/0/1. The original next three cells at h-3 then force G(h-3)=0. This is incompatible with the actual U growth equations.

Write x=U(h-2), y=U(h-3), z=U(h-4), a=carryU(h-2), b=carryU(h-1), p=carryU(h-3), f=carryU(h+2), g=carryU(h+3), q=carryU(h+4). The central G10 equation gives x+b=3+10f. The next maps give12+10(b+g)=x+y+a+f and10(a+q)=y+z+p+g. Original carry recurrences give b=floor((x+a)/10), a=floor((y+p)/10), g=floor((y+f)/10), q=floor((z+g)/10). The last zero equation is a sum of two nonnegative residues, so y+p=10a. The bit bounds and central/twelve equations are then inconsistent. This is the exact20-argument arithmetic theorem twelve_followed_zero_impossible.

Consequently the second arm holds. Its G13 equation plus y<=18 forces x3, y9, a1, b0, p1, f0, g0. This is the exact17-argument theorem thirteen_forces_opposite_nine. Thus the actual conclusion is D(h-2)=11,E15,O7,G13, U(h-2)=3 and U(h-3)=9 with true opposite ordinary/reflected cuts1/0. The prior D(h-1)=11 remains in the retained parent.

True SAME-U growth indices, with source width2h:
- output h-1 uses ordinary NEXT h and high endpoint h+2; reflected incoming h+1;
- output h-2 uses ordinary NEXT h-1 and high endpoint h+3; reflected incoming h+2;
- output h-3 uses ordinary NEXT h-2 and high endpoint h+4; reflected incoming h+3.
All room follows from the original m>=4 and L>=2m+9, giving h>=8.

The finite checker records only the six bounded solutions of the second-map arithmetic before using the third-map contradiction. It is computational evidence, not a Lean proof, does not expand the frozen inverse graph, and does not classify full orbit completions.

Pending: independent actual source/own-API review; genuine Lean compilation, default replay and full type/axiom audit. The actual bridge imports the uncompiled original centre chain, while the arithmetic core imports Std alone. No native admission or conjecture resolution is claimed. Next centre analysis may use the forced opposite9 at h-3, retaining both central U alternatives.
