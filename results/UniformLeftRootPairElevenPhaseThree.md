# Root pair eleven: corrected third-cell restriction

For the original rotation-zero returning LEFT cap, width at least three and root penultimate eleven, the corrected target domain is `[0,2,4,6,9,11,13,15]`.
The first opening equation retains its actual incoming carry: `z1 = 1 + (w0+k0)/10 + (w0+1)%10`.
The prior uncompiled alphabet `[1,3,5,7,10,12,14,16]` omitted that carry and is not retained as a theorem claim.
All three actual opening edges, their shared physical carries, the checked phase-three last-cell domain, and the complete original row checker remain in use.
The generic three-edge draft already admits the explicit local sequence `(11,2) → (2,4) → (4,8) → (4,12)` with all displayed prefix values zero; a separate Lean counterexample draft preserves this correction.
Actual failed-build diagnostics remain at f91cb4b2cc5836b7e80fdb339a73c1e9320f4ffc; corrected compilation and official replay are pending.
The local sequence is not asserted to extend to a full returning cap.
No cap or Lychrel witness is claimed, and P196 remains unresolved.
