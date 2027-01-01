# Balanced DBB with a genuine recurrent-head4 return

2027-01-01 UTC. Addendum to README.md in this directory. Paper proof and executed exact arithmetic, not Lean kernel verification and not an existence proof.

The earlier witnesses restored only the first two coefficients. To improve them, impose the six necessary recurrent head4 states proved in README.md. Use the complete temporal port vector for DBB=GFFGFGF, and the previously realized complete Opp9 target at the fixed cut with low-bit history (0,1,0,0,1,0,1). Invert the last TWO ordinary columns exactly: their initial values are 4,9 and the final value of the second is4. This enforces the genuine left-front advance1 and exact tip4 return, rather than enumerating a fixed physical cap. The inverse relation uses the outgoing low bit, high inlet and emitted high digit to reconstruct each predecessor digit/port, with both endpoint coefficient constraints. There are 196 possible predecessor temporal ports for this target.

From the exterior, process the exact four-head source and target constraints, then compose unrestricted ordinary-column port transitions until one of these inverse target states is reached. For the whole six-state head4 graph the initial port set has84 states; a constructive witness was reached. Restricting to head4 SELF-return gives8 initial ports and still reaches a witness. These are local synthesis operations only; the final witnesses below are independently checked in physical semantics, without relying on completeness of the synthesis.

For any M>=3, the two even-width folded inputs are:

    [13,9,11,15,2,6,4] ++ 9^(M+1) ++ [14,4]
    [13,9,9,9,16,2,6,4] ++ 9^(M+1) ++ [14,4]

Both genuinely undergo DBB, with two left single pops, one right single pop, both fronts advance1, no gap depletion, and odd output center digit5. Exact outputs:

    [13,9,9,12,9,6,12,4] ++ 9^(M+1) ++ [14,9], raw center10
    [13,9,9,9,12,3,3,10,4] ++ 9^(M+1) ++ [14,9], raw center10.

The first advances along an edge in the exact six-state recurrent head4 SCC; the second restores the entire first FOUR ordinary pairs. Both return both facing tips exactly, and increase the actual folded pair count by one. The first macro's complete intermediate gap lengths, right suffix, true center and port pattern are the same as README.md. The new left prefixes are recorded in head4_return.py. The same full-port insertion proof applies at the fixed interior cut for all M>=3. Independent decimal replay of M=3..100 for both new families checked196 concrete seeds, 1372 first-macro transitions and1568 nonpal rows. The arithmetic check also validates all fourteen first-macro insertion identities.

There is a genuine second DBB macro for all M>=8, still with an opposite-port insertion cut. The full fourteen-clock low-bit history for both witnesses is

    0,1,0,0,1,0,1, 0,1,0,1,0,1,0.

The script checks all28 source cut identities for these two fourteen-step histories, including exact center parity and direct integer reverse-add. Thus the fourteen-clock statement is uniform in M>=8 by the same insertion induction. After the second macro the width is even, the gap is M-1 (loss2 relative to start), and the four-head endpoints are respectively

    (13,9,10,5), (13,9,9,14).

Neither endpoint is in the necessary recurrent head4 set. These specific families therefore do not supply a perpetual DBB return. In fact, if DBB continued indefinitely, the head2 projection would remain in its unique recurrent SCC after the displayed initial head, and the head3 projection would eventually remain in the (13,9,9)/(13,9,11) SCC. It cannot leave this SCC and later return; the first witness exits it after two macros. For the second, either head3 later exits this SCC (same contradiction), or the head4 projection remains within the restricted head4 graph, whose unique recurrent SCC contains its initial head and excludes the second macro endpoint. It too cannot leave and later return. This excludes indefinite literal DBB for these witnesses, without excluding a different variable calendar after the second macro.

The constructive next gate is a nonlinear phase-changing head4-compatible stack renewal with a different second macro or a genuinely regenerating second right suffix. The successful head4 self-return resolves the earlier head2-only mismatch for one macro, but not the deeper stack or second-center return. The rank in README.md also excludes arbitrary long stationary common prefixes under a one- or two-macro DBB return.

Reproduce: python3 head4_return.py, with dbb_audit.py in the same directory. Actual execution ended HEAD4_RETURN_PASS. No generic fixed-cap impossibility, all-time existence, Lean acceptance or changed reverse-and-add definitions are claimed.
