# Multilayer signed-defect repair under original decimal growth

2027-01-02 Pacific. Paper identities and executed direct integer audit; not Lean-checked, not an all-time existence proof. Reviewed the original Opp9 stack budget and recovery.py, GFFG defect amplification, and subsequent main commits (latest observed 2c0c945b26893fecb589eee186d6df8385087a78). This is a nonlinear multi-layer property repair, not a cap enumeration.

Let U=(u_0,...,u_{w-1}) be a suffix of the actual folded raw word, with nonempty exterior. Define L_i and H_i as ascending and descending carries at the cut before cell i, so A_i=u_i+L_i-10L_{i+1}, B_i=u_i+H_{i+1}-10H_i. Use actual center and exterior ports. Write
    d_i=u_i+u_{w-1-i}-18
    e_i=L_i+H_{w-i}-1
    r_i=A_i+B_{w-1-i}-9=d_i+e_i-10e_{i+1}.
For F the next reflected defect at i equals r_i+r_{w-1-i}. For even-to-odd G, advance the exterior cut one cell. The new suffix has length w-1 and cell i equals A_{i+1}+B_i. Its reflected defect is r_{i+1}+r_{w-1-i}. These identities follow by direct summation.

Suppose the first k reflected pairs have strict endpoints (not 9); their interior is anti-reflected and begins and ends in strict complementary coefficients. For layer i<k put c_i=cat(u_i)+cat(u_{w-1-i})-1, cat(x)=[x>=10], and set d_k=c_k=0. Strict coefficients reset the carries irrespective of incoming bits, so e_{i+1}=e_{w-i}=c_i for i=0..k. The strict inner pair resets both discrepancies to zero; the remaining anti core preserves zero discrepancy since complementary raw coefficients and complementary incoming carries normalize to complementary digits. Consequently even-to-odd G gives
    d'_i=(d_i-9c_i)+(d_{i+1}-9c_{i+1})
for i<k, with all remaining defects zero. The entire shifted suffix is anti-reflected iff d_i=9c_i at EVERY layer (necessity backwards from the terminal zero). Arbitrarily many signed-nine defects can therefore be repaired simultaneously.

## Algebraically synthesized two-layer FG repair

Choose any finite anti-reflected W, including empty, and even source
    P=[6], U=[6,7,2] W [16,16,7].
Split q_i into hi=min(q_i,9), lo=q_i-hi, read hi followed by reversed lo; the source is positive and initially nonpalindromic (outer digits 6,0). Outer two defects are (-5,+5), categories (-1,0). The exact flat ledger yields
    d'_0=2*(-5)-1+0-20*(-1)=9
    d'_1=2*5+(-1)+0-20*0=9.
Actual F: ascending carry at exterior cut zero, even-center carry zero because final coefficient 7, descending carry through outer 6 zero. Genuine head 6 yields 12 with no growth. Normalization gives prefix [12], suffix [12,14] V [13,15], where V is anti-reflected and begins with 4 or 5, ends with 14 or 13 respectively. Interior anti follows because complementary-category pair 7,16 supplies complementary carries into [2]W[16]. The actual central pair emits digits 8 and 7 (ascending carry from 16 is 1, descending inlet 0), so the output is nonpalindromic.

Actual G: head 12 forces growth, emitted least-significant digit 2 differs from new leading 1. Both defects +9 satisfy the multilayer theorem. Advance cut one column: entire suffix becomes anti-reflected. New exterior [3,6], suffix first and last 8,10, true raw center 12 (last 15 receives descending carry 1 and emits 6). Calendar FG, heads 6,12,3. Suffix loses one column; repair gate, not nondepleting return alone.

Empty W gives literal trajectory 66729970770000 -> 66737678762766 -> 133464466436532. Arbitrary W is a finite family identity, not infinite safety.

## Verification and remaining gate

Executed 24,480 W instances (all half-words length 0..3, optional middle nine, and 10,000 deterministic random longer half-words), 48,960 literal steps and 73,440 safe rows. Also 3,000 random multilayer checks of the general defect identity against original decimal arithmetic and actual center. Lean/lake absent; no kernel verification. Serotine AGENT_LIMIT. No Work/Codex. Prior GFFG example's third attempted injection has defects (-1,0) then (1,-1), not the required pair; no third connected renewal or all-time invariant. Next gate: actual odd-to-even injection followed by autonomous flats producing multilayer signed-nine conditions, replenishing lost column. Restricted scalar search with four flats, zero incoming left carry throughout, complementary second-layer categories until final flat found no solution; not general exclusion. Existence remains open.
