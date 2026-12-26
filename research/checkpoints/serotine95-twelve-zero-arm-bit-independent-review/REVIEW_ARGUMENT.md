# Independent selector review

Reviewed pair: 42b75e8933d6263b8e2776c690ed198e73ef0bdb. Status: SOURCE_API_PASS_NATIVE_PENDING. R126 authored the source; Incoming independently reviewed the actual pair. No source/audit change or native execution occurred.

## Both corrected paths

| r | First predecessor | Second predecessor | Third prefix | Global contradiction |
|---|---|---|---|---|
|0|[6,0,9,10]|[3,0,4,15]|[1,10,1]|10 <= 3|
|1|[6,0,14,9]|[3,0,7,4]|[1,10,3]|10 <= 5|

## Source, mathematics and API findings

### 1. scope

Both public endpoints retain SAME Canonical (orbit 196 k) d W, k >= 3 and W >= 5. The selector retains three bit bounds plus a <= c and e <= c; no occurrence is asserted.

### 2. both zero arms

The actual cut r=carry p 3 retains both [6,0,9,10] and [6,0,14,9], including their distinct five low/reflected cuts. The rejected single-arm claim is not used.

### 3. scalar counterexample

The ordinary-decide conjunction NgCell 14 0 1 9 1 1 and NgCell 9 1 1 0 1 1 verifies the omitted local branch; it is not an original196 occurrence.

### 4. outer12 clock

A growing output has outer coefficient at most10, so outer12 forces nongrowth. The actual predecessor's nextWidth equation then gives L=W.

### 5. six zero clock

Growing outer6 forces preceding outer15, whose reflected residue contributes5 or6 to the next inner output. Second output0 is impossible; the nongrowing predecessor is [3,0,4+3r,15-11r].

### 6. three zero clock

Growing outer3 forces preceding outer12, contributing2 or3 to the next inner output. Second output0 again forces nongrowth and yields prefix [1,10,1+2r].

### 7. global same row

The accepted Global theorem is applied to that SAME canonical third predecessor. Its positive-second clause gives10 <= (1+2r)+2, contradictory for r=0 and r=1. Prefix[1,10] alone is never banned.

### 8. time guards

k>=3 supplies positive time for the three actual pullbacks. Global permits the resulting time(k-1-1)-1 including zero; no missing predecessor is assumed.

### 9. width and indices

W>=5 gives initial predecessor L>=4; every cell0..3 is in range. Nongrowth restores widthW before the next actual pullback. Reflected natural-subtraction indices remain actual bounded cuts.

### 10. a equals c

If a=0, the third cell has low inlet0/reflected inlet1 and excludes output18, so c=0. If a=1, a<=c<=1 gives c=1. Neither zero-arm carry is dropped.

### 11. a zero contradiction

With a=0, c=e=0. The first public endpoint excludes the exact same [12,1,9,0] target, using both histories. Consequently a=c=1.

### 12. same final witness

The returned p is the actual_predecessor witness chosen before bit selection. Its canonical value, admissibility, width, nongrowth and all nextColumns equalities are preserved.

### 13. final cuts

The selected SAME predecessor is [6,5,9,4e] with low cuts[0,0,0,0,0] and reflected cuts[0,0,0,0,e]. Both remaining e bits are permitted; no stronger selector is claimed.

### 14. reuse status

Nineteen private declarations match their disclosed actual donor files. The genuine2d95 review is source-only evidence;2ab1 is a source-only text donor. Only accepted Foundation and Global are imported.

### 15. audit and safeguards

Raw full types match their audits at233/1081 bytes; trimmed types227/1075. Full caller counts10/18, exact application order, FQN prints and namespace placement match. Strict options remain intact; no placeholder or unjustified axiom appears.

### 16. verification limit

95 executed source/API checks pass, including760 bounded assignments for six new scalar cells. This is an independent SOURCE_API_PASS_NATIVE_PENDING review, with no source edit or native acceptance.

No future caller from a pending TenTwelve frontier is included. P196 remains unresolved.
