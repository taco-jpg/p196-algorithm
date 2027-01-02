# Actual reduced-ray two-defect handoff

2027-01-02. **A finite, genuine same-root handoff, not an infinite recurrence or a Lychrel seed.** One opposite pair of reduced-ray defects annihilates at the same physical GF macro at which another opposite pair is born at a different site. This is distinct from an isolated singleton or a separate unlinked packet experiment.

## Original arithmetic and source

Use [StrictGFReducedRay.lean](../strict-gf-autonomous-reduced-ray/StrictGFReducedRay.lean), exact verified blob `be82078422859bfb97cbe464385f28833ea59fc1`, and its original strict GF deficit provider. All words here are LSD first. For a padded ray word D of length m let J(D) be the ordinary normalization of
```
10^m + 11 value(D) + 2.
```
In length m+1, put q_i=j_i+j_(m-i), where j are the actual normalized J digits, and e_0=0, e_(i+1)=floor((q_i+e_i)/10). Then the exact next reduced word is
```
Dnext_i = q_i - 9 e_(m+1-i).
```
The verified provider proves that the initial original positive integer corresponding to J is
```
N0=Gnum(J,m+1)=10^(m+3)-10 J-2,
```
and its two actual clocks are G then F with endpoint Gnum(J(Dnext),m+2) whenever the *physical reduced successor* obeys the gate 11 value(Dnext)+2 < 9*10^(m+1). Both intermediate phase types are nonpal, and J's actual center is included, not imposed independently.

For any K>=6 define the finite half word
```
p = [5,6] 8^K [2,2,5,2,2] 8^K 2^K [6,9,6,0,1,0] (4,0)^K.
```
Let D0=p ++ reverse(p), or p ++ [4] ++ reverse(p). Its length m is even or odd respectively. Site A begins at index a=K+2, site B at b=2+3K+5 (0-based). D0 is a literal padded palindrome, not presumed reachable; J0=J(D0) defines the actual seed above.

Denote D1=red(J0), J1=J(D1), D2=red(J1). D0 begins and ends with 56... in exterior-to-interior order, so its normalized value fraction lies in [.568,.569). Thus J0 leading digit7, next high digit2, units7, low next-digit1. Consequently first two reduced digits on both sides of D1 are 5,3 (raw pair sums14,3 are strict). Hence D1's normalized fraction lies in [.53,.54). J1 begins with6, ends7, giving leading/units reduced D2=4. Both real gates hold since D1 and D2 have leading5 and4 respectively. The actual initial N0, N1=step(N0), N2=step(N1) have widths m+3,m+4,m+4 and exterior literal digits 9...8,1...7,9...8. By the original provider N2=Gnum(J1,m+2); the two tracked physical reduced words D1 and D2 therefore belong to the same one finite-root original orbit. For the alternative odd D0, the center raw affine adjacent sums are all4, so the center lies in clean scalar8 in D1 and scalar5 in D2; for even D0 we use the full actual center normalization without assigning a synthetic terminal. No later ordinary clock is required or asserted.

## Exact local carry tables and guard extension

At an interior cut away from the two outer affine constants, the multiplication-by-11 raw columns are adjacent sums of the local D digits. Given the two halves lo and hi in the same folded order, normalize adjacent(lo) from the left and adjacent(reverse hi) from the right. Add the emitted digits in mirrored order to get q. For its low reduction use the outgoing high addition carry, and vice versa, as in the displayed provider formula.

The companion Lean file proves the ordinary normalization concatenation identities, strict low/high reset lemmas, and the following four finite tables (actual digits, not mod9 shadows). Each table includes the whole local window and its four incoming/outgoing multiplication/addition carries. For brevity the interior packet and its adjoining homogeneous stocks are shown below.

* A at D0: matched 8 stock, [2,2,5,2,2] wall, matched 8 stock. The affine adjacent sums 10,4,7,7,4,10 have strict multiplication carries. The local raw q is [1,9,14,14,9,1] with background14. At the two q9 cells, the neighboring strict low and high columns force opposed addition carry directions. Therefore D1 at A is
  * low: [1,0,5,5,9,1];
  * high reflected: [1,9,5,5,0,1];
  * both surrounding stocks become5.
* A at D1: multiplication incoming carries are both1 from scalar5 stock, addition carries both0 from raw2 stock. The output at the next actual macro is entirely matched in scalar2 stock: [1,5,2,1,0,1,2,5,1]. Neither original opposite defect survives at A.
* B at D0: scalar2 stock, [6,9,6,0,1,0], alternating4,0 stock. Both multiplication/addition directions have carry0 in the guard. Interior q is [17,11,11,13,2,2], flanked by q8. The D1 first coefficient8 is absorbed into the matched scalar8 stock. Both reflected sides now have the wall [2,2,4,2,2] between scalar8 stocks.
* B at D1: the same two opposite q9 births as the first table, now with middle q12 rather than14. D2 at B is
  * low: [1,0,3,3,9,1];
  * high reflected: [1,9,3,3,0,1];
  * surrounding stocks5.

This is simultaneously one actual handoff: D1 A contains the opposite defects and D1 B is matched; D2 A is matched and D2 B contains the new opposite defects.

**Uniform validity for K>=6.** Away from a boundary, adjacent sums in scalar8, scalar5, scalar2, alternating4,0 are respectively16,10,4,4, giving actual normalized J digits7,1,4,4, and reflected raw sum14,2,8,8. Each strict column resets its outgoing carry, regardless of the earlier carry bit, as in the Lean reset lemmas. Thus after a strict guard, all subsequent equal stock columns are exact in both directions. The given windows retain at least three guard input digits each side. In A0 the left preceding transition 6+8=14 and right wall-to-stock sum2+8=10 are strict high, so the scalar8 guard has the carry settled already at its first internal column; in the right A0 stock its far-side transition to2 is also10. Hence at D1 the scalar5 stock on either side of A retains the extra strict columns needed to settle the multiplication carry before the three-digit guard and to settle the addition carry on the next raw2. B0 left begins with the strict transition8+2=10 then raw4; the first raw4 resets the carry and all further raw4 columns are exact. Its far-side source to the B packet begins with2+6=8 (strict low). After B0 the left D1 scalar8 stock retains at least K-2 untouched columns plus the matched8 alias at the first B coefficient, so even K=6 has the five settled columns needed for the next B1 table. B0 right alternating stock has strict raw4 and the packet-to-stock transition0+4=4, so at D1 it gives matched8 throughout the needed three guard columns and beyond. The two sites and true center are separated by these strictly resetting stocks; no carry from either defect or center can propagate past them. Inserting additional stock columns preserves all four local entry/exit bits, by ordinary normalization concatenation. This proves the local tables for all K>=6, independent of the selected numerical checks. Odd/even total widths and both genuine reflected sides are covered by the full-word construction and original Gnum provider.

## Scope, execution and reproduction

The four local carry tables, concatenation and reset lemmas are strict Lean 4.19.0 with warningAsError, eight endpoints, source blob `4029ff252a380efd1fce7919b2382abffcd4e39b`. Official lean4checker replay exited 0. The four concrete table endpoints have **no axioms**; concat uses propext; reset uses propext and Quot.sound. No sorry, admit, native_decide. These are local arithmetic proofs, not a formal Lean proof of the entire parameterized embedding. The embedding above is analytic using the separately verified original provider, with literal independent checker.

Run `node check.js`: 12 exact cases, K=6,7,11,20,64,200, both actual padded parities, max deficit width2027, 24 actual clocks and 36 nonpal rows, exact four window ports, all reduced/gate comparisons, and literal shared original N2. Selected K6 even source has m=86, a=8,b=25; D1 starts5315..., D2 starts4784....

**No repeatability:** the matched annihilation packet at A is not the preimage [6,9,6,0,1,0] used at B, and the true head evolves rather than restarting by fiat. This proves one exact source-linked transfer of protected opposite defects, not an indefinitely replenishing family. No inference about an infinite safe orbit, an unbounded connected component, or the decimal Lychrel conjecture.
