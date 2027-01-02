# Exact anti-binary quotient run transformation through four flat clocks

Let X be a true m-digit decimal binary integer (digits0/1), complement-reflected X+R_m(X)=(10^m−1)/9. Thus its digit word starts1, ends0 and has an even number of maximal runs, with their lengths r_1,…,r_(2k) palindromic. Assume each r_i≥2. Let A0=9X (literal digits9/0) and original n0=11A0=99X. All calculations below are on the original decimal reverse-add; quotient A_j=n_j/11 is used only for arithmetic.

Multiplication 11A0 overflows by one digit because the leading9 run has at least two digits. Its raw adjacent sums are0,9,18; each run of9 activates carry at its second member, carries through its first following0, then clears. The reversed interior carry word is exactly W=(R_m(X)−1)/10 (leading binary1 omitted). For an overflowing multiplier11, the exact quotient formula is A1=A0+10R_m(A0)−90W−9 (reverse the m+1 lower normalized digits and append leading1 in reverse). Hence

 A1=9(X+9R_m(X))=9(10^m−1)−72X.

This is the normalization of raw coefficients9 on a binary1,81 on a binary0. The resulting literal word is leading1; each 1-run contributes 0^(r−1)7; each interior 0-run contributes 9^(s−1)2; the final 0-run ends1 instead2. Actual n0,n1 have the same width m+2 (a true F).

For n=11A with nonoverflowing multiplier, the exact quotient map is A_next=A+R(A)−9W, with reversed multiplier carry tape W. The complement reflection of X gives exact mirrored pair sums in A1: endpoints2; interior9 when consecutive source bits coincide,14 at a fall1→0,4 at a rise0→1. Multiplier adjacent sums are strict (0,7,16,18,11,2,10 near runs; boundary1/10 etc). Thus W digits determined by high adjacent sums, with no carry ambiguity. At every fall the digit pair sum14 loses9; at every rise4 loses0; equal-bit domains retain 0 for11 or9 for00. Therefore A2 is leading2; same run domains 0^(r−1),9^(s−1), markers5 at falls and4 at rises; final digit2. There is no signed normalization carry.

The same argument applies to A2: adjacent sums0,5,14,18,13,4,11 etc strict; fall paired sum10 loses9, rise8 loses0. A3 is leading4, same domains, markers1/8 at falls/rises, final4.

Next adjacent sums0,1,10,18,17,8,13 etc remain strict. The raw quotient coefficients before normalization now have leading/trailing8, domains0 and9, fall coefficient −7, rise16. Normalize from the low end. A borrow at a fall turns the preceding 0-run into9, changes an earlier rise16 to15 (digit5, carry1); that carry turns the preceding 9-run into0 and changes an earlier fall−7 to−6 (digit4, borrow1). The first borrow reduces leading8 to7. The final fall, before the untouched final 9-run, becomes3. Thus the exact A4 is:

 leading7; each 1-run contributes 9^(r−1)4 (last such marker3 instead4); each interior 0-run contributes 0^(s−1)5; last 0-run contributes 9^(s−1)8.

All n0,…,n4 have original width m+2, hence four genuine F clocks. n0 ends0. n1,n2,n3 have mirrored outer second digits distinct: leading pair second1/2/4 respectively, low-side second0/1/3. Thus none is palindrome. If k=1 (one 1-run and one 0-run), the final A4 gives an actual palindrome n4. If k≥2, first interior fall4 mirrors the last fall3; on multiplying11, adjacent raw sums with the 9 stock there are13 and12, both with incoming1, producing distinct literal mirrored digits4 and3. Hence n4 is nonpal exactly when k≥2. In all cases its literal endpoints8/8, so the next actual growth G gives endpoints1/6 and is safe. This last fact does not erase the single-run earlier palindrome.

This is an all-parameter **variable run-payload four-clock** map and exact safety distinction, not recurrent. After its G, the quotient width changes and paired marker alignment shifts; no all-time return is asserted. The companion checker covers all palindromic run lengths2..7 with up to8 runs.
