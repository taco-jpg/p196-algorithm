# Ordered parity erasure and physical parity-shadow saturation

2027-01-01 Pacific, researcher 1020. Exact paper proofs under original canonical decimal reverse-and-add. No decimal Lychrel existence theorem. The Lean draft is inactive and uncompiled; local Lean/lake unavailable and download DNS failed. Base of this branch: 3cc04b77878f3beddf90a09ce6a1ce11f639e1a5.

## 1. Exact chronological parity-wall identity

Let q_i=d_i+d_(L-1-i) be the full symmetric source raw row of a positive canonical integer, indexed least-significant first. Let c_0=0, c_(i+1)=floor((q_i+c_i)/10) and s_i=q_i+c_i-10c_(i+1). A genuine G appends the actual digit 1; F appends nothing. Define p(x)=x mod 2, H(x)=[x>=10], and chi(x)=(x+H(x)) mod 2 for x!=9. XOR is denoted by ^.

For F, the parity of the new raw pair at i is c_i ^ c_(L-1-i). Indeed the source raw coefficients at these positions agree. Moreover evenness of this output pair implies equality of its two digits: their difference equals c_i-c_(L-1-i) modulo 10; evenness first forces the bounded incoming carries equal, then the digit difference is a multiple of ten in [-9,9]. Thus for an actual F the entire new raw row is even iff the actual output is a palindrome. For interior i with q_(i-1),q_(i+1)!=9, this parity is H(q_(i-1)) ^ H(q_(i+1)).

For G the parity at the new pair indexed 0 is 1 ^ p(q_0). At an old interior cut 1<=i<L, true reflection in the enlarged width pairs positions i and L-i, so the parity is

    m_i = p(q_(i-1)) ^ p(q_i) ^ c_i ^ c_(L-i).

If both adjacent raw symbols are non-nine, the two carry bits are H(q_(i-1)) and H(q_i). Hence m_i=chi(q_(i-1)) ^ chi(q_i). With no nines and actual G, q_0>=10, so the outer mismatch is chi(q_0). The exact number of odd **folded ordinary pairs** in the output is

    chi(q_0) + (1/2)*sum_(i=1..L-1) [chi(q_(i-1)) != chi(q_i)].

This counts a mirrored cut only once; if the new width is odd the center is self-reflected and contributes zero. It is a full-width identity, not a local timer.

## 2. Neutral-nine correction at arbitrary width

Split the full source into non-nine symbols and maximal nine runs. For two consecutive non-nine symbols a,b with r>=1 intervening nines, the carry bits across every intervening cut are H(a), H(b) because nine transmits carry unchanged. Write delta=H(a)^H(b). The sum of m_i on the r+1 cuts from a to b is exactly

    (r-1)*delta + (p(a)^1^delta) + (p(b)^1^delta).

If r=0 the contribution is chi(a)^chi(b). A leading run of r>=1 nines must be followed by a high symbol b if G is genuine; symmetry gives a matching trailing run. The leading-run interior cuts and its exit contribute r-1+p(b); the exterior pair parity is zero. The trailing run contributes the same. In the absence of an outer nine run add 2*chi(q_0) for the exterior cuts. Summing all contributions and dividing by two yields the full odd folded-pair count. All-nine cannot grow.

Consequently an even G output with no nines requires chi identically zero, but is not necessarily a palindrome. Across an interior nine run, evenness requires equal H for r>=2, and both endpoints odd; for r=1 it requires p(a)=p(b)=1^delta. A change in chi between successive non-nine symbols can therefore be hidden only by an isolated nine separating opposite H and even raw endpoints. This is an exact ordered erasure rule.

## 3. Saturation theorem: EVERY ordered parity word is a genuine growing output one clock before palindrome

For every target width W>=3 and every binary list r of length floor(W/2), there is a positive finite integer n of width L=W-1 such that T(n) has width W, is NOT palindromic, has precisely the folded pair-sum parity list r, and T^2(n) is palindromic. There is no need to search for the root.

Construction: for i=0,...,floor(W/2)-1 set u_i=r_0 ^ ... ^ r_i. Construct the symmetric source raw row by specifying the outside-in values. At the head choose q_0=13-u_0 (12 or 13). At each other ordinary pair choose q_i=2+u_i. If the source width is odd, its last specified position is the self-reflected center; choose q_i=2 if u_i=0 and 12 if u_i=1. Reflect the half to make the complete row. The head is high and the true center is even if present, so this is a valid canonical source profile (positive leading digit, source digits in 0..9), realized for example by the original FoldedDecimal.realizingDigit. There are no nines and chi(q_i)=u_i on every specified position. Head>=12 implies genuine growth. The exact identity from section 1 gives target head parity u_0=r_0 and all interior pair parities u_(i-1)^u_i=r_i, including the genuine new pair at an old odd center. When the new width is odd the new center is not a pair.

Every source coefficient belongs to {2,3,12,13}; any incoming carry is 0 or 1, so each normalized digit is in {2,3,4}, and the appended leading digit is 1. The units digit equals 2 or 3, hence the output is not a palindrome (even for the all-zero r). Its digits are at most four, so the next actual addition has no carry and is palindromic. This proves the assertion for every width and every binary word, without a width cutoff or a fabricated center.

For W=2, a genuine growth from a one-digit seed necessarily has a single odd pair (e.g. 6->12->33); W>=3 is the stated universal range.

**Implication:** any attempt to certify safety from the entire ordered folded parity word and width alone, even with a marker saying that the previous clock genuinely grew, fails on every parity word at every W>=3. This is stronger than an obstruction to a parity count or fixed local window. It is NOT an obstruction to a resource tracking ordered raw magnitudes, full port histories, or actual fixed-root ancestry.

## 4. Exact F parity-shadow saturation

For an even-width actual F output of width 2m, its folded parity word can be any binary word except a word with exactly one 1. Every allowed word can be realized in a true F output whose next actual step is a palindrome.

Use true inward folded ports l_i=c_i, h_i=c_(2m-i), so l_0=h_0=0 and l_m=h_m. At a non-nine cell, l_(i+1)=h_i=H(q_i); at a nine cell l_(i+1)=l_i, h_(i+1)=h_i. Write D_i=l_i^h_i and r_i=l_i^h_(i+1). At a non-nine cell D_(i+1)=D_i^r_i. At a nine cell D_(i+1)=D_i=r_i. Since D_0=D_m=0, a singleton 1 is impossible: a non-nine 1 toggles without a return, while a nine 1 requires an earlier toggle to D=1.

For an even number of ones, use all non-nine cells. Starting at true ports (0,0), prescribe h_(i+1)=l_i^r_i, l_(i+1)=h_i and choose q_i=2 if h_i=0, 13 if h_i=1. D_m=0 ensures the true even terminal. For an odd number >=3, select the second 1 as the unique neutral-nine cell. At it D_i=1, preserve both carries and set q_i=9. At all other cells use the preceding construction. There are an even number of toggles overall, and the nine lies strictly between the first and third ones so is not the head or last ordinary pair. The physical terminal is again correct, and the head q_0=2 is positive and flat. On non-nine cells normalized digits <=4 give pair sum <=8; at the opposite-port nine the output pair is exactly 9. Thus every output raw pair <=9, so the next actual step is palindromic. The shared center and actual low/high paths certify the unique ordinary carries.

For odd width 2m+1 (m>=1), every binary word of length m is realized. Use all non-nine cells with the same recurrence; the actual center has no equality requirement on l_m,h_m. Choose center raw q_m=2 when h_m=0 or 12 when h_m=1; floor((q_m+l_m)/10)=h_m, center normalized digit<=3 and is genuine. The ordinary output pairs <=8 and the doubled output center<=6, so the next step is palindromic. For width 1 the empty word is realized by e.g. n=1.

These are assertions about true finite decimal roots. They do not fix one root across arbitrary width or time.

## 5. Unbounded creation and deletion on actual two-clock histories

For k>=1, use the canonical decimal root with digits (222999)^k (444000)^k. Its folded coefficients are (2,2,2,13,13,13)^k; no nine, head2, even width12k. Source is not a palindrome (raw 13 is odd). Its first clock is F, with a carry because raw13 occurs, so that output is also nonpalindromic. The exact F parity identity gives two odd output pairs at each of the 2k-1 high/low interfaces, separated from the next interface by at least one even pair. Thus the output has exactly 4k-2 odd folded pairs and 4k-2 ordered parity walls. All normalized digits <=4, hence the very next F has all carries zero and produces a palindrome, with zero odd pairs and zero walls. The initial carry-reduced colour was identically zero.

This gives arbitrarily many certificates born from zero reduced-colour walls, then deleted together on a palindrome. One cannot treat these certificates as irreversible tokens without tracking their actual ancestry. This is not a repeated periodic scan or a claim of infinite erasure cycles.

## 6. Remaining finite-root gate

The ordered wall formulas label each odd output pair by its exact source cut or neutral-run ports. The constructive saturation theorems show why neither the complete parity word nor a count of walls suffices. A distinct next approach is a coupled ancestry of magnitude threshold changes and reduced-colour changes, preserving labels across F/G and true center birth, with a uniform bound on actual erasures for one fixed finite root. No such label renewal or fixed-root bound is proved. In particular, the construction in section 3 varies the root with target width and cannot establish co-Buchi existence.

Diagnostics: independent enumeration of 198,909 valid symmetric raw words of width <=8 confirmed the exact run formula and F evenness test; 100 direct integer instances of section 5 passed. These checks are supplementary, not the proof of the all-width statements. The uncompiled Lean source is kept outside the active Lean tree and is not marked as verified.
