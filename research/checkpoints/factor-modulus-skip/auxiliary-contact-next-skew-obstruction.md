# Immediate auxiliary-skew same-next reentry obstruction

This extends the fixed-rank contact future literal obstruction in \`auxiliary-contact-future-rank-obstruction\`. It permits any same-folded digit split at the very next literal state, but the desired new auxiliary word must have the same skew as \(\Phi(D_0)\), i.e. the next correct auxiliary phase. For the fixed-rank statement, rank, cap separation, and original fixed source phase are unchanged; the final section strengthens the result uniformly in the initial rank. The graph is a complete *necessary* gate; no positive conclusion is inferred from any intermediate overapproximation.

Let \(A',L'\) be the two padded 228-digit target caps of a genuine rank-118 contact, with \(Q'=10^{118}\). The next real integer has upper/lower caps \(U=A'+R_{228}(L')\), \(V=L'+R_{228}(A')\):
\[
n''=UQ'^2+V.
\]
With \(g\in\{0,1\}\) the actual width gain, the candidate separated factor cap sum is \(T''=(D''+1)(Q'-1)\), \(D''\) length111 and same signed digit differences as \(\Phi(D_0)\) (which starts1 and ends9). Its length is229. The new physical cap width is \(228+g\). Thus in F it has a top carry1 while in G it has no top carry.

If F and \(V\) has overflow, a nonzero ordinary raw digit protrudes beyond the proposed width228 cap; same-folded separation is impossible. For the remaining F branch \(D''_0=1\) and the fixed signed first/last skew \(-8\) forces \(D''_{110}=9\), hence the last digit of the proposed normalized cap sum is 0. The first normalized cap sum digit after the omitted leading carry is allowed arbitrarily. This F gate dies already at its first pair. G with lower-cap overflow is also dead at its first pair under the same-skew necessary gate.

For the actual next cap sums U,V, their two opposing carry streams are scanned by the same ordinary decimal addition machinery as the contact. With high-first paired cap digits \(a,l\) and \(a_*,l_*\), the cross sums \(x=a+l_*\) and \(y=l+a_*\) determine the normalized outputs \(U_i,V_i,U_j,V_j\) from four carry bits and their successors. For F, the next actual folded raw pair is \(U_i+V_j, U_j+V_i\). For G it is \(U_{i-1}+V_j,U_j+V_{i-1}\), including the actual initial overflow bits at \(i=0\) and the final true cap middle (the last pair of left output digits). The middle decimal gap remains zero.

For a proposed same-folded cap digit split at raw pair \(q_l,q_r\), choose the two cap addition carries and the desired normalized cap sum digit pair \(t_l,t_r\). Write \(v_l,v_r\) for the two unnormalized cap digit sums fixed by these carries. Necessary and sufficient local feasibility of the split is
\[
v_l+v_r=q_l+q_r,\qquad
\max(0,q_l-9,v_l-9,v_l-q_r)
\le
\min(9,q_l,v_l,v_l-q_r+9),
\]
with lower endpoint at least1 at the actual leading cap digit. Indeed choose upper left digit \(a\) in this interval and the other three are \(q_l-a,v_l-a,q_r-v_l+a\). All carry streams meet at their actual cap ends.

For G, the candidate \(T''=D''\mid 9^7\mid\mathrm{comp}_{111}D''\). Its normalized pair sums are fixed by the desired skew at indices 0..110, and all remaining digits are 9. A necessary local overapproximation first enumerates all such digit choices: the G/no lower overflow branch has one surviving terminal state (maximum1768 states), but this does not yet link normalized digits within each complemented block. The exact refinement on the same finite graph imposes both links:

* For the rank contact's own \(T'\), recorded left and right normalized pair digits \(a_r,b_r\) satisfy \(a_r+b_{109-r}=b_r+a_{109-r}=9\) for \(r=0,\ldots,109\).
* For the next same-skew alias's \(T''\), its chosen pair digits \(u_r,v_r\) satisfy \(u_r+v_{110-r}=v_r+u_{110-r}=9\) for \(r=0,\ldots,110\).

Trim the entire combined carry graph backwards from its accepting terminal. Peel the first and last remaining paired transitions in synchrony, with left index \(r\) and right \(110-r\). Check the alias complementary links immediately. Delay the left contact label by one transition, then check its complementary pair against the next right contact label (the two reflection axes differ by one). All exact link comparisons are necessary; every genuine contact and alias yields a path in this graph. The resulting paired product sizes are \([2,4,9,8,4,4,1,2,0]\), so no path remains before its middle. This excludes the remaining G branch.

Combining branches, the immediate next literal state of **any** contact in this fixed architecture cannot be recoded by equal genuine folded raw sums into a separated rank118 cap with the next correct auxiliary skew. This does not rule out other auxiliary phases, rank changes, overlapping caps, cross-width same-next collisions, different skew classes or a delayed return. No Lychrel conclusion.

Exact checker blob 1941c7dd42f37b4c37cdad639f7ccf9eb42cb387.

## Uniform separated rank \(p\ge113\)

The entire obstruction in fact applies to every integer initial exponent \(p\ge113\), not only 117. Fix exactly the same \(D_0,M\) and source auxiliary phase; use \(Q=10^p,Q'=10^{p+1}\). The source cap width is \(p+113\); target width is \(p+111\); the next candidate width is \(p+111+g\). The contact and same-skew next payload lengths are still 110 and 111. The source cap-sum word is the same 113-digit prefix followed by a nine gap and its complemented suffix; thus **every** outer paired source input up to index112 is unchanged. Through that paired input, the two target-normalizing streams check target pair indices \(0,\ldots,110\). The contact's pair constraints (110 payload positions and then symmetric nine gap) and the next same-skew pair constraints (111 payload positions) are likewise independent of \(p\). A genuine wider or shorter cap simply adds/removes center columns after these steps. Even at \(p=113\) the last processed pair index112 is physical; any earlier final meeting restrictions only reduce the path set. The odd-width center also imposes additional constraints, and need not be examined for a negative result.

Discard all center restrictions and all suffix-trim tests in the \(G\) branch. Permit **every** state reachable after source pair112 as the right boundary of the dual-axis cross-link product, and every first-two-source-column state as its left boundary. With the same necessary comparisons, the exact counts are
\[
[1536,720,848,416,160,112,16,32,0].
\]
Thus no genuine source for any \(p\ge113\) can have such immediate same-folded reentry. The F/J0 and G/J1 first-pair exclusions are independent of \(p\) for the same reason; F/J1 is still impossible by physical extent. No assumption on the parity of \(p\) is needed. This uses only a width-independent initial portion of the normalized carry graph, not a width scan. It does not exclude contact-to-other-skew or delayed/cross-width alias recurrence. Uniform checker blob 91425fecb61c084581a5c0ee5217d987e2f22cee.
