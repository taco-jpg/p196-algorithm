# Genuine growth rank contact for the P53 auxiliary skew

## Positive finite original integer identity

Use the same fixed \(\Phi(a)=10^{\ell(a)}+a-\operatorname{rev}_{\ell(a)}a\) and P53 signed skew \(\delta=q-9\) as in the earlier auxiliary F contact. Construct the 110-digit \(D_0\) with mirrored digits \(\max(\delta_i,0),\max(-\delta_i,0)\), and let \(D=\Phi^{12}(D_0)\) (length113). The checker computes the full exact digits. Take \(p=117,Q=10^p,T=(D+1)(Q-1)\), \(w=230\).
The literal witness is specified by \(A\) in checker 839a6c4f4026a7b77a0f079dac52f88592a7cc9a, \(L=T-A\). The exact ordinary cap equations are
\[
H=A+R_wL,\quad J=L+R_wA,\quad
N=AQ^2+L,\qquad
f(N)=HQ^2+J=(H/100)(10Q)^2+J.
\]
Here \(H\) has **231 digits** and ends in two zeros; \(J\) fits 229 digits. In particular the actual integer width gains one, 464 to465, and the new upper and lower cap width is 229. Both original integers are nonpalindromic; no arbitrary growth clock was supplied. Moreover the target cap sum is exactly
\[
H/100+J=(D'+1)(10Q-1)
\]
with a 111-digit \(D'\) having the same skew as the 114-digit \(\Phi(D)\) after three neutral central digits are removed. Hence the target has literal rank118. This is different from the earlier F contact: the rank gain is accompanied by genuine physical growth. The actual literal recurrence is only one step.

## Complete contact selector

All digits are indexed most-significant-first. For each source cap pair \(i,j=w-1-i\), enumerate the exact allowed three ordinary addition carry pairs for \(A+L=T\), \(H=A+R_wL\) and \(J=L+R_wA\), with outer high carry1 for H and0 for J. The source sum digit pair determines possible cross sums \(x=a_i+l_j,y=l_i+a_j\), using the interval for the four input digits. Enforce H's last two digits zero and J's first padded digit zero. The target upper/lower pair is indexed by
\[
A'_r=H_{r-1},\quad L'_r=J_{r+1},
\]
where \(H_{-1}=1\) is the genuine overflow. At source read \(i\ge2\), the completed target pair \(r=i-2\) has unnormalized cap sums \(H_{i-3}+J_{i-1}\) and \(H_{w-1-i}+J_{w+1-i}\). Keep the required lag digits and the two actual target carry bits. The target sum has the form \(D'\mid 9^7\mid\operatorname{comp}_{111}D'\). Its normalized pair sums are \(9+\delta'_r\) for payload indices \(0\le r<111\), and 18 in the gap. At the final source pair, check the remaining target pair and exact odd cap middle, digit9. This local graph alone is necessary, not sufficient, since complementary links across distinct payload indices are not yet checked.

The local graph has max4176 states and 37 terminal states. Trim to accepting terminals, then peel the first and last transitions for the 111 payload pairs, enforcing their complementary normalized digit links. The two axes are \(r\leftrightarrow110-r\); after 55 paired peels, match the exact central payload transition. There are 14 matching midpoint edges. Reconstruct the literal digits from one complete path and independently recheck the original reverse-add identity and skew as above. Full reconstruction checker e71abce7c1a47bffea2ad27e244fbdc57cecd614; literal checker 839a6c4f4026a7b77a0f079dac52f88592a7cc9a. This does not prove an arbitrary width family or renewal.


Root independently replayed the compact literal checker. The graph is a constructive finite search certificate, not an all-time proof. No subsequent rank or skew retention is asserted here.
