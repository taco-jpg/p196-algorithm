# The b=2 decorated residue-zero edge into the pure K(a,4) component

Use the ordinary decimal reversal and \(f(n)=n+\operatorname{rev}(n)\). For every integer \(a\ge4\), write \(H=10^a,\ M=H-1\) and \(D=100H-91\). This is the \(c=9,b=2\) specialization of the decorated rank corridor.

The source \(D\) is the literal word \(9^a09\), of width \(a+2\). Its full reflected digit sums are \(18,9,18^{a-2},9,18\); it is nonpalindromic. Its ordinary reverse is \(91H-1\). Hence
\[
 f(D)=191H-92=190\,9^{a-2}\,08,\qquad
 \operatorname{rev}(f(D))=810H-909.
\]
The displayed right-hand digit word is an actual width \(a+3\), and its first digit 1 and last digit 8 differ. Thus
\[
 f^2(D)=1001M.
\]
The latter has actual width \(a+4\), literal word \(1000\,9^{a-4}\,8999\), first digit 1 and last digit 9. It is nonpalindromic.

There are two independent positive safe entrances to this same state:
\[
T=1000M,\qquad J=819M.
\]
The first is a trailing-zero palindrome-quotient source: \(\operatorname{rev}(T)=M\), so \(f(T)=1001M\). The second is a residue-zero multiple of a binary palindrome. Namely \(E=91M/9=10^{a+1}+1+(H-100)/9\) has literal digits \(101^{a-2}01\), and \(J=81E\) has literal word \(818\,9^{a-3}\,181\) interpreted by the exact block formula below. Direct arithmetic gives
\[
J=819H-819=818H+(H-819),\quad
\operatorname{rev}(J)=182M,\quad f(J)=1001M.
\]
To verify the word carefully, \(H-819\) is the padded \(a\)-digit word \(9^{a-3}181\), so \(J\) has the stated width \(a+3\), and reversal gives \(181\,9^{a-3}\,818=182M\). Also \(910M=10(91M)=10(9E)\) is a third safe entrance, because \(9E\) is a literal palindrome and \(f(910M)=1001M\).

Finally, \(1001M=1000H+(H-1001)\). Its ordinary reverse is \(9999H-9999=9999M\), as seen from the high block \(1000\) and the padded lower block \(H-1001\). Therefore
\[
 f^3(D)=f^2(T)=11000M.
\]
This is also the first image of \(K(a,4)=M(10^4-1)\): \(K(a,4)\) is \((9998)H+(H-9999)\), whose ordinary reverse is \(1001M\), and their sum is \(11000M\). This calculation includes \(a=4\), since all blocks then have sufficient width and the top digit is nonzero.

All intermediate sources and common successors are nonpalindromic: \(T,910M,11000M\) end in zero with positive leading digit; \(J\) begins 8 and ends 1; \(1001M\) begins 1 and ends 9; \(K(a,4)\) has raw endpoint sum 10 but its next reflected sum 9, including \(a=4\). Thus these are actual safe-component edges, not padded aliases.

The decorated root has width \(a+2\) while \(K(a,4)\) has width \(a+4\). No relation to a different outer rank is proven, so this edge alone does not imply an unbounded safe component.