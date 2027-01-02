# Adjacent-parameter shared-core trailing-rank aliases (not a component connection)

Write \(M=10^m-1,\ U=10^{2v+m+2},\ W=10^v M\), for \(v\ge7,\ m\ge6\). Use ordinary unpadded reversal and \(f(n)=n+\operatorname{rev}(n)\). The published fixed-parameter family includes
\[
Y(v,m)=121(U+1)+12089W.
\]
There is an exact paired alias across neighboring parameters. Define
\[
B=1099M,\qquad Q(v,m)=121U/100+1099W/10.
\]
The literal word of \(B\) is \(1098\,9^{m-4}\,8901\), hence a palindrome of width \(m+4\). The literal word of \(Q\) is
\[
121\,0^{v-3}\,B\,0^{v-1},
\]
where \(B\) denotes that whole decimal word. This follows by the displayed polynomial and separation of the two nonzero blocks; the true width is \(2v+m+3\). Removing the actual trailing zeros under reversal gives exactly
\[
\operatorname{rev}(Q)=B\,10^v+121=1099W+121.
\]
The same ordinary reversal applies to \(10Q\) and \(100Q\). Consequently,
\[
\begin{aligned}
f(Q)&=121(U/100+1)+12089W/10 =Y(v-1,m),\\
f(10Q)&=121(U/10+1)+2198W,\\
f(100Q)&=121(U+1)+12089W=Y(v,m).
\end{aligned}
\]
The three source widths are \(2v+m+3,\ 2v+m+4,\ 2v+m+5\), and their three outputs have exactly the corresponding widths. Each source is nonpalindromic because of its nonzero leading digit and trailing zero. The outputs have equal outer cap words 121 with separated central blocks. The literal central blocks \(12089M\) and \(2198M\) are nonpalindromic: for a positive \(c<10^m\), \(cM=(c-1)10^m+(10^m-c)\), and for the two \(c\) here the respective reversal multipliers are \(11979\) and \(2088\), different from \(c\). Their widths and placements under true global reflection remain the same, so every output is nonpalindromic.

No parity restriction on \(m\) is necessary. In particular, two neighboring \(Y\)-parameter components have actual one-step roots differing by multiplication by 100, with the intermediate multiple of 10 explicitly controlled. **There is not yet a safe edge connecting those roots or their components.** Scaling a source is not a reverse-add graph operation; this exact pair only reduces the missing connection to a specific concrete shared-core trailing-rank problem.