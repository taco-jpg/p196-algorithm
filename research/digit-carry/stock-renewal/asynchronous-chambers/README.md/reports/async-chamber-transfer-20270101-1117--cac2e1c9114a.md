# Asynchronous chamber birth and signed contact transport (2027-01-01)

Status: mathematical checkpoint, not decimal Lychrel existence. Independent of #962 packet b432a97bbe6e6501f17e5225fb2e33074994517d (fetch 422; issue 962 fetch 404). No local Lean executable; local finite arithmetic draft is uncompiled. No claim of novelty across the full repository.

## Exact physical folded law

For width W, k=floor(W/2), q_i is the sum of physical digits at i,W-1-i; odd center c=2d_center. Low carries l_0=0, l_{i+1}=(q_i+l_i)/10 floored; high carries h_i=(q_i+h_{i+1})/10 floored. At even center h_k=l_k; at odd center h_k=(c+l_k)/10 floored and d=(c+l_k)%10. Let u_i=(q_i+l_i)%10, v_i=(q_i+h_{i+1})%10. F iff h_0=0: q'_i=u_i+v_i, center 2d if odd. G iff h_0=1: q'_0=1+u_0, q'_i=v_{i-1}+u_i (1<=i<k); even-to-odd center 2v_{k-1}; odd-to-even append v_{k-1}+d. These are the original integer operation, with true width.

Every row q_i in 0..18 with q_0>0 and valid center is realized by high digits min(q_i,9), low digits max(q_i-9,0), center c/2. Any odd pair sum proves nonpalindromicity.

A live chamber 9^m has opposed ports (p,1-p). G removes exactly one cell from it, flips p, and creates non-9 boundaries: for p=0 the left and right new boundary values are x+10 and y-10, for p=1 x-10 and y+10, where x,y are old non-9 neighbors. At head a live G run has p=0 and new head 10. A live run cannot touch an even center (h_k=l_k). At an odd center the appended pair is c-10<=8 if p=0, or 9+c+1>=10 if p=1. Thus no endpoint exception. For F every old live cell becomes 9, but new ports can be matched. Any new live 9 in F must descend from q=4 or14, since 2q+l_i+h_{i+1}-10(l_{i+1}+h_i)=9 forces opposite incoming carries and q in {4,9,14}. The F cut graph is 01 --14--> 11 --14--> 10 --4--> 00 --4--> 01, with 9 loops at 01/10.

Let L=live mass, C=live chamber count, B=new live cells not in surviving cores, D=old live cells lost on F. Exact arbitrary-calendar accounting:
L_T=L_0+sum B - sum_G C - sum_F D.
G occurs infinitely often along any positive orbit (strict integer increase). Therefore any persistent live-stock certificate must renew unbounded birth mass, not merely release a finite bridge bank.

## Directionally programmable arbitrary-bank birth

Choose r>=1, a,b>=3, independent m_0,...,m_r>=2. Source true even q =
[12] 0^a 9^m0 B0 9^m1 ... B_(r-1) 9^mr 18^b.
Each bridge is independently selected as [14,p,9+s,4]. Old chambers all have (l,h)=(0,1). G image including the first old cell on the right is [4,5+p,p+s,4+s,14]: on adjacent non-9 source cells G sums their reduced residues q-9*[q>9]. F uses ports (1,0). Exact choices:

| left/right repair (alpha,beta) | source B | G image | F image | inner new live length w |
|---|---|---|---|---|
|00|14,4,14,4|4,9,9,9,14|10,9,9,9,8|3|
|10|14,0,14,4|4,5,5,9,14|9,10,11,9,8|1|
|01|14,4,15,4|4,9,10,10,14|10,9,1,2,9|1|
|11|14,3,15,4|4,8,9,10,14|9,17,9,1,9|1|

Each table identity follows by the division/modulo carry rule. Remove alpha leading and beta trailing 9s from F image. Its first non-9 is high and last low, so all old wires have (0,1) again; the new inner wires have (1,0). The G head [3,3]0^(a-1)[10] forces F. G tail [8]18^(b-1), true c=18. F head [6,6]0^(a-2)[1,0]; tail [18,17]18^(b-2), true c=18. Physical calendar GF exact for every parameter selection.

With beta_(-1)=alpha_r=0, m'_i=m_i-1+beta_(i-1)+alpha_i. Hence C'=2r+1, L'-L=sum_i(alpha_i+beta_i+w_i)-(r+1)>=r-1. All rows contain odd pair sum 9. This is a simultaneous independently programmable stock transfer and birth, not a recurrent alphabet: the four-cell source bridges are spent.

## Global asynchronous deficit and relative transport

While a finite contact [s,e] with non-9 endpoints is flanked by surviving live 9 runs, G takes its support to [s,e+1]; F takes it to [s+alpha,e-beta] if nonempty, where alpha,beta are the leading/trailing cells changed to 9. The G result follows from the explicit non-9 boundary law, F from raw 9 preservation. With g=number of actual G clocks since contact birth:
s(t)=s(0)+sum_F alpha;
e(t)=e(0)+g-sum_F beta;
w(t)=w(0)+g-sum_F(alpha+beta);
midpoint(t)-P(t)=midpoint(0)-P(0)+(sum_F alpha-sum_F beta)/2,
where P=(W-1)/2 is the true physical midpoint and grows g/2. For neighboring persistent contacts i,i+1, their live gap is exactly
m_i(t)=m_i(0)-g(t)+sum_F(beta_i+alpha_(i+1)).
The condition is bounded cumulative renewal deficit for each live gap, with actual port compatibility. At births/mergers restart on inherited endpoints. This is an exact necessary accounting condition, not an established bound.

Complement-reflection symmetric contacts q_j+q_ref=18 have alpha=beta: carry reflection-complement exchanges low and high with complementary carry bits by floor((19-(q+c))/10)=1-floor((q+c)/10), and complements normalized digits. F preserves symmetry about the same midpoint, G about midpoint+1/2. So isolated symmetric contacts have invariant relative position to the true center and each other; their widths must stay bounded to avoid collision. Asymmetric repairs allow relative transport, not yet recurrence.

## Genuine GFFGF merger (all source bridges type 11)

Each support evolves [14,3,15,4] ->G [4,8,9,10,14] ->F [17,9,1] ->F [14,9,4] ->G [4,4,14,14] ->F empty, the last by the exact neutral carry cycle. The outer heads at t=0..5:
[12]0^a;
[3,3]0^(a-1)[10];
[6,6]0^(a-2)[1,0];
[12,12]0^(a-2)[2,1];
[3,6,3]0^(a-3)[2,3,11];
[6,12,6]0^(a-3)[4,7,2].
Tails:
18^b;
[8]18^(b-1);
[18,17]18^(b-2);
[17,16]18^(b-2);
[7,15,16]18^(b-2);
[16,11,14]18^(b-2).
True centers absent,18,18,18,absent,absent. The final physical even state is exactly
[6,12,6]0^(a-3)[4,7,2] 9^(sum_i m_i+4r-2) [16,11,14]18^(b-2).
All six rows contain 9. This erases all the original bridges and cannot on its own renew their charge.

## Verification and blocker

Python independent literal integer reverse/add: PASS 500 symmetric GF families, 10,000 random folded dynamics/G chamber checks, 500 heterogeneous direction-choice families, 300 arbitrary-width GFFGF mergers. Random tests are regression evidence, not proof of an unbounded orbit. Uniform identities above are by exact carry algebra. No Lean executable and no verified Lean result. Next obligation: regenerate source bridge charge or find a different recurrent contact alphabet from exact daughter contacts while maintaining bounded local deficits and genuine head/center. Uncontrolled repeated doubling cannot work because actual folded width grows only linearly with elapsed time. No finite positive seed or closed all-time class established.
