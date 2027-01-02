# Exact five-clock 179 relay and independent-gap three-clock 30 relay

Original decimal f(n)=n+reverse(n); no modified arithmetic. Let K(a,b)=(10^a−1)(10^b−1) for a>=b>=1, and K_w=K(w,w−1), H=10^w.

## 179 times adjacent minus factors gains two ranks (w>=4)

Literal decimal rows, superscript meaning repetition, evaluated by concatenation:
n0 = 178·9^(w−4)·8031·0^(w−4)·179
n1 = 114·9^(w−2)·34·0^(w−2)·50
n2 = 165·0^(w−3)·373·9^(w−3)·461
n3 = 329·9^(w−3)·747·0^(w−3)·022
n4 = 55·0^(w−2)·494·9^(w−2)·45
n5 = 10·9^w·89·0^w.

Exact integer values, by evaluation using 9^k=10^k−1 and padded zero blocks:
n0=179(H−1)(H/10−1)=(179H²−1969H+1790)/10.
n1=115H²−66H+50.
n2=165H²+374H−539.
n3=330H²−253H+22.
n4=550H²+495H−55.
n5=1100H²−11H.

All repetitions nonnegative since w>=4, and each first literal digit is nonzero. Their true padded reversals (leading zeros allowed after reversal, harmless for integer value) are:
rev n0 = 971·0^(w−4)·1308·9^(w−4)·871 = (971H²+1309H−1290)/10.
rev n1 = 05·0^(w−2)·43·9^(w−2)·411 = 50H²+440H−589.
rev n2 = 164·9^(w−3)·373·0^(w−3)·561 = 165H²−627H+561.
rev n3 = 220·0^(w−3)·747·9^(w−3)·923 = 220H²+748H−77.
rev n4 = 54·9^(w−2)·494·0^(w−2)·055 = 550H²−506H+55.

Thus literal addition gives f(n_j)=n_(j+1) identically for j=0..4. Widths 2w+2,2w+3,2w+3,2w+3,2w+3,2w+4; actual calendar GFFFG. All six rows nonpal: first/last digits differ for n0,1,2,3,5, and n4 second digit5 versus second-last4. From general first-step identity below, n5=f(K(w+2,w+1))=S1(w+2,gap2), so 179K_w and K_(w+2) share a safe numerical future at unequal ages. This holds for every w>=4, not just multiples of4 suggested by the optional Pal1 quotient predecessor representation.

The discovery through literal G-source raw [10,14]9^(r−3)[3], r=w+1, was exact: its ordinary raw at source maps by true G to [1,6,4]9^(r−4)[13],center6, then F to [2,12]9^(r−3)[6],center14, shared with 30K_(w+1). For r=0mod4, first G result admits literal Pal1 trailing rank2 representative 100(A7rev(A)), A=1633(6633)^(r/4−2)663. This is ancillary; the literal identities above are independent of that representative.

## Independent gap relay for 30 times K(a,b), a>=b+2,b>=4

Write H=10^a,T=10^b and S=10^(a-b). For any a>=b, K itself has digit string 9^(b−1)8·9^(a−b)·0^(b−1)1, width a+b; reversing and evaluating gives
f(K(a,b))=11(T/10)(H−1).
(This also holds at a=b: empty middle run permitted.) For b>=2 (in particular all cases used here), K and its first image are nonpal by endpoints: K lead9 units1, image ends0.

For n=30K(a,b), normalize precisely four base-10 blocks, widths from high to low 2,b,a−b,b:
29 | T−31 | S−30 | 30.
Indeed signed monomials 30HT−30H−30T+30 require a borrow at −30T, propagated across −30H, leaving top29. Both lower blocks are nonnegative padded since S>=100 and T>=10^4. Width a+b+2 (leading2). Padded reversal of 30 over b digits is 3T/100; padded reversal of S−30 is S−1−(92S/100); padded reversal of T−31 is T−1−(3T/100); rev2(29)=92. Evaluating reversed blocks yields exactly reverse(n)=(H−1)(3T+8). Therefore
F1=f(n)=(H−1)(33T−22).

For any 1<U<H, n_U=(H−1)U has block digits U−1 of actual width d and H−U padded a digits. The exact complement-reversal formula is reverse(n_U)=(H−1)(10^d−rev_d(U−1)). Proof: H−U=H−1−(U−1), so its padded reversal is H−1−rev_a(U−1); shift that reversed low block by 10^d and append rev_d(U−1) to cancel. With U1=33T−22 (<H), U1−1=32·9^(b−2)·77, whose reversal is 78T−77, and d=b+2. Thus
F2=(H−1)(55T+55).
For U2=55T+55 (<H), U2−1=55·0^(b−2)·54, d=b+2, reversal45T+55. Hence
F3=(H−1)110T=f(K(a,b+2)).
The final output formula is still valid at gap2 (b+2=a); only source coefficients U1,U2 required the above disjoint guard. The first source ends0, F1 leads3 ends2, F2 begins55 and ends45 (second digits mismatch), F3 ends at least b+1 zeros. All are genuine nonpal rows. Therefore for every a>=b+2,b>=4, 30K(a,b) lies in the same safe component as K(a,b+2), moving the smaller rank by2. Adjacent gap1 is the separate known 30K_w→K_(w+1) bridge.

## Limitation
These are exact finite component relays, not iterability: no connection of K_w itself to 179K_w, or of K(a,b) to 30K(a,b), has been proved. The multipliers alter the source. Merely having unbounded width over independent parameter choices is not an unbounded connected component.