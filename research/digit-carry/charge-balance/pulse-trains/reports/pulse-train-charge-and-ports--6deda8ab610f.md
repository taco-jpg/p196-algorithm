# Scalar 6/12 pulse: physical charge ledger and three-emission launch target

**Status:** independent exact local computation and elementary arithmetic constraints; NOT decimal Lychrel existence or a Lean kernel certificate. The supplied packet f6754a8 was not retrievable, so this pulse was independently synthesized and replayed. Calendar FFFGFFGFFFGG.

## True physical-port identity

For the actual positive n-digit input, let q_i=a_i+a_(n-1-i), actual carry c_0=0, c_(i+1)=floor((q_i+c_i)/10), g=c_n. Define L_i=c_i, H_i=c_(n-i), u_i=q_i+L_i-10L_(i+1), v_i=q_i+H_(i+1)-10H_i. Thus L_0=0,H_0=g. Next q'_i=u_i+v_i for F, u_i+v_(i-1) for G at i>=1, and u_0+1 for G at i=0. These are true ordinary digit addition identities.

For 1<=m<=floor(n/2), put S_m=sum(q_i,0<=i<m), K_m=sum(L_(i+1)+H_i,0<=i<m). Exact telescoping gives

    S'_m=2 S_m-9 K_m+H_m-L_m-g v_(m-1).

Indeed summing low and high output strips telescopes to -9K_m+L_0-L_m+H_m-H_0. For G replace the last v by the new leading 1, canceling H_0=g; for F H_0=0. No artificial boundary assumption.

Set s_t=6/12, k_t=0/1 respectively, b_t=s_t-9k_t=s_(t+1)/2, E_t=S_m-ms_t, C_t=K_m-2mk_t. Then E'=2E-9C+H_m-L_m-g v_(m-1). For a moving cut add the signed sum of q'_i-s_(t+1) on the swept interval; zero when it is scalar. At matched scalar ports E'=2E-9C-gb. Consequently for the given calendar

    E_12=4096 E_0-9 sum(2^(11-t) C_t)-975
    975=3*256+6*32+6*2+3.

For r macros the constant is B_r=975(4096^r-1)/4095. With existing isolated pulses subtracted, a returning residual cap of excess e emitting a pulse Q requires weighted residual carry sum ((4096^r-1)e-Q-B_r)/9.

The whole-digit form has no cut assumptions: digit sum D, digit length n, total carries J satisfy D'=2D-9J. Delta=D-n*s/2 then gives Delta'=2Delta-9(J-n*k)-g*b; true center included.

## Independent pulse

Phase zero P=[10,10,9,8,10,14,6,2,6,8,6,2,6,14,10,8,9,10,10], symmetric about middle symbol. Local carry replay:

| t | clock | width | excess | carry excess | output mismatches |
|---|---|---:|---:|---:|---:|
|0|F|19|44|18|14|
|1|F|21|-74|-20|12|
|2|F|21|32|12|8|
|3|G|21|-44|-16|22|
|4|F|22|56|22|18|
|5|F|22|-86|-36|8|
|6|G|22|152|36|22|
|7|F|21|-20|-10|10|
|8|F|21|50|16|12|
|9|F|21|-44|-12|10|
|10|G|21|20|10|20|
|11|G|18|-50|-16|18|

Exactly +2 translation after 12, maximum width 22; axis moves g/2 each step, integral-axis centers even. All output phases have digit mismatches. The phase-zero word has odd q, hence cannot be the raw pairword of a palindrome. Isolated pulse excess evolves Q'=2Q-9C, with weighted sum 455*44=20020.

Scalar q=6/12 resets either-direction carry to k regardless of input. Thus scalar-separated copies, spacing >=26, glue independently (one-cell shift at G, disjoint affected regions). Arbitrary fixed spacings preserved in local evolution; terminal pulse can be centered at the true physical midpoint. Reflect earlier half-word copies about that axis. A symmetric raw word with positive q_0 and even central coefficient if odd length lifts to a positive actual decimal integer by splitting each pair into min(9,q) and q-min(9,q), leading digit chosen positive, central digit q_center/2. Given a physical head launch matching clock and preserving scalar-separated pulses forever, this supplies an all-time mismatch marker. **No physical head launch found.**

## Spatial charge and three-emission target

12r steps grow by 4r actual digits, 2r paired sites. N+rev(N)=2N mod9, so over 12r digit sum is unchanged mod9. If exterior and center caps return and j isolated phase-zero pulses are inserted, digit sum changes by 12r+44j. Therefore 3r+8j=0 mod9. For one pulse and p=2r, 44+6p is a unit mod9: impossible with returning caps, any even p. Uniform fixed-p cap supercycle must emit a multiple of nine pulses. Variable spacing permits three pulses iff r=1 mod3. Minimum with each gap >=26 is r_i=(13,13,14), spatial gaps (26,26,28), 480 clocks, added halfwidth 80. Residual cap charge must change by -3r_i-44 mod9 per emission, so the successive classes are h,h+7,h+5,h. This is an arithmetic target, NOT physical closure. Scalar-only cap waiting cycle with no pulses needs r=0 mod3. More generally 3r+8j+Delta(cap charge)=0 mod9.

## True first-pair gate

For F q_0'=2q_0+H_1 with q_0+H_1<10; for G q_0'=q_0 mod10+1 with q_0+H_1>=10. Over the 12 clocks only transitions 1->1 and 1->10 are possible, 8 port-bit paths each; 10 cannot start another macro. An infinite clock therefore forces q_0 trace (1,2,5,11,2,5,10,1,2,4,9,10,1). Allowed H_1 strings: 011010000110,011010000111,011010100110,011010100111,011110000110,011110000111,011110100110,011110100111. Necessary head ports only.

## Reproduction (Python, no dependencies)

```python
P=[10,10,9,8,10,14,6,2,6,8,6,2,6,14,10,8,9,10,10]
clk='FFFGFFGFFFGG'
a=[6]*20+P+[6]*40
initial=a[:]; axis2=58; weighted=0
qs=[44,-74,32,-44,56,-86,152,-20,50,-44,20,-50]
cs=[18,-20,12,-16,22,-36,36,-10,16,-12,10,-16]
ms=[14,12,8,22,18,8,22,10,12,10,20,18]
for t,g in enumerate(clk):
    k=t%2;s=6+6*k;b=s-9*k
    assert all(a[i]==a[axis2-i] for i in range(len(a)) if 0<=axis2-i<len(a))
    if axis2%2==0: assert a[axis2//2]%2==0
    l=[k];h=[0]*(len(a)+1);h[-1]=k;u=[];v=[0]*len(a)
    for q in a:
        z=q+l[-1];u.append(z%10);l.append(z//10)
    for i in range(len(a)-1,-1,-1):
        z=a[i]+h[i+1];v[i]=z%10;h[i]=z//10
    w=v if g=='F' else [b]+v[:-1]
    q=sum(x-s for x in a)
    c=sum(l[1:])+sum(h[:-1])-2*len(a)*k
    assert (q,c,sum(x!=y for x,y in zip(u,w)))==(qs[t],cs[t],ms[t])
    a=[x+y for x,y in zip(u,w)]
    assert sum(x-(18-s) for x in a)==2*q-9*c
    assert a[:4]==[18-s]*4 and a[-4:]==[18-s]*4
    weighted+=2**(11-t)*c;axis2+=g=='G'
assert a==[6]*2+initial[:-2] and weighted==20020
print('PULSE_PASS')
paths=[]
for start in range(1,19):
    rows=[(start,())]
    for g in clk:
        rows=[((q%10+1 if g=='G' else 2*q+h),bits+(h,))
              for q,bits in rows for h in (0,1)
              if (q+h>=10)==(g=='G')]
    paths.extend((start,end,bits) for end,bits in rows)
assert len(paths)==16 and set((a,b) for a,b,_ in paths)=={(1,1),(1,10)}
print('HEAD_PASS')
```

Independent local full checker also tested exact cut and whole-digit identities on 3000 genuine integer additions (45186 cut comparisons). SMT attempts to synthesize alternative symmetric width<=22 pulses of charge 0 or 1 mod3 timed out, not UNSAT. No Lean executable available in this runtime; no kernel verification claimed and no original definitions changed. Next constructive target: actual three-emission head cycle with required residue phases and true H1 gates, not the native all-period exterior graph. No existence result yet.
