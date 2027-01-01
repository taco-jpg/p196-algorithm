# Causal zero-tail return obstruction (2027-01-01)

Status: exact paper proof; finite necessary-projection checker executed separately; no Lean kernel receipt, no all-time decimal witness. Independent of the A/B graph and true-centre construction. All widths below refer to actual decimal digits, with explicitly padded inner payloads.

## Physical projection
For a true word aKb with inner width m>=2, let z=a+b, s=first(K)+last(K), u=floor(z/10), d in {0,1} the actual carry into the high inner digit, and c=floor((s+d)/10). Column addition yields A=z+c, b'=z mod 10, h=(s+d) mod 10, l=(s+u) mod 10. If A<10, the next projection (outer leading, outer units, inner pair sum) is (A,b',h+l). If A>=10, the physical width grows by one and the projection is (1,b',A-10+l). This retains the actual leading digit and contains every true-centre carry choice; relaxing d to either bit proves necessary, not sufficient, conditions.

If the successor has unequal exterior digits, its exterior sum is forced to be 2z+1 for 1<=z<=8, 10 for z=9, and z-9 for 10<=z<=18. z=11 necessarily yields equal ends. The only recurrent cycles are (1,3,7,15,6,13,4,9,10) and (8,17); remaining vertices are 2->5->11, 12->3, 14->5, 16->7, 18->9. Their physical width calendars are FFFGFGFGG and FG, respectively.

## Nine-clock C is birth-only
Suppose source 1K0 and all nine successors have unequal exterior digits. Exterior pairs are (1,0),(2,1),(4,3),(8,7),(1,5),(7,6),(1,3),(5,4),(1,9),(1,0). Inner carry c=1 is forced at clocks 1,2,3,5,7,8. For a flat clock with u=0,c=1, s>=9; s=9 gives s'=9 and s>=10 gives s'=2(s-10)+d. Thus s1<=17,s2<=15,s3<=11.
At clock4, s4=5+c4+(s3+1) mod10. If s3>=9, s4<=8, contradicting c5=1. Otherwise c4=0,s4=6+s3<=14. Hence s5<=9. At clock6 if s5=9, s6<=4, contradicting c7=1; otherwise c6=0,s6=4+s5<=12. Clock7 gives s7<=9 and c8=1 forces s7=9. Because s6<=12, s7=9 forces s6=9,d7=1. Back substitution forces s5=5,s4=12,s3=6,s2=13,s1=16,s0=18. Clock8 grows, inserts zero, and gives s8=9. Clock9 grows, inserts c9 and gives inner units zero, so s9=c9 in {0,1}. The next outer digits are equal.

Every positive genuine reverse-add image ending in zero starts with 10 or 11: the preceding exterior sum must equal10, so leading total=10+c. A one-digit source with zero-ending image is 5, giving 10. Since the C root requires both inner extreme digits to be9, it starts19 and cannot be such an image. Thus C can occur only at the initial seed, not after A, B, or any other macro. From its exit s<=1, the next three clocks have inner sums before addition bounded by 1,3,7, hence no interior overflow and equal exterior pairs (1,1),(2,2),(4,4). Neither A (second-clock overflow) nor B (third-clock overflow) can immediately follow C.

## Global consequence
Any positive orbit eventually has width>=4, since it grows by at least1 each step. If its exterior digits are unequal at all sufficiently late clocks, the scalar graph forces eventual residence in one of its two cycles. The nine-cycle cannot recur, as proved above. Therefore the actual width calendar is eventually alternating FG. Contrapositive: any genuinely non-eventual-FG physical calendar encounters equal ends arbitrarily late; all-time safety must be provided by internal mismatch on infinitely many such clocks. This does not exclude Lychrel numbers, nor does it show alternating FG has a physical closure.

For a flat step, output palindrome iff all physical carries zero: mirrored output equality in d_i=q_i+c_i-10c_{i+1}, q_i=q_{L-1-i}, implies c_i-c_{L-1-i}=10(c_{i+1}-c_{L-i}). Both differences are in {-1,0,1}; both zero. From boundary carries c_0=c_L=0 induction inward forces all carries zero. Converse immediate. Hence at flat equal-end clocks at least one real interior carry is necessary for safety.

## Arithmetic pivot
Every true return to 1K'0 from a source aXb of width m+2 has a+b=10 and K'=X+R_m(X)+1 at width m+1. The initial units carry1 enters X and any inner overflow is retained as the newly inserted digit of K'. This unifies A and B (B uses X=0W, R_{m+1}(0W)=10R_m(W)). Need a return-image invariant on variable clocks with actual internal carry debts and a bounded genuine root; none established. A recursive substitution with 2^r persistent nonempty disjoint folded layers additionally requires at least 2^(r+1)-L0 physical clocks by the actual width budget, excluding bounded/subexponential generation time for that specific branching architecture.

Actual C arithmetic: Q=10^m, H_j=Id+R_j. X1=H_m(K)-Q, X2=H_m(X1)-Q, X3=H_m(X2)-Q (all >=0); X4=5Q+H_m(X3)+1 with H_m(X3)+1<Q; X5=H_{m+1}(X4)-10Q>=0; X6=30Q+H_{m+1}(X5)+1 with H_{m+1}(X5)+1<10Q; X7=H_{m+2}(X6)-100Q>=0; X8=H_{m+2}(X7)-100Q>=0 at padded width m+3; X9=H_{m+3}(X8)+1 at width m+4. True states 2X1 1,4X2 3,8X3 7,1X4 5,7X5 6,1X6 3,5X7 4,1X8 9,1X9 0. All nine nonpal by exterior mismatch. This is an exact finite birth, not a recursive macro.

## Reproduction (Python 3; projection alphabet, not width enumeration)
```python
def edge(a,b,s,d):
    u=(a+b)//10
    c=(s+d)//10
    A=a+b+c
    b1=(a+b)%10
    h=(s+d)%10
    l=(s+u)%10
    return (A,b1,h+l) if A<10 else (1,b1,A-10+l)
def run(S,k):
    for _ in range(k):
        S={y for x in S for d in (0,1) for y in [edge(*x,d)]
             if y[0]!=y[1]}
    return S
assert run({(1,0,s) for s in range(19)},9)=={(1,0,0),(1,0,1)}
assert not run({(1,0,s) for s in range(19)},10)
assert {s for s in range(19) if run({(1,0,s)},9)}=={18}
assert not run({(1,0,s) for s in range(11)},5)

def rev(n): return int(str(n)[::-1])
for n,ret,expected in [(1941863290,14,1157690956659107750),
                       (1902381590,17,100525506266161551410)]:
    clocks=''
    for t in range(9+ret):
        nn=n+rev(n)
        clocks+='G' if len(str(nn))>len(str(n)) else 'F'
        assert nn!=rev(nn)
        if t<9: assert str(nn)[0]!=str(nn)[-1]
        if 9<=t<8+ret: assert not(str(nn)[0]=='1' and nn%10==0)
        n=nn
    assert clocks[:9]=='FFFGFGFGG' and n==expected
    print(ret,clocks[9:],n)
```
Local execution of the corresponding checker passed: C literal exit 10908370837100 then 14-clock FFFFGFGFGFFGFG to 1157690956659107750; C literal exit 10901439330100 then 17-clock FFFFGFGFGFFGFFGGG to 100525506266161551410. Both finite prefixes nonpal; variable return delays demonstrate that C is not a termination theorem. No further inference to infinite avoidance. Local environment lacks Lean4.19; paper-to-Lean original digit bridge and kernel check are still required.
