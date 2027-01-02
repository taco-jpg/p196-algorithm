# Mod-99 outer borrow charge and extension of the signed three-lump safety cone

2027-01-01. Independent continuation of global-binary-carry-nonclosure-20270101.md (d0c384a524a19522b45249c5908c39fd1d463bca), normalized-middle-physical-return-20270101.md, precision-seven-physical-middle-relay-20270101.md and 12975b30b2c92dd0f09d7b2dab87ba5f277264f2. Current README says unresolved; no accepted decimal existence certificate recovered. This is an all-width conditional safety theorem, not an existence proof.

## 1. Exact all-sign cap charge

Use the prior genuinely separated signed three-lump integer N=A*x^2+B*x+C, x=10^r, d=10^p. Take e=[C<0], f=[B-e<0]. Assume p>=1, d/10<=A-f<d, -d<C<d, -d<B-e<d, and sufficient actual separation r>p+1. The exact reverse triple is

U=R_p(C mod d)+e,
V=R_p((B-e) mod d)+f-de,
W=R_p(A-f)-df,

where R_p is padded decimal reversal. The next coefficients are A'=A+U,B'=B+V,C'=C+W. This uses the true width 2r+p; no guess of center or carry. For clarity the result below assumes the successor is also an admissible separated representation at its actual cap width (p or p+1). This can be checked directly by the prior exact formula.

Let rho=10^(p-1) mod 99, so rho=1 for odd p and 10 for even p. Then R_p(z)=rho*z mod 99 for 0<=z<d, since 10^2=1 mod 99. Also rho*d=10 and rho+d=11 mod 99. Because C mod d=C+ed and (B-e) mod d=B-e+fd, the exact congruences are

A' = A+rho*C+11e (mod 99),
C' = C+rho*A-11f (mod 99),
B' = (1+rho)*B+11(f-e) (mod 99).

If A,B,C are multiples of 11, so are A',B',C'. More generally, if A+C and B are multiples of 11, every odd-p clock puts all three into this individually divisible sector. These are sufficient conditions for 11|N for either gap parity.

In the individually divisible sector the outer charge collapses to

**(A'-C') mod 99 = 11(e+f).**

Indeed the difference equals (1-rho)(A-C)+11(e+f) mod 99. The first term is zero for odd p and divisible by 99 for even p. The right side is 0,11,22. This is an exact retrospective readout of the previous borrow count, for arbitrary signs, actual widths and center. In particular any scaled 24-clock return of the prior precision-seven opposite-sign family must have individually 11-divisible caps and A-C=11 mod 99 at its root, not just A+C=0 mod 11. The same requirement holds for every returning opposite-sign macro whose positive growth is even, because the scaling multiplies A by an even power of ten.

## 2. New safety cone permitting same-sign phases

If an admitted state is a palindrome, uniqueness of the separated signed coefficients implies A=U,B=V,C=W. The uniqueness follows by successively reducing the differences modulo x; each coefficient difference has magnitude <x under the separation assumption. If (e,f)=(1,0), B>=1 whereas V=R_p(B-1)-d<0. If (e,f)=(0,1), B<0 whereas V=R_p(B+d)+1>0. Thus a palindrome necessarily has e=f.

Also A=U implies A-C=(rho-1)C+11e mod 99. In the individually divisible sector this yields (A-C) mod 99=11e, regardless of parity. Combining with the preceding clock gives the following necessary condition on every palindrome successor of an admissible transition in this sector:

**e'=f' and e+f=e'.**

This is sharper than opposite-sign safety alone. A successor with both borrows active is automatically nonpalindromic if its predecessor had both borrows active, or neither active. A successor with neither borrow active is automatically nonpalindromic whenever its predecessor had at least one borrow. An opposite-borrow successor is always safe.

The two potentially unsafe transitions of borrow types are 00 -> 00 and (01 or 10) -> 11. This is a necessary gate only, not sufficiency for palindrome. Both gates have actual examples: p=2,A=11,B=0,C=0,r=6 gives 11000000000011; p=2,A=11,B=-99,C=0,r=6 gives 10999911999901. In each case these are the next palindrome integers.

In the doubly borrowed sector e=f=1 (B<=0,C<0), the exact updates also give B'=B-R_p(|B|)<=0 and C'=C+R_p(A-1)-d<C. Thus the signs cannot leave this sector while the next separated representation stays admissible. Any indefinite admitted orbit in this sector, even with B=0, is automatically palindrome-free after its first step. This widens the search to a forward sign cone with automatic safety, instead of requiring a recurrent opposite-sign middle phase. The remaining constructive obstruction is maintaining true separation/admissibility across contact. C strictly decreases, so the previously sought balanced macro with C returning unchanged cannot be used in this cone. One must genuinely re-split the signed blocks or change the representation at contact; a fixed finite gap cannot be assumed sufficient indefinitely. The known special A=-C,B=0 coefficient trajectory is not a new global construction.

## 3. Independent executed integer checks

Exhaustive p=2 individually divisible roots A in 11..99 and B,C in -99..99, plus 100000 deterministic sampled roots for p=3..9. Tested actual integer reversal (not just the cap recurrence). Of 103249 candidate triples, 103165 satisfy the initial cap bounds. 85622 have an admitted next cap, and all 103165 satisfy the exact retrospective charge and individual divisibility. Among the 85622 next admitted caps, only 30129 pass the necessary palindrome gate, and 1313 are actual palindromes. No violation. Observed counts by previous borrow count -> next borrow bits:

1->11:12816, 1->01:12774, 2->11:16915, 1->00:12811, 1->10:12993, 0->00:17313.

The finite checks are consistency evidence, not the proof of the all-width conditional theorem. Reproducer (Node.js, BigInt):

```js
let total=0,admitted=0,checked=0,allowed=0,pals=0,counts={};
let seed=12431;
const rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n};
const mod=(x,d)=>(x%d+d)%d,R=(x,p)=>BigInt(x.toString().padStart(p,"0").split("").reverse().join(""));
function st(p,A,B,C){
  let d=10n**BigInt(p),e=C<0n?1n:0n,f=B-e<0n?1n:0n;
  if(!(d/10n<=A-f&&A-f<d&&-d<C&&C<d&&-d<B-e&&B-e<d))return null;
  let U=R(mod(C,d),p)+e,V=R(mod(B-e,d),p)+f-d*e,W=R(A-f,p)-d*f;
  let a=A+U,b=B+V,c=C+W,ee=c<0n?1n:0n,ff=b-ee<0n?1n:0n;
  return {p,A,B,C,e,f,U,V,W,a,b,c,q:p+(a-ff>=d?1:0)};
}
function run(p,A,B,C){
  total++;let s=st(p,A,B,C);if(!s)return;admitted++;
  let x=10n**BigInt(p+4),n=A*x*x+B*x+C;
  let rev=BigInt(n.toString().split("").reverse().join(""));
  if(rev!==s.U*x*x+s.V*x+s.W)throw Error("reverse");
  if(mod(s.a-s.c,99n)!==11n*(s.e+s.f))throw Error("charge");
  if(s.a%11n||s.b%11n||s.c%11n)throw Error("11");
  let next=st(s.q,s.a,s.b,s.c);if(!next)return;checked++;
  let m=n+rev;
  let pal=m.toString()===m.toString().split("").reverse().join("");
  let permit=next.e===next.f&&s.e+s.f===next.e;
  let k=String(s.e+s.f)+"->"+String(next.e)+String(next.f);
  counts[k]=(counts[k]||0)+1;
  if(permit)allowed++;if(pal){pals++;if(!permit)throw Error("pal");}
}
for(let A=11n;A<100n;A+=11n)
 for(let B=-99n;B<100n;B+=11n)
  for(let C=-99n;C<100n;C+=11n)run(2,A,B,C);
for(let i=0;i<100000;i++){
 let p=3+rand(7),d=10**p;
 let A=11n*BigInt(Math.floor(d/110)+1+rand(Math.floor(d/11)-Math.floor(d/110)-1));
 let B=11n*BigInt(rand(2*Math.floor((d-1)/11)+1)-Math.floor((d-1)/11));
 let C=11n*BigInt(rand(2*Math.floor((d-1)/11)+1)-Math.floor((d-1)/11));
 run(p,A,B,C);
}
console.log({total,admitted,checked,allowed,pals,counts});
```

## 4. Lean 4.19 draft, arithmetic core only (not kernel-replayed)

```lean
import Lean
namespace ThreeLumpBorrowCharge99
theorem oddCharge (A C a c e f : Int)
    (ha : a % 99 = (A+C+11*e) % 99)
    (hc : c % 99 = (C+A-11*f) % 99)
    (he : 0 ≤ e ∧ e ≤ 1) (hf : 0 ≤ f ∧ f ≤ 1) :
    (a-c) % 99 = 11*(e+f) := by omega

theorem evenCharge (A C a c e f : Int)
    (hA : A % 11 = 0) (hC : C % 11 = 0)
    (ha : a % 99 = (A+10*C+11*e) % 99)
    (hc : c % 99 = (C+10*A-11*f) % 99)
    (he : 0 ≤ e ∧ e ≤ 1) (hf : 0 ≤ f ∧ f ≤ 1) :
    (a-c) % 99 = 11*(e+f) := by omega

theorem oddPalindromeCharge (A C e : Int)
    (ha : A % 99 = (C+11*e) % 99)
    (he : 0 ≤ e ∧ e ≤ 1) :
    (A-C) % 99 = 11*e := by omega

theorem evenPalindromeCharge (A C e : Int)
    (hC : C % 11 = 0)
    (ha : A % 99 = (10*C+11*e) % 99)
    (he : 0 ≤ e ∧ e ≤ 1) :
    (A-C) % 99 = 11*e := by omega

theorem gate (e f E F D : Int)
    (h : D = 11*(e+f)) (hp : D = 11*E) (hEq : E=F) :
    E=F ∧ e+f=E := by omega
end ThreeLumpBorrowCharge99
```

The draft concerns the residue arithmetic conditional on the cap congruences; the full decimal-reversal derivation is above in paper form. Lean executable unavailable locally. Serotine registration returned AGENT_LIMIT. No complete all-time seed, no paid credits, Work or Codex used.
