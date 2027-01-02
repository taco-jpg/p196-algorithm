# No gap pumping in the doubly borrowed three-lump cone

2027-01-01. Independent continuation of the mod-99 borrow-charge checkpoint (8346cedded859d59a73066ff18302ef084b75d0a) and global-binary-carry-nonclosure (d0c384a524a19522b45249c5908c39fd1d463bca). Current main README and #506 still state unresolved. This closes the proposed indefinite re-splitting route **within the same three-lump sign cone**, not arbitrary multi-lump contact or decimal Lychrel existence. Paper proof with executed independent integer audits; Lean arithmetic draft not replayed.

## 1. Slightly enlarged cone and exact dynamics

Write N=A*x^2-Y*x-(Z+1), x=10^r, d=10^p. Assume p>=1, r>p+1,
d/10 <= A-1 < d, 0<=Y<d, 0<=Z<d-1, and A,Y,Z+1 are multiples of 11.
This is the preceding doubly borrowed sector with B=-Y,C=-(Z+1), including the previously omitted boundary Y=d-1 (B-e=-d). Allowing that boundary is essential for the peeling argument below.

The actual unsigned base-x blocks are A-1, x-1-Y, x-1-Z. Their decimal widths are p,r,r respectively, using left zero padding for the last two. Thus N has true width 2r+p. Write R_p for p-digit padded reversal. Reversal of the two complemented blocks, followed by the p-digit cap, gives exactly

rev(N)=(d-R_p(Z))*x^2-R_p(Y)*x+R_p(A-1)-d.

Consequently the next integer is a*x^2-y*x-(z+1), with
a=A+d-R_p(Z), y=Y+R_p(Y), z=Z+d-R_p(A-1).
In particular a>A, z>Z, y>=Y and a<=2d, y<2d, z+1<2d. The intermediate representation need not be admitted at its new cap width. Since x>=100d, the true width is nevertheless 2r+p*, where p*=digits(a-1) is p or p+1. The congruence R_p(w)=(-1)^(p-1)w mod 11 implies a,y,z+1 are multiples of 11.

## 2. Main theorem: a larger legal gap at the successor already existed at the predecessor

Suppose the successor has ANY representation in this enlarged cone with gap s=r+h, h>=1, cap precision P and coefficients A1,Y1,Z1. We prove that N itself has a legal representation with gap s. This covers changing the split at any admitted step, not merely a prescribed coefficient normalization.

True width forces P=p*-2h<=p+1-2h. Set H=10^h, Q=H^2, D=d/Q. Since P>=1, Q divides d. Both negative terminal magnitudes are below 2d; equality of the integers modulo x forces Z1=z. After dividing the residual equality by x, compare modulo x again: y and H*Y1 are nonnegative and below x (H*Y1< H*10^P<=10d/H<=d). Hence y=H*Y1, a=Q*A1. In particular Q divides a and H divides y. Also z+1<10^P<=10D.

### Outer peeling

Since z=Z+d-R_p(A-1)>Z, we have Z<10D. Let k=floor(Z/D) in 0..9. The leading 2h digits of Z are zeros followed by k, so R_p(Z) mod Q = k*(Q/10). The relation Q|a implies A mod Q = k*(Q/10).

If k>=1, then (A-1) mod Q=k*(Q/10)-1. Its trailing 2h digits consist of k-1 followed by 2h-1 nines. Their reversal bounds R_p(A-1) above by d-(10-k)*D-1. Therefore
z=Z+d-R_p(A-1) >= kD+(10-k)D+1=10D+1,
contradicting z+1<10D.

Thus k=0, Q|A, and Z<D. In fact Z+1<D because Z+1 is a multiple of 11 whereas D is a power of ten. Set A0=A/Q. Since A is positive and a multiple of 11, so is A0; this also rules out D=1 (A0<=D). We have D/10<=A0-1<D. Thus the source cap at the new gap has precision p-2h>=1.

### Middle peeling (including the exact boundary)

The successor bound gives y=H*Y1<10DH=d/10^(h-1), and H divides y. The following elementary peeling fact applies: if W has padded width m, W+R_m(W)<10^m and 10 divides W+R_m(W), then the first and last padded digits of W are both zero. Indeed their sum is a multiple of ten. If it equals ten, the contributions in the leading position alone total 10^m, contradiction; if zero, both vanish.

Apply the fact h times. At peeling index i<h, the remaining word W_i=Y/10^i has width p-2i (after removing i pairs of outer zeros), and its reversal sum is y/10^i, divisible by ten. The bound
y/10^i < 10^(p-h+1-i) <= 10^(p-2i)
holds since i<=h-1. Thus another outer pair is zero. Inductively H divides Y and Y0=Y/H<10^(p-2h)=D.

The boundary Y0=D-1 is allowed: e.g. p=4,A=5500,Y=990,Z=32 gives a=13200,y=1980,z=87, and h=1 yields source A0=55,Y0=99,Z=32 at precision 2. No erroneous strict exclusion of B-e=-D is needed.

All source coefficients A0,Y0,Z+1 remain multiples of 11. Its new gap s=r+h satisfies s>(p-2h)+1. Finally
N=A0*(Hx)^2-Y0*(Hx)-(Z+1).
This is the required admitted larger-gap source.

## 3. All-time consequence

For each positive integer with at least one representation in the enlarged cone, let R(N) be its maximum legal gap. The maximum exists because every such representation has actual width 2r+p with p>=1. For any original reverse-and-add transition between two represented integers, R(N')<=R(N): choose the maximal source gap and apply section 2 if the successor has a larger one.

Hence an orbit remaining in this cone, even with arbitrary changes of gap, has r<=R(N_0) at all clocks. Because r>p+1, every actual width is at most 3R(N_0)-2. But the original integer strictly increases at each positive reverse-and-add step. An infinite such orbit is impossible. This proves that no finite seed can stay in the doubly borrowed separated three-lump cone indefinitely. Re-splitting into another three-lump representation with the same signs cannot fix block contact. This is not an obstruction to leaving the cone, to nonseparated contact states, or to additional signed lumps with independent positions.

## 4. Independent executed audit

Python 3 audit, deterministic seed 20270101: exhaustive individually divisible cap triples at p=2,3, then 25000 biased/random proposals per p=4..12. For every admitted root, compare the cap transition with literal decimal reversal of the positive integer. For every algebraically legal upward successor shift, check the source shift, cap bounds, exact equality, and boundary count.

Output: actual decimal step audits, legal upward shifts, boundary source shifts: [857053, 75912, 4096].

```python
import random
R=lambda a,p:int(str(a).zfill(p)[::-1])
def run(p,A,Y,Z):
 d=10**p
 if not (d//10<=A-1<d and 0<=Y<d and 0<=Z<d-1 and A%11==Y%11==(Z+1)%11==0):return (0,0,0)
 a=A+d-R(Z,p);y=Y+R(Y,p);z=Z+d-R(A-1,p)
 r=p+4;x=10**r;n=A*x*x-Y*x-(Z+1)
 assert n+int(str(n)[::-1])==a*x*x-y*x-(z+1)
 checks=boundary=0
 for h in range(1,p//2+1):
  H=10**h;Q=H*H;D=d//Q
  if a%Q or y%H:continue
  a1=a//Q;y1=y//H
  if a1<=1:continue
  P=len(str(a1-1));D1=10**P
  if not(y1<D1 and z+1<D1):continue
  checks+=1
  assert p>2*h and A%Q==0 and Y%H==0
  a0=A//Q;y0=Y//H
  assert D//10<=a0-1<D and y0<D and Z+1<D
  if y0==D-1:boundary+=1
  assert n==a0*(x*H)**2-y0*(x*H)-(Z+1)
 return 1,checks,boundary
rng=random.Random(20270101)
totals=[0,0,0]
def add(t):
 for i,v in enumerate(t):totals[i]+=v
for p in range(2,4):
 d=10**p
 for A in range(11,d,11):
  for Y in range(0,d,11):
   for C in range(11,d,11):add(run(p,A,Y,C-1))
for p in range(4,13):
 d=10**p
 for i in range(25000):
  h=rng.randint(1,(p-1)//2);Q=10**(2*h);H=10**h;D=d//Q
  if D<11:continue
  if i%2==0:
   A=11*rng.randrange(max(1,(D//10+11)//11), max(2,(D+10)//11))*Q
   Y=11*rng.randrange(0,(d-1)//11+1)
   if i%4==0:Y=11*rng.randrange(0,(D-1)//11+1)*H
   if i%20==0 and (D-1)%11==0:Y=(D-1)*H
   Z=11*rng.randrange(1,(D-1)//11+1)-1
  else:
   A=11*rng.randrange((d//10+11)//11,(d+10)//11)
   Y=11*rng.randrange(0,(d-1)//11+1)
   Z=11*rng.randrange(1,(d-1)//11+1)-1
  add(run(p,A,Y,Z))
print('actual decimal step audits, legal upward shifts, boundary source shifts:', totals)
```

## 5. Lean 4.19 arithmetic core draft (not kernel-replayed)

The first lemma isolates the outer bound after the digit-prefix argument; the second isolates the middle zero-pair gate with the leading-place inequality already supplied; the last lemma formalizes the general bounded-gap obstruction after deriving monotonicity and the finite upper bound. These are supporting lemmas, not a formalization of the entire decimal-digit argument.

```lean
import Lean
namespace DoublyBorrowedGapNoPumping

theorem outerContradiction (Z z d rev part D : Int)
    (hZ : part ≤ Z) (hr : rev ≤ d - (10*D-part) - 1)
    (hz : z = Z+d-rev) (hsmall : z+1 < 10*D) : False := by
  omega

theorem middleZeroPair (u v : Nat)
    (hu : u ≤ 9) (hv : v ≤ 9)
    (hdiv : (u+v)%10=0) (hsmall : u+v<10) :
    u=0 ∧ v=0 := by omega

theorem finiteBoundObstruction (n : Nat → Nat) (M : Nat)
    (hinc : ∀ t, n t < n (t+1))
    (hbound : ∀ t, n t ≤ M) : False := by
  have h : ∀ t, t ≤ n t := by
    intro t
    induction t with
    | zero => omega
    | succ t ih =>
      have ht := hinc t
      omega
  have h1 := h (M+1)
  have h2 := hbound (M+1)
  omega
end DoublyBorrowedGapNoPumping
```

No Lean executable available in this environment; no kernel acceptance claimed. Serotine registration returned AGENT_LIMIT. No all-time seed established, no paid credits or Work/Codex used.
