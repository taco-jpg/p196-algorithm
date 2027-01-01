# Dual-release offline inverse language (December 31, 2026)

**Partial result only; no Lychrel existence claim, no new Lean theorem or axiom.** Source: Recovery962DualNeutralRelease.lean, exact blob 15467271e874b781a497853e66a88e1201cf8b21, published commit e43f6670f780ad6b5fbc23c9e1f4be35ab510898. The four 52-cell collars are T0=P, T1=W, T2=rev W, T3=rev P. The two one-step releases preserve all four stock counts. This checkpoint instead permits arbitrary nonuniform intermediate raw pair sums, and synchronizes two stock counts across disjoint intervals offline.

## Exact carry relation

Represent a positive decimal integer by its folded pair sums q in outer-to-inner order and optional actual center digit x. Its next integer is independent of the choice of digits realizing each pair sum. A root with first q>0 can always be realized with a nonzero leading digit. An odd q anywhere certifies nonpalindromicity of every realization of that row.

For each inverse layer choose g=0 (flat F) or 1 (growth G). Read the target pair sums r from the exterior. State (l,h,p) consists of low-side incoming carry l, high-side outgoing carry h, and the previous high digit p, unused in F. For a guessed source q in 0..18 and high-side incoming carry k in 0..1, put a=q+l, b=q+k. Require floor(b/10)=h. The next state is (floor(a/10),k,p'), where p'=b mod 10 in G and p'=0 in F. In F require r=(a mod 10)+(b mod 10); in G require r=(a mod 10)+p. Initial state is (0,g,g), and the first q in every layer must be positive. Thus growth is aligned by the actual leading digit 1, not an arbitrary shift.

With target parity odd, inverse G has even source, and the terminal condition is l=h and p equals the target center. With target parity even, inverse G has odd source: remove the final target pair from ordinary scanning, choose actual source center x in 0..9, require floor((2x+l)/10)=h and final target pair=p+((2x+l) mod 10). F preserves parity: for even require l=h; for odd choose x with floor((2x+l)/10)=h and (2x+l) mod 10 equal to the target center. These equations are the genuine decimal carry and terminal conditions.

One additional exact restriction: for a constant extreme target block r=0 or 18, a flat inverse block of length >=2, or a growth inverse block of length >=3, must be uniform. For 0 the source letters are all 0 or all 9; for 18 they are all 9 or all 18. To verify: enumerate the above transition equation for l,h,k in {0,1}, p in {0,...,9}, q in {0,...,18}. The F extreme graphs each have two isolated self-loops (source labels as just stated) and one isolated nonloop edge. The G extreme graphs each have two recurrent self-loops and only transient paths of length <=2 outside the self-loop components. Exits from a self-loop, when present, have the same source label as that loop and cannot return or continue to a different loop. This is a local restriction, not an assertion of all-depth inverse uniformity; neutral 9 blocks can have arbitrary nonuniform walks.

## Explicit two-count predicate

For H inverse steps and calendar gamma in {F,G}^H, let R count inverse G steps from even target parity (each removes one folded pair). Construct a layered state tuple with one carry state per step, plus an H-bit mask recording whether an odd source q has occurred in each row. A column transition of target letter r existentially chooses the q in each layer; the source letter of layer i is the target letter of layer i+1 at that same column. It updates the mask and all carry states. No choices at a stock's two interfaces are independent: the entire layered state is propagated. Let M_r be this Boolean relation, and P_i the ordered product for collar T_i (P_0's first column uses the positive-q restriction). Let I be the tuple of initial states, and E_R the terminal acceptance set obtained by recursively consuming the remaining R zeros using the above true-center equations, starting at odd center 0, ending with no residual pair and all odd-witness bits set. The first 208+2a+2b columns are common to all rows.

Define the concrete offline language
```
L_gamma(a,b) := I P_0 M_9^a P_1 M_18^b P_2 M_9^a P_3 M_0^b E_R != empty
```
for a,b>=0. This is exactly the sufficient odd-witness inverse language for target
```
P 9^a W 18^b rev(W) 9^a rev(P) 0^(R+b), actual center 0.
```
It allows all nonuniform hidden row words, not just uniform stock preimages; the two synchronized counts are genuine. Root halfwidth is exactly 208+2a+2b, independent of H except through the chosen counts. For fixed gamma this is an effective grammar: Boolean relation powers are eventually periodic separately in a and b, so finite products of unary preperiod/congruence classes describe membership. Equivalently, for independently variable u,v,w,z>=R, use M_9^u, M_18^v, M_9^w, M_0^(z-R). A min-plus traversal of the four stock loops computes the minimum root residual without enumerating all determinized subsets. This is an offline full-history construction, not an online mask policy.

An actual all-depth closure would follow from proving a constant C with, for arbitrarily large H, some gamma,a,b satisfying L_gamma(a,b) and a+b<=C. All roots would then belong to a fixed finite set of positive integers. The finite acceptance results below do **not** establish this uniform bound. In particular the regular powers at each H have state spaces depending on H, so finite-H eventual periodicity does not prove all-H closure.

## Computation and exact original-decimal witness

The fixed-root specialization a=b=0 accepts the reverse calendar prefix of GFFF repeated through H=13 (GFFF GFFF GFFF G). In particular:

| H | R | root pairs | peak reachable layered states |
|---:|---:|---:|---:|
| 9 | 1 | 208 | 29902 |
| 10 | 1 | 208 | 112822 |
| 11 | 1 | 208 | 431226 |
| 12 | 1 | 208 | 1654930 |
| 13 | 2 | 208 | 862300 |

H=14 was not completed within the execution budget; it is not a rejection. The arbitrary-count layered calculation at H=4 (reverse GFFF) accepts all independent nonnegative stock counts, including zero. H=5 with GFFFF fails already at T0 in that restricted odd-witness search; GFFFG accepts. The H=13 accepting path was reconstructed by exact predecessor membership in the stored forward sets.

Reproduce H=13 using the companion source:

```sh
g++ -O3 -std=c++17 fixed_root_witness.cpp -o /tmp/dual_witness
/tmp/dual_witness 1000100010001
```

Actual positive 417-digit seed, obtained by choosing valid digits for the reconstructed pair sums:

```
140000000000000000000000070000000000000000000000600000200000000000000000400000000000040000000000000000000000000000000000000000000004000000000000000040000000050000000000000000000070000000000001000000000000000072025231460841997995624584950599516571318802876665997154824993332179118682438992494050430921879522962334713637685391580028993754150494299834286811971233349993189997566678208813175615995059495690781204770376699
```

Independent ordinary decimal-integer check (not Lean/kernel certification):

```python
s = "140000000000000000000000070000000000000000000000600000200000000000000000400000000000040000000000000000000000000000000000000000000004000000000000000040000000050000000000000000000070000000000001000000000000000072025231460841997995624584950599516571318802876665997154824993332179118682438992494050430921879522962334713637685391580028993754150494299834286811971233349993189997566678208813175615995059495690781204770376699"
P = (1,5,10,12,13,10,3,7,14,11,4,2,3,9,15,7,9,15,11,14,13,13,14,5,5,12,6,15,6,7,11,12,8,4,4,9,16,8,2,10,15,13,12,12,11,12,17,4,5,4,7,2)
W = (16,11,14,13,14,1,6,7,6,6,5,3,8,16,10,2,9,14,14,10,6,7,11,12,3,12,6,13,13,4,5,5,4,7,3,9,11,3,9,15,16,14,7,4,11,15,8,5,6,8,13,17)
assert len(s)==417
cal=[]
for _ in range(13):
    assert s != s[::-1]
    t=str(int(s)+int(s[::-1]))
    cal.append(str(len(t)-len(s)))
    s=t
assert s != s[::-1] and len(s)==421 and s[210]=="0"
assert tuple(int(s[i])+int(s[-1-i]) for i in range(210)) == P+W+W[::-1]+P[::-1]+(0,0)
assert "".join(cal)=="1000100010001"
```

Verified length sequence: 417,418,418,418,418,419,419,419,419,420,420,420,420,421. A direct extension of this particular reconstructed root by the next inverse F fails in the odd-witness language; another root must be chosen offline, or a different calendar used. This is exactly why a single chosen online ancestor cannot establish closure.

## Remaining mathematical target

Prove the uniform two-count bound by a temporal residual induction or find a repeatable physical carry/collar return. The state-space growth of the fixed-H product is not an all-depth proof and running deeper alone is not the objective. The observed H=13 bounded-root path is a useful positive test for the concrete predicate. No Lean compiler is present in the execution environment, so this checkpoint is explicitly an analytic/computational finding rather than a newly kernel-verified theorem.
