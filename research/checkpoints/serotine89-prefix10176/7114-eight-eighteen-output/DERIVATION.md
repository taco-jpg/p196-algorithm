# Actual fifth outputs for Q3=8 or18

Status: SOURCE_ONLY_COMPLETE_UNCOMPILED. The new source has no native run. It imports accepted FifthChain7114 directly, with accepted FourthChain7114 和 PhysicalTransport transitively available. Existing C4 ranges are consumed without a new proof. Independent physical-binding review is PASS_STATIC_BINDING on sourceff34be5b 和 audit0020cdfb. It confirms both accepted branch contracts, all original cuts, five families, 和 all22 audit arguments; it is not native acceptance. Publication 和 any gate activation remain parent-owned.

## Original physical contract

The single public theorem preserves the same 22 named inputs: C,D,E at width W; F,Q at width W+1; the four consecutive PhysicalStep relations; actual clock0010; prefixes31016,7114,1439,5813,10176; W>=5; 和 Q3=8 or18. Every scalar inlet below remains an application of the original carry function to the same row. No earlier predecessor, future profile, or independent realization is introduced.

Accepted FourthChain gives the common low carries at index4: C,D,E have1 和 F has0. It also gives carry C(W-4)=1 和 carry F(W-3)=1. In the Q3=8 branch, E3=13 和 carry D(W-4)=0. In the Q3=18 branch, E3=18 和 carry D(W-4)=1. The actual low carry Q4 is respectively0 or1.

The accepted FifthChain theorem supplies C4 in10..13 for Q3=8, 和 C4 in14..18 for Q3=18. Its acceptance is original run51682554079/job159761308179, source commit3df626892e0f192b32504c2b894eb0e2a0189e3e, source SHA256810f22743d26a5bebdd4c1f666a4f33631a09696c387233663a59f1f3760be89. No dependency proof or old native stage was rerun.

## Exact linked column equations

Write X=C4,Y=D4,Z=E4,U=F4,V=Q4, with actual inlets

```
a=carry C(W-5), b=carry D(W-5), c=carry E(W-5),
d=carry F(W-4), e=carry E(W-4).
```

The public theorem exposes all nine linked equations:

```
1=(X+a)/10
Y=(X+1)%10+(X+a)%10
carry D(W-4)=(Y+b)/10
Z=(Y+1)%10+(Y+b)%10
e=(Z+c)/10
U=(Z+1)%10+(E3+e)%10
1=(U+d)/10
V=U%10+(U+d)%10
carry Q(W-3)=(V+carry Q(W-4))/10.
```

The E→F growth equation shifts the reflected index by one column; the input e belongs to E at W-4. The F→Q nongrowth equation instead uses d, the actual F carry at W-4. The proof never identifies these two different row carries. W>=5 guards every source index4, with all reflected overlaps retained.

## Common bounds 和 branch facts

Admissibility gives U<=18 和 d<=1. The actual quotient1 forces U>=9. The Q emission then forces V<=17. These bounds apply to both selected branches.

For Q3=8, substituting its accepted X range 和 the actual D quotient0 into the linked equations gives U<=13 和 V<=9. These are necessary same-history bounds. The Q3=18 branch retains the common bounds together with its accepted X range 和 actual low Q carry1.

## Conditional Q3=8 families

The sharper result explicitly assumes V differs from0,4,5,9. It concludes C4 differs from12, V belongs to{1,2,3,6,7}, 和 the actual carry Q(W-3)=0. Its five alternatives are fully expanded in the public Lean type:

| Family | X | Y | Z | U | V | a | b | d | e |
|---|---:|---:|---:|---:|---|---:|---:|---|---:|
| 1 | 10 | 2 | 6 | 10 | 1 | 1 | 1 | 1 | 0 |
| 2 | 11 | 3 | 7 | 11 | 2+d | 0 | 0 | actual binary carry | 0 |
| 3 | 13 | 7 | 15 | 10 | 1 | 0 | 0 | 1 | 1 |
| 4 | 13 | 7 | 16 | 11 | 2+d | 0 | 1 | actual binary carry | 1 |
| 5 | 13 | 8 | 18 | 13 | 6+d | 1 | 1 | actual binary carry | 1 |

c is absent from all five family conclusions. It retains its original physical value 和 bound; no choice of a new carry is asserted. The conditional allowed values of V are at most7. Since the next Q inlet is binary, the final displayed quotient therefore gives the original Q high carry0.

## Verification boundary 和 preserved evidence

The parent-owned enumerate_output.py 和 scalar-evidence.json remain unchanged. They contain preliminary arithmetic evidence only; their finite enumeration was read, not rerun. The two new private Lean helpers provide the corresponding scalar deductions through finite coefficient/carry cases, targeted substitution, 和 omega. The physical consumer binds those helpers to the original rows, uses the accepted C4 bounds, 和 exports one explicit endpoint.

The complete expanded audit applies all 22 named binders. Static checks confirm its exact type identity with the source, one public endpoint, two verbatim private helpers, 和 no proof placeholders. Strict compilation, official same-object replay, imported type audit, 和 axiom inspection remain necessary before this new endpoint is accepted. The four exclusion hypotheses are not discharged here, 和 no whole Q3=8 exclusion or P196 resolution is claimed.
