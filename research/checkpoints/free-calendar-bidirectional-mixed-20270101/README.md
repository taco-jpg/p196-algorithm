# Bidirectional mixed free-calendar renewal (2027-01-01)

**OPEN. No actual Lychrel seed. Paper reduction and executed finite computations, not Lean-certified.** Main README and recent commits through 41e80fdcb9c9a5b6ba4eb29a6483d714956edae8 checked; no accepted existence certificate reported. Required free-calendar-periodic-quotient-20261231 README read. This continues free-calendar-exact-cap-head-lift-20270101, not the excluded fixed P53 calendar.

## Exact constructive interface
Enumerate genuine canonical caps with at most three symmetric pairs and an optional true even center. Each cap transition uses exact opposite-nine-stock normalization, including incoming/final carries and appended high stock digit 9p on growth. Retain reserve gain r and the complete cap sequence. The full cap width changes by g-2r; a closed growing cap cycle therefore has sum(r)=sum(g)/2>0.

At each stationary exterior column, let the outer port be (l,h,d) and inner (u,v,e), with d=e=0 placeholders on a flat clock. Choose x in 0..18. Exact equations A=x+l-10u, B=x+v-10h require both to be digits. Flat: y=A+B. Growth: y=A+d and e=B. At the actual leading boundary impose l=0,h=g,d=g,x>0. At the stock boundary impose l=p,h=1-p,d=9p on growth, d=0 on flat. Enumerate cyclic x(t) through every temporal phase, retaining the complete port vector. Reverse spatial transitions are exact: compute h,B by divmod(x+v,10), require B=e on growth, choose l with floor((x+l)/10)=u and d with y=A+d (or y=A+B on flat). Temporal reachability pruning retains correlations.

A bidirectional join supplies a stationary exterior for the entire cap cycle. A CLOSED result has no spatial width limit: after the mandatory positive outer column, repeated complete port vectors can be deleted; both directions enumerate inverse relations, so exhaustion of either frontier excludes this exact calendar. LIMIT/DEPTH/interruption is not exclusion.

If a growing join is found, form Q_t(k)=head_t ++ 9^k ++ cap_t ++ 9^k ++ reverse(head_t), k>=1. The physical equations give Q_t(k)->Q_(t+1)(k+r_t) uniformly, retaining the true center. The original palindrome criterion applies: p=1 forces a high coefficient in the head, p=0 forces one in the cap; stock gives 9 outside {0,11}. Realize the initial symmetric coefficients by decimal digits and take the first ordinary image as seed. Induct on the growing return. This is conditional on a join and original-semantics verification.

## Mixed calendar results
Synchronize cap graph with actual leading coefficient x in 1..18. For each cap edge choose inward high carry v, require floor((x+v)/10)=g, compute next leading coefficient x%10+(1 if g else (x+v)%10). This is necessary, not yet a full head. A simple product cycle can revisit the cap at different leading phases, admitting nonidentical temporal blocks.

- K=3: 75,448 cap states, 85,912 edges, 6,216 after in/out pruning. Bounded simple-cap enumeration stopped at 3,000,014 traversed edges; 663 calendars of period <=20. All 663 exact calendars CLOSED, 9,128 emitted cyclic column paths.
- Synchronized product: 111,888 states, 127,284 edges, 2,360 after pruning. Simple product-cycle enumeration up to period 40 completed in 701,893 traversed edges; 172 cycle encounters revisited a cap; 337 distinct calendars.
- 200k port-state limit, 80 layers, interrupted: 183 printed mixed results, 169 CLOSED, 14 LIMIT, 13,017,884 emitted paths.
- 12k limit, 80 layers: all 337 processed, 58 CLOSED, 279 LIMIT, 4,487,914 emitted paths.
- Union: 169 of 337 mixed calendars CLOSED, 168 undecided. Some calendars may overlap the 663 simple-cap calendars. Not exhaustive over arbitrary nonsimple product cycles or periods above 40.
- 69,321 independent original whole-integer cap/center checks passed, reserves 1,3,7, using actual synthetic heads for all four (g,p) types. These are per-frame controls, not full renewal witnesses.
- Positive control recovered a width-53 head for known P53 period-12 calendar: 7 forward + 46 backward layers, 6,330 and 20,735 vertices, 27,105 emitted paths. 36 independent decimal head/stock controls passed. No matching cap asserted.

No joined growing candidate. Lean/Lake absent, no new kernel check. Serotine authenticated but disclosed no slot availability; no registration or interference.

## Reproduction
Run in this directory, Python 3 and C++17:

~~~sh
python caps.py 3 20 3000000 > caps3.json
python mixed.py 3 40 10000000 > mixed3.json
python - <<'PY'
import json
for src,dst in [('caps3.json','calendars.txt'),('mixed3.json','mixedcal.txt')]:
 with open(dst,'w') as f:
  for x in json.load(open(src)): print(len(x['gp']),*x['gp'],file=f)
PY
g++ -O3 -std=c++17 meet.cpp -o meet
./meet 200000 60 1000 < calendars.txt > all.log
./meet 200000 80 183 < mixedcal.txt > mixed-prefix.log
./meet 12000 80 1000 < mixedcal.txt > mixed12k.log
python controls.py
echo '12 3 0 0 1 2 1 0 1 3 0 1 0' > positive.txt
./meet 500000 120 1 < positive.txt > positive.log
python head_controls.py
~~~

Readback blob hashes matching local executed sources:
caps.py d047c45e31509e9dc84511a6a3932575f3f2f8a3; mixed.py 7c39936b55620146c3a9f9c6ceaf08e52d40e78d; meet.cpp 3de56e8a0ff63ce39a659812c340fe88503e4622; controls.py 242844d1e597deecdda992b921e270314ecb17fe; head_controls.py 1e186d314761496e0529e47058178d9d2354818b.

Next: exact leading-prefix product and symbolic port-vector sets to handle longer mixed calendars and the 168 undecided cases. Do not classify cutoff as closure.
