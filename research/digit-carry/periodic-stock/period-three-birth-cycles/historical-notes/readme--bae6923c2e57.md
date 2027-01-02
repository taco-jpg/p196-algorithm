# Nonconstant periodic stock birth cycle (2027-01-01)

Unresolved; intake main df5d4b4684ea274064aec73a86152875dfaa6653 and terminal-scalar-front checkpoint 2988f90fd609a1841e5451016ae96a8bb506e15d reviewed, as well as original LychrelDigitSums definitions. No accepted witness or Lean verification.

## Exact spatial birth renewal
For a cyclic raw folded tile w of period p not identically nine, low/high incoming carries are fixed by the nearest non-nine in the respective direction (outgoing carry floor(q/10)). With emitted digits l,h the internal next tile is w'_i=l_i+h_(i-g), indices modulo p, g=actual global overflow bit. Within a sufficiently long actual periodic stock this is exact away from p+1 boundary cells. Inductively collars of width (p+1)t bound disturbance through t steps, with the physical growth pairing shift and the actual center handled separately.

A nonconstant period-three birth cycle, in oriented coordinates:
```
(0,9,9) F (0,18,18) G (9,9,18) F (0,0,18)
F (1,1,16) G (8,2,8) F (16,4,16) G (14,11,11)
F (10,4,4) F (0,9,9)
```
Two equal-port nine cells per three repeatedly regenerate and emit eighteen. Two periods contain six genuine growth requests, corresponding to three new folded pairs, exactly one tile. Compatible finite head and true-center collar returns with palindrome exclusion would give a growing physical family. This is a conditional construction, not an accepted physical return.

Physical seed family q=(6,8,4)(0,9,9)^k, true center digit 5: for k=41..100, 900 direct integer/carry/center checks passed, all 16 states safe in each seed, actual growth calendar agrees for 15 clocks. The head rejects clock 16 of the prescribed cycle. An absent center or center 0..4 instead produces a palindrome at clock one. For arbitrary k>=41 the untouched periodic core can absorb whole-tile insertion, preserving both boundary collars and true center through the finite 15-clock macro by the locality argument. No all-time extension established.

## Executed reproduction and limitations
Primitive necklaces p=2,3,4,5: 163, 2280, 32490, 495216 graph nodes; respectively 0,7,4,8 recurrent components containing both equal-port-nine births and growth. Graph stores one label per source/target pair, so positive cycles are valid but this is not an exhaustive labelled-calendar census. 5998 independently compared physical integer/carry/true-center transitions validated bulk rule. Nineteen representative calendars tested with head defect prefixes of length <=3; no return, only the above calendar survived an oriented period (59 head starts, maximum 15). Adaptive actual-head-selected continuation timed out; no completed census. Lean/lake --version each exit 127. Serotine registration AGENT_LIMIT; no agents changed.

## Minimal standalone replay of constructive finding
```python
def ring(q,g):
    p=len(q)
    j=next(i for i,x in enumerate(q) if x!=9)
    lo=[0]*p; hi=[0]*p
    c=q[j]//10
    for i in range(j+1,j+p+1):
        i%=p;lo[i]=(q[i]+c)%10;c=(q[i]+c)//10
    c=q[j]//10
    for i in range(j-1,j-p-1,-1):
        i%=p;hi[i]=(q[i]+c)%10;c=(q[i]+c)//10
    return tuple(lo[i]+hi[(i-g)%p] for i in range(p))
w=(0,9,9); gs=(0,1,0,0,1,0,1,0,0)
v=w
for g in gs:v=ring(v,g)
assert v==w
def realize(q,z):
    lo=[max(x-9,0) for x in q]
    hi=[x-y for x,y in zip(q,lo)]
    return int(''.join(map(str,hi+[z]+lo[::-1])))
for k in range(41,101):
    n=realize((6,8,4)+w*k,5)
    for t in range(15):
        s=str(n);assert s!=s[::-1]
        n+=int(s[::-1])
        assert len(str(n))-len(s)==gs[t%9]
    assert str(n)!=str(n)[::-1]
print("900 physical clocks, 60 seeds")
```
Next: adaptive joint head/center recurrence within a birth-producing bulk component, allowing the actual growth calendar to choose edges instead of imposing a representative cycle. All-small phases require an independent physical safety guard.
