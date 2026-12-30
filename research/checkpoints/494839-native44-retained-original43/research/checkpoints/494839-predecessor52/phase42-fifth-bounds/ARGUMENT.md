# Exact42-to43 fifth bounds

Write the actual five-cell source as [4,a,b,d,e], with omitted-suffix inlet c≤1. All coefficients are≤18. Put q=(e+c)/10, r=(d+q)/10, s=(b+r)/10, t=(a+s)/10. These are the internally linked binary high carries, not independent choices.

For target [11,12,z,w,y], the exact stationary42 equations are:

```text
12 = a%10 + (4+t)%10
z  = (b+a/10)%10 + (a+s)%10
w  = (d+(b+a/10)/10)%10 + (b+r)%10
y  = (e+(d+(b+a/10)/10)/10)%10 + (d+q)%10
```

The first equation plus actual t=(a+s)/10 gives a8/17. For z10, the next equation forces b2/11; for z14, it forces b6/15.

| z,w | Allowed source fourth d | Bound on high digit(d+q)%10 | Consequence |
|---|---|---|---|
| 10,5 | 3/12 | ≥2 | y≥2 |
| 14,10 | 4/13 | ≤5 | y≤14 |
| 14,15 | d9 with q0, or d18 | ≥8 | y≥8 |
| 10,7 | 5/14 | ≥4 | y≥4 |
| 14,12 | 6/15 | ≤7 | y≤16 |

The remaining summand in y is a genuine low digit in0..9. The high-digit bounds therefore give the stated inequalities. In the d9 case, permitting an independent q1 would invalidate the lower bound; the proof explicitly retains q0 forced by the preceding fourth-output equation.

The actual consumer obtains the complete shared42/43 prefixes from original capsB, using the accepted5→5 stationary projection with c=highCarry(b+42,Q42,5). The scalar inlet remains inside that actual suffix normalization. The independent offsets0/80/160 are transported only through the existing port-aware API; no row-period equation is used.

Each source-fourth classification splits only already bounded binary quotient expressions before linear arithmetic. This is symbolic coefficient algebra, not a new prefix-domain census. The stationary output, coordinate, list, 和 bound helper bodies are credited copies of the corresponding short Head9Third43Cut helpers; no theorem from that pending module is imported.

The candidate is separate from frozen18/23. Compilation, official replay, 和 axiom audit remain required.
