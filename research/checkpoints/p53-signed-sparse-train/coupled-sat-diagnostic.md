# Asymmetric two-middle P53 selector diagnostic

Exact model generator: p53-coupled-sat.py. One selected d0=3 exact enumeration of 6,857 legal initial raw tapes had zero survivors by phase10. That small-width result is not a general obstruction. A separate single full d0=54 QF_BV solver run returned:

```
asymmetric variables 1416 binary carries 2760 SMT length 985729
status: unsat
```

The configured limit was 120000 ms, using standard libz3.so.4 version 4.13.3.0. The result is **external solver diagnostic only**, with no Lean-checked UNSAT proof. It does not disprove a more general coupled, multi-pulse, or variable-calendar architecture. No satisfying witness was found and no additional solver run or width sweep was made.

The target differs from the single midpoint selector. Consider four separated signed coefficients E_t,-U_t,-Einner_t,A_t at reflected exponent positions 0,r,r+s,2r+s, with r,s≥60. U_t>0 and Einner_t has the same sign as the known outer E_t. The normalized short pair is a_t=U_t-[Einner_t>0], e_t=Einner_t+10^{d_t}[Einner_t<0], both ordinary d_t-place words. Its asymmetric raw sums P_t,i=a_t,i+e_t,d_t-1-i determine the pair update U_(t+1)=value(P_t)+1, Einner_(t+1)=value(reverse P_t)-10^{d_t}. Each step's outgoing carries, sign, and physical short-amplitude bounds are built into the model; a growth in outer cap precision pads the actual high decimal places explicitly.

The terminal target is P_24=9³ ++ P_0 ++ 0³ (low-first), which suffices algebraically for the two *middle* coefficients' next responses to scale by 1000 under r→r+3, while the verified outer pair scales A by 10^6 and leaves E unchanged. This asymmetric target is not the single-midpoint symmetric 9³/P0/9³ condition in QuadraticCoalescent. It would need a separate actual unequal-gap Lean adapter if a positive model were found. No such model or unconditional all-time theorem is asserted.
