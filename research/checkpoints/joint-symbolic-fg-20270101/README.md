# Joint symbolic head/body synthesis and temporal carry current (2027-01-01)

Status: unresolved, paper proof and computational experiments only. Intake main 43653645e2a438e8cd17893c12000a21a41fc2f3, README and CURRENT_STATE both explicitly unresolved. Reviewed terminal-scalar-front-20261231 at 2988f90fd609a1841e5451016ae96a8bb506e15d and previous period-five body report. Original Lychrel196 definitions unchanged.

## Exact whole-prefix transport

Let N be actual width, 2W<N, B=10^W, A the least-significant W-digit block, H the most-significant W-digit block, rev_W exact W-digit reversal (including zero padding). Let l be actual incoming carry at raw column W, h at N-W, g final overflow, d emitted digit at N-W on G and zero on F. Summing ordinary decimal columns gives

    A' = A + rev_W(H) - B*l
    10^g H' = H + rev_W(A) + h - d.

On G, the high W digits are the quotient by ten of the high-block sum. Thus for any temporal interval,

    sum rev_W(H_t) = B*sum l_t + A_T-A_0.

At any periodic return, single-column low digit cancellation gives the exact temporal carry current:

    sum_t high_digit_t(i) = 10*sum_t low_carry_t(i+1) - sum_t low_carry_t(i).

Valid independently of spatial width and temporal period; for nonperiodic paths add the low digit endpoint difference. Mod9, s=A+H obeys s'=2s-l+h-d. Fixed p5 body at T40 has phase offsets [3,6,0,3,6] and admissible start residues [1,4,7], [2,5,8], [0,3,6], [1,4,7], [2,5,8]. No phase excluded by that gate alone.

Executed independent Python ordinary-integer cross-check: 30000 steps, 16668 growth clocks, 15076 odd widths. This is not a kernel proof.

## Joint synthesis, not prescribed body

For a strict-FG construction, solve simultaneously for W outer coefficients, P cyclic body coefficients, and the actual width axis K0=N0-1 mod 2P, with T divisible by 8 and 2P dividing T/2. At every clock:
- Binary actual carries in both directions, 5-bit q values 0..18 (sum with carry <=19; no bit wrap).
- Outer low carry0, outgoing high carry g=t mod2.
- F next pairs u_i+v_i; G next pairs u_i+v_(i-1), leading1 at i=0.
- Periodic body seam requires equality of low and high carries at the two ends, and previous high emitted digit on G. At least one body coefficient !=9 each clock, so both periodic carry values are unique.
- K_t=K0+floor(t/2) mod2P. For each local body j require B_t(j)=B_t(K_t-2W-j modP). If K_t even require B_t(K_t/2-W modP) even. At least one unequal emitted pair in every body row, including true shift on G.
- Mandatory strict-FG prefix3 (F rows 8,12,9 / 8,13,5 / 8,14,8 / 8,16,16, G rows 17,5,0 / 17,6,11 / 17,8,17 / 17,13,14); temporal closing edge. All shorter seams can be extended with full body to W.

If an accepted certificate exists, choose actual N0 sufficiently large with K0=N0-1 mod2P. Realize q as sums of two digits, first high digit positive, and any actual central digit as half its even coefficient. Reflection and non-nine reset imply that periodic carry histories equal physical carries, including at the true center. A full unaffected body period contains the unequal emitted pair at each step. After T clocks the folded width has grown by T/4 pairs (a whole number of periods), with same exterior, body and axis. Induction gives all-time actual nonpalindromic successors; the first successor is a finite positive Lychrel seed. No accepted certificate exists from this experiment.

## Executed solver results

System libz3 via ctypes QF_BV, not Lean. Fixed p5 body [7,10,10,7,2] with known cycle, T40, W8: UNSAT (4.63s), all five phases. W20: UNKNOWN at 8s, and UNKNOWN at 12s with temporal carry current gates. An earlier W20 run was interrupted without status. Joint unknown period4 body, T16, W8, all axis choices: UNSAT (9.751s), includes nonprimitive words and shorter matching seams. These are bounded solver results without independently verified UNSAT proofs. No exclusion of wider or longer-period heads or other calendars. The prior p5 cyclic body passed 20 independent edge, intrinsic mismatch and true-axis checks.

The independent acceptance checker in certificate.py uses ordinary integer quotient/remainder and no trusted solver. Its full-certificate branch has not been exercised because no passing candidate was found. Local archive contains exact SMT-LIB queries, Python source and logs. Lean/lake absent; no kernel verification. Next: symbolic spatial relational closure with current-count gates or variable-calendar joint synthesis, not another fixed terminal scalar scan.
