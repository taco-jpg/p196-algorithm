# Nonperiodic stock reset and a two-clock obstruction to the first 196 anchor reset

Status: paper proof and exact integer control, no existence witness. This is a pivot away from periodic-stock equality and finite-width scans. It uses the actual original reverse-and-add operation throughout.

## 1. Exact rejection of the adjacent-width control family

For z_m=119 7^(2m-1) 801 (see README), use the quantitative precontact lemma there with p=1, c0=3, H=9. Initial width 2m+5>=25 is sufficient. At m=10 the ninth ordinary iterate is

    4969966222222222222226699694

a palindrome. Hence every m>=10 has a palindrome at clock9, by the exact carry/period induction in that lemma (not extrapolation from samples). Direct exact integer comparisons at m=3,...,9 give first palindrome at clock9 as well. At m=1 it is 4964444694. This leaves m=2 outside the all-width rejection, and makes no claim about its eventual orbit.

In particular no positive-shift safe common-future cycle containing the x_m, y_m, or z_m families from README can exist: iterating the cycle would connect infinitely many increasing parameters, eventually m>=3, contradicting their proved finite terminal. The width-changing one-step edge itself is genuine; it is the additional renewal that fails. The checker also confirms that the x and y pump states (997,7,empty,0,002) and (109,8,8,8,900) have exactly the same one-step state (119,7,7,7,801).

## 2. An arbitrary-stock macro with an exact reset

Use a true finite canonical anchor b=A C B with equal nonempty exterior cap lengths m, optional true center C, and A starting nonzero. Now the inserted words U,V are arbitrary equal-length decimal words, NOT powers of a fixed period. Let I_b(U,V)=A U C V B.

At every clock use the actual anchor b_t=T^t(b), split at its true center, and the physical two seam carries l,h computed on that anchor as in README section 2. For a nonempty inserted pair, require that H=reverse(V)+U and reverse(H) preserve l and h respectively, under exact column normalization. Apply the same U',V' normalization and center commutations in README for exponent 1. For an empty inserted pair the lift is the anchor itself and all recentering guards are vacuous. Thus this is an exact partial transducer on arbitrary equal-length pairs, preserving their length. Its guards use the complete actual stock and the true center. Induction on the clock, not periodicity, proves the lift.

Suppose an anchor macro of T clocks has b_T=A_T C_T B_T, with

    A_T = A L,     B_T = R B,     C_T = C,
    |L|=|R|=d>0.

If a stock pair survives all T guards and its transformed pair is (U_T,V_T), the real output is exactly

    I_b(L U_T, V_T R).

Define the partial macro M(U,V)=(L U_T,V_T R). Its stock length increases by d. This is a nonperiodic growth law: L and R need not be periodic or equal, and the transformed stock can change at every clock and macro. The only remaining conditions are a nonempty invariant language S of stock pairs on which every guard succeeds, M(S) subset S, and at every anchor clock A_t != reverse(B_t) (sufficient all-width safety). These conditions alone would prove existence from any finite member of S, even if the zero-stock anchor has a finite palindrome outside the chosen macro. There is no need for a fixed periodic word or a return to a fixed stock state.

In outer-to-center paired coordinates (U,W=reverse(V)), every image of M begins with the literal pair prefix (L,reverse(R)), independent of the old stock. This observation allows an exact universal-tail rejection or a carry-firewall proof of closure without scanning a maximum width.

## 3. Universal-tail obstruction for the first 196 reset

Take b=196, A=1, C=9, B=6. Direct original-integer arithmetic identifies the first positive clock whose anchor has the same outer digits, same actual center, larger odd width, as T=394. No anchor palindrome occurs through clock394. The endpoint width is175 and its true center digit is9. The endpoint is

    1778454537909671666458777706015033238912824167892804354621725406747689983526148491800069959997204741625499985648694626135452518188860537119932429421597867854675077018734564876

so d=86. The first two entries of the raw pair prefix H_L=L+reverse(R) are 14,15 (the literal first digits of the two added stocks are 77 and78 respectively). This is independent of arbitrary old stock appended after the prefix.

At the first anchor clock 196 -> 887, the actual low exterior is 1+6=7, so l=0. The doubled actual center 9 produces 18, so h=1. The step is flat. For ANY stock starting with raw H=(14,15,...), the first low output digit is4. The high normalization traverses from the center toward the outer end, and column q1=15 forces the carry into q0=14 to equal1 regardless of all later columns and their carry. Thus the first high output digit is5. The new raw first stock entry is exactly9. This conclusion holds even if the old stock is empty; if a seam guard fails, the candidate already rejects.

At the next anchor clock 887 -> 1675, the low exterior 8+7=15 gives l=1, the true center column 16+1 produces digit7 and carry1, and actual overflow is1. It is odd-to-even growth. The first low inserted output digit, for H'_0=9, is (9+1) mod10=0. That digit is the last digit of V' in MSD order. The true-center recentering commutation requires this last digit to equal the actual center output7. It fails, independent of every other stock digit.

Consequently EVERY macro image of the 394-clock 196 reset fails its second attempted lifted clock of the next macro. No nonempty invariant S can exist for this particular reset and guard mechanism. This obstruction covers all finite stock lengths and all nonperiodic tails after the fixed added prefix, not merely periodic or scanned finite cases. It does not exclude different anchor returns, variable-time resets, or different exact recenterings. It does not prove 196 terminates.

## 4. Reproduction

    def T(n):
        return n + int(str(n)[::-1])
    n=196
    for t in range(1,395):
        n=T(n)
        s=str(n)
        assert s != s[::-1]
        match = len(s)>3 and len(s)%2==1 and s[0]== '1' and s[-1]=='6' and s[len(s)//2]=='9'
        assert match == (t==394)
    assert len(s)==175
    m=len(s)//2
    L=s[1:m]
    R=s[m+1:-1]
    assert len(L)==len(R)==86
    assert [int(a)+int(b) for a,b in zip(L[:2],R[::-1][:2])]==[14,15]

    for m in [1,*range(3,11)]:
        n=int('119'+'7'*(2*m-1)+'801')
        for t in range(9):
            assert str(n)!=str(n)[::-1]
            n=T(n)
        assert str(n)==str(n)[::-1]

Local exact integer execution passed these checks. No Lean kernel receipt. The nonperiodic transducer induction and the two-column rejection are paper proofs; the finite anchor endpoint is independently reproducible. The next target is a reset (possibly from different anchor phases, with variable clock count) whose inserted prefix is compatible with every forced exterior guard and whose inner seam has a genuine invariant language. No existence proof has been completed.
