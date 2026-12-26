# Actual phase43 head4: full following-word source

Status: complete source; independent review and native acceptance pending.

Let K=(Q 43).tail. The physical theorem retains the complete established
Head12CompleteTrace, FiftyHeadTrace, FortySevenPortTrace and
FortyThreeSixSourceTrace. If K.headD 0=4, write K=4::L and use the same
U selected by Q45=8::U.

The new result supplies the actual words N and W with

- N=aligned L 0 0; N is bounded and nonempty;
- exitCarry N.reverse 0=0 and N.headD 0<=9;
- L is nonempty, 9<=L.headD 0<=14, exitCarry L 0=0 and exitCarry L.reverse 0=1;
- U=2::W; W is bounded and nonempty;
- exitCarry W 0=1 and exitCarry W.reverse 1=1;
- fourResidual N=W++[16];
- ShiftedNinePrefix.word N.reverse (8+exitCarry N 1)=(W++[16]).reverse.

Here the complete residual is

```lean
List.zipWith (·+·) (digits N 1++[8+exitCarry N 1])
  (9::(digits N.reverse 0).reverse)
```

The actual source outlet1 bounds the aligned N head by17. If N.reverse0
were1, the phase44 factor would give U.head3. The accepted phase47 port
would then give W.reverse1=1, so the full W++[16] head is at least9,
including W=[]. But the same N head lies between9 and17, and the residual
head is (N.head+1)%10<=8. Thus the aligned outlet is0. Reversing its full
residual gives exactly the accepted shifted-nine theorem, whose source
inlet0/outlet0 and target inlet1 are retained. Terminal16 transmits that
inlet1 to the same W.reverse.

This does not exclude K.head4 as a whole. It removes only its aligned
outlet1/U.head3 sub-arm and provides a stricter actual following-word
interface. Root's separate Q39-to-Q43 six-row source is not an import or
premise here. The earlier unpublished K.head0 draft is also not used.
