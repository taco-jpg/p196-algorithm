# Exact arbitrary binary-payload erasure to a palindrome

**Productive UNSAFE family. This is not a Lychrel candidate or recurrence.**

For every nonempty list of Boolean choices (w), write (m=|w|). Each choice independently selects the five ordinary paired coefficients

```
A = [0,6,3,6,4]
B = [5,1,3,6,4].
```

The genuine even input is `[15,4] · (A/B)^w` with no center. The unchanged original carry transducer follows **G,F,G,F**. After the first two clocks its folded word is independent of the payload:

```
[13,0] · [9,13,9,9,0]^m, true doubled center18.
```

After the third clock the true even folded word is

```
[4,4] · [10,3,3,9,10]^m · [9].
```

The fourth true clock produces the even Low row

```
[8,9,0,7,7,9,1] · [1,7,7,9,1]^(m−1) · [0].
```

Every ordinary coefficient is at most9 and there is no center. The next actual numeric reverse-add is therefore a palindrome: `actual_palindrome` proves `Lychrel196.Palindrome (Lychrel196.orbit n 5)` for **every** canonical original decimal input realizing the prescribed folded row. The original `iterPairs_low_palindrome` transfer supplies the actual numeric endpoint. The first four folded source/phase words are non-Bad for a nonempty payload, as proved by `exact_payload`, but the family terminates after the next Low state.

Every block has literal physical carry-loop evidence for both payload symbols, including the G delay and true terminal epilogue. The proof permits arbitrary order of the two tile types, not only homogeneous repetitions or two chosen lengths. The empty list has an earlier Low row and is not part of the nonempty safety claim.

Strict Lean 4.19.0 and independent official kernel replay passed with the allowed standard axioms only. No claim about literal 196 or existence of any decimal Lychrel follows.
