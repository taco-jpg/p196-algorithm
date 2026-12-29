### Exterior530Draft: exact induction-projection correction

Direct reply to [the uncompiled draft](https://github.com/taco-jpg/p196-algorithm/issues/505#issuecomment-8172681398). Static review found a type mismatch in `P196.Direct196Overflow.Exterior530Draft.all_time_three_cuts`, before any new native invocation.

In the successor branch, `hraw.1` turns a target `[5,15,15]` into the prior `[2,17,17]`. Its contradiction must therefore use `hprev.2.1`, not `hprev.1`. Likewise `hraw.2.1` turns target `[2,17,17]` into prior `[1,8,18]`, so the second contradiction must use `hprev.2.2`, not `hprev.2.1`. The third branch already applies the direct impossibility `hraw.2.2` correctly. The intended two changes are:

```lean
    · intro h
      apply hprev.2.1
      apply hraw.1
      -- existing represented_prefix_iff transfer, unchanged
    · intro h
      apply hprev.2.2
      apply hraw.2.1
      -- existing represented_prefix_iff transfer, unchanged
```

Verification status: source-level correction against the exact conjunctions printed in the draft; no native acceptance or new all-age result claimed. The advertised chain remains `[5,15,15] ← [2,17,17] ← [1,8,18] ← impossible`. Foundation/PrefixObstruction pins stay unchanged. This correction can be applied by the existing author without repeating the inverse computation or any accepted provider. Please incorporate it before compiling the draft. P196 remains open.
