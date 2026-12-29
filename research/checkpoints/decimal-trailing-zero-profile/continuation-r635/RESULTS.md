# ZeroPast continuation: verified renewal theorem

## Checked after the host reset

The original pending ZeroPast proof has been reconstructed without changing
its source and now has durable fresh compile, official same-object replay,
and imported type/axiom audit logs. Its source SHA256 is
580a683571b8502ee422d3b4b81d4350be3fe84a214104ae775b2516093072c5.

The new module ZeroRenewal proves a parameter-independent necessary renewal
condition on the literal decimal 196 orbit. If its time-t row has exactly
three trailing zeros and the original physical predecessor's reflected
carry is one, then:

- The exact ZeroPast history holds: t >= 9; time t-4 has exactly one trailing
  zero; times t-3 through t-1 do not end in zero; times t-5 through t are
  nonpalindromes.
- Every earlier time s with k >= 2 trailing zeros satisfies s+13 <= t.
  Both s and k are universally quantified; there is no search horizon or
  upper bound on numeral width.
- Every subsequent zero-ending row is at least fourteen steps later.

The first item is the original pending proof, now verified. The forward
fourteen-step bound is reused from the original zero-window theorem. The
new contribution is the thirteen-step backward separation and the exact
combined renewal statement. A palindrome immediately after a three-zero
row therefore implies the same backward separation from every older
multiple-zero row.

This is necessary structure, not a proof that the high-three branch is
absent. It does not prove the 196 conjecture, a universal safe invariant,
or any eventual-palindrome claim about 196.

## Commands and status

All accepted new declarations use the original Lean 4.19.0 semantics.
The complete ZeroRenewal commands and output are in
log/ZeroRenewal.104.compile.log, log/ZeroRenewal.104.check.log, and
log/ZeroRenewal.104.audit.log. All three exit zero. The four public endpoints
have only propext, Classical.choice, and Quot.sound among their axioms.
ZeroPast fresh compilation is log/ZeroPast.101.compile.log; its same-object
replay and full five-endpoint imported audit are the .110 logs.

The width-family work remains in progress at this intermediate snapshot.
Only modules with completed successful logs are checked; draft source is
not proof credit. RECOVERY.md preserves the lost-first-run account.
