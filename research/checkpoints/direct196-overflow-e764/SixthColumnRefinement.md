# Sixth-column1100 refinement

Status: complete Lean sources pending the coordinated gate; no child build or
reference update. Only the four assigned roots[11,11,0,0,a,b],a,b∈{0,11},
were probed. The exact existing inverse/probe functions were reused.

The finite cases are:

| Target | Saved long rows | Rank |
|---|---:|---:|
| [11,11,0,0,0,11] |86|7|
| [11,11,0,0,11,0] |1|0|
| [11,11,0,0,11,11] |7|3|

Their union has94 rows. All3969 admissible full words of widths1..5 were
checked for incoming short edges. None enters the ranked tree; zero short rows
were added. The Lean checker evaluates complete longPred6 and shortWordsK6
independently of the saved Python edges. PrefixR then bounds actual ancestry
with every initial width retained.

Lean source:
lean/P196/Direct196Overflow/Prefix1100Sixth.lean,
blob2a085a7e3511a3a5facc7bf6b83eb9a393201875.
Four endpoints: certificate_checked, iterated_prefix_ancestry,
ordinary_prefix_ancestry, no_196_palindrome_after_prefix.
Fin3 indices0,1,2 select the table rows and bounds7,0,3.
The ordinary bridge uses canonical uniqueness and projectK6; no out-of-width
digits or independently chosen carries are assumed.
A hypothetical actual196 palindrome at t+1 is excluded after any of the three
source projections by the accepted no-palindrome-through-100 theorem.

Completed data prefix1100_sixth_certificate.json:
285e5623db60530d424714d386bee51e31a2651d.
Short-completion script complete_prefix1100_sixth_short.py:
a1fa12eda5298779438d9b0e85001c29473cad37.

The fourth root[11,11,0,0,0,0] produced a saved94-cycle after7027 visited
rows, without hitting the10000-row cap. Its217-edge entry and complete cycle
are preserved; this is an abstract prefix-method witness, not an actual orbit.
Raw probe prefix1100_sixth_probe.json.gz:
0ab38d31600abc4ca42c71f1f699b568a7a829df.
Raw JSON SHA256:
54a522aaf2eb4fdbb65019432723996cd9320eaeadd7f0c0014cdfec2bde1ee4.
Gzip SHA256:
6a29f702dcd9f8c3ed9e6496b4d5c510cfb0268501c8749871ca703424354adf.
Probe script probe_prefix1100_sixth.py:
35a5ebd6baea97ef3c4a4f972d86c5e6c5b8cd7d.
The script imports only existing function ASTs, so no old root is rerun.
A capped result would remain UNKNOWN.

The combined consumer is
lean/P196/Direct196Overflow/SixthBoundary.lean,
blob90ee5ee4743eaaaec8e2627df1a1d48e0d5a79a4.
It consumes root's separate rank27 pair in Prefix10101Sixth main
28f39d78d849b526ea8fb17e7528b9cb2382a446 and the unchanged reflection helper
publicized in DigitBoundary79304b62939c62bab5aca62bac2b9c192f97aee6.

Its two endpoints are remaining_three_six_prefixes and
remaining_three_digit_prefixes. Under the actual canonical source, actual
final carry1, and actual palindromic successor, the remaining q6 alternatives
are101000,101001,110000(bits multiplied by11). The corresponding actual
leading decimal prefixes at t+1 are111100,111101,121000.
All index4/5 uses are guarded by6≤L from finite100 and numeric196_width_bounds.
The digit result uses full palindrome reflection of the canonical output,
not a claim that raw columns are digits.

These are necessary conditions only; no occurrence, first-hit statement,
or resolution of196 is asserted.

Reproduce short completion without rerunning long closures:

```sh
python research/checkpoints/direct196-overflow-e764/complete_prefix1100_sixth_short.py --saved-long-data research/checkpoints/direct196-overflow-e764/prefix1100_sixth_probe.json.gz
```

Plain JSON and gzip are supported. The output defaults beside the script.
