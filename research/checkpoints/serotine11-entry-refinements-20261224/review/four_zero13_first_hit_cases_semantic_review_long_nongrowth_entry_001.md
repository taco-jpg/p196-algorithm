# FourZero13FirstHitCases: independent source review

Status: PASS for the exact source/API review; native verification remains pending.

The reviewed source has SHA256 `35334aaf58e0b012102c03eff6c1d584488ecba8a9aefc61644a04f843c770e5`. It imports the accepted ancestry wrapper and exact pending R1 source `a333181fc76f23ffdb6c0f40bbeacafe05287fdb56eb42fda0ddd4e4a7761786`. No native acceptance of the latter is assumed here.

All source constraints refer to the same supplied canonical `e,L`. The accepted bounds give `0 < E4` and `E4 <= 10`. The exact FourEntryPrefix projection `hp.2.2.2.2` is `E2 = 10`; with the accepted outer-one result and the two supplied zeros this is precisely R1's prefix.

The actual adapter is instantiated at `u = t - 4 + 1`. `hrun.start` is the exact required canonical source, and `NongrowthRun.literal_carries` supplies all four nested zero carries without a new word or independent carry selection. The final palindrome is an explicit premise at `t+1`, transported by `u+4=t+1`; it is not silently extracted from the run structure. Canonical uniqueness binds the numeric width estimate back to `L`, so index4 is valid.

R1's second conclusion is `E4 != 9`. With the accepted strict positivity and upper bound10, the advertised alternatives follow over natural numbers. The result is a necessary restriction for this actual conditional history; it neither asserts occurrence nor excludes the entire branch.

The exact single endpoint agrees with its full-type and axiom audit source. This review found no blocking semantic or API issue. It ran no Lean, checker, imported audit, experiment, or census and changed no source or frozen gate. R1's dependency acceptance and the consumer's own native gate remain outstanding.
