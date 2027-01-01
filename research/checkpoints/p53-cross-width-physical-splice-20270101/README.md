# Exact cross-width P53 physical splice synthesis (2027-01-01)

OPEN unless an explicit witness is recorded below. No Lean verification. Main README explicitly reported no accepted existence certificate; required free-calendar-periodic-quotient README and previous inverse-block checkpoint read. This is a constructive search for a genuine nondepleting cap return, not an exclusion. The key issue with extending dying trajectories backward is that every exact predecessor must also die; such extensions can only serve as donors, not directly discover a cycle. We instead recombine different trajectories at arbitrary paired cuts (even across widths), preserving an exact common temporal interface.

For a cut i, match low incoming carry c[i], high inward carry c[n-i], and on even-to-odd growth the preceding high digit B[i-1]; on odd-to-even growth match the following low digit A[i]. Flat requires only the two carries. In a flat step pair outputs are A[i]+B[i]. Even growth outputs A[i]+B[i-1], with fixed outside digit 9p and true center 2B[w-1]. Odd growth outputs A[i+1]+B[i], with actual odd center emission C used for the last pair. Thus matching the cut signatures for h clocks allows prefix of one cap and suffix (including actual center) of another to concatenate to an exact h-clock trajectory, even when cap widths differ. This is an elementary physical carry argument; the implementation also checks each splice step against whole cap arithmetic and samples independent arbitrary-precision integer reverse-and-add with real P53 head and stocks. A repeated cap with same phase and parity yields a 24m-clock return, growing stock by 3m; the original P53 conditional bridge supplies all-time safety. No inference from finite survival alone.

Reproduce: node splice.js 18000. Deterministic xorshift PRNG. Search uses bounded donor cache, randomized mutation/inverse donor generation, and horizons 4,8,12,16,20,24. Not exhaustive.

Executed output:
```json
{
  "trials": 18000,
  "splices": 109292,
  "spliceControls": 875828,
  "physicalControls": 23965,
  "inverse": 6810,
  "invSuccess": 53,
  "max": 61,
  "maxByH": {
    "4": 61,
    "8": 61,
    "12": 61,
    "16": 61,
    "20": 61,
    "24": 61
  },
  "witness": null,
  "novel": 2036,
  "bins": 18036
}
```

Serotine status authenticated but provided no available slot; no registration attempted. Source is the exact executed experiment function with CLI wrapper. No Lean proof or global exclusion claimed.
