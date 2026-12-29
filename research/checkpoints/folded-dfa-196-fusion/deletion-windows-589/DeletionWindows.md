# Independent loop deletions on the actual 196 orbit

The universal no-DFA target remains open. The module below proves an all-size necessary condition. A DFA witness has not been obtained.

## Verified Lean result

For any positive number N of states, an original Closed, Safe DFA accepting the seed must accept a whole family of shortenings of its actual orbit at time t. Whenever `8 * (1 + m * N) ≤ t + 11`, keep the first pair intact, then take m consecutive windows of N pair letters. There is a proper nonempty interval in each window such that **all simultaneous subsets of these deletions** retain acceptance. They use the same suffix and center. The mixtures include at least m+1 distinct lengths. No assertion of 2^m distinct strings is needed.

Each interval is a loop at the state entering that interval. Induction on the number of windows chooses the later loops independently of the earlier decisions, because keeping or deleting a loop reaches the same state. The general theorem permits any N+1 designated cuts per window and arbitrary protected margins. For an arithmetic refutation at size N one may give a single actual row and windows such that every choice of one interval per window has some mixed deletion with a true `checkBadChain`. This is `Obstruction N`. The one-window criterion needs a bad chain for every pair of cuts.

* Exact checked module [DeletionWindows.lean.txt](https://github.com/taco-jpg/p196-algorithm/blob/9a19893a523e301cac6495c93b66e7159533f97c/research/checkpoints/folded-dfa-196-fusion/deletion-windows-589/drafts/01/DeletionWindows.lean.txt) at commit `9a19893a523e301cac6495c93b66e7159533f97c`, Git blob `865d1b6a7fc61d75fcfefda8b9d287ce896e1e9f`. The historical draft path is retained verbatim.
* Original imports at `2243e27cd9d8ec477c9c900cb7fc1a2daecdb008`. The direct import is `P196.FoldedDFAMonitor.FinitePrefixCertificate.Core`. Original DFA, Closed, Safe, seed and checkers are unchanged. The argument uses the same `fin_injective_le` helper as the earlier state bounds.
* [Serial Actions job](https://github.com/taco-jpg/p196-algorithm/actions/runs/52443825530/job/162233171834), CI commit `6a7b6abdb6df652ee526b3c06c9bc0baa32fa981`, Lean 4.19.0 and lean4checker `e11f65c651edd58d68ba260015d2bfde5102cd7f`. Individual module compile and independent checker passed. All eleven audit prints use only the permitted axioms or subsets. The combined job failed because other modules did not compile. The earlier CI job 162231992304 ran out of virtual memory in a dependency before testing this module.

The runner put sources and objects under modules/, set LEAN_PATH to the absolute modules/ path and used these commands there with dependencies compiled.

```sh
lean -j1 -DElab.async=false -o DeletionWindows.olean DeletionWindows.lean
../checker/.lake/build/bin/lean4checker DeletionWindows
```

The following lines are verbatim excerpts from the job.

```
2026-12-29T03:48:52.5979781Z Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)
2026-12-29T03:51:12.2242534Z SOURCE P196.FoldedDFAMonitor.FinitePrefixCertificate.Core b0f93556db2b4dbf8674b9c9789b5052a537dc00f726cfe89db0f64a29148150
2026-12-29T03:51:12.7897448Z COMPILED P196.FoldedDFAMonitor.FinitePrefixCertificate.Core ab7066230d60b9a0f91b0972427dcc934efaaa58e7ea8639fe97f6a8b42aa097
2026-12-29T03:51:26.8502782Z INTAKE 9a19893a523e301cac6495c93b66e7159533f97c research/checkpoints/folded-dfa-196-fusion/deletion-windows-589/drafts/01/DeletionWindows.lean.txt DeletionWindows 865d1b6a7fc61d75fcfefda8b9d287ce896e1e9f
2026-12-29T03:51:26.8503904Z SOURCE DeletionWindows 6189264342c04e54883ef8aec53048f43c43034efda0c3b36616cb5c67d5af9a
2026-12-29T03:51:28.0950027Z 'Fusion196.DeletionWindows.skip_shorter' depends on axioms: [propext, Quot.sound]
2026-12-29T03:51:28.0950989Z 'Fusion196.DeletionWindows.window_collision' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-29T03:51:28.0951954Z 'Fusion196.DeletionWindows.simultaneous' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-29T03:51:28.0952722Z 'Fusion196.DeletionWindows.safe_plan' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-29T03:51:28.0953418Z 'Fusion196.DeletionWindows.length_chain' depends on axioms: [propext, Quot.sound]
2026-12-29T03:51:28.0954131Z 'Fusion196.DeletionWindows.row_accepted' depends on axioms: [propext, Quot.sound]
2026-12-29T03:51:28.0954720Z 'Fusion196.DeletionWindows.row_long' depends on axioms: [propext, Quot.sound]
2026-12-29T03:51:28.0955380Z 'Fusion196.DeletionWindows.split_windows' depends on axioms: [propext, Quot.sound]
2026-12-29T03:51:28.0956128Z 'Fusion196.DeletionWindows.actual_cubes' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-29T03:51:28.0956840Z 'Fusion196.DeletionWindows.excludes_size' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-29T03:51:28.0957497Z 'Fusion196.DeletionWindows.one_window' does not depend on any axioms
2026-12-29T03:51:28.1179310Z COMPILED DeletionWindows 8b44df71c3ef65f9cfca9b06bf5adad4169652fbd0b330de11bcbf22d9a4ece4
2026-12-29T03:51:45.8883119Z KERNEL P196.FoldedDFAMonitor.FinitePrefixCertificate.Core 0
2026-12-29T03:52:40.6034892Z KERNEL DeletionWindows 0
```

## Finite diagnostic

[diagnostic.js](diagnostic.js) ran in V8 and also runs with `node diagnostic.js`. Every orbit row through time 190 was cross-checked against direct big-integer reverse-and-add. A graph edge connects cuts when deleting the gap is legal and a bad predecessor occurs at delay 0 through 40. This means a palindrome after 1 through 41 additions. The biggest observed clique size was 5 at times 14, 17, 19 and 21. This finite horizon supplies no exclusion beyond the tested cases.

At time 23, pairs [17,9,9,10,9,8] with no center, take windows with cuts 0 through 3 and 3 through 6. Of their 36 joint gap choices, 33 have an individual deletion giving a bad chain. The other three require deleting [3,4) together with [1,2), [1,3), or [2,3), respectively. Their bad delays are 7, 15 and 7. These delays are independently checked by actual decimal arithmetic starting from canonical numbers realizing the shortened folds. A null in the replay denotes no detected hit through this finite delay.

```json
{
  "rows": 191,
  "lastTime": 190,
  "badHorizon": 40,
  "largest": 5,
  "at": [
    14,
    17,
    19,
    21
  ],
  "t23": {
    "pairs": [
      17,
      9,
      9,
      10,
      9,
      8
    ],
    "center": null,
    "left": [
      [
        0,
        1,
        4
      ],
      [
        0,
        2,
        4
      ],
      [
        0,
        3,
        10
      ],
      [
        1,
        2,
        null
      ],
      [
        1,
        3,
        null
      ],
      [
        2,
        3,
        null
      ]
    ],
    "right": [
      [
        3,
        4,
        null
      ],
      [
        3,
        5,
        7
      ],
      [
        3,
        6,
        1
      ],
      [
        4,
        5,
        12
      ],
      [
        4,
        6,
        1
      ],
      [
        5,
        6,
        1
      ]
    ],
    "mixed": [
      [
        [
          1,
          2
        ],
        [
          3,
          4
        ],
        7
      ],
      [
        [
          1,
          3
        ],
        [
          3,
          4
        ],
        15
      ],
      [
        [
          2,
          3
        ],
        [
          3,
          4
        ],
        7
      ]
    ]
  }
}
```

## Unchecked continuation

The additional RowWalks draft in drafts/01 has not been verified by this job. It studies local recoloring at every row, preserving the two endpoint colors. The deletion-only generalization needs a well-quasi-order for finite sets of decorated words, with every decoration of a longer word admitting some decorated shorter word as a subsequence. None of the finite diagnostics is used as an all-time induction hypothesis.
