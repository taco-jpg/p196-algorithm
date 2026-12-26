# Preprint

`p196_computation.pdf` is the typeset note (computation only). Build: `tectonic p196_computation.tex` (or any LaTeX
with `siunitx`, `algorithm`, `algpseudocode`, `cleveref`, `tikz`). `make_figs.py` regenerates `figs/` from
`../data/throughput.csv` (per-chunk observations of the production run, one row per checkpoint).
`../p196_computation_draft.md` is the earlier Markdown draft of the same content.

## Research status and source map

The [12-page PDF](p196_computation.pdf), its [editable LaTeX source](p196_computation.tex), and the [earlier Markdown draft](../p196_computation_draft.md) describe the same finite computational project. They are different editions of one provenance trail, not three independent results. The PDF explicitly limits its conclusions to the reported computed iterates and states that the work is not formally verified. No Lean endpoint for the complete GPU engine or the full reported production run has been established by this organizational review.

| Export | Editable source and data | Meaning |
| --- | --- | --- |
| [Growth figure](figs/fig_growth.pdf) | [make_figs.py](make_figs.py), [throughput.csv](../data/throughput.csv) | Figure 4: digit count and per-chunk digit growth in the recorded finite run. |
| [Throughput figure](figs/fig_throughput.pdf) | [make_figs.py](make_figs.py), [throughput.csv](../data/throughput.csv) | Figure 3: recorded throughput by engine and digit count. |
| [Checkpoint table](../data/milestones.csv) | The paper's section 8.4 and recorded milestone rows | Checkpoint lengths and hashes; the multi-gigabyte digit files themselves are not stored here. |

Both figure PDFs were text-extracted and visually inspected during the organization audit. They are plot exports supporting the paper, not separate paper proofs. The full PDF text was reviewed, including the finite-run limit, reproduction instructions, absent large checkpoint payloads and lack of formal verification. This review does not rerun the GPU computation or certify its hardware execution.

The paper's reproduction commands refer to the unpacked [v10 release](../../engine/releases/lychrel196_v10.zip). After extraction, its `tools/` and `synth/` paths are relative to that release directory. Read the [archive inventory](../../../../docs/ARCHIVE_CONTENTS.md) for preserved package contents and the [central backlog](../../../../docs/FORMALIZATION_BACKLOG.md) for the computational formalization boundary.
