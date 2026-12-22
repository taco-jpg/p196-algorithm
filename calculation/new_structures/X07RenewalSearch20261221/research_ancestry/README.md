# Five-pair ancestry filter and two-phase synthesis

**COMPUTED checkpoint. Decimal certificate: absent.**

The finite graph has2,345,778 source prefixes and3,518,667 distinct edges.
Repeated deletion of vertices with no remaining predecessor retains497,471
prefixes. This is the greatest subset in which every vertex has at least one
predecessor in the subset. Removed vertices have maximum recorded depth48.

The graph overapproximates quotient ancestry by allowing both unknown inner
borrows. A49-step guarded quotient history with every tracked width at least10
must end in the retained set. Membership does not establish49 physical
predecessors. This restriction is not required for arbitrary renewal cycles
whose guarded intervals may be shorter.

`results.json` records all three new two-phase/two-band constructions: the
general kernel-compatible model timed out; the saved-prefix model and the
compatible p8-port model returned UNSAT under their exact stated constraints.
The existing `lat2.txt` exterior ports supplied compatibility inputs only.
Every recorded outcome is limited to its explicit collars, periodic blocks,
linked sizes, clock, ancestry condition and endpoint equations.

The three model versions are preserved separately. The final version is an
exact copy of the executed final source; the earlier versions were recovered
by reversing subsequent option-only edits. They were not rerun for publication.

The compressed membership vector is byte-for-byte equivalent after decoding:

```bash
g++ -O3 -std=c++17 kernel.cpp -o kernel
./kernel 5 kernel5.bin kernel5-pairs.txt
python check_kernel.py
```

The checker can read either regenerated `kernel5.bin` or the included gzip
artifact. Its recorded50,000 ordinary-integer transition checks and1,000
depth49 checks validate the implementation, not infinite decimal avoidance.
The optional `phase_ports.py` CLI is bounded by32 additions and16 cumulative
digit-growth events; it is a necessary exterior check, not a full-word cycle.
