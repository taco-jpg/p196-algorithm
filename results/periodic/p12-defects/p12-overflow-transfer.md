# Agent5P12OverflowTransfer

**PAPER PROOF.** An exact 684-state two-sided carry transducer decides
all finite-support, symmetric one-step-invisible perturbations wholly
inside the decimal period-12, spatial-period-9 lattice bulk in the
three overflow phases t=0,4,8, for arbitrarily large bulk widths.
In those phases the ONLY first-defect residues that never close are
r=7,4,1 respectively (mod 9). Every other phase/residue start admits
a two-column accepting path with just ONE changed symmetric site.
The 24 witnesses match the previous single-site table; the new result
is that the other three starts are impossible at ANY finite bulk width.
This excludes neither centre-reaching/exterior perturbations nor
periodic centres, decimal certificates, or the orbit of 196.
Proof: [p12 overflow transfer](../../../reports/periodic/p12-defects/p12-overflow-transfer.md).
Reproduce: `python3 calculation/decimal_frontier/lattice_kinks/code/k2_overflow_transfer.py`.