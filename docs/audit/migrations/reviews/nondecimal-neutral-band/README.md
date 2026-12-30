# Nondecimal neutral-band relocation controls

Reviewed candidate: `20cf5fba973bc44bfdcc81576b781c99626684df`.

The twenty moved files preserve the four original certificate payloads and every executable mode. Five existing controls passed from a working directory outside the repository. Their source/dependency bytes were unchanged in the final candidate. The separately repaired base20 reconstruction then exited zero and `cmp` matched all 22,847 bytes of the preserved certificate.

The original failure is retained: reconstruction initially tried to instrument a compatibility include wrapper. Reading its exact original canonical translation unit fixed execution. A second, pre-existing serialization mismatch added one trailing newline; removing that newline from the generator output restored exact reproduction without changing the certificate. All earlier logs and the actual commands remain in this directory.

This is an independent relocation regression receipt for these four packages. It adds no new mathematical theorem or Lean acceptance. Cross-package live references, final combined paths, and the complete repository migration gates remain separate obligations. P196 remains unresolved.
