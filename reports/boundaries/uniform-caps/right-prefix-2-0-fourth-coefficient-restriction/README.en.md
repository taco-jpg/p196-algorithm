> **English reading copy.** This copy uses the [incoming English text](https://github.com/taco-jpg/p196-algorithm/blob/ba02828ee963ea1b3c20beab4d38ecb456b876a6/reports/research/AAECRightPrefix20Fourth/README.md). The [preserved original](README.md) retains its exact source bytes and verification bindings. Status statements, commands, and code paths below describe that historical checkpoint; this reading copy does not assert acceptance of the current migrated tree.

# Verified third-to-fourth coefficient restriction

Assume `Right228 R 0`, every row has at least five coefficients, and row0 begins with \(2,0\). Write \(y=R_0[2]\), \(z=R_0[3]\). The new endpoint `N76RightPrefix205Successor.right228_prefix20_fourth_constraint` proves the following necessary restriction:

| \(y\) | Permitted \(z\) |
| --- | --- |
| 0 | \(0\le z\le12\) |
| 1 | \(z=9\) or \(11\le z\le18\) |
| 2 | \(0\le z\le14\) |
| 3 | \(z=9\) or \(13\le z\le18\) |
| 4 | \(0\le z\le16\) |
| 5 | \(z=9\) or \(15\le z\le18\) |
| 6 | \(0\le z\le18\) |
| 7 | \(1\le z\le18\) |
| 8 | \(0\le z\le18\) |
| 9 | \(1\le z\le18\) |
| 10 | \(0\le z\le18\) |

Values \(y>10\) are excluded. The \(y=5\) case retains the earlier accepted result.

## Physical proof

The actual row227-to0 closing edge forces the first three coefficients of row227 to be \(10,10,9\). With \(d=R_{227}[3]\), \(e=R_{227}[4]\), its genuine suffix carries \(u,v\) satisfy
\[
u,v\le1,\quad \lfloor(d+u)/10\rfloor=1,\quad
u=\lfloor(e+v)/10\rfloor,
\]
\[
y=(d+1)\bmod10+(d+u)\bmod10,\qquad
z=(e+1)\bmod10+(e+v)\bmod10.
\]
The preceding row226-to227 high edge gives \(d\le14\). When \(9\le d\le12\), two adjacent projections sharing the same actual source coefficient give
\[
d\le e+5,\qquad e\le d+6.
\]
The finite proof first selects the two possible intermediate coefficients for each \(d\in\{9,10,11,12\}\), then checks their next outputs. The table follows from these inequalities and the shared carry equations.

The original collars, exterior ports and closing seam remain present. No fixed width17, CSP-trace correctness, or local realizability converse is assumed.

## Actual Lean verification

The module is `P196.UniformCapGluing.RightPrefix205Successor`. Its three previously accepted public statements and proof bodies remain byte-identical.

Strict Lean4.19.0 compilation exited0 in18.788845753 seconds; official same-object kernel replay exited0 in5.712795003 seconds. All107 dependency source/object pairs were unchanged, with zero dependency rebuilds. All four audited endpoints use only the standard axioms `propext`, `Classical.choice`, and `Quot.sound`. There are no proof placeholders or additional axioms.

- Source: 5af9a3cb8198edf093a213bcf4e88f723d7981239833596478abb46806c248f0
- Object: 7269e4a20689cf2835d89c81623f23cccead5c704f66753886afdbe497622d2d
- Report: b7a1c65a8fb120de9a94b4ce77f88c41e9520cbb77936b39fb9472a3a0aec718
- Checker commit: e11f65c651edd58d68ba260015d2bfde5102cd7f
- Checker binary: 4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9

Candidate8a84 lost its pending output during an executor reset; its native result is unknown. The first factored-source launch stopped before compilation because the restored checker lacked Git metadata. Authentic upstream Git objects were restored before the successful fresh attempt. These events are preserved.

The earlier accepted prefix20 archive is Librarylibfile_18c01718f0e88191aa709d3b8729a6e2, published at e2603f9a8fde818d745a6bdd99a23143eb19b920.

This is a necessary cap restriction. No complete cap has been produced; P196 remains unresolved.

## Persistent evidence

Complete proof bundle: [P196_RightPrefix20_FourthConstraint_Verified_000001.tar.gz](https://chatgpt.com/library?file_id=libfile_56a950151e648191a162bab596a1758d&account_id=personal).

Archive SHA-256: `8f93536d728b3794c15b1c9c3656f153c570504f1ed1718fb3ba4ce745aaa2be`; 15,600,067 bytes; 38 outer entries and 214 dependency entries. The public `text_evidence.zip` preserves all textual provenance streams, including failed attempts and recovery receipts. Text ZIP SHA-256: `0301709831432b279459c7f0799c2734039739f63ac43160555cfadddce0214a`.

The accepted source is reproduced verbatim in `RightPrefix205Successor.lean.txt`. The complete Library archive also contains the actual accepted object and frozen dependency objects. This publication adds a report; canonical repository integration is tracked separately. P196 remains unresolved.
