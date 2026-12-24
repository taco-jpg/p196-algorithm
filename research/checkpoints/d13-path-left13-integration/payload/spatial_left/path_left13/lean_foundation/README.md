# Existing even-row Lean foundation

`manifest.json` records exact source, object, build receipt, replay receipt 和 log identities for the five-module project import closure of `P196.N228EvenRowSupport.Basic`, `OriginalRow` 和 `Boundaries`. Every recorded existing build 和 official replay returned exit code 0. All corresponding current source/object/log hashes match those receipts. No missing project binding remains.

Four objects totaling 1,196,608 bytes must enter the next root archive: the three requested even-row modules 和 `P196.N228OddRowSupport.Paths`. `P196.N228OddCellJoin.Basic` is already present in the 93-object archive; its archived source/object bytes were rehashed 和 matched against the retained receipts. The resulting archive will contain 97 project objects if its other entries remain unchanged.

`new_archive_pairs` supplies exact local object paths, intended archive object paths, retained source paths 和 build/replay receipt paths. The objects themselves remain at their original verified donor paths until the root archive includes them. Only four missing source files 和 unique small receipt/log evidence were copied here. The existing empty replay log 和 existing odd-join evidence are reused.

The only external project import is `Std`. Its source/object identity, the installed Lean 4.19.0 executable 和 the official checker executable are recorded. Their transitive standard-library dependencies use that installed distribution. No compiler, checker, solver, cursor migration or search was run for this binding task. Donor publication bytes 和 production sources remain unchanged.

`verify_foundation.py` performs the recorded identity checks 和 evidence retention. This is a durability record for existing mathematics. It adds no mathematical result 和 does not certify the native C++ compiler or implementation.
