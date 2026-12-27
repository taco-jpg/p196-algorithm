# Independent fixed-sixteen control review

The actual source/control core is `352d7f495ed5114d511be9e7fa317c8d497843c3`, binding `12c9eba47edd8fb2d785e994030fa23683e85eaa`, final `ab3aa1564089368965b4f82410450f45ae5c39de`.

The independent review has 748 core checks and 80 documentary checks, with 38 separate native report-contract checks; all pass. Author520 and preparer27 results are kept separate. The candidate remains16 modules/17 endpoints/48 stages over6 existing objects and111 grafts, with58 measured accepted exclusions.

The complete current177 core versions, six binding versions and final receipt were read and hash/path-bound. Three historical before-images are separately retained as immutable input references. All87 origin paths and80 ancestry records are included in the context shards. The report discloses historical source/control authorship and the two reviewer-only comparison corrections; candidate source/control bytes did not change.

## Reproduction

From a checkout containing the review files, use `node reproduce.mjs /path/to/local/repository`. This only reads the exact immutable UTF-8 text objects listed in INPUT_REFERENCES.json and performs static JavaScript checks. It disables lazy Git fetch. Missing objects cause failure; the program does not download original objects, run Lean/Python/native controllers, mutate refs or obtain logs/artifacts. The saved review context contains actual Git metadata collected in this review; the runner also verifies every text object's current immutable path before reading its body.

`reproduce_review.js` can instead be supplied with a read-only complete-text provider. The review executes that exact program against the already returned immutable texts and compares all saved check results. No native acceptance is claimed. Root owns any later activation and original custody.
