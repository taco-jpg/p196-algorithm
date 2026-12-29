# TenNineElevenZeroHighParents — selected R1

Status: SOURCE_ONLY_UNCOMPILED. No new Lean compilation, kernel replay, or imported-audit execution occurred.

## Selected interface
- Module: P196.Direct196Nongrowth.TenNineElevenZeroHighParents.
- Full6 raw endpoint: ten_nine_eleven_zero_eight_nine_nongrowing_profile.
- Full12 canonical endpoint: numeric_ten_nine_eleven_zero_eight_nine_parents.
- Input width is at least5. The canonical theorem uses the supplied adjacent rows and preserves nongrowth, equal widths, nextWidth, and every in-range output map.
- Output prefix [10,9,11,0,8] forces predecessor [5,4,15,9,13] with reflected carry5=1.
- Output prefix [10,9,11,0,9] forces predecessor [5,4,15,9,14] with reflected carry5=0.
- Both alternatives have ordinary carries1..5 = [0,0,1,1,1] and reflected carries1..4 = [0,1,1,1].
- No later coefficient/carry or further predecessor-phase exclusion is asserted.

## Review and preserved error
The first comparison rejected the private tail9 contract: x=19,a=2,b=0 satisfies its original premises. This is a genuine private-source defect, not a checker defect. Public Admissible already gives x<=18.
Selected R1 adds that private bound and supplies it from hq.2.2.1 at index4. Both public types and the audit are literal.
The focused comparison passes75 new checks and13 manual findings. It verifies the corrected universal scalar by5 symbolic contradiction certificates; the five unchanged contracts reuse25 prior complete certificates without rerunning them.
Both construction inputs, both comparison inputs/checkers/reports, the counterexample JSON/Lean, and the exact two-edit inverse are retained.

## Existing dependency
TenZeroNineThirdGrowingBound exact source adda35fd0bf8c807a19bd9816bad661dc184857f and audit3e064aba3522545fd1e8823b806739774bc6f15e have existing THREEPASS result8232a2980fbae98358f496e13a72e2dae85fbd28. The new canonical theorem calls its full12 public directly. No supplier proof or native execution was repeated.

## Reproduction
BUILD.py takes a saved build-input JSON and a fresh output directory. AUTHOR_CHECK.py is the failed original comparison and must remain historical; its report is AUTHOR_REPORT.json. AUTHOR_CHECK_R1.py is the focused selected comparison and depends on the preserved original report. Running these source-review programs is distinct from compiling Lean.
The capsule contains existing provider references with attributed prior custody; all new artifacts have genuine creation and exact readback records.
