#!/usr/bin/env python3
"""Read only the literal fifteen-new-module evidence allowlist and emit bounded exact bytes."""
from __future__ import annotations
import argparse
import base64
import hashlib
import json
import os
from pathlib import Path
import stat

PREFIX = "P196_R91_Q5_WHOLE_PARENT_FIFTEEN_BYTES_V1"
CHUNK_BYTES = 32768
MAX_TOTAL_RAW_BYTES = 24 * 1024 * 1024
MAX_CONSOLE_BYTES = 36 * 1024 * 1024
FOOTER_RESERVE_BYTES = 262144
ALLOWLIST = (
    ("r91-q5-whole-parent-fifteen-prepare/preparation.json", 131072),
    ("r91-q5-whole-parent-fifteen-prepare/packet/control.json", 2097152),
    ("r91-q5-whole-parent-fifteen-prepare/packet/provenance/input.json", 2097152),
    ("r91-q5-whole-parent-fifteen-prepare/packet/provenance/ACCEPTED_CONTEXT_VALIDATION.json", 262144),
    ("r91-q5-whole-parent-fifteen-prepare/packet/provenance/ACCEPTED_IMPORT_COPY_RECEIPT.json", 262144),
    ("r91-q5-whole-parent-fifteen-prepare/packet/provenance/SOURCE_VALIDATION.json", 262144),
    ("r91-q5-whole-parent-fifteen-preflight/control.json", 2097152),
    ("r91-q5-whole-parent-fifteen-preflight/result.json", 131072),
    ("r91-q5-whole-parent-fifteen-runtime-receipt.json", 262144),
    ("r91-q5-whole-parent-fifteen-run/control.json", 2097152),
    ("r91-q5-whole-parent-fifteen-run/result.json", 4194304),
    ("r91-q5-whole-parent-fifteen-run/progress.json", 4194304),
    ("r91-q5-whole-parent-fifteen-prepare/packet/work/P196/Direct196Nongrowth/Q1127161716TwoTailExclusion.lean", 131072),
    ("r91-q5-whole-parent-fifteen-prepare/packet/audits/Q1127161716TwoTailExclusion.lean.txt", 131072),
    ("r91-q5-whole-parent-fifteen-run/work/P196/Direct196Nongrowth/Q1127161716TwoTailExclusion.lean", 131072),
    ("r91-q5-whole-parent-fifteen-run/modules/00-Q1127161716TwoTailExclusion/ImportedAudit.lean", 131072),
    ("r91-q5-whole-parent-fifteen-run/modules/00-Q1127161716TwoTailExclusion/result.json", 524288),
    ("r91-q5-whole-parent-fifteen-run/modules/00-Q1127161716TwoTailExclusion/evidence/control.json", 262144),
    ("r91-q5-whole-parent-fifteen-run/modules/00-Q1127161716TwoTailExclusion/evidence/dependency-reuse.json", 262144),
    ("r91-q5-whole-parent-fifteen-run/modules/00-Q1127161716TwoTailExclusion/evidence/compile.json", 262144),
    ("r91-q5-whole-parent-fifteen-run/modules/00-Q1127161716TwoTailExclusion/evidence/compile.log", 1048576),
    ("r91-q5-whole-parent-fifteen-run/modules/00-Q1127161716TwoTailExclusion/evidence/replay.json", 262144),
    ("r91-q5-whole-parent-fifteen-run/modules/00-Q1127161716TwoTailExclusion/evidence/replay.log", 1048576),
    ("r91-q5-whole-parent-fifteen-run/modules/00-Q1127161716TwoTailExclusion/evidence/audit.json", 262144),
    ("r91-q5-whole-parent-fifteen-run/modules/00-Q1127161716TwoTailExclusion/evidence/audit.log", 1048576),
    ("r91-q5-whole-parent-fifteen-prepare/packet/work/P196/Direct196Nongrowth/ElevenSixFourteenSwappedRNineRun.lean", 131072),
    ("r91-q5-whole-parent-fifteen-prepare/packet/audits/ElevenSixFourteenSwappedRNineRun.lean.txt", 131072),
    ("r91-q5-whole-parent-fifteen-run/work/P196/Direct196Nongrowth/ElevenSixFourteenSwappedRNineRun.lean", 131072),
    ("r91-q5-whole-parent-fifteen-run/modules/01-ElevenSixFourteenSwappedRNineRun/ImportedAudit.lean", 131072),
    ("r91-q5-whole-parent-fifteen-run/modules/01-ElevenSixFourteenSwappedRNineRun/result.json", 524288),
    ("r91-q5-whole-parent-fifteen-run/modules/01-ElevenSixFourteenSwappedRNineRun/evidence/control.json", 262144),
    ("r91-q5-whole-parent-fifteen-run/modules/01-ElevenSixFourteenSwappedRNineRun/evidence/dependency-reuse.json", 262144),
    ("r91-q5-whole-parent-fifteen-run/modules/01-ElevenSixFourteenSwappedRNineRun/evidence/compile.json", 262144),
    ("r91-q5-whole-parent-fifteen-run/modules/01-ElevenSixFourteenSwappedRNineRun/evidence/compile.log", 1048576),
    ("r91-q5-whole-parent-fifteen-run/modules/01-ElevenSixFourteenSwappedRNineRun/evidence/replay.json", 262144),
    ("r91-q5-whole-parent-fifteen-run/modules/01-ElevenSixFourteenSwappedRNineRun/evidence/replay.log", 1048576),
    ("r91-q5-whole-parent-fifteen-run/modules/01-ElevenSixFourteenSwappedRNineRun/evidence/audit.json", 262144),
    ("r91-q5-whole-parent-fifteen-run/modules/01-ElevenSixFourteenSwappedRNineRun/evidence/audit.log", 1048576),
    ("r91-q5-whole-parent-fifteen-prepare/packet/work/P196/Direct196Nongrowth/ElevenSixFourteenUniformNineRun.lean", 131072),
    ("r91-q5-whole-parent-fifteen-prepare/packet/audits/ElevenSixFourteenUniformNineRun.lean.txt", 131072),
    ("r91-q5-whole-parent-fifteen-run/work/P196/Direct196Nongrowth/ElevenSixFourteenUniformNineRun.lean", 131072),
    ("r91-q5-whole-parent-fifteen-run/modules/02-ElevenSixFourteenUniformNineRun/ImportedAudit.lean", 131072),
    ("r91-q5-whole-parent-fifteen-run/modules/02-ElevenSixFourteenUniformNineRun/result.json", 524288),
    ("r91-q5-whole-parent-fifteen-run/modules/02-ElevenSixFourteenUniformNineRun/evidence/control.json", 262144),
    ("r91-q5-whole-parent-fifteen-run/modules/02-ElevenSixFourteenUniformNineRun/evidence/dependency-reuse.json", 262144),
    ("r91-q5-whole-parent-fifteen-run/modules/02-ElevenSixFourteenUniformNineRun/evidence/compile.json", 262144),
    ("r91-q5-whole-parent-fifteen-run/modules/02-ElevenSixFourteenUniformNineRun/evidence/compile.log", 1048576),
    ("r91-q5-whole-parent-fifteen-run/modules/02-ElevenSixFourteenUniformNineRun/evidence/replay.json", 262144),
    ("r91-q5-whole-parent-fifteen-run/modules/02-ElevenSixFourteenUniformNineRun/evidence/replay.log", 1048576),
    ("r91-q5-whole-parent-fifteen-run/modules/02-ElevenSixFourteenUniformNineRun/evidence/audit.json", 262144),
    ("r91-q5-whole-parent-fifteen-run/modules/02-ElevenSixFourteenUniformNineRun/evidence/audit.log", 1048576),
    ("r91-q5-whole-parent-fifteen-prepare/packet/work/P196/Direct196Nongrowth/Q1127161716OrdinaryTwoExitExclusion.lean", 131072),
    ("r91-q5-whole-parent-fifteen-prepare/packet/audits/Q1127161716OrdinaryTwoExitExclusion.lean.txt", 131072),
    ("r91-q5-whole-parent-fifteen-run/work/P196/Direct196Nongrowth/Q1127161716OrdinaryTwoExitExclusion.lean", 131072),
    ("r91-q5-whole-parent-fifteen-run/modules/03-Q1127161716OrdinaryTwoExitExclusion/ImportedAudit.lean", 131072),
    ("r91-q5-whole-parent-fifteen-run/modules/03-Q1127161716OrdinaryTwoExitExclusion/result.json", 524288),
    ("r91-q5-whole-parent-fifteen-run/modules/03-Q1127161716OrdinaryTwoExitExclusion/evidence/control.json", 262144),
    ("r91-q5-whole-parent-fifteen-run/modules/03-Q1127161716OrdinaryTwoExitExclusion/evidence/dependency-reuse.json", 262144),
    ("r91-q5-whole-parent-fifteen-run/modules/03-Q1127161716OrdinaryTwoExitExclusion/evidence/compile.json", 262144),
    ("r91-q5-whole-parent-fifteen-run/modules/03-Q1127161716OrdinaryTwoExitExclusion/evidence/compile.log", 1048576),
    ("r91-q5-whole-parent-fifteen-run/modules/03-Q1127161716OrdinaryTwoExitExclusion/evidence/replay.json", 262144),
    ("r91-q5-whole-parent-fifteen-run/modules/03-Q1127161716OrdinaryTwoExitExclusion/evidence/replay.log", 1048576),
    ("r91-q5-whole-parent-fifteen-run/modules/03-Q1127161716OrdinaryTwoExitExclusion/evidence/audit.json", 262144),
    ("r91-q5-whole-parent-fifteen-run/modules/03-Q1127161716OrdinaryTwoExitExclusion/evidence/audit.log", 1048576),
    ("r91-q5-whole-parent-fifteen-prepare/packet/work/P196/Direct196Nongrowth/ElevenSixFourteenSwappedRFiveNineReturn.lean", 131072),
    ("r91-q5-whole-parent-fifteen-prepare/packet/audits/ElevenSixFourteenSwappedRFiveNineReturn.lean.txt", 131072),
    ("r91-q5-whole-parent-fifteen-run/work/P196/Direct196Nongrowth/ElevenSixFourteenSwappedRFiveNineReturn.lean", 131072),
    ("r91-q5-whole-parent-fifteen-run/modules/04-ElevenSixFourteenSwappedRFiveNineReturn/ImportedAudit.lean", 131072),
    ("r91-q5-whole-parent-fifteen-run/modules/04-ElevenSixFourteenSwappedRFiveNineReturn/result.json", 524288),
    ("r91-q5-whole-parent-fifteen-run/modules/04-ElevenSixFourteenSwappedRFiveNineReturn/evidence/control.json", 262144),
    ("r91-q5-whole-parent-fifteen-run/modules/04-ElevenSixFourteenSwappedRFiveNineReturn/evidence/dependency-reuse.json", 262144),
    ("r91-q5-whole-parent-fifteen-run/modules/04-ElevenSixFourteenSwappedRFiveNineReturn/evidence/compile.json", 262144),
    ("r91-q5-whole-parent-fifteen-run/modules/04-ElevenSixFourteenSwappedRFiveNineReturn/evidence/compile.log", 1048576),
    ("r91-q5-whole-parent-fifteen-run/modules/04-ElevenSixFourteenSwappedRFiveNineReturn/evidence/replay.json", 262144),
    ("r91-q5-whole-parent-fifteen-run/modules/04-ElevenSixFourteenSwappedRFiveNineReturn/evidence/replay.log", 1048576),
    ("r91-q5-whole-parent-fifteen-run/modules/04-ElevenSixFourteenSwappedRFiveNineReturn/evidence/audit.json", 262144),
    ("r91-q5-whole-parent-fifteen-run/modules/04-ElevenSixFourteenSwappedRFiveNineReturn/evidence/audit.log", 1048576),
    ("r91-q5-whole-parent-fifteen-prepare/packet/work/P196/Direct196Nongrowth/ElevenSixFourteenSwappedRFiveFourFollowing.lean", 131072),
    ("r91-q5-whole-parent-fifteen-prepare/packet/audits/ElevenSixFourteenSwappedRFiveFourFollowing.lean.txt", 131072),
    ("r91-q5-whole-parent-fifteen-run/work/P196/Direct196Nongrowth/ElevenSixFourteenSwappedRFiveFourFollowing.lean", 131072),
    ("r91-q5-whole-parent-fifteen-run/modules/05-ElevenSixFourteenSwappedRFiveFourFollowing/ImportedAudit.lean", 131072),
    ("r91-q5-whole-parent-fifteen-run/modules/05-ElevenSixFourteenSwappedRFiveFourFollowing/result.json", 524288),
    ("r91-q5-whole-parent-fifteen-run/modules/05-ElevenSixFourteenSwappedRFiveFourFollowing/evidence/control.json", 262144),
    ("r91-q5-whole-parent-fifteen-run/modules/05-ElevenSixFourteenSwappedRFiveFourFollowing/evidence/dependency-reuse.json", 262144),
    ("r91-q5-whole-parent-fifteen-run/modules/05-ElevenSixFourteenSwappedRFiveFourFollowing/evidence/compile.json", 262144),
    ("r91-q5-whole-parent-fifteen-run/modules/05-ElevenSixFourteenSwappedRFiveFourFollowing/evidence/compile.log", 1048576),
    ("r91-q5-whole-parent-fifteen-run/modules/05-ElevenSixFourteenSwappedRFiveFourFollowing/evidence/replay.json", 262144),
    ("r91-q5-whole-parent-fifteen-run/modules/05-ElevenSixFourteenSwappedRFiveFourFollowing/evidence/replay.log", 1048576),
    ("r91-q5-whole-parent-fifteen-run/modules/05-ElevenSixFourteenSwappedRFiveFourFollowing/evidence/audit.json", 262144),
    ("r91-q5-whole-parent-fifteen-run/modules/05-ElevenSixFourteenSwappedRFiveFourFollowing/evidence/audit.log", 1048576),
    ("r91-q5-whole-parent-fifteen-prepare/packet/work/P196/Direct196Nongrowth/ElevenSixFourteenSwappedRFiveFourCenterGap.lean", 131072),
    ("r91-q5-whole-parent-fifteen-prepare/packet/audits/ElevenSixFourteenSwappedRFiveFourCenterGap.lean.txt", 131072),
    ("r91-q5-whole-parent-fifteen-run/work/P196/Direct196Nongrowth/ElevenSixFourteenSwappedRFiveFourCenterGap.lean", 131072),
    ("r91-q5-whole-parent-fifteen-run/modules/06-ElevenSixFourteenSwappedRFiveFourCenterGap/ImportedAudit.lean", 131072),
    ("r91-q5-whole-parent-fifteen-run/modules/06-ElevenSixFourteenSwappedRFiveFourCenterGap/result.json", 524288),
    ("r91-q5-whole-parent-fifteen-run/modules/06-ElevenSixFourteenSwappedRFiveFourCenterGap/evidence/control.json", 262144),
    ("r91-q5-whole-parent-fifteen-run/modules/06-ElevenSixFourteenSwappedRFiveFourCenterGap/evidence/dependency-reuse.json", 262144),
    ("r91-q5-whole-parent-fifteen-run/modules/06-ElevenSixFourteenSwappedRFiveFourCenterGap/evidence/compile.json", 262144),
    ("r91-q5-whole-parent-fifteen-run/modules/06-ElevenSixFourteenSwappedRFiveFourCenterGap/evidence/compile.log", 1048576),
    ("r91-q5-whole-parent-fifteen-run/modules/06-ElevenSixFourteenSwappedRFiveFourCenterGap/evidence/replay.json", 262144),
    ("r91-q5-whole-parent-fifteen-run/modules/06-ElevenSixFourteenSwappedRFiveFourCenterGap/evidence/replay.log", 1048576),
    ("r91-q5-whole-parent-fifteen-run/modules/06-ElevenSixFourteenSwappedRFiveFourCenterGap/evidence/audit.json", 262144),
    ("r91-q5-whole-parent-fifteen-run/modules/06-ElevenSixFourteenSwappedRFiveFourCenterGap/evidence/audit.log", 1048576),
    ("r91-q5-whole-parent-fifteen-prepare/packet/work/P196/Direct196Nongrowth/ElevenSixFourteenSwappedRFiveFourFiveCenterGap.lean", 131072),
    ("r91-q5-whole-parent-fifteen-prepare/packet/audits/ElevenSixFourteenSwappedRFiveFourFiveCenterGap.lean.txt", 131072),
    ("r91-q5-whole-parent-fifteen-run/work/P196/Direct196Nongrowth/ElevenSixFourteenSwappedRFiveFourFiveCenterGap.lean", 131072),
    ("r91-q5-whole-parent-fifteen-run/modules/07-ElevenSixFourteenSwappedRFiveFourFiveCenterGap/ImportedAudit.lean", 131072),
    ("r91-q5-whole-parent-fifteen-run/modules/07-ElevenSixFourteenSwappedRFiveFourFiveCenterGap/result.json", 524288),
    ("r91-q5-whole-parent-fifteen-run/modules/07-ElevenSixFourteenSwappedRFiveFourFiveCenterGap/evidence/control.json", 262144),
    ("r91-q5-whole-parent-fifteen-run/modules/07-ElevenSixFourteenSwappedRFiveFourFiveCenterGap/evidence/dependency-reuse.json", 262144),
    ("r91-q5-whole-parent-fifteen-run/modules/07-ElevenSixFourteenSwappedRFiveFourFiveCenterGap/evidence/compile.json", 262144),
    ("r91-q5-whole-parent-fifteen-run/modules/07-ElevenSixFourteenSwappedRFiveFourFiveCenterGap/evidence/compile.log", 1048576),
    ("r91-q5-whole-parent-fifteen-run/modules/07-ElevenSixFourteenSwappedRFiveFourFiveCenterGap/evidence/replay.json", 262144),
    ("r91-q5-whole-parent-fifteen-run/modules/07-ElevenSixFourteenSwappedRFiveFourFiveCenterGap/evidence/replay.log", 1048576),
    ("r91-q5-whole-parent-fifteen-run/modules/07-ElevenSixFourteenSwappedRFiveFourFiveCenterGap/evidence/audit.json", 262144),
    ("r91-q5-whole-parent-fifteen-run/modules/07-ElevenSixFourteenSwappedRFiveFourFiveCenterGap/evidence/audit.log", 1048576),
    ("r91-q5-whole-parent-fifteen-prepare/packet/work/P196/Direct196Nongrowth/ElevenSixFourteenSwappedRFiveFourFiveNineRows.lean", 131072),
    ("r91-q5-whole-parent-fifteen-prepare/packet/audits/ElevenSixFourteenSwappedRFiveFourFiveNineRows.lean.txt", 131072),
    ("r91-q5-whole-parent-fifteen-run/work/P196/Direct196Nongrowth/ElevenSixFourteenSwappedRFiveFourFiveNineRows.lean", 131072),
    ("r91-q5-whole-parent-fifteen-run/modules/08-ElevenSixFourteenSwappedRFiveFourFiveNineRows/ImportedAudit.lean", 131072),
    ("r91-q5-whole-parent-fifteen-run/modules/08-ElevenSixFourteenSwappedRFiveFourFiveNineRows/result.json", 524288),
    ("r91-q5-whole-parent-fifteen-run/modules/08-ElevenSixFourteenSwappedRFiveFourFiveNineRows/evidence/control.json", 262144),
    ("r91-q5-whole-parent-fifteen-run/modules/08-ElevenSixFourteenSwappedRFiveFourFiveNineRows/evidence/dependency-reuse.json", 262144),
    ("r91-q5-whole-parent-fifteen-run/modules/08-ElevenSixFourteenSwappedRFiveFourFiveNineRows/evidence/compile.json", 262144),
    ("r91-q5-whole-parent-fifteen-run/modules/08-ElevenSixFourteenSwappedRFiveFourFiveNineRows/evidence/compile.log", 1048576),
    ("r91-q5-whole-parent-fifteen-run/modules/08-ElevenSixFourteenSwappedRFiveFourFiveNineRows/evidence/replay.json", 262144),
    ("r91-q5-whole-parent-fifteen-run/modules/08-ElevenSixFourteenSwappedRFiveFourFiveNineRows/evidence/replay.log", 1048576),
    ("r91-q5-whole-parent-fifteen-run/modules/08-ElevenSixFourteenSwappedRFiveFourFiveNineRows/evidence/audit.json", 262144),
    ("r91-q5-whole-parent-fifteen-run/modules/08-ElevenSixFourteenSwappedRFiveFourFiveNineRows/evidence/audit.log", 1048576),
    ("r91-q5-whole-parent-fifteen-prepare/packet/work/P196/Direct196Nongrowth/ElevenSixFourteenSwappedRFiveFourFiveRepeatZero.lean", 131072),
    ("r91-q5-whole-parent-fifteen-prepare/packet/audits/ElevenSixFourteenSwappedRFiveFourFiveRepeatZero.lean.txt", 131072),
    ("r91-q5-whole-parent-fifteen-run/work/P196/Direct196Nongrowth/ElevenSixFourteenSwappedRFiveFourFiveRepeatZero.lean", 131072),
    ("r91-q5-whole-parent-fifteen-run/modules/09-ElevenSixFourteenSwappedRFiveFourFiveRepeatZero/ImportedAudit.lean", 131072),
    ("r91-q5-whole-parent-fifteen-run/modules/09-ElevenSixFourteenSwappedRFiveFourFiveRepeatZero/result.json", 524288),
    ("r91-q5-whole-parent-fifteen-run/modules/09-ElevenSixFourteenSwappedRFiveFourFiveRepeatZero/evidence/control.json", 262144),
    ("r91-q5-whole-parent-fifteen-run/modules/09-ElevenSixFourteenSwappedRFiveFourFiveRepeatZero/evidence/dependency-reuse.json", 262144),
    ("r91-q5-whole-parent-fifteen-run/modules/09-ElevenSixFourteenSwappedRFiveFourFiveRepeatZero/evidence/compile.json", 262144),
    ("r91-q5-whole-parent-fifteen-run/modules/09-ElevenSixFourteenSwappedRFiveFourFiveRepeatZero/evidence/compile.log", 1048576),
    ("r91-q5-whole-parent-fifteen-run/modules/09-ElevenSixFourteenSwappedRFiveFourFiveRepeatZero/evidence/replay.json", 262144),
    ("r91-q5-whole-parent-fifteen-run/modules/09-ElevenSixFourteenSwappedRFiveFourFiveRepeatZero/evidence/replay.log", 1048576),
    ("r91-q5-whole-parent-fifteen-run/modules/09-ElevenSixFourteenSwappedRFiveFourFiveRepeatZero/evidence/audit.json", 262144),
    ("r91-q5-whole-parent-fifteen-run/modules/09-ElevenSixFourteenSwappedRFiveFourFiveRepeatZero/evidence/audit.log", 1048576),
    ("r91-q5-whole-parent-fifteen-prepare/packet/work/P196/Direct196Nongrowth/ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroOutputs.lean", 131072),
    ("r91-q5-whole-parent-fifteen-prepare/packet/audits/ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroOutputs.lean.txt", 131072),
    ("r91-q5-whole-parent-fifteen-run/work/P196/Direct196Nongrowth/ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroOutputs.lean", 131072),
    ("r91-q5-whole-parent-fifteen-run/modules/10-ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroOutputs/ImportedAudit.lean", 131072),
    ("r91-q5-whole-parent-fifteen-run/modules/10-ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroOutputs/result.json", 524288),
    ("r91-q5-whole-parent-fifteen-run/modules/10-ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroOutputs/evidence/control.json", 262144),
    ("r91-q5-whole-parent-fifteen-run/modules/10-ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroOutputs/evidence/dependency-reuse.json", 262144),
    ("r91-q5-whole-parent-fifteen-run/modules/10-ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroOutputs/evidence/compile.json", 262144),
    ("r91-q5-whole-parent-fifteen-run/modules/10-ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroOutputs/evidence/compile.log", 1048576),
    ("r91-q5-whole-parent-fifteen-run/modules/10-ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroOutputs/evidence/replay.json", 262144),
    ("r91-q5-whole-parent-fifteen-run/modules/10-ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroOutputs/evidence/replay.log", 1048576),
    ("r91-q5-whole-parent-fifteen-run/modules/10-ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroOutputs/evidence/audit.json", 262144),
    ("r91-q5-whole-parent-fifteen-run/modules/10-ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroOutputs/evidence/audit.log", 1048576),
    ("r91-q5-whole-parent-fifteen-prepare/packet/work/P196/Direct196Nongrowth/ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroCenterGap.lean", 131072),
    ("r91-q5-whole-parent-fifteen-prepare/packet/audits/ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroCenterGap.lean.txt", 131072),
    ("r91-q5-whole-parent-fifteen-run/work/P196/Direct196Nongrowth/ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroCenterGap.lean", 131072),
    ("r91-q5-whole-parent-fifteen-run/modules/11-ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroCenterGap/ImportedAudit.lean", 131072),
    ("r91-q5-whole-parent-fifteen-run/modules/11-ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroCenterGap/result.json", 524288),
    ("r91-q5-whole-parent-fifteen-run/modules/11-ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroCenterGap/evidence/control.json", 262144),
    ("r91-q5-whole-parent-fifteen-run/modules/11-ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroCenterGap/evidence/dependency-reuse.json", 262144),
    ("r91-q5-whole-parent-fifteen-run/modules/11-ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroCenterGap/evidence/compile.json", 262144),
    ("r91-q5-whole-parent-fifteen-run/modules/11-ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroCenterGap/evidence/compile.log", 1048576),
    ("r91-q5-whole-parent-fifteen-run/modules/11-ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroCenterGap/evidence/replay.json", 262144),
    ("r91-q5-whole-parent-fifteen-run/modules/11-ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroCenterGap/evidence/replay.log", 1048576),
    ("r91-q5-whole-parent-fifteen-run/modules/11-ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroCenterGap/evidence/audit.json", 262144),
    ("r91-q5-whole-parent-fifteen-run/modules/11-ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroCenterGap/evidence/audit.log", 1048576),
    ("r91-q5-whole-parent-fifteen-prepare/packet/work/P196/Direct196Nongrowth/ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroFollowing.lean", 131072),
    ("r91-q5-whole-parent-fifteen-prepare/packet/audits/ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroFollowing.lean.txt", 131072),
    ("r91-q5-whole-parent-fifteen-run/work/P196/Direct196Nongrowth/ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroFollowing.lean", 131072),
    ("r91-q5-whole-parent-fifteen-run/modules/12-ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroFollowing/ImportedAudit.lean", 131072),
    ("r91-q5-whole-parent-fifteen-run/modules/12-ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroFollowing/result.json", 524288),
    ("r91-q5-whole-parent-fifteen-run/modules/12-ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroFollowing/evidence/control.json", 262144),
    ("r91-q5-whole-parent-fifteen-run/modules/12-ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroFollowing/evidence/dependency-reuse.json", 262144),
    ("r91-q5-whole-parent-fifteen-run/modules/12-ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroFollowing/evidence/compile.json", 262144),
    ("r91-q5-whole-parent-fifteen-run/modules/12-ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroFollowing/evidence/compile.log", 1048576),
    ("r91-q5-whole-parent-fifteen-run/modules/12-ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroFollowing/evidence/replay.json", 262144),
    ("r91-q5-whole-parent-fifteen-run/modules/12-ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroFollowing/evidence/replay.log", 1048576),
    ("r91-q5-whole-parent-fifteen-run/modules/12-ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroFollowing/evidence/audit.json", 262144),
    ("r91-q5-whole-parent-fifteen-run/modules/12-ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroFollowing/evidence/audit.log", 1048576),
    ("r91-q5-whole-parent-fifteen-prepare/packet/work/P196/Direct196Nongrowth/ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroFiltered.lean", 131072),
    ("r91-q5-whole-parent-fifteen-prepare/packet/audits/ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroFiltered.lean.txt", 131072),
    ("r91-q5-whole-parent-fifteen-run/work/P196/Direct196Nongrowth/ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroFiltered.lean", 131072),
    ("r91-q5-whole-parent-fifteen-run/modules/13-ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroFiltered/ImportedAudit.lean", 131072),
    ("r91-q5-whole-parent-fifteen-run/modules/13-ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroFiltered/result.json", 524288),
    ("r91-q5-whole-parent-fifteen-run/modules/13-ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroFiltered/evidence/control.json", 262144),
    ("r91-q5-whole-parent-fifteen-run/modules/13-ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroFiltered/evidence/dependency-reuse.json", 262144),
    ("r91-q5-whole-parent-fifteen-run/modules/13-ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroFiltered/evidence/compile.json", 262144),
    ("r91-q5-whole-parent-fifteen-run/modules/13-ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroFiltered/evidence/compile.log", 1048576),
    ("r91-q5-whole-parent-fifteen-run/modules/13-ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroFiltered/evidence/replay.json", 262144),
    ("r91-q5-whole-parent-fifteen-run/modules/13-ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroFiltered/evidence/replay.log", 1048576),
    ("r91-q5-whole-parent-fifteen-run/modules/13-ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroFiltered/evidence/audit.json", 262144),
    ("r91-q5-whole-parent-fifteen-run/modules/13-ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroFiltered/evidence/audit.log", 1048576),
    ("r91-q5-whole-parent-fifteen-prepare/packet/work/P196/Direct196Nongrowth/ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroTenSeven.lean", 131072),
    ("r91-q5-whole-parent-fifteen-prepare/packet/audits/ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroTenSeven.lean.txt", 131072),
    ("r91-q5-whole-parent-fifteen-run/work/P196/Direct196Nongrowth/ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroTenSeven.lean", 131072),
    ("r91-q5-whole-parent-fifteen-run/modules/14-ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroTenSeven/ImportedAudit.lean", 131072),
    ("r91-q5-whole-parent-fifteen-run/modules/14-ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroTenSeven/result.json", 524288),
    ("r91-q5-whole-parent-fifteen-run/modules/14-ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroTenSeven/evidence/control.json", 262144),
    ("r91-q5-whole-parent-fifteen-run/modules/14-ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroTenSeven/evidence/dependency-reuse.json", 262144),
    ("r91-q5-whole-parent-fifteen-run/modules/14-ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroTenSeven/evidence/compile.json", 262144),
    ("r91-q5-whole-parent-fifteen-run/modules/14-ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroTenSeven/evidence/compile.log", 1048576),
    ("r91-q5-whole-parent-fifteen-run/modules/14-ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroTenSeven/evidence/replay.json", 262144),
    ("r91-q5-whole-parent-fifteen-run/modules/14-ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroTenSeven/evidence/replay.log", 1048576),
    ("r91-q5-whole-parent-fifteen-run/modules/14-ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroTenSeven/evidence/audit.json", 262144),
    ("r91-q5-whole-parent-fifteen-run/modules/14-ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroTenSeven/evidence/audit.log", 1048576),
    ("r91-q5-whole-parent-fifteen-prepare.log", 1048576),
    ("r91-q5-whole-parent-fifteen-preflight.log", 1048576),
    ("r91-q5-whole-parent-fifteen-runtime.log", 1048576),
    ("r91-q5-whole-parent-fifteen-gate.log", 1048576),
    ("r91-q5-whole-parent-fifteen-job-outcomes.json", 65536),
    ("r91-q5-whole-parent-fifteen-run/work/P196/Direct196Nongrowth/Q1127161716TwoTailExclusion.olean", 16777216),
    ("r91-q5-whole-parent-fifteen-run/work/P196/Direct196Nongrowth/Q1127161716TwoTailExclusion.trace", 1048576),
    ("r91-q5-whole-parent-fifteen-run/work/P196/Direct196Nongrowth/ElevenSixFourteenSwappedRNineRun.olean", 16777216),
    ("r91-q5-whole-parent-fifteen-run/work/P196/Direct196Nongrowth/ElevenSixFourteenSwappedRNineRun.trace", 1048576),
    ("r91-q5-whole-parent-fifteen-run/work/P196/Direct196Nongrowth/ElevenSixFourteenUniformNineRun.olean", 16777216),
    ("r91-q5-whole-parent-fifteen-run/work/P196/Direct196Nongrowth/ElevenSixFourteenUniformNineRun.trace", 1048576),
    ("r91-q5-whole-parent-fifteen-run/work/P196/Direct196Nongrowth/Q1127161716OrdinaryTwoExitExclusion.olean", 16777216),
    ("r91-q5-whole-parent-fifteen-run/work/P196/Direct196Nongrowth/Q1127161716OrdinaryTwoExitExclusion.trace", 1048576),
    ("r91-q5-whole-parent-fifteen-run/work/P196/Direct196Nongrowth/ElevenSixFourteenSwappedRFiveNineReturn.olean", 16777216),
    ("r91-q5-whole-parent-fifteen-run/work/P196/Direct196Nongrowth/ElevenSixFourteenSwappedRFiveNineReturn.trace", 1048576),
    ("r91-q5-whole-parent-fifteen-run/work/P196/Direct196Nongrowth/ElevenSixFourteenSwappedRFiveFourFollowing.olean", 16777216),
    ("r91-q5-whole-parent-fifteen-run/work/P196/Direct196Nongrowth/ElevenSixFourteenSwappedRFiveFourFollowing.trace", 1048576),
    ("r91-q5-whole-parent-fifteen-run/work/P196/Direct196Nongrowth/ElevenSixFourteenSwappedRFiveFourCenterGap.olean", 16777216),
    ("r91-q5-whole-parent-fifteen-run/work/P196/Direct196Nongrowth/ElevenSixFourteenSwappedRFiveFourCenterGap.trace", 1048576),
    ("r91-q5-whole-parent-fifteen-run/work/P196/Direct196Nongrowth/ElevenSixFourteenSwappedRFiveFourFiveCenterGap.olean", 16777216),
    ("r91-q5-whole-parent-fifteen-run/work/P196/Direct196Nongrowth/ElevenSixFourteenSwappedRFiveFourFiveCenterGap.trace", 1048576),
    ("r91-q5-whole-parent-fifteen-run/work/P196/Direct196Nongrowth/ElevenSixFourteenSwappedRFiveFourFiveNineRows.olean", 16777216),
    ("r91-q5-whole-parent-fifteen-run/work/P196/Direct196Nongrowth/ElevenSixFourteenSwappedRFiveFourFiveNineRows.trace", 1048576),
    ("r91-q5-whole-parent-fifteen-run/work/P196/Direct196Nongrowth/ElevenSixFourteenSwappedRFiveFourFiveRepeatZero.olean", 16777216),
    ("r91-q5-whole-parent-fifteen-run/work/P196/Direct196Nongrowth/ElevenSixFourteenSwappedRFiveFourFiveRepeatZero.trace", 1048576),
    ("r91-q5-whole-parent-fifteen-run/work/P196/Direct196Nongrowth/ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroOutputs.olean", 16777216),
    ("r91-q5-whole-parent-fifteen-run/work/P196/Direct196Nongrowth/ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroOutputs.trace", 1048576),
    ("r91-q5-whole-parent-fifteen-run/work/P196/Direct196Nongrowth/ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroCenterGap.olean", 16777216),
    ("r91-q5-whole-parent-fifteen-run/work/P196/Direct196Nongrowth/ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroCenterGap.trace", 1048576),
    ("r91-q5-whole-parent-fifteen-run/work/P196/Direct196Nongrowth/ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroFollowing.olean", 16777216),
    ("r91-q5-whole-parent-fifteen-run/work/P196/Direct196Nongrowth/ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroFollowing.trace", 1048576),
    ("r91-q5-whole-parent-fifteen-run/work/P196/Direct196Nongrowth/ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroFiltered.olean", 16777216),
    ("r91-q5-whole-parent-fifteen-run/work/P196/Direct196Nongrowth/ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroFiltered.trace", 1048576),
    ("r91-q5-whole-parent-fifteen-run/work/P196/Direct196Nongrowth/ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroTenSeven.olean", 16777216),
    ("r91-q5-whole-parent-fifteen-run/work/P196/Direct196Nongrowth/ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroTenSeven.trace", 1048576),
)


def sha256(raw):
    return hashlib.sha256(raw).hexdigest()


def line(event, value):
    return PREFIX + " " + event + " " + json.dumps(
        value, ensure_ascii=True, sort_keys=True, separators=(",", ":")) + "\n"


def regular_bytes(root, relative, limit):
    path = root / relative
    if any(parent.is_symlink() for parent in (path, *path.parents)):
        return None, {"status": "REJECTED", "reason": "SYMLINK"}
    try:
        descriptor = os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK)
    except FileNotFoundError:
        return None, {"status": "ABSENT"}
    except OSError as error:
        return None, {"status": "UNREADABLE", "errno": error.errno}
    with os.fdopen(descriptor, "rb") as handle:
        before = os.fstat(handle.fileno())
        if not stat.S_ISREG(before.st_mode):
            return None, {"status": "REJECTED", "reason": "NOT_REGULAR"}
        if before.st_size > limit:
            return None, {"status": "OMITTED", "reason": "FILE_LIMIT",
                          "observed_bytes": before.st_size, "limit_bytes": limit}
        raw = handle.read(limit + 1)
        after = os.fstat(handle.fileno())
    if (before.st_dev, before.st_ino, before.st_size, before.st_mtime_ns,
        before.st_ctime_ns) != (after.st_dev, after.st_ino, after.st_size,
                               after.st_mtime_ns, after.st_ctime_ns):
        return None, {"status": "REJECTED", "reason": "CHANGED_DURING_READ"}
    if len(raw) != before.st_size or len(raw) > limit:
        return None, {"status": "REJECTED", "reason": "READ_SIZE_DIFFERS"}
    return raw, {"status": "EXACT", "bytes": len(raw), "sha256": sha256(raw)}


def frames(relative, raw, pin):
    count = (len(raw) + CHUNK_BYTES - 1) // CHUNK_BYTES
    result = [line("FILE_BEGIN", {"path": relative, **pin, "chunks": count,
                                 "encoding": "base64", "chunk_bytes": CHUNK_BYTES})]
    for index in range(count):
        part = raw[index * CHUNK_BYTES:(index + 1) * CHUNK_BYTES]
        result.append(line("CHUNK", {"path": relative, "index": index, "chunks": count,
                                    "bytes": len(part), "sha256": sha256(part),
                                    "data_base64": base64.b64encode(part).decode("ascii")}))
    result.append(line("FILE_END", {"path": relative, **pin, "chunks": count}))
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--runner-temp", type=Path, required=True)
    args = parser.parse_args()
    root = args.runner_temp.absolute()
    if any(parent.is_symlink() for parent in (root, *root.parents)):
        raise ValueError("Runner temporary root is a symlink")
    if not root.is_dir():
        raise ValueError("Runner temporary root is absent")
    header = {
        "schema": "p196-mirrored-inlet-console-byte-custody-v1",
        "allowlist_count": len(ALLOWLIST), "chunk_bytes": CHUNK_BYTES,
        "max_total_raw_bytes": MAX_TOTAL_RAW_BYTES,
        "max_console_bytes": MAX_CONSOLE_BYTES,
        "native_processes": 0, "network_calls": 0, "file_writes": 0,
        "acceptance_claimed": False, "old_foundation_bodies_exported": False,
        "old_accepted_source_object_bodies_exported": False,
        "source_run_identity": "Read exact exported job-outcomes/control/result records",
    }
    emitted = 0
    total_raw = 0
    summary = []

    def emit(text):
        nonlocal emitted
        size = len(text.encode("ascii"))
        if emitted + size > MAX_CONSOLE_BYTES:
            raise ValueError("Console byte budget exhausted")
        print(text, end="", flush=True)
        emitted += size

    emit(line("BEGIN", header))
    for relative, limit in ALLOWLIST:
        raw, pin = regular_bytes(root, relative, limit)
        if raw is None:
            record = {"path": relative, **pin}
            summary.append(record)
            emit(line("FILE_STATUS", record))
            continue
        record = {"path": relative, **pin}
        if total_raw + len(raw) > MAX_TOTAL_RAW_BYTES:
            record["status"] = "OMITTED"
            record["reason"] = "TOTAL_RAW_LIMIT"
            summary.append(record)
            emit(line("FILE_STATUS", record))
            continue
        parts = frames(relative, raw, pin)
        size = sum(len(item.encode("ascii")) for item in parts)
        if emitted + size + FOOTER_RESERVE_BYTES > MAX_CONSOLE_BYTES:
            record["status"] = "OMITTED"
            record["reason"] = "CONSOLE_LIMIT"
            summary.append(record)
            emit(line("FILE_STATUS", record))
            continue
        for item in parts:
            emit(item)
        total_raw += len(raw)
        summary.append(record)
    canonical_summary = json.dumps(summary, ensure_ascii=True, sort_keys=True,
                                   separators=(",", ":")).encode("ascii")
    emit(line("END", {
        "status": "ALLOWLIST_EXPORT_FINISHED_NO_ACCEPTANCE_CLAIM",
        "members": summary, "members_sha256": sha256(canonical_summary),
        "exported_raw_bytes": total_raw, "console_bytes_before_footer": emitted,
        "native_processes": 0, "network_calls": 0, "file_writes": 0,
        "complete_original_archive_remains_authoritative": True,
        "omitted_or_absent_files_are_not_claimed_as_exported": True,
    }))


if __name__ == "__main__":
    main()
