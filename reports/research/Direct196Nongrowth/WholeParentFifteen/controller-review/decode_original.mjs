const NATIVE15_EXPECTED_PATHS = [
  "r91-q5-whole-parent-fifteen-prepare/preparation.json",
  "r91-q5-whole-parent-fifteen-prepare/packet/control.json",
  "r91-q5-whole-parent-fifteen-prepare/packet/provenance/input.json",
  "r91-q5-whole-parent-fifteen-prepare/packet/provenance/ACCEPTED_CONTEXT_VALIDATION.json",
  "r91-q5-whole-parent-fifteen-prepare/packet/provenance/ACCEPTED_IMPORT_COPY_RECEIPT.json",
  "r91-q5-whole-parent-fifteen-prepare/packet/provenance/SOURCE_VALIDATION.json",
  "r91-q5-whole-parent-fifteen-preflight/control.json",
  "r91-q5-whole-parent-fifteen-preflight/result.json",
  "r91-q5-whole-parent-fifteen-runtime-receipt.json",
  "r91-q5-whole-parent-fifteen-run/control.json",
  "r91-q5-whole-parent-fifteen-run/result.json",
  "r91-q5-whole-parent-fifteen-run/progress.json",
  "r91-q5-whole-parent-fifteen-prepare/packet/work/P196/Direct196Nongrowth/Q1127161716TwoTailExclusion.lean",
  "r91-q5-whole-parent-fifteen-prepare/packet/audits/Q1127161716TwoTailExclusion.lean.txt",
  "r91-q5-whole-parent-fifteen-run/work/P196/Direct196Nongrowth/Q1127161716TwoTailExclusion.lean",
  "r91-q5-whole-parent-fifteen-run/modules/00-Q1127161716TwoTailExclusion/ImportedAudit.lean",
  "r91-q5-whole-parent-fifteen-run/modules/00-Q1127161716TwoTailExclusion/result.json",
  "r91-q5-whole-parent-fifteen-run/modules/00-Q1127161716TwoTailExclusion/evidence/control.json",
  "r91-q5-whole-parent-fifteen-run/modules/00-Q1127161716TwoTailExclusion/evidence/dependency-reuse.json",
  "r91-q5-whole-parent-fifteen-run/modules/00-Q1127161716TwoTailExclusion/evidence/compile.json",
  "r91-q5-whole-parent-fifteen-run/modules/00-Q1127161716TwoTailExclusion/evidence/compile.log",
  "r91-q5-whole-parent-fifteen-run/modules/00-Q1127161716TwoTailExclusion/evidence/replay.json",
  "r91-q5-whole-parent-fifteen-run/modules/00-Q1127161716TwoTailExclusion/evidence/replay.log",
  "r91-q5-whole-parent-fifteen-run/modules/00-Q1127161716TwoTailExclusion/evidence/audit.json",
  "r91-q5-whole-parent-fifteen-run/modules/00-Q1127161716TwoTailExclusion/evidence/audit.log",
  "r91-q5-whole-parent-fifteen-prepare/packet/work/P196/Direct196Nongrowth/ElevenSixFourteenSwappedRNineRun.lean",
  "r91-q5-whole-parent-fifteen-prepare/packet/audits/ElevenSixFourteenSwappedRNineRun.lean.txt",
  "r91-q5-whole-parent-fifteen-run/work/P196/Direct196Nongrowth/ElevenSixFourteenSwappedRNineRun.lean",
  "r91-q5-whole-parent-fifteen-run/modules/01-ElevenSixFourteenSwappedRNineRun/ImportedAudit.lean",
  "r91-q5-whole-parent-fifteen-run/modules/01-ElevenSixFourteenSwappedRNineRun/result.json",
  "r91-q5-whole-parent-fifteen-run/modules/01-ElevenSixFourteenSwappedRNineRun/evidence/control.json",
  "r91-q5-whole-parent-fifteen-run/modules/01-ElevenSixFourteenSwappedRNineRun/evidence/dependency-reuse.json",
  "r91-q5-whole-parent-fifteen-run/modules/01-ElevenSixFourteenSwappedRNineRun/evidence/compile.json",
  "r91-q5-whole-parent-fifteen-run/modules/01-ElevenSixFourteenSwappedRNineRun/evidence/compile.log",
  "r91-q5-whole-parent-fifteen-run/modules/01-ElevenSixFourteenSwappedRNineRun/evidence/replay.json",
  "r91-q5-whole-parent-fifteen-run/modules/01-ElevenSixFourteenSwappedRNineRun/evidence/replay.log",
  "r91-q5-whole-parent-fifteen-run/modules/01-ElevenSixFourteenSwappedRNineRun/evidence/audit.json",
  "r91-q5-whole-parent-fifteen-run/modules/01-ElevenSixFourteenSwappedRNineRun/evidence/audit.log",
  "r91-q5-whole-parent-fifteen-prepare/packet/work/P196/Direct196Nongrowth/ElevenSixFourteenUniformNineRun.lean",
  "r91-q5-whole-parent-fifteen-prepare/packet/audits/ElevenSixFourteenUniformNineRun.lean.txt",
  "r91-q5-whole-parent-fifteen-run/work/P196/Direct196Nongrowth/ElevenSixFourteenUniformNineRun.lean",
  "r91-q5-whole-parent-fifteen-run/modules/02-ElevenSixFourteenUniformNineRun/ImportedAudit.lean",
  "r91-q5-whole-parent-fifteen-run/modules/02-ElevenSixFourteenUniformNineRun/result.json",
  "r91-q5-whole-parent-fifteen-run/modules/02-ElevenSixFourteenUniformNineRun/evidence/control.json",
  "r91-q5-whole-parent-fifteen-run/modules/02-ElevenSixFourteenUniformNineRun/evidence/dependency-reuse.json",
  "r91-q5-whole-parent-fifteen-run/modules/02-ElevenSixFourteenUniformNineRun/evidence/compile.json",
  "r91-q5-whole-parent-fifteen-run/modules/02-ElevenSixFourteenUniformNineRun/evidence/compile.log",
  "r91-q5-whole-parent-fifteen-run/modules/02-ElevenSixFourteenUniformNineRun/evidence/replay.json",
  "r91-q5-whole-parent-fifteen-run/modules/02-ElevenSixFourteenUniformNineRun/evidence/replay.log",
  "r91-q5-whole-parent-fifteen-run/modules/02-ElevenSixFourteenUniformNineRun/evidence/audit.json",
  "r91-q5-whole-parent-fifteen-run/modules/02-ElevenSixFourteenUniformNineRun/evidence/audit.log",
  "r91-q5-whole-parent-fifteen-prepare/packet/work/P196/Direct196Nongrowth/Q1127161716OrdinaryTwoExitExclusion.lean",
  "r91-q5-whole-parent-fifteen-prepare/packet/audits/Q1127161716OrdinaryTwoExitExclusion.lean.txt",
  "r91-q5-whole-parent-fifteen-run/work/P196/Direct196Nongrowth/Q1127161716OrdinaryTwoExitExclusion.lean",
  "r91-q5-whole-parent-fifteen-run/modules/03-Q1127161716OrdinaryTwoExitExclusion/ImportedAudit.lean",
  "r91-q5-whole-parent-fifteen-run/modules/03-Q1127161716OrdinaryTwoExitExclusion/result.json",
  "r91-q5-whole-parent-fifteen-run/modules/03-Q1127161716OrdinaryTwoExitExclusion/evidence/control.json",
  "r91-q5-whole-parent-fifteen-run/modules/03-Q1127161716OrdinaryTwoExitExclusion/evidence/dependency-reuse.json",
  "r91-q5-whole-parent-fifteen-run/modules/03-Q1127161716OrdinaryTwoExitExclusion/evidence/compile.json",
  "r91-q5-whole-parent-fifteen-run/modules/03-Q1127161716OrdinaryTwoExitExclusion/evidence/compile.log",
  "r91-q5-whole-parent-fifteen-run/modules/03-Q1127161716OrdinaryTwoExitExclusion/evidence/replay.json",
  "r91-q5-whole-parent-fifteen-run/modules/03-Q1127161716OrdinaryTwoExitExclusion/evidence/replay.log",
  "r91-q5-whole-parent-fifteen-run/modules/03-Q1127161716OrdinaryTwoExitExclusion/evidence/audit.json",
  "r91-q5-whole-parent-fifteen-run/modules/03-Q1127161716OrdinaryTwoExitExclusion/evidence/audit.log",
  "r91-q5-whole-parent-fifteen-prepare/packet/work/P196/Direct196Nongrowth/ElevenSixFourteenSwappedRFiveNineReturn.lean",
  "r91-q5-whole-parent-fifteen-prepare/packet/audits/ElevenSixFourteenSwappedRFiveNineReturn.lean.txt",
  "r91-q5-whole-parent-fifteen-run/work/P196/Direct196Nongrowth/ElevenSixFourteenSwappedRFiveNineReturn.lean",
  "r91-q5-whole-parent-fifteen-run/modules/04-ElevenSixFourteenSwappedRFiveNineReturn/ImportedAudit.lean",
  "r91-q5-whole-parent-fifteen-run/modules/04-ElevenSixFourteenSwappedRFiveNineReturn/result.json",
  "r91-q5-whole-parent-fifteen-run/modules/04-ElevenSixFourteenSwappedRFiveNineReturn/evidence/control.json",
  "r91-q5-whole-parent-fifteen-run/modules/04-ElevenSixFourteenSwappedRFiveNineReturn/evidence/dependency-reuse.json",
  "r91-q5-whole-parent-fifteen-run/modules/04-ElevenSixFourteenSwappedRFiveNineReturn/evidence/compile.json",
  "r91-q5-whole-parent-fifteen-run/modules/04-ElevenSixFourteenSwappedRFiveNineReturn/evidence/compile.log",
  "r91-q5-whole-parent-fifteen-run/modules/04-ElevenSixFourteenSwappedRFiveNineReturn/evidence/replay.json",
  "r91-q5-whole-parent-fifteen-run/modules/04-ElevenSixFourteenSwappedRFiveNineReturn/evidence/replay.log",
  "r91-q5-whole-parent-fifteen-run/modules/04-ElevenSixFourteenSwappedRFiveNineReturn/evidence/audit.json",
  "r91-q5-whole-parent-fifteen-run/modules/04-ElevenSixFourteenSwappedRFiveNineReturn/evidence/audit.log",
  "r91-q5-whole-parent-fifteen-prepare/packet/work/P196/Direct196Nongrowth/ElevenSixFourteenSwappedRFiveFourFollowing.lean",
  "r91-q5-whole-parent-fifteen-prepare/packet/audits/ElevenSixFourteenSwappedRFiveFourFollowing.lean.txt",
  "r91-q5-whole-parent-fifteen-run/work/P196/Direct196Nongrowth/ElevenSixFourteenSwappedRFiveFourFollowing.lean",
  "r91-q5-whole-parent-fifteen-run/modules/05-ElevenSixFourteenSwappedRFiveFourFollowing/ImportedAudit.lean",
  "r91-q5-whole-parent-fifteen-run/modules/05-ElevenSixFourteenSwappedRFiveFourFollowing/result.json",
  "r91-q5-whole-parent-fifteen-run/modules/05-ElevenSixFourteenSwappedRFiveFourFollowing/evidence/control.json",
  "r91-q5-whole-parent-fifteen-run/modules/05-ElevenSixFourteenSwappedRFiveFourFollowing/evidence/dependency-reuse.json",
  "r91-q5-whole-parent-fifteen-run/modules/05-ElevenSixFourteenSwappedRFiveFourFollowing/evidence/compile.json",
  "r91-q5-whole-parent-fifteen-run/modules/05-ElevenSixFourteenSwappedRFiveFourFollowing/evidence/compile.log",
  "r91-q5-whole-parent-fifteen-run/modules/05-ElevenSixFourteenSwappedRFiveFourFollowing/evidence/replay.json",
  "r91-q5-whole-parent-fifteen-run/modules/05-ElevenSixFourteenSwappedRFiveFourFollowing/evidence/replay.log",
  "r91-q5-whole-parent-fifteen-run/modules/05-ElevenSixFourteenSwappedRFiveFourFollowing/evidence/audit.json",
  "r91-q5-whole-parent-fifteen-run/modules/05-ElevenSixFourteenSwappedRFiveFourFollowing/evidence/audit.log",
  "r91-q5-whole-parent-fifteen-prepare/packet/work/P196/Direct196Nongrowth/ElevenSixFourteenSwappedRFiveFourCenterGap.lean",
  "r91-q5-whole-parent-fifteen-prepare/packet/audits/ElevenSixFourteenSwappedRFiveFourCenterGap.lean.txt",
  "r91-q5-whole-parent-fifteen-run/work/P196/Direct196Nongrowth/ElevenSixFourteenSwappedRFiveFourCenterGap.lean",
  "r91-q5-whole-parent-fifteen-run/modules/06-ElevenSixFourteenSwappedRFiveFourCenterGap/ImportedAudit.lean",
  "r91-q5-whole-parent-fifteen-run/modules/06-ElevenSixFourteenSwappedRFiveFourCenterGap/result.json",
  "r91-q5-whole-parent-fifteen-run/modules/06-ElevenSixFourteenSwappedRFiveFourCenterGap/evidence/control.json",
  "r91-q5-whole-parent-fifteen-run/modules/06-ElevenSixFourteenSwappedRFiveFourCenterGap/evidence/dependency-reuse.json",
  "r91-q5-whole-parent-fifteen-run/modules/06-ElevenSixFourteenSwappedRFiveFourCenterGap/evidence/compile.json",
  "r91-q5-whole-parent-fifteen-run/modules/06-ElevenSixFourteenSwappedRFiveFourCenterGap/evidence/compile.log",
  "r91-q5-whole-parent-fifteen-run/modules/06-ElevenSixFourteenSwappedRFiveFourCenterGap/evidence/replay.json",
  "r91-q5-whole-parent-fifteen-run/modules/06-ElevenSixFourteenSwappedRFiveFourCenterGap/evidence/replay.log",
  "r91-q5-whole-parent-fifteen-run/modules/06-ElevenSixFourteenSwappedRFiveFourCenterGap/evidence/audit.json",
  "r91-q5-whole-parent-fifteen-run/modules/06-ElevenSixFourteenSwappedRFiveFourCenterGap/evidence/audit.log",
  "r91-q5-whole-parent-fifteen-prepare/packet/work/P196/Direct196Nongrowth/ElevenSixFourteenSwappedRFiveFourFiveCenterGap.lean",
  "r91-q5-whole-parent-fifteen-prepare/packet/audits/ElevenSixFourteenSwappedRFiveFourFiveCenterGap.lean.txt",
  "r91-q5-whole-parent-fifteen-run/work/P196/Direct196Nongrowth/ElevenSixFourteenSwappedRFiveFourFiveCenterGap.lean",
  "r91-q5-whole-parent-fifteen-run/modules/07-ElevenSixFourteenSwappedRFiveFourFiveCenterGap/ImportedAudit.lean",
  "r91-q5-whole-parent-fifteen-run/modules/07-ElevenSixFourteenSwappedRFiveFourFiveCenterGap/result.json",
  "r91-q5-whole-parent-fifteen-run/modules/07-ElevenSixFourteenSwappedRFiveFourFiveCenterGap/evidence/control.json",
  "r91-q5-whole-parent-fifteen-run/modules/07-ElevenSixFourteenSwappedRFiveFourFiveCenterGap/evidence/dependency-reuse.json",
  "r91-q5-whole-parent-fifteen-run/modules/07-ElevenSixFourteenSwappedRFiveFourFiveCenterGap/evidence/compile.json",
  "r91-q5-whole-parent-fifteen-run/modules/07-ElevenSixFourteenSwappedRFiveFourFiveCenterGap/evidence/compile.log",
  "r91-q5-whole-parent-fifteen-run/modules/07-ElevenSixFourteenSwappedRFiveFourFiveCenterGap/evidence/replay.json",
  "r91-q5-whole-parent-fifteen-run/modules/07-ElevenSixFourteenSwappedRFiveFourFiveCenterGap/evidence/replay.log",
  "r91-q5-whole-parent-fifteen-run/modules/07-ElevenSixFourteenSwappedRFiveFourFiveCenterGap/evidence/audit.json",
  "r91-q5-whole-parent-fifteen-run/modules/07-ElevenSixFourteenSwappedRFiveFourFiveCenterGap/evidence/audit.log",
  "r91-q5-whole-parent-fifteen-prepare/packet/work/P196/Direct196Nongrowth/ElevenSixFourteenSwappedRFiveFourFiveNineRows.lean",
  "r91-q5-whole-parent-fifteen-prepare/packet/audits/ElevenSixFourteenSwappedRFiveFourFiveNineRows.lean.txt",
  "r91-q5-whole-parent-fifteen-run/work/P196/Direct196Nongrowth/ElevenSixFourteenSwappedRFiveFourFiveNineRows.lean",
  "r91-q5-whole-parent-fifteen-run/modules/08-ElevenSixFourteenSwappedRFiveFourFiveNineRows/ImportedAudit.lean",
  "r91-q5-whole-parent-fifteen-run/modules/08-ElevenSixFourteenSwappedRFiveFourFiveNineRows/result.json",
  "r91-q5-whole-parent-fifteen-run/modules/08-ElevenSixFourteenSwappedRFiveFourFiveNineRows/evidence/control.json",
  "r91-q5-whole-parent-fifteen-run/modules/08-ElevenSixFourteenSwappedRFiveFourFiveNineRows/evidence/dependency-reuse.json",
  "r91-q5-whole-parent-fifteen-run/modules/08-ElevenSixFourteenSwappedRFiveFourFiveNineRows/evidence/compile.json",
  "r91-q5-whole-parent-fifteen-run/modules/08-ElevenSixFourteenSwappedRFiveFourFiveNineRows/evidence/compile.log",
  "r91-q5-whole-parent-fifteen-run/modules/08-ElevenSixFourteenSwappedRFiveFourFiveNineRows/evidence/replay.json",
  "r91-q5-whole-parent-fifteen-run/modules/08-ElevenSixFourteenSwappedRFiveFourFiveNineRows/evidence/replay.log",
  "r91-q5-whole-parent-fifteen-run/modules/08-ElevenSixFourteenSwappedRFiveFourFiveNineRows/evidence/audit.json",
  "r91-q5-whole-parent-fifteen-run/modules/08-ElevenSixFourteenSwappedRFiveFourFiveNineRows/evidence/audit.log",
  "r91-q5-whole-parent-fifteen-prepare/packet/work/P196/Direct196Nongrowth/ElevenSixFourteenSwappedRFiveFourFiveRepeatZero.lean",
  "r91-q5-whole-parent-fifteen-prepare/packet/audits/ElevenSixFourteenSwappedRFiveFourFiveRepeatZero.lean.txt",
  "r91-q5-whole-parent-fifteen-run/work/P196/Direct196Nongrowth/ElevenSixFourteenSwappedRFiveFourFiveRepeatZero.lean",
  "r91-q5-whole-parent-fifteen-run/modules/09-ElevenSixFourteenSwappedRFiveFourFiveRepeatZero/ImportedAudit.lean",
  "r91-q5-whole-parent-fifteen-run/modules/09-ElevenSixFourteenSwappedRFiveFourFiveRepeatZero/result.json",
  "r91-q5-whole-parent-fifteen-run/modules/09-ElevenSixFourteenSwappedRFiveFourFiveRepeatZero/evidence/control.json",
  "r91-q5-whole-parent-fifteen-run/modules/09-ElevenSixFourteenSwappedRFiveFourFiveRepeatZero/evidence/dependency-reuse.json",
  "r91-q5-whole-parent-fifteen-run/modules/09-ElevenSixFourteenSwappedRFiveFourFiveRepeatZero/evidence/compile.json",
  "r91-q5-whole-parent-fifteen-run/modules/09-ElevenSixFourteenSwappedRFiveFourFiveRepeatZero/evidence/compile.log",
  "r91-q5-whole-parent-fifteen-run/modules/09-ElevenSixFourteenSwappedRFiveFourFiveRepeatZero/evidence/replay.json",
  "r91-q5-whole-parent-fifteen-run/modules/09-ElevenSixFourteenSwappedRFiveFourFiveRepeatZero/evidence/replay.log",
  "r91-q5-whole-parent-fifteen-run/modules/09-ElevenSixFourteenSwappedRFiveFourFiveRepeatZero/evidence/audit.json",
  "r91-q5-whole-parent-fifteen-run/modules/09-ElevenSixFourteenSwappedRFiveFourFiveRepeatZero/evidence/audit.log",
  "r91-q5-whole-parent-fifteen-prepare/packet/work/P196/Direct196Nongrowth/ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroOutputs.lean",
  "r91-q5-whole-parent-fifteen-prepare/packet/audits/ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroOutputs.lean.txt",
  "r91-q5-whole-parent-fifteen-run/work/P196/Direct196Nongrowth/ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroOutputs.lean",
  "r91-q5-whole-parent-fifteen-run/modules/10-ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroOutputs/ImportedAudit.lean",
  "r91-q5-whole-parent-fifteen-run/modules/10-ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroOutputs/result.json",
  "r91-q5-whole-parent-fifteen-run/modules/10-ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroOutputs/evidence/control.json",
  "r91-q5-whole-parent-fifteen-run/modules/10-ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroOutputs/evidence/dependency-reuse.json",
  "r91-q5-whole-parent-fifteen-run/modules/10-ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroOutputs/evidence/compile.json",
  "r91-q5-whole-parent-fifteen-run/modules/10-ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroOutputs/evidence/compile.log",
  "r91-q5-whole-parent-fifteen-run/modules/10-ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroOutputs/evidence/replay.json",
  "r91-q5-whole-parent-fifteen-run/modules/10-ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroOutputs/evidence/replay.log",
  "r91-q5-whole-parent-fifteen-run/modules/10-ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroOutputs/evidence/audit.json",
  "r91-q5-whole-parent-fifteen-run/modules/10-ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroOutputs/evidence/audit.log",
  "r91-q5-whole-parent-fifteen-prepare/packet/work/P196/Direct196Nongrowth/ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroCenterGap.lean",
  "r91-q5-whole-parent-fifteen-prepare/packet/audits/ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroCenterGap.lean.txt",
  "r91-q5-whole-parent-fifteen-run/work/P196/Direct196Nongrowth/ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroCenterGap.lean",
  "r91-q5-whole-parent-fifteen-run/modules/11-ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroCenterGap/ImportedAudit.lean",
  "r91-q5-whole-parent-fifteen-run/modules/11-ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroCenterGap/result.json",
  "r91-q5-whole-parent-fifteen-run/modules/11-ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroCenterGap/evidence/control.json",
  "r91-q5-whole-parent-fifteen-run/modules/11-ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroCenterGap/evidence/dependency-reuse.json",
  "r91-q5-whole-parent-fifteen-run/modules/11-ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroCenterGap/evidence/compile.json",
  "r91-q5-whole-parent-fifteen-run/modules/11-ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroCenterGap/evidence/compile.log",
  "r91-q5-whole-parent-fifteen-run/modules/11-ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroCenterGap/evidence/replay.json",
  "r91-q5-whole-parent-fifteen-run/modules/11-ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroCenterGap/evidence/replay.log",
  "r91-q5-whole-parent-fifteen-run/modules/11-ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroCenterGap/evidence/audit.json",
  "r91-q5-whole-parent-fifteen-run/modules/11-ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroCenterGap/evidence/audit.log",
  "r91-q5-whole-parent-fifteen-prepare/packet/work/P196/Direct196Nongrowth/ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroFollowing.lean",
  "r91-q5-whole-parent-fifteen-prepare/packet/audits/ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroFollowing.lean.txt",
  "r91-q5-whole-parent-fifteen-run/work/P196/Direct196Nongrowth/ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroFollowing.lean",
  "r91-q5-whole-parent-fifteen-run/modules/12-ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroFollowing/ImportedAudit.lean",
  "r91-q5-whole-parent-fifteen-run/modules/12-ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroFollowing/result.json",
  "r91-q5-whole-parent-fifteen-run/modules/12-ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroFollowing/evidence/control.json",
  "r91-q5-whole-parent-fifteen-run/modules/12-ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroFollowing/evidence/dependency-reuse.json",
  "r91-q5-whole-parent-fifteen-run/modules/12-ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroFollowing/evidence/compile.json",
  "r91-q5-whole-parent-fifteen-run/modules/12-ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroFollowing/evidence/compile.log",
  "r91-q5-whole-parent-fifteen-run/modules/12-ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroFollowing/evidence/replay.json",
  "r91-q5-whole-parent-fifteen-run/modules/12-ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroFollowing/evidence/replay.log",
  "r91-q5-whole-parent-fifteen-run/modules/12-ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroFollowing/evidence/audit.json",
  "r91-q5-whole-parent-fifteen-run/modules/12-ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroFollowing/evidence/audit.log",
  "r91-q5-whole-parent-fifteen-prepare/packet/work/P196/Direct196Nongrowth/ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroFiltered.lean",
  "r91-q5-whole-parent-fifteen-prepare/packet/audits/ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroFiltered.lean.txt",
  "r91-q5-whole-parent-fifteen-run/work/P196/Direct196Nongrowth/ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroFiltered.lean",
  "r91-q5-whole-parent-fifteen-run/modules/13-ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroFiltered/ImportedAudit.lean",
  "r91-q5-whole-parent-fifteen-run/modules/13-ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroFiltered/result.json",
  "r91-q5-whole-parent-fifteen-run/modules/13-ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroFiltered/evidence/control.json",
  "r91-q5-whole-parent-fifteen-run/modules/13-ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroFiltered/evidence/dependency-reuse.json",
  "r91-q5-whole-parent-fifteen-run/modules/13-ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroFiltered/evidence/compile.json",
  "r91-q5-whole-parent-fifteen-run/modules/13-ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroFiltered/evidence/compile.log",
  "r91-q5-whole-parent-fifteen-run/modules/13-ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroFiltered/evidence/replay.json",
  "r91-q5-whole-parent-fifteen-run/modules/13-ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroFiltered/evidence/replay.log",
  "r91-q5-whole-parent-fifteen-run/modules/13-ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroFiltered/evidence/audit.json",
  "r91-q5-whole-parent-fifteen-run/modules/13-ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroFiltered/evidence/audit.log",
  "r91-q5-whole-parent-fifteen-prepare/packet/work/P196/Direct196Nongrowth/ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroTenSeven.lean",
  "r91-q5-whole-parent-fifteen-prepare/packet/audits/ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroTenSeven.lean.txt",
  "r91-q5-whole-parent-fifteen-run/work/P196/Direct196Nongrowth/ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroTenSeven.lean",
  "r91-q5-whole-parent-fifteen-run/modules/14-ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroTenSeven/ImportedAudit.lean",
  "r91-q5-whole-parent-fifteen-run/modules/14-ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroTenSeven/result.json",
  "r91-q5-whole-parent-fifteen-run/modules/14-ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroTenSeven/evidence/control.json",
  "r91-q5-whole-parent-fifteen-run/modules/14-ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroTenSeven/evidence/dependency-reuse.json",
  "r91-q5-whole-parent-fifteen-run/modules/14-ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroTenSeven/evidence/compile.json",
  "r91-q5-whole-parent-fifteen-run/modules/14-ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroTenSeven/evidence/compile.log",
  "r91-q5-whole-parent-fifteen-run/modules/14-ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroTenSeven/evidence/replay.json",
  "r91-q5-whole-parent-fifteen-run/modules/14-ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroTenSeven/evidence/replay.log",
  "r91-q5-whole-parent-fifteen-run/modules/14-ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroTenSeven/evidence/audit.json",
  "r91-q5-whole-parent-fifteen-run/modules/14-ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroTenSeven/evidence/audit.log",
  "r91-q5-whole-parent-fifteen-prepare.log",
  "r91-q5-whole-parent-fifteen-preflight.log",
  "r91-q5-whole-parent-fifteen-runtime.log",
  "r91-q5-whole-parent-fifteen-gate.log",
  "r91-q5-whole-parent-fifteen-job-outcomes.json",
  "r91-q5-whole-parent-fifteen-run/work/P196/Direct196Nongrowth/Q1127161716TwoTailExclusion.olean",
  "r91-q5-whole-parent-fifteen-run/work/P196/Direct196Nongrowth/Q1127161716TwoTailExclusion.trace",
  "r91-q5-whole-parent-fifteen-run/work/P196/Direct196Nongrowth/ElevenSixFourteenSwappedRNineRun.olean",
  "r91-q5-whole-parent-fifteen-run/work/P196/Direct196Nongrowth/ElevenSixFourteenSwappedRNineRun.trace",
  "r91-q5-whole-parent-fifteen-run/work/P196/Direct196Nongrowth/ElevenSixFourteenUniformNineRun.olean",
  "r91-q5-whole-parent-fifteen-run/work/P196/Direct196Nongrowth/ElevenSixFourteenUniformNineRun.trace",
  "r91-q5-whole-parent-fifteen-run/work/P196/Direct196Nongrowth/Q1127161716OrdinaryTwoExitExclusion.olean",
  "r91-q5-whole-parent-fifteen-run/work/P196/Direct196Nongrowth/Q1127161716OrdinaryTwoExitExclusion.trace",
  "r91-q5-whole-parent-fifteen-run/work/P196/Direct196Nongrowth/ElevenSixFourteenSwappedRFiveNineReturn.olean",
  "r91-q5-whole-parent-fifteen-run/work/P196/Direct196Nongrowth/ElevenSixFourteenSwappedRFiveNineReturn.trace",
  "r91-q5-whole-parent-fifteen-run/work/P196/Direct196Nongrowth/ElevenSixFourteenSwappedRFiveFourFollowing.olean",
  "r91-q5-whole-parent-fifteen-run/work/P196/Direct196Nongrowth/ElevenSixFourteenSwappedRFiveFourFollowing.trace",
  "r91-q5-whole-parent-fifteen-run/work/P196/Direct196Nongrowth/ElevenSixFourteenSwappedRFiveFourCenterGap.olean",
  "r91-q5-whole-parent-fifteen-run/work/P196/Direct196Nongrowth/ElevenSixFourteenSwappedRFiveFourCenterGap.trace",
  "r91-q5-whole-parent-fifteen-run/work/P196/Direct196Nongrowth/ElevenSixFourteenSwappedRFiveFourFiveCenterGap.olean",
  "r91-q5-whole-parent-fifteen-run/work/P196/Direct196Nongrowth/ElevenSixFourteenSwappedRFiveFourFiveCenterGap.trace",
  "r91-q5-whole-parent-fifteen-run/work/P196/Direct196Nongrowth/ElevenSixFourteenSwappedRFiveFourFiveNineRows.olean",
  "r91-q5-whole-parent-fifteen-run/work/P196/Direct196Nongrowth/ElevenSixFourteenSwappedRFiveFourFiveNineRows.trace",
  "r91-q5-whole-parent-fifteen-run/work/P196/Direct196Nongrowth/ElevenSixFourteenSwappedRFiveFourFiveRepeatZero.olean",
  "r91-q5-whole-parent-fifteen-run/work/P196/Direct196Nongrowth/ElevenSixFourteenSwappedRFiveFourFiveRepeatZero.trace",
  "r91-q5-whole-parent-fifteen-run/work/P196/Direct196Nongrowth/ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroOutputs.olean",
  "r91-q5-whole-parent-fifteen-run/work/P196/Direct196Nongrowth/ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroOutputs.trace",
  "r91-q5-whole-parent-fifteen-run/work/P196/Direct196Nongrowth/ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroCenterGap.olean",
  "r91-q5-whole-parent-fifteen-run/work/P196/Direct196Nongrowth/ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroCenterGap.trace",
  "r91-q5-whole-parent-fifteen-run/work/P196/Direct196Nongrowth/ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroFollowing.olean",
  "r91-q5-whole-parent-fifteen-run/work/P196/Direct196Nongrowth/ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroFollowing.trace",
  "r91-q5-whole-parent-fifteen-run/work/P196/Direct196Nongrowth/ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroFiltered.olean",
  "r91-q5-whole-parent-fifteen-run/work/P196/Direct196Nongrowth/ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroFiltered.trace",
  "r91-q5-whole-parent-fifteen-run/work/P196/Direct196Nongrowth/ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroTenSeven.olean",
  "r91-q5-whole-parent-fifteen-run/work/P196/Direct196Nongrowth/ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroTenSeven.trace"
];

function utf8(s){const a=[];for(const c of s){const n=c.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>6),128|(n&63));else if(n<65536)a.push(224|(n>>12),128|((n>>6)&63),128|(n&63));else a.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return a;}
function b64decode(s){const tab="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",a=[];let n=0,b=0;for(const c of s){const v=tab.indexOf(c);if(v<0)continue;n=(n<<6)|v;b+=6;if(b>=8){b-=8;a.push((n>>b)&255);}}return a;}
function padded(a){const z=a.slice(),n=z.length;z.push(128);while(z.length%64!==56)z.push(0);const h=Math.floor(n/536870912),l=(n*8)>>>0;for(let i=3;i>=0;i--)z.push((h>>>(i*8))&255);for(let i=3;i>=0;i--)z.push((l>>>(i*8))&255);return z;}
const hex32=n=>(n>>>0).toString(16).padStart(8,"0"),rotr=(n,k)=>(n>>>k)|(n<<(32-k));
function sha256(a){const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];let H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];const z=padded(a);for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+4*i]<<24)|(z[o+4*i+1]<<16)|(z[o+4*i+2]<<8)|z[o+4*i+3];for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(rotr(x,7)^rotr(x,18)^(x>>>3))+w[i-7]+(rotr(y,17)^rotr(y,19)^(y>>>10)))|0;}let [a,b,c,d,e,f,g,h]=H;for(let i=0;i<64;i++){const t1=(h+(rotr(e,6)^rotr(e,11)^rotr(e,25))+((e&f)^(~e&g))+K[i]+w[i])|0,t2=((rotr(a,2)^rotr(a,13)^rotr(a,22))+((a&b)^(a&c)^(b&c)))|0;h=g;g=f;f=e;e=(d+t1)|0;d=c;c=b;b=a;a=(t1+t2)|0;}H=H.map((v,i)=>(v+[a,b,c,d,e,f,g,h][i])|0);}return H.map(hex32).join("");}
function sha1(a){let H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];const z=padded(a),rol=(x,n)=>(x<<n)|(x>>>(32-n));for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+i*4]<<24)|(z[o+i*4+1]<<16)|(z[o+i*4+2]<<8)|z[o+i*4+3];for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[a,b,c,d,e]=H;for(let i=0;i<80;i++){const f=i<20?((b&c)|(~b&d)):i<40?(b^c^d):i<60?((b&c)|(b&d)|(c&d)):(b^c^d),k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6,t=(rol(a,5)+f+e+k+w[i])|0;e=d;d=c;c=rol(b,30);b=a;a=t;}H=H.map((x,i)=>(x+[a,b,c,d,e][i])|0);}return H.map(hex32).join("");}
function gitBlob(a){return sha1([...utf8("blob "+a.length+"\0"),...a]);}
function raw(result){const r=result.structuredContent||result;return r.encoding==="base64"?b64decode(r.content):utf8(r.content);}
function pin(result){const a=raw(result);return{bytes:a.length,sha256:sha256(a)};}
function canon(x){if(Array.isArray(x))return"["+x.map(canon).join(",")+"]";if(x&&typeof x==="object")return"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}";return JSON.stringify(x);}
function eq(a,b,l){if(canon(a)!==canon(b))throw Error("Mismatch: "+l);}
function check(v,l){if(!v)throw Error("Check failed: "+l);}

function decodeBase64Binary(encoded) {
 if(encoded.length%4!==0||!/^(?:[A-Za-z0-9+/]{4})*(?:[A-Za-z0-9+/]{2}==|[A-Za-z0-9+/]{3}=)?$/.test(encoded))throw new Error("Invalid base64");
 const alphabet="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",out=[];
 for(let i=0;i<encoded.length;i+=4){const a=alphabet.indexOf(encoded[i]),b=alphabet.indexOf(encoded[i+1]),c=encoded[i+2]==="="?0:alphabet.indexOf(encoded[i+2]),d=encoded[i+3]==="="?0:alphabet.indexOf(encoded[i+3]);out.push((a<<2)|(b>>4));if(encoded[i+2]!=="=")out.push(((b&15)<<4)|(c>>2));if(encoded[i+3]!=="=")out.push(((c&3)<<6)|d);}
 return out.map(x=>String.fromCharCode(x)).join("");
}
function decodeConsole(raw,decodeBase64,binarySHA256,textSHA256){
  const frames=[];
  for(const line of raw.split("\n")){
    const m=line.match(/P196_R91_Q5_WHOLE_PARENT_FIFTEEN_BYTES_V1 ([A-Z_]+) (\{.*\})$/);
    if(m)frames.push({event:m[1],value:JSON.parse(m[2])});
  }
  const require=(ok,msg)=>{if(!ok)throw Error(msg)};
  require(frames.filter(x=>x.event==="BEGIN").length===1,"unique BEGIN");
  require(frames.filter(x=>x.event==="END").length===1,"unique END");
  const files={},statuses={};let active=null,checks=2;
  for(const f of frames){
    const v=f.value;
    if(f.event==="FILE_BEGIN"){
      require(active===null&&!files[v.path]&&!statuses[v.path],"unique file begin");
      require(v.status==="EXACT"&&v.encoding==="base64"&&v.chunk_bytes===32768,"exact file header");
      active={begin:v,chunks:[]};checks+=2;
    }else if(f.event==="CHUNK"){
      require(active&&v.path===active.begin.path,"chunk belongs to open file");
      require(v.index===active.chunks.length&&v.chunks===active.begin.chunks,"chunk index/count");
      const data=decodeBase64(v.data_base64);
      require(data.length===v.bytes&&binarySHA256(data)===v.sha256,"chunk bytes/hash");
      active.chunks.push(v);checks+=3;
    }else if(f.event==="FILE_END"){
      require(active&&v.path===active.begin.path,"file end belongs to open file");
      const h=active.begin;require(v.status==="EXACT"&&v.bytes===h.bytes&&v.sha256===h.sha256&&v.chunks===h.chunks,"end header identity");
      require(active.chunks.length===h.chunks,"complete file chunks");
      const bytes=active.chunks.map(x=>decodeBase64(x.data_base64)).join("");
      require(bytes.length===h.bytes&&binarySHA256(bytes)===h.sha256,"whole file bytes/hash");
      let text=null;if(!v.path.endsWith(".olean"))text=decodeURIComponent(escape(bytes));
      files[v.path]={bytes:h.bytes,sha256:h.sha256,text,base64_chunks:active.chunks.map(x=>x.data_base64),begin:h,end:v};
      active=null;checks+=4;
    }else if(f.event==="FILE_STATUS"){
      require(active===null&&!files[v.path]&&!statuses[v.path],"unique absent member");
      statuses[v.path]=v;checks++;
    }else require(f.event==="BEGIN"||f.event==="END","recognized frame kind");
  }
  require(active===null,"no unfinished file");checks++;
  const footer=frames.find(x=>x.event==="END").value;
  const canon=v=>Array.isArray(v)?v.map(canon):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,canon(v[k])])):v;
  require(textSHA256(JSON.stringify(canon(footer.members)))===footer.members_sha256,"inventory hash");checks++;
  require(footer.members.length===242&&Object.keys(files).length+Object.keys(statuses).length===242,"complete allowlist");checks++;
  require(new Set(footer.members.map(x=>x.path)).size===242,"unique inventory");checks++;
  require(JSON.stringify(footer.members.map(x=>x.path))===JSON.stringify(NATIVE15_EXPECTED_PATHS),"literal frozen242-member order");checks++;
  const header=frames.find(x=>x.event==="BEGIN").value;
  require(header.allowlist_count===242&&header.chunk_bytes===32768&&header.max_total_raw_bytes===25165824&&header.max_console_bytes===37748736,"frozen exporter limits");checks++;
  require(header.native_processes===0&&header.network_calls===0&&header.file_writes===0&&header.acceptance_claimed===false&&header.old_accepted_source_object_bodies_exported===false,"exporter-only custody scope");checks++;
  require(footer.complete_original_archive_remains_authoritative===true&&footer.omitted_or_absent_files_are_not_claimed_as_exported===true,"explicit incomplete-console qualification");checks++;
  for(const m of footer.members){
    if(m.status==="EXACT")require(files[m.path]&&files[m.path].bytes===m.bytes&&files[m.path].sha256===m.sha256,"inventory exact member");
    else require(statuses[m.path]&&statuses[m.path].status===m.status,"inventory absent member");
    checks++;
  }
  require(Object.values(files).reduce((a,f)=>a+f.bytes,0)===footer.exported_raw_bytes,"total exact bytes");checks++;
  return {schema:"p196-console-custody-decoded-v1",checks,frames,files,statuses,footer};
}
function decodeOriginalNative15(raw){return decodeConsole(raw,decodeBase64Binary,s=>sha256(Array.from(s,c=>c.charCodeAt(0))),s=>sha256(utf8(s)));}

