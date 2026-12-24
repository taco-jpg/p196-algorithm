# Repair2: aggregation-proof indentation

Source c451169aacf95a82f223486a6be2974851a5eb8a; failed gate51564805390, job159368606722.

The previous clock 和 carry repairs compile. Canonical verification failed before new-module official replay because PrefixWindowEdgeTable's multiline `next hs => exact` continuation was outside the tactic body. The identical pattern in PrefixWindowRefinedTable is repaired simultaneously. Both proofs now place `exact` on its own four-space line 和 remaining arguments at six spaces. Declarations, hypotheses, actual tuples 和 coordinates are unchanged. Independent source/API review passed. No compiler acceptance is claimed yet.

The full failed log is adjacent. Partial build cache was saved at10:24:22.0247844 UTC,1422630767bytes, key w20-window-profile-c451169aacf95a82f223486a6be2974851a5eb8a-51564805390-1. Restore this exact cache but retain the accepted sourcee3daa7fa11-module receipt/object/trace/ledger guards 和 canonical --changed e3daa7fa baseline. Failed diagnostic synthetic sorryAx was never accepted. The10new modules still require full build, official replay 和40endpoint audits.
