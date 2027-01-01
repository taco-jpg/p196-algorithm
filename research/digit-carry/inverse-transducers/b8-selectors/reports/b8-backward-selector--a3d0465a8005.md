# B8 mixed-tile backward selector

Source-only archive of research task checkpoint commit `40e61b07506f2508489fe08c1c961430d0b32148`. Original three files are byte-identical, now under a descriptive topic path.

Independent root replay (2027-01-01): exact Python certificate passed, including T6 empty inverse prefix, R3 depth-11 prefix exhaustion and B8 local carry/finite integer checks. The original `BackwardPrefixDraft.lean.txt` compiled unchanged after copying to a `.lean` filename under Lean 4.19 with warnings-as-errors, and official lean4checker exited zero. Its two finite list computation endpoints have no axioms. This does NOT formally establish the semantic lift to original decimal dynamics or all-parameter B8 closure; those arguments remain arithmetic notes. No decimal Lychrel number or recurrent bounded-root selector has been proved.
