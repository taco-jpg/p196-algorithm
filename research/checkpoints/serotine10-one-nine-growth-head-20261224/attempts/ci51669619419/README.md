# Actual Head3 compilation failure and narrow repair

Run51669619419 at a861c086 failed during strict compilation of the single new module. Its complete original artifact, raw job and full Lake transcript are preserved here. The canonical report records failure; official replay and the imported intended-type audit did not run.

The sole error at original line85 was that `simp only` did not rewrite a hypothesis expressed on `columnSum d L` into the local `r` alias. The repair adds exactly `change carry r L = 1 at hg` after that alias. All three public theorem headers and both imports are byte-identical. Original source78e988de and repaired source779b8647 are retained separately. Independent source/API review passed; this is not native acceptance.

All42 inherited source/object/trace identities were unchanged. The original flat `kernel-replay-ok.json` is included byte-for-byte from the failed run artifact, without any new accepted Head entry. The three additional IncomingNineEighteen transitive products retain their original compiled-import-cache provenance; restoring their exact bytes does not establish fresh individual replay.

Run `python3 reassemble.py` in this directory to reconstruct and CRC-check the exact12863801-byte original artifact. The two part hashes and original artifact ID are in archive-parts.json. Generated sorryAx in the failed compiler output is not accepted proof evidence. The repaired same-scope gate still requires strict compilation, official SAME-object replay, all canonical imported audits and the exact three intended-type applications.
