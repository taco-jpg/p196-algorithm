# Official changed-source gate passed

The unchanged repository verifier passed at source commit `7789270fbe403a5cd8eaa34fac854e1b024ea4c4`, against baseline `95f9e022168988a7000d9f2a4f1c32d2cd621673`, in GitHub Actions run `51643971724`, job `159633272339`.

Source rules checked all 6916 active Lean modules in that candidate. The changed-source build selected eight new modules; all eight received fresh official kernel replay. All 37 registered endpoint inventories passed with only the permitted axioms. This is a changed-source success, not a full repository native build.

`official-report.json` is the original report from artifact17791237674, SHA256 `002407d80968f6c99ab2e4c70ff9bcfc3dea4c138edd3819b327e03dbb4bbfe6`. `original-ci-artifact.zip` is the original downloaded artifact, SHA256 `0ac2cbf15b94e771e680fb918c3b09a767d697af94fc5181e11a73af2192ac4b`. `official-verifier.log` and `original-job.log` retain the actual original outputs. `artifact-binding.json` recomputes all eight replay keys from the exact archived source, object and trace bytes. All eight object hashes also match the earlier standalone accepted objects.

The verified command was `timeout 1200 python3 tools/verify.py --changed "$BASE_COMMIT" --report-json "$RUNNER_TEMP/r17-adjacency-verification.json"`, with the exact baseline above, one Lean thread, one replay worker, replay batch size one, and an 8GiB address-space cap.

Main activation and complete-inventory catalog maintenance remain separate. No source is activated by this evidence-only checkpoint, and P196 remains unresolved.
