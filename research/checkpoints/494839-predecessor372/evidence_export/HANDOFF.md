# Native30 evidence-only exporter — ready for Root review/staging

Script e04eb114b090ff813ff118705ef1f6b3aea7fc4a; workflow 9e7e1df4d75c5bce5f27d14f5ac417b7badf6b04; inert review template 8a1ceed5a6db90c1f6dee353e3e688481613f7fd. Every blob has exact full readback.

Stage only the new workflow at .github/workflows/research-494839-evidence-export.yml 和 script at research/checkpoints/494839-evidence-export/export_native30.py. The template is review material, not an activated file. Root then creates an activation-only child at research/checkpoints/494839-evidence-export/ACTIVATE.json, replacing only status with ROOT_REVIEWED_ACTIVATION 和 expected_stage_parent with the exact stage SHA. Other frozen fields remain exact.

The exporter verifies completed run52518922243/attempt1/head aa1624b8b180dc8383a89c7f11d69a289842468d, job162483089684, artifact18143867949/10819052B/SHA256989422a0c912ff8e9a297df8de13f6e35eb1149d4eb051d8d5a4d354988fa557. Metadata reads agree.

It preserves the original ZIP/raw job log, raw-log chunks, original sources/receipts/binary objects, 和 SHA256/Git-blob index. ZIP paths/types are validated. Raw Git indexing bypasses byte-changing text filters 和 ignore exclusions. One new checkpoint is committed against the exact unchanged activation head, followed by ordinary non-force push. Native workflow/history/proofs are untouched. Pause other branch writes through publication.

Only a small evidence summary is printed. No tokens, original payloads, mathematical acceptance, or source disposition claims are printed. Capture failures retain partial evidence through a separate upload-artifact. No execution, staging, activation, compiler, or provider replay occurred during preparation.
