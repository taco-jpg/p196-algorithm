# Z first official continuation after metadata-only restoration failure

The original hosted operation failed during metadata freezing because the accepted Rc wrapper was not restored at its canonical path. The original failure records one freezer invocation and zero official-wrapper or new-source compiler invocations. The raw original archive and all 235 members are retained under repair_evidence.

This repair adds one destination for the existing 23,233-byte accepted Rc wrapper payload. All 963 original destinations and all 608 payload identities remain unchanged; there are now 964 destinations. All 28 explicit preparation reads and the remaining protected maps, original-member paths, source/object pairs and directory scans are covered by the static input report.

The metadata freezer, strict plan, replay wrapper, helper, Z source, compiled object and original compile receipt remain byte-identical. The coordinator requires the exact retained metadata-only failure before continuing. A separately reviewed branch may perform the first same-object official replay and eight fresh imported audits. Root owns that activation. No restoration, freezer, compiler, checker or proof ran during this preparation.
