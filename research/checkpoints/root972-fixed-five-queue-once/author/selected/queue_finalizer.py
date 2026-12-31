"""Original singleton final integrity function with one explicit shared-context count.
The queue validates and pins provider_count=87 plus already accepted queue objects
before each leaf. All runtime/source/object/archive checks remain literal.
Exactly one target still executes in each invocation of this function.
"""
def finalize_three(self):
    integrity_errors = []
    try:
        if self.runtime_records:
            for row in self.runtime_records:
                got = fingerprint(Path(row["path"]))
                if got != {key: row[key] for key in ("bytes", "sha256", "permissions")}:
                    integrity_errors.append("runtime_changed:" + row["path"])
            self.report["runtime_inputs_unchanged"] = not integrity_errors
        else:
            self.report["runtime_inputs_unchanged"] = None
        for row in self.report["restored_accepted_objects"]:
            got = fingerprint(Path(row["object_path"]))
            if got != {key: row[key] for key in ("bytes", "sha256", "permissions")}:
                integrity_errors.append("provider_changed:" + row["module"])
            source_got = fingerprint(Path(row["source_path"]))
            if source_got != row["source_identity"]:
                integrity_errors.append("provider_source_changed:" + row["module"])
        for spec in TARGETS:
            for kind in ("source", "imported_axiom", "audit"):
                got = bind_file(self.work / "source" / safe_member(spec[kind + "_path"]),
                                tuple(spec[kind + "_pin"]))
                if got["permissions"] != 0o444:
                    integrity_errors.append("source_mode_changed:" + spec[kind + "_path"])
        generated = []
        for spec in TARGETS:
            module = spec["module"]
            source = self.work / "objects" / module_path(module, ".olean")
            if source.exists():
                target = self.evidence / "objects" / module_path(module, ".olean")
                pin = fingerprint(source)
                if target.exists():
                    if fingerprint(target) != pin:
                        integrity_errors.append("archived_new_object_changed:" + module)
                else:
                    exact_write(target, source.read_bytes(), pin["permissions"])
                generated.append({"module": module, "path": str(target.relative_to(self.evidence)),
                                  **fingerprint(target)})
        self.report["generated_objects_preserved"] = generated
    except BaseException as error:
        integrity_errors.append(type(error).__name__ + ":" + str(error))
    self.report["final_input_integrity_errors"] = integrity_errors
    prefix = self.report["component_verified_prefix"]
    final_ok = (not integrity_errors and self.report["runtime_inputs_unchanged"] is True and
                len(self.report["restored_accepted_objects"]) == self.ready["provider_count"])
    self.report["accepted_modules"] = list(prefix) if final_ok else []
    admitted = set(self.report["accepted_modules"])
    for component in self.report["modules"]:
        component["accepted"] = component["module"] in admitted
        if component["accepted"]:
            component["status"] = "PASS_COMPILE_DEFAULT_REPLAY_IMPORTED_AXIOMS_FULL_LITERAL_AUDIT"
        elif component["module"] in prefix:
            component["status"] = "FOURPASS_REJECTED_FINAL_INPUT_BINDINGS"
    for record in self.report.get("generated_objects_preserved", []):
        record["component_accepted"] = record["module"] in admitted
    self.report["status"] = ("PASS_A0_CORE124_ALL_FOUR_GATES" if len(admitted) == 1 else
                             "FAILED_PARTIAL_" + str(len(admitted)) + "_ADMITTED")
    self.report["canonical_pool_admission"] = False
    self.report["terminal_observed_unix_ns"] = time.time_ns()
    self.save()
    return len(admitted) == 1

