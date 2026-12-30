    def execute(self):
        commit = os.environ["GITHUB_SHA"]
        source_root = self.work / "source"
        objects = self.work / "objects"
        source_root.mkdir()
        objects.mkdir()
        for spec in TARGETS:
            for kind in ("source", "imported_axiom", "audit"):
                relative = safe_member(spec[kind + "_path"])
                destination = source_root / relative
                raw = self.fetch_source(commit, PACKET + "/source/" + str(relative) + ".txt",
                                        destination, tuple(spec[kind + "_pin"]))
                require(git_blob_sha1(raw) == spec[kind + "_git_sha1"], "Source Git pin changed")
                text = raw.decode("utf-8", errors="strict")
                require([line for line in text.splitlines() if line.lstrip().startswith("#")] ==
                        spec[kind + "_commands"], "Changed exact query-command inventory")
                require(re.findall(r"(?m)^import\s+([A-Za-z0-9_.]+)\s*$", text) ==
                        spec[kind + "_imports"], "Changed source or literal-audit imports")
                if kind == "audit":
                    require(len(re.findall(r"(?m)^(?:theorem|example)\s+(?:literal_[A-Za-z0-9_]+)?", text)) ==
                            spec["literal_declarations"], "Changed full literal declaration count")
                os.chmod(destination, 0o444)
                exact_write(self.evidence / "source" / relative, raw)
                self.source_paths.append(destination)
        pins_path = self.work / "STANDARD_LIBRARY_PINS.json"
        pins_raw = self.fetch_source(commit, PACKET + "/STANDARD_LIBRARY_PINS.json",
                                    pins_path, STANDARD_PINS)
        exact_write(self.evidence / "source/STANDARD_LIBRARY_PINS.json", pins_raw)
        self.restore_providers(objects)
        toolchain, checker_root = self.work / "toolchain", self.work / "checker"
        toolchain.mkdir()
        checker_root.mkdir()
        lean_archive = self.work / "lean-4.19.0-linux.tar.zst"
        self.download("https://github.com/leanprover/lean4/releases/download/v4.19.0/lean-4.19.0-linux.tar.zst",
                      lean_archive, 700 * CHUNK)
        env = self.native_environment(toolchain, objects)
        self.stage("setup01_unpack_lean", "tooling", "unpack",
                   ["/usr/bin/tar", "--zstd", "-xf", str(lean_archive),
                    "--strip-components=1", "-C", str(toolchain)],
                   self.work, env)
        lean = toolchain / "bin/lean"
        require(fingerprint(lean)["sha256"] == LEAN_SHA, "Pinned Lean executable mismatch")
        for library, size, sha in [
            ("libleanshared.so", 153918616, "2ab605c74c78f9ba4431a7b5305a4b28a9071d8a826f223eb14fe5530f78e14d"),
            ("libleanshared_1.so", 6120, "44bc5837306f8e24a5db0db56d56ca3114415bd65e3b107426d3c93e21d20098"),
            ("libInit_shared.so", 6120, "44bc5837306f8e24a5db0db56d56ca3114415bd65e3b107426d3c93e21d20098")]:
            bind_file(toolchain / "lib/lean" / library, (size, sha))
        checker_archive = self.work / "lean4checker.tar.gz"
        self.download("https://codeload.github.com/leanprover/lean4checker/tar.gz/" + CHECKER_REF,
                      checker_archive, 64 * CHUNK)
        with tarfile.open(checker_archive, "r:gz") as tar:
            for member in tar:
                parts = safe_member(member.name).parts
                require(parts and parts[0] == "lean4checker-" + CHECKER_REF,
                        "Checker source archive prefix differs from pinned commit")
                require(not member.issym() and not member.islnk() and
                        (member.isdir() or member.isfile()), "Unexpected checker source member")
                if len(parts) == 1:
                    continue
                dst = checker_root.joinpath(*parts[1:])
                if member.isdir():
                    dst.mkdir(parents=True, exist_ok=True)
                else:
                    inp = tar.extractfile(member)
                    require(inp is not None, "Missing checker source bytes")
                    with inp:
                        exact_write(dst, inp.read(), member.mode & 0o777)
        require((checker_root / "lean-toolchain").read_text().strip() ==
                "leanprover/lean4:v4.19.0", "Checker toolchain mismatch")
        self.stage("setup02_build_official_checker", "tooling", "build_checker",
                   [str(toolchain / "bin/lake"), "build", "Lean4Checker", "lean4checker"],
                   checker_root, env)
        checker = checker_root / ".lake/build/bin/lean4checker"
        require(checker.is_file(), "Official checker did not build")
        standard_pins = unique_json(pins_raw)["files"]
        require(len(standard_pins) == 1471, "Wrong standard-library inventory size")
        observed_runtime = []
        for row in standard_pins:
            safe_member(row["path"])
            path = toolchain / row["path"]
            got = bind_file(path, (row["bytes"], row["sha256"]))
            require(got["permissions"] == row["permissions"], "Standard input permissions changed")
            observed_runtime.append({"path": str(path), **got})
        require(len({row["path"] for row in observed_runtime}) == 1471,
                "Duplicate standard input")
        for path in (lean, checker, toolchain / "lib/lean/libleanshared.so",
                     toolchain / "lib/lean/libleanshared_1.so", toolchain / "lib/lean/libInit_shared.so"):
            observed_runtime.append({"path": str(path), **fingerprint(path)})
        atomic_json(self.evidence / "RUNTIME_BINDINGS.json", {
            "toolchain": "leanprover/lean4:v4.19.0", "checker_source_commit": CHECKER_REF,
            "checker_build_status": "PASS_OFFICIAL_SOURCE_BUILD",
            "historical_checker_binary_equality_required": False,
            "records": observed_runtime})
        self.report["runtime_inputs"] = len(observed_runtime)
        self.report["checker_object"] = fingerprint(checker)
        self.runtime_records = observed_runtime
        common = [str(lean), "-j1", "-s65536", "-DElab.async=false"]
        strict = [*common, "-DwarningAsError=true", "-DautoImplicit=false"]
        native_paths = [lean, checker, toolchain / "lib/lean/libleanshared.so",
                        toolchain / "lib/lean/libleanshared_1.so",
                        toolchain / "lib/lean/libInit_shared.so"]
        verified_paths = []
        for index, spec in enumerate(TARGETS):
            module = spec["module"]
            component = self.report["modules"][index]
            component["status"] = "RUNNING"
            component["stage_offset"] = len(self.report["stages"])
            target = objects / module_path(module, ".olean")
            target.parent.mkdir(parents=True, exist_ok=True)
            base = f"{index + 1:02d}_" + module
            protected = [*self.source_paths, *self.provider_paths, *native_paths, *verified_paths]
            self.save()
            try:
                self.stage(base + "_compile", "leaf", "compile",
                           [*strict, "-o", str(target), spec["source_path"]] ,
                           source_root, env, spec["source_queries"], protected)
                require(target.is_file() and not target.is_symlink(),
                        "New target compilation produced no regular object")
                pin = fingerprint(target)
                component["compiled_object"] = pin
                self.stage(base + "_default_same_object_replay", "leaf", "default_replay",
                           [str(checker), module], source_root, env,
                           protected=[*protected, target])
                require(fingerprint(target) == pin, "New object changed after default replay")
                self.stage(base + "_imported_axiom_audit", "leaf", "imported_axiom_audit",
                           [*strict, spec["imported_axiom_path"]], source_root, env,
                           spec["imported_axiom_queries"], [*protected, target])
                require(fingerprint(target) == pin, "New object changed after imported axiom audit")
                self.stage(base + "_full_literal_audit", "leaf", "full_literal_audit",
                           [*strict, spec["audit_path"]], source_root, env,
                           spec["audit_queries"], [*protected, target])
                require(fingerprint(target) == pin, "New object changed after full literal audit")
                component["status"] = "FOURPASS_PENDING_FINAL_INPUT_BINDINGS"
                component["source_query_outputs"] = len(spec["source_queries"])
                component["audit_query_outputs"] = len(spec["audit_queries"])
                component["imported_axiom_query_outputs"] = len(spec["imported_axiom_queries"])
                self.report["component_verified_prefix"].append(module)
                verified_paths.append(target)
                exact_write(self.evidence / "objects" / module_path(module, ".olean"),
                            target.read_bytes(), pin["permissions"])
                self.save()
            except BaseException as error:
                component["status"] = "FAILED_PARTIAL_COMPONENT_NOT_ACCEPTED"
                component["failure_type"], component["failure"] = type(error).__name__, str(error)
                self.save()
                raise
        self.report["status"] = "CORE_VERIFIED_PENDING_FINAL_BINDINGS"
        self.save()

