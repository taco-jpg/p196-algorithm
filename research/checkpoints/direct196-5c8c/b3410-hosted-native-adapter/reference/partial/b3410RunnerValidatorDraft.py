def bind_identity(raw, pin, label):
    require(isinstance(pin, dict) and type(pin.get("bytes")) is int and pin["bytes"] > 0,
            "Invalid exact byte identity: " + label)
    bind_raw(raw, (pin["bytes"], pin["sha256"]), label)
    require(git_blob_sha1(raw) == pin["git_blob"], "Exact Git blob mismatch: " + label)
    return raw

def core_pin(pin):
    return {key: pin[key] for key in ("bytes", "sha256", "git_blob")}

def validate_closed_manifest(closure, custody):
    require(closure["repository"] == REPOSITORY and closure["provider_count"] == 129,
            "Wrong exact129 transport")
    require(closure["module"] == TARGETS[0]["module"] and len(TARGETS) == 1,
            "Changed target module")
    require(custody["accepted_provider_count"] == 129 and custody["pending_provider_count"] == 0,
            "Selected accepted-provider authority changed")
    require(custody["node_count"] == 130 and custody["standard_runtime_roots"] == ["Lean", "Std"],
            "Changed selected graph or standard roots")
    providers = custody["providers"]
    require(isinstance(providers, dict) and len(providers) == 129 and
            set(providers) == set(SELECTED_PROVIDERS), "Selected129 provider set changed")
    rows = closure["rows"]
    require(isinstance(rows, list) and len(rows) == 129 and
            len({r["module"] for r in rows}) == 129, "Repeated or missing provider row")
    indexed = {r["module"]: r for r in rows}
    require(set(indexed) == set(providers), "Transport broadens or omits accepted providers")
    physical = closure["physical_git_inputs"]
    require(isinstance(physical, list) and len(physical) == 90 and
            len({p["pin"]["git_blob"] for p in physical}) == 90,
            "Physical carrier aliases differ from selected90")
    physical_pins = {p["pin"]["git_blob"]: core_pin(p["pin"]) for p in physical}
    for carrier in physical:
        pin = carrier["pin"]
        require(type(pin["bytes"]) is int and 0 < pin["bytes"] <= 16 * CHUNK and
                re.fullmatch(r"[a-f0-9]{64}", pin["sha256"]) and
                re.fullmatch(r"[a-f0-9]{40}", pin["git_blob"]), "Invalid physical carrier pin")
    def carrier_pin(pin):
        require(physical_pins.get(pin["git_blob"]) == core_pin(pin),
                "Unselected physical Git carrier")
    def transport(route, pin):
        kind = route["kind"]
        if kind == "git_utf8_blob":
            carrier_pin(route["physical"])
            require(core_pin(route["physical"]) == core_pin(pin), "Wrong direct source carrier")
        elif kind == "ordinary_git_file":
            require(route["repository"] == REPOSITORY and
                    route["ref"] == "01d0d35da774b830313f7a4b0f15cb5c2c220a06",
                    "Wrong original M203 custody")
            safe_member(route["path"])
            require(route["path"].startswith("research/checkpoints/direct196-5c8c/m203-original-object-routes/"),
                    "M203 path escaped original exact subtree")
            require(core_pin(route["raw_pin"]) == core_pin(pin), "M203 raw identity changed")
        elif kind == "actions_artifact_member":
            require(route["archive"] == "original334_actions", "Unselected Actions archive")
            safe_member(route["member"])
            require(core_pin(route["raw_pin"]) == core_pin(pin), "Original334 member identity changed")
        elif kind == "accepted_zip_member":
            require(route["archive"] in ("349", "1018"), "Unselected accepted ZIP")
            safe_member(route["member"])
            require(core_pin(route["raw_pin"]) == core_pin(pin), "Accepted ZIP member identity changed")
        elif kind == "historical_encoded_object":
            require(route["codec"] in ("base64-gzip", "concat-base64-gzip",
                                      "json-zlib-base64-file", "json-zlib-base64-payload"),
                    "Unsupported original encoding")
            require(isinstance(route["physical"], list) and 1 <= len(route["physical"]) <= 128,
                    "Invalid historical carrier sequence")
            for part in route["physical"]:
                carrier_pin(part)
            require(core_pin(route["raw_pin"]) == core_pin(pin), "Historical object identity changed")
        else:
            raise VerificationError("Unselected transport kind")
    for module, row in indexed.items():
        accepted = providers[module]
        require(row["selected_record"] == accepted, "Literal selected provider record changed: " + module)
        require(row["imports"] == accepted["imports"], "Provider imports changed: " + module)
        for kind, suffix in (("source", ".lean"), ("object", ".olean")):
            pin = row["raw_" + kind]
            require(core_pin(pin) == core_pin(accepted[kind]) and
                    type(pin["bytes"]) is int and 0 < pin["bytes"] <= LIMITS["output_file_bytes"],
                    "Selected provider identity changed: " + module)
            require(str(module_path(module, suffix)) in row["destination"][kind] and
                    row["destination"][kind].endswith(str(module_path(module, suffix))),
                    "Provider destination does not preserve full module path")
            transport(row[kind + "_transport"], pin)
        require(isinstance(row["original_authority"], dict) and row["original_authority"],
                "Missing retained original authority")
    require(closure["categories"] == {"original334_actions": 84, "historical_physical_carriers": 38,
            "individual_accepted_archives": 2, "m203_ordinary_git_files": 5},
            "Transport category totals changed")
    original = closure["archives"]["original334_actions"]
    require(original["repository"] == REPOSITORY and original["artifact_id"] == 17973092001 and
            original["run_id"] == 52100455722 and original["run_attempt"] == 1 and
            original["job_id"] == 161099927304 and original["bytes"] == 472674181 and
            original["sha256"] == "37e63e87654d43afbbe8aca517ea96f6b974f16fd799321ea52e5460935013dc" and
            original["archive_get_url"] == "https://api.github.com/repos/" + REPOSITORY +
            "/actions/artifacts/17973092001/zip", "Wrong original334 archive")
    for key in ("349", "1018"):
        archive = closure["archives"][key]
        require(archive["archive"]["bytes"] <= 4 * CHUNK and
                1 <= len(archive["parts"]) <= 16, "Accepted ZIP exceeds exact bounds")
        for part in archive["parts"]:
            carrier_pin(part["pin"])
    graph = custody["graph"]
    target = TARGETS[0]["module"]
    require(set(graph) == set(providers) | {target} and
            graph[target] == TARGETS[0]["source_imports"], "Changed target graph")
    order = custody["topological_order"]
    require(len(order) == 130 and len(set(order)) == 130 and set(order) == set(graph),
            "Invalid selected topological order")
    positions = {name: index for index, name in enumerate(order)}
    for module, deps in graph.items():
        require(deps == (TARGETS[0]["source_imports"] if module == target else providers[module]["imports"]),
                "Graph differs from literal import record")
        require(all(dep in ("Lean", "Std") or (dep in positions and positions[dep] < positions[module])
                    for dep in deps), "Graph is cyclic or has an unresolved import")
    visited = set()
    def visit(module):
        if module in ("Lean", "Std") or module in visited:
            return
        require(module in graph, "Missing transitive dependency")
        visited.add(module)
        for dep in graph[module]:
            visit(dep)
    visit(target)
    require(visited == set(graph), "Unused or missing selected provider")
    require(closure["topological_order"] == [m for m in order if m != target],
            "Transport restoration order differs from selected graph")
    require(custody["target"]["source"]["git_blob"] == TARGETS[0]["source_git_sha1"] and
            custody["target"]["audit"]["git_blob"] == TARGETS[0]["audit_git_sha1"],
            "Selected target source or full audit changed")
    return indexed

