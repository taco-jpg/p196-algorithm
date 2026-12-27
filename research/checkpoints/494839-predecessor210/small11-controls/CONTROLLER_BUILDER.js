function buildNative11Controller(base, projection, constants, apiPin, api, fragments, hash) {
    const operations = []; let current = base;
    function stable(value) {
        if (Array.isArray(value)) return "[" + value.map(stable).join(",") + "]";
        if (value && typeof value === "object") return "{" + Object.keys(value).sort().map(k => JSON.stringify(k) + ":" + stable(value[k])).join(",") + "}";
        return JSON.stringify(value);
    }
    function edit(label, before, after, all = false) {
        const count = current.split(before).length - 1;
        if (all ? count < 1 : count !== 1) throw Error(label + " occurrence count " + count);
        current = all ? current.split(before).join(after) : current.replace(before, after);
        operations.push({label, before, after, count, replace_all: all});
    }
    function functionBlock(text, name) {
        const start = text.indexOf("def " + name + "(");
        if (start < 0) throw Error("missing function " + name);
        const match = /\n(?:def |class |if __name__)/g; match.lastIndex = start + 1;
        const next = match.exec(text);
        return text.slice(start, next ? next.index + 1 : text.length);
    }
    function pythonJSON(name, value) {
        const raw = JSON.stringify(value, null, 2);
        if (raw.includes("'''")) throw Error("unsafe Python JSON delimiter");
        return name + " = json.loads(r'''" + raw + "''')\n";
    }
    edit("lower protocol family", "live118-obstruction-two", "fresh18-eleven", true);
    edit("workflow filename family", "live118_obstruction_two", "fresh18_eleven", true);
    edit("upper protocol family", "LIVE118_OBSTRUCTION_TWO", "FRESH18_ELEVEN", true);
    edit("description", '"""Verify two local obstruction sources using twenty-five immutable original imports."""',
         '"""Verify eleven Fresh18 sources using thirty-one immutable original imports."""');
    const oldSubjects = current.slice(current.indexOf("SUBJECTS = ("), current.indexOf("PREVIOUS_SOURCE_PINS"));
    const newSubjects = "SUBJECTS = (\n" + projection.subjects.map(s =>
        "    (" + JSON.stringify(s.module) + ", " + JSON.stringify(s.source.git_blob) + "),").join("\n") + "\n)\n";
    edit("eleven exact first-invocation source pins", oldSubjects, newSubjects);
    edit("exact eleven-source scope", functionBlock(current, "validate_scope"), fragments.validate_scope.trimEnd() + "\n\n");
    edit("Late historical Forward row remains unchanged",
         'old["original_objects"] == [r for r in manifest["original_objects"] if r["module"] != LATE_MODULE]',
         'old["original_objects"] == [HISTORICAL_FORWARD_ROW]');
    edit("main original restoration routing and exact eleven-source invocation",
         current.slice(current.indexOf("def main(")), fragments.main);
    const declared = {
        RECENT_ORIGINALS_API: apiPin,
        RECENT_METADATA_BINDINGS: api.metadata_bindings,
        SELECTED_RECENT_MODULES: api.selected_modules,
        FORWARD_PROVENANCE_BINDING: constants.forward_provenance_binding,
        FORWARD_PROVENANCE_REVIEW: constants.forward_provenance_review,
        HISTORICAL_FORWARD_ROW: constants.historical_forward_row,
        EXPECTED_ORIGINAL_ROWS: constants.expected_original_rows,
        LEGACY_QUALIFIED_ROWS: constants.legacy_qualified_rows,
        RECENT_BATCH_CONTRACT: constants.recent_batch_contract
    };
    for (const [key, batch] of Object.entries(api.batches)) {
        const contract = declared.RECENT_BATCH_CONTRACT[key];
        if (!contract || JSON.stringify(batch.modules) !== JSON.stringify(contract.modules) ||
            stable(batch.original_run) !== stable(contract.original_run))
            throw Error("exact original API batch alignment " + key);
    }
    const globals = Object.entries(declared).map(([name,value]) => pythonJSON(name,value)).join("\n") + "\n";
    edit("complete exact recent-original metadata constants", "def require(condition, message):",
         globals + "def require(condition, message):");
    edit("metadata authenticator before native main", "def main():",
         fragments.authenticate_recent_originals.trimEnd() + "\n\n\ndef main():");
    let inverse = current;
    for (const op of operations.slice().reverse()) {
        if (inverse.split(op.after).length - 1 !== op.count) throw Error("inverse count " + op.label);
        inverse = op.replace_all ? inverse.split(op.after).join(op.before) : inverse.replace(op.after, op.before);
    }
    if (inverse !== base) throw Error("complete controller inverse");
    const names = [...base.matchAll(/^(?:def |class )([A-Za-z_]\w*)/gm)].map(m => m[1]);
    const blocks = names.map(name => {
        const prefix = base.includes("\nclass " + name) ? "class " : "def ";
        function block(text) {
            const start = text.indexOf(prefix + name);
            const re = /\n(?:def |class |if __name__)/g; re.lastIndex = start + 1;
            const next = re.exec(text); return text.slice(start, next ? next.index + 1 : text.length);
        }
        const before = block(base), after = block(current);
        return {name, before: hash.pin(before), after: hash.pin(after), byte_exact: before === after,
                before_text: before, after_text: after};
    });
    return {raw: current, pin: hash.pin(current), operations, blocks, inverse_pass: true,
            added_functions: ["authenticate_recent_originals"],
            exact_source_modules: projection.subjects.map(s=>s.module),
            source_invocations: 0, fixture_invocations: 0, original_payload_actions: 0};
}
