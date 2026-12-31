/* Deterministic source-only builder for the exact final reviewed maintenance set.
 * No execution, Git/ref mutation, or author-selected manifest acceptance.
 * All resulting bytes still require the complete final controller peer.
 */
function buildGuard(original, extraPaths) {
 const base=[
  "tools/catalog_archived_lean.py","tools/catalog_frozen_lean.py","tools/test_catalog_frozen_lean.py",
  "docs/audit/frozen_lean_inputs.json","docs/audit/frozen_lean_inputs.original_inventory.json","docs/REFERENCE_DISPOSITIONS.json"
 ];
 const required=["tools/audit_checkpoints.py","tools/audit_root797_public_exports.py","tools/test_audit_root797_public_exports.py","tools/audit_external_runtime_manifest.py","tools/test_audit_external_runtime_manifest.py","tools/audit_retained_nonjson_text.py","tools/test_audit_retained_nonjson_text.py"];
 if(!Array.isArray(extraPaths)||new Set(extraPaths).size!==extraPaths.length||!required.every(p=>extraPaths.includes(p))||extraPaths.some(p=>!/^tools\/(?:audit_|test_audit_)[A-Za-z0-9_]+\.py$/.test(p)))throw new Error("exact typed repair paths required");
 const oldSet='MAINTENANCE_INPUT_PATHS = frozenset({\n    "tools/catalog_archived_lean.py",\n    "tools/catalog_frozen_lean.py",\n    "tools/test_catalog_frozen_lean.py",\n    "docs/audit/frozen_lean_inputs.json",\n    "docs/audit/frozen_lean_inputs.original_inventory.json",\n    "docs/REFERENCE_DISPOSITIONS.json",\n})';
 const names=[...base,...extraPaths].sort();
 const newSet="MAINTENANCE_INPUT_PATHS = frozenset({\n"+names.map(p=>"    "+JSON.stringify(p)+",\n").join("")+"})";
 const originalPin={mode:"100644",bytes:227720,sha256:"eb3023bc2acac9068054f016b0cd9963dcaf86c942e017a0b10d053ba6ec031e",git_blob:"0a63d61147b036cd45114cb4a88f05101e750d63"};
 const block=`    repaired_policy_path = "tools/audit_checkpoints.py"
    expected_original_policy = ${JSON.stringify(originalPin)}
    policy_changes = activation.get("reviewed_policy_changes")
    require(isinstance(policy_changes, dict)
            and set(policy_changes) == {repaired_policy_path},
            "Exact one reviewed policy replacement is required")
    require(repaired_policy_path not in activation["unchanged_policy_files"],
            "Edited checkpoint auditor cannot remain an unchanged policy")
    replacement = policy_changes[repaired_policy_path]
    require(isinstance(replacement, dict)
            and set(replacement) == {"original", "selected"}
            and replacement["original"] == expected_original_policy,
            "Original checkpoint auditor identity differs")
    require(tree_rows(root, activation["base_commit"], [repaired_policy_path]).get(repaired_policy_path)
            == {"mode": expected_original_policy["mode"],
                "git_blob": expected_original_policy["git_blob"]},
            "Original auditor is not from the exact current base")
    original_auditor = git(root, "cat-file", "blob", expected_original_policy["git_blob"])
    require(identity(original_auditor) == {key: expected_original_policy[key]
                                          for key in ("bytes", "sha256", "git_blob")},
            "Original checkpoint auditor whole bytes differ")
    require(isinstance(maintenance_files, dict)
            and maintenance_files.get(repaired_policy_path) == replacement["selected"],
            "Selected policy replacement is not the exact reviewed maintenance input")
`;
 const paths=["AGENTS.md","tools/verify.py","tools/lean_source.py","tools/check_documentation_language.py","tools/prepare_git_evidence_refs.py","tools/research_catalog.py","tools/audit_preservation.py","tools/check_references.py",".github/workflows/verify.yml"].sort();
 const exactPolicy=`    require(set(activation["unchanged_policy_files"]) == set(${JSON.stringify(paths)}),
            "The nine unchanged original policy paths must remain exact")
`;
 const transforms=[
 [oldSet,newSet],
 ['    for path, pin in sorted(activation["unchanged_policy_files"].items()):\n',exactPolicy+'    for path, pin in sorted(activation["unchanged_policy_files"].items()):\n'],
 ['    maintenance_files = activation.get("reviewed_maintenance_files")\n','    maintenance_files = activation.get("reviewed_maintenance_files")\n'+block],
 ['               "reviewed_maintenance_file_count": len(maintenance_files),\n','               "reviewed_maintenance_file_count": len(maintenance_files),\n               "reviewed_policy_change_count": len(policy_changes),\n']
 ];
 let selected=original;for(const[a,b]of transforms){if(selected.split(a).length!==2)throw new Error("unique exact guard anchor");selected=selected.replace(a,b);}
 let inverse=selected;for(const[a,b]of [...transforms].reverse()){if(inverse.split(b).length!==2)throw new Error("unique exact guard inverse");inverse=inverse.replace(b,a);}
 if(inverse!==original)throw new Error("whole guard inverse");
 return {source:selected,transforms,maintenance_paths:names,original_policy:originalPin,unchanged_policy_paths:paths};
}
return buildGuard;
