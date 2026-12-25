function verifyBoundaryEvidenceReference(before, after, patch) {
  const checks = [];
  function check(name, value) { checks.push({name, pass: !!value}); if (!value) throw new Error(name); }
  check("exact_one_site_forward", before.slice(0, patch.offset) + patch.after + before.slice(patch.offset + patch.before.length) === after);
  check("exact_one_site_inverse", after.slice(0, patch.offset) + patch.before + after.slice(patch.offset + patch.after.length) === before);
  check("baseline_site_exact", before.slice(patch.offset, patch.offset + patch.before.length) === patch.before);
  check("prefix_exact", after.slice(0, patch.offset) === before.slice(0, patch.offset));
  check("suffix_exact", after.slice(patch.offset + patch.after.length) === before.slice(patch.offset + patch.before.length));
  const start = before.indexOf("def restore_additional_module(");
  const end = before.indexOf("\ndef prepare():", start);
  check("site_within_additional_restorer", start >= 0 && patch.offset > start && patch.offset < end);
  check("fixed_module_and_storage_dispatch", patch.after.startsWith('    if module==BOUNDARY and spec["archive"].get("storage_schema")==BOUNDARY_CHUNK_STORAGE_SCHEMA:\n'));
  check("legacy_copy_exact_else_branch", patch.after.endsWith("    else:\n    " + patch.before));
  check("full_archive_descriptor_retained", patch.after.includes('"archive_descriptor":spec["archive"]'));
  check("full_original_intake_descriptor_retained", patch.after.includes('"original_module_intake_descriptor":spec'));
  check("original_artifact_identity_retained", patch.after.includes('"original":BOUNDARY_CHUNK_ORIGINAL'));
  check("fixed_recovery_provenance_retained", patch.after.includes('"recovery_provenance":BOUNDARY_CHUNK_RECOVERY'));
  check("observed_size_and_sha_retained", patch.after.includes('"validated_archive_bytes":len(raw),"validated_archive_sha256":sha(raw)'));
  check("computed_identity_not_blob_claim", patch.after.includes('"computed_original_zip_git_blob_status":"COMPUTED_ONLY"') && patch.after.includes('"original_zip_git_blob":None,"original_zip_git_blob_status":"ABSENT"'));
  check("raw_body_not_serialized", !/:raw\b/.test(patch.after) && !/raw\.(?:decode|hex)|base64/.test(patch.after));
  check("reference_json_suffix", patch.after.includes('Path(spec["archive"]["local_file"]).name+".provenance.json"'));
  check("no_new_assert_or_native_command", !/\bassert\b|subprocess|Popen|lean4checker|lake|urlopen/.test(patch.after));
  function blocks(s) {
    const starts = [...s.matchAll(/^(?:def|class) ([A-Za-z_][A-Za-z_0-9]*)[^\n]*\n/gm)];
    return Object.fromEntries(starts.map((m,i)=>[m[1],s.slice(m.index,i+1<starts.length?starts[i+1].index:s.length)]));
  }
  const b=blocks(before), a=blocks(after);
  check("all_callable_names_retained", JSON.stringify(Object.keys(b))===JSON.stringify(Object.keys(a)));
  const changed=[];
  for (const name of Object.keys(b)) {
    if (b[name]!==a[name]) changed.push(name);
    if (name!=="restore_additional_module") check("unchanged_callable_"+name,b[name]===a[name]);
  }
  check("only_additional_restorer_changed",JSON.stringify(changed)===JSON.stringify(["restore_additional_module"]));
  check("whole_NativeGate_identical",b.NativeGate===a.NativeGate);
  check("snapshot_literal_identical",(before.match(/^SOURCE_PACKET_COMMIT=.*$/m)||[])[0]===(after.match(/^SOURCE_PACKET_COMMIT=.*$/m)||[])[0]);
  return {checks_passed:checks.length,checks_failed:0,checks,callable_count:Object.keys(b).length,unchanged_callables:Object.keys(b).length-1,changed_callables:changed};
}
