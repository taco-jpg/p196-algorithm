function review(I,H,S){
 const checks=[],add=(id,pass,detail)=>checks.push({id,pass:!!pass,...(detail?{detail}:{})});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),sort=x=>[...x].sort();
 const N=JSON.parse(I.inventory),L=JSON.parse(I.ledger),A=JSON.parse(I.selected_activation),B=JSON.parse(I.base_activation),C=JSON.parse(I.candidate_compare_api),K=JSON.parse(I.candidate_commit_api);
 const pins={inventory:"f933fbd93e6b329c4b9f4c5ed448deb9fd0ceba4",ledger:"8ced9b150219a5b4f22ed4559de3838f809791c1",old_archive_loader:"c3d4139143581060b1b7336e3db5d57019080bcf",selected_archive_loader:"0e883e4b6a23ba6a7d9e0e30a3431fd35df57033",new_loader:"dd7d93e99a89e9522ce4066ff4083ef64492d133",tests:"548cc945419cdc64c0a13bf8847bae933821abe4",old_guard:"858b335b0fab9a22c0b0c2c9fa5d898f30ea8d13",selected_guard:"2b44087b2b74cee86505cca80771d16870f10a18",lexer:"e5be91155c1263d12742047dee17bfc1a831b411",base_activation:"6e7e5e1e39d06694d03e7192d7c819c1ff8468a1",selected_activation:"eb44c1a1425e4d14a55b7397a040b85943928fda"};
 for(const[k,v]of Object.entries(pins))add("whole_input."+k,H.pin(I[k]).git_blob===v);
 add("original.arithmetic",N.raw_lean_count===8199&&N.registered_count===7422&&N.existing_archived_count===170&&N.unregistered_count===607&&8199-170-607===7422&&eq(N.missing,[]));
 add("ledger.exact607",L.file_count===607&&L.files.length===607&&new Set(L.files.map(r=>r.path)).size===607&&N.files.length===607);
 const originals=new Map(N.files.map(r=>[r.path,r])),bodies=new Map();
 for(const r of L.files){
  add("identity."+r.path,eq({path:r.path,git_blob:r.git_blob,mode:r.mode,bytes:r.bytes},originals.get(r.path)));
  add("fields."+r.path,eq(sort(Object.keys(r)),sort(["path","git_blob","mode","bytes","sha256","imports"])));
  add("pin."+r.path,/^[0-9a-f]{64}$/.test(r.sha256)&&/^[0-9a-f]{40}$/.test(r.git_blob)&&Number.isInteger(r.bytes)&&r.bytes>=0);
  add("scope."+r.path,r.mode==="100644"&&r.path.endsWith(".lean")&&!r.path.startsWith("lean/")&&/^(research\/checkpoints\/|historical\/|source\/)/.test(r.path)&&!r.path.split("/").includes(".."));
  add("imports."+r.path,Array.isArray(r.imports)&&r.imports.every(m=>typeof m==="string"&&m.length>0&&!/\s/.test(m)));
  const old=bodies.get(r.git_blob);if(old)add("same_blob."+r.path,eq([old.sha256,old.bytes,old.imports],[r.sha256,r.bytes,r.imports]));else bodies.set(r.git_blob,r);
 }
 add("distinct288",bodies.size===288);
 add("snapshot",L.snapshot_commit===I.base_commit&&L.snapshot_tree==="250115f118be146769a71da5d498bb70ec951c32"&&L.scope_inventory_git_blob===pins.inventory);
 add("zero_credit",L.classification==="frozen-original-input-custody-only"&&L.proof_acceptance_credit===0&&L.provider_adoptions===0&&L.native_actions===0&&L.source_status.includes("failure, rejection or source-only status are unchanged")&&L.source_status.includes("no native-status inference"));
 const insertion="    import catalog_frozen_lean\n    catalog_frozen_lean.load(root, paths, archived)\n";
 add("archive83bytes",H.pin(I.selected_archive_loader).bytes-H.pin(I.old_archive_loader).bytes===83);
 add("archive_inverse",I.selected_archive_loader.split(insertion).length===2&&I.selected_archive_loader.replace(insertion,"")===I.old_archive_loader);
 for(const fn of ["partition","check_imports"])add("literal."+fn,I.selected_archive_loader.slice(I.selected_archive_loader.indexOf("def "+fn+"("))===I.old_archive_loader.slice(I.old_archive_loader.indexOf("def "+fn+"(")));

 const required=[
 ["fixed_count","FILE_COUNT = 607"],
 ["fixed_role",'ROLE = "archived-inert-original-input"'],
 ["fixed_inventory",'INVENTORY_BLOB = "'+pins.inventory+'"'],
 ["fixed_ledger",'LEDGER_BLOB = "'+pins.ledger+'"'],
 ["exact_snapshot",'SNAPSHOT = "'+I.base_commit+'"'],
 ["exact_schema","require(set(doc) == {"],
 ["exact_row_fields",'require(set(row) == {"path", "git_blob", "mode", "bytes", "sha256", "imports"}'],
 ["integer_zero","type(doc[k]) is int and doc[k] == 0"],
 ["scope_set","and set(selected) == set(expected)"],
 ["tree_coverage","require(set(original) == set(current) == set(expected)"],
 ["tree_identity","require(original[name] == current[name] == pin"],
 ["worktree_identity",'require(identity(raw) == {k: row[k] for k in ("git_blob", "sha256", "bytes")}'],
 ["imports_literal",'imports = lean_source.imports(raw.decode("utf-8"))'],
 ["imports_equal",'require(type(row["imports"]) is list and row["imports"] == imports'],
 ["regular_nonexecuting","stat.S_ISREG(info.st_mode) and not info.st_mode & 0o111"],
 ["safe_path",'path.as_posix() == name and not path.is_absolute()'],
 ["no_parent_path",'".." not in path.parts'],
 ["no_active_path",'not name.startswith("lean/")'],
 ["pin_both_documents",'identity(ledger_raw)["git_blob"] == LEDGER_BLOB'],
 ["snapshot_tree",'SNAPSHOT + "^{tree}"'],
 ["actual_ancestry",'git(root, "merge-base", "--is-ancestor", SNAPSHOT, "HEAD")'],
 ["both_current_original",'current = tree_rows(root, "HEAD", names)'],
 ["archived_disjoint","require(not set(selected) & set(archived)"],
 ["read_only_git",'["git", "-C", str(root), *args]'],
 ["bounded_git","timeout=90"],
 ["inert_only","result[name] = (ROLE, frozenset(imports))"]
 ];
 for(const[id,s]of required)add("loader."+id,I.new_loader.includes(s));
 add("loader.only_read_only_git_calls",eq([...I.new_loader.matchAll(/git\(root, "([^"]+)"/g)].map(m=>m[1]).sort(),["ls-tree","merge-base","rev-parse"].sort()));
 add("loader.no_execution_or_network",!/\b(?:exec|eval|compile)\(|shell=True|requests\.|urllib\.|write_bytes\(|write_text\(/.test(I.new_loader));
 const testNames=[...I.tests.matchAll(/def (test_\w+)\(/g)].map(m=>m[1]);
 add("tests.fifteen",testNames.length===15);
 for(const word of ["positive_keeps_rejected","production_scope","snapshot_and_scope","extra_or_missing_ledger","duplicate_missing_and_extra","inventory_mutations","declared_source_identity","git_tree_identity","actual_byte_change","worktree_execute_bit","symlink_rejected","missing_inventory_path","unsafe_or_active","missing_loader_ledger","corrupted_loader_documents"])add("tests.case."+word,testNames.some(n=>n.includes(word)));
 add("tests.fixtures_isolated",I.tests.includes("tempfile.TemporaryDirectory()")&&I.tests.includes('with patch.object(frozen, "FILE_COUNT", 2):'));
 add("tests.production_scope_asserted",I.tests.includes('self.assertEqual(frozen.FILE_COUNT, 607)'));
 add("tests.not_claimed_run",I.runtime.python_executed===false&&I.runtime.unit_tests_executed===false);
 const block1='MAINTENANCE_INPUT_PATHS = frozenset({\n    "tools/catalog_archived_lean.py",\n    "tools/catalog_frozen_lean.py",\n    "tools/test_catalog_frozen_lean.py",\n    "docs/audit/frozen_lean_inputs.json",\n    "docs/audit/frozen_lean_inputs.original_inventory.json",\n})\n\n';
 const block2='    maintenance_files = activation.get("reviewed_maintenance_files")\n    require(isinstance(maintenance_files, dict)\n            and set(maintenance_files) == MAINTENANCE_INPUT_PATHS,\n            "Exact reviewed frozen-input maintenance file set differs")\n    for path, pin in sorted(maintenance_files.items()):\n        require(pin["mode"] == "100644", "Maintenance input mode differs")\n        read_exact_tree_file(root, path, pin)\n';
 const back=I.selected_guard.replace(block1,"").replace(block2,"")
 .replace('require(path in files or path in allowed_generated or path in maintenance_files,\n                "Unreviewed changed path")','require(path in files or path in allowed_generated, "Unreviewed changed path")')
 .replace('               "reviewed_file_count": len(files),\n               "reviewed_maintenance_file_count": len(maintenance_files),\n               "delta_count": len(delta),','               "reviewed_file_count": len(files), "delta_count": len(delta),');
 add("guard.exact_inverse",back===I.old_guard);
 add("guard.exact827bytes",H.pin(I.selected_guard).bytes-H.pin(I.old_guard).bytes===827);
 for(const s of ['35 <= len(files) <= 256','len(delta) <= 512','os.environ.get("GITHUB_RUN_ATTEMPT") == "1"','event["before"] == activation["event_before"]','and not event.get("deleted") and not event.get("forced")','Native activation requires the genuine independent control review','Entire candidate delta differs','Unreviewed changed path','Archive Lean bytes must have .lean.txt suffix'])add("guard.preserved."+s,I.old_guard.includes(s)&&I.selected_guard.includes(s));

 const mapPaths={
 "docs/audit/frozen_lean_inputs.json":"ledger",
 "docs/audit/frozen_lean_inputs.original_inventory.json":"inventory",
 "tools/catalog_frozen_lean.py":"new_loader",
 "tools/catalog_archived_lean.py":"selected_archive_loader",
 "tools/test_catalog_frozen_lean.py":"tests",
 "research/checkpoints/direct196-5c8c/terminal-three-ci/guard.py":"selected_guard"};
 const guardPath="research/checkpoints/direct196-5c8c/terminal-three-ci/guard.py";
 add("manifest.five_exact_maintenance_paths",eq(sort(Object.keys(A.reviewed_maintenance_files)),sort(Object.keys(mapPaths).filter(p=>p!==guardPath))));
 for(const[path,key]of Object.entries(mapPaths)){
   const p=path===guardPath?A.reviewed_files[path]:A.reviewed_maintenance_files[path],got=H.pin(I[key]);
   add("manifest.pin."+path,p.mode==="100644"&&["git_blob","sha256","bytes"].every(k=>p[k]===got[k]));
   const r=I.candidate_tree_rows.find(r=>r.path===path);
   add("actual_tree."+path,r&&r.mode===p.mode&&r.git_blob===p.git_blob&&r.bytes===p.bytes);
   let tree=I.candidate_tree;
   for(const [i,segment]of path.split("/").entries()){
     const body=JSON.parse(I.candidate_tree_bodies[tree]),entry=body.tree.find(e=>e.path===segment);
     add("tree_walk."+path+"."+i,body.sha===tree&&!body.truncated&&!!entry);
     if(i===path.split("/").length-1)add("tree_leaf."+path,entry.type==="blob"&&entry.mode===p.mode&&entry.sha===p.git_blob&&entry.size===p.bytes);
     else {add("tree_directory."+path+"."+i,entry.type==="tree"&&entry.mode==="040000");tree=entry.sha;}
   }
 }
 add("commit.exact",K.sha===I.candidate_commit&&K.tree.sha===I.candidate_tree&&eq(K.parents.map(p=>p.sha),[I.base_commit]));
 add("commit.manifest",K.message.includes("Terminal-CI-Manifest: "+pins.selected_activation));
 add("manifest.parent_event",A.base_commit===I.base_commit&&A.event_before===I.base_commit&&eq(A.parents,[I.base_commit]));
 add("compare.exact_six",C.base_commit.sha===I.base_commit&&C.merge_base_commit.sha===I.base_commit&&C.ahead_by===1&&C.behind_by===0&&C.total_commits===1&&eq(sort(C.files.map(r=>r.filename)),sort(Object.keys(mapPaths))));
 add("delta.exact_six",A.delta.length===6&&eq(sort(A.delta.map(r=>r.path)),sort(Object.keys(mapPaths))));
 for(const r of A.delta){
   const f=C.files.find(f=>f.filename===r.path),pin=H.pin(I[mapPaths[r.path]]);
   add("delta.actual."+r.path,f&&f.sha===pin.git_blob&&r.new.git_blob===pin.git_blob&&r.new.mode==="100644"&&f.status===(r.old?"modified":"added"));
 }
 add("delta.originals_preserved",A.delta.every(r=>!originals.has(r.path)&&!r.path.endsWith(".lean")&&!/registry|ACCEPTANCE|RESULT|SOURCE_PLAN|manifest\.json/.test(r.path)));
 add("execution62.set",Object.keys(A.reviewed_files).length===62&&eq(sort(Object.keys(A.reviewed_files)),sort(Object.keys(B.reviewed_files))));
 for(const[path,row]of Object.entries(B.reviewed_files))if(path!==guardPath)add("execution.literal."+path,eq(A.reviewed_files[path],row));
 add("policy.ten_literal",Object.keys(A.unchanged_policy_files).length===10&&eq(A.unchanged_policy_files,B.unchanged_policy_files));
 add("generated_scope.literal",eq(A.reviewed_generated_outputs,B.reviewed_generated_outputs));
 for(const k of ["schema","repository","ref","packet","workflow","unknown_prior_runs_untouched","preserved_original_attempt"])add("activation.literal."+k,eq(A[k],B[k]));
 add("review_gated",A.mode==="maintenance_only"&&A.independent_control_review.status==="PENDING"&&A.independent_control_review.map===null);
 const failure=JSON.parse(I.original_run_result),failed=failure.commands.find(x=>x.label==="catalog-write-initial");
 add("failure.original_actual",failure.commit===I.base_commit&&failure.run_id==="52747289648"&&failure.native_actions===0&&failed.status==="FAILED"&&failed.returncode===1);
 add("failure.preserved",A.preserved_prior_attempts.some(r=>r.run_id===52747289648&&r.commit===I.base_commit&&r.native_actions===0&&r.native_status==="SKIPPED"));
 add("catalog.inert_presentation",I.catalog.includes("row['evidence_status'] = (archived[row['path']][0] if row['path'] in archived else")&&I.selected_archive_loader.includes('def partition(')&&I.selected_archive_loader.includes('def check_imports('));
 const ref=JSON.parse(S.authorInputs);
 add("provenance.exact_inputs",H.pin(S.authorInputs).git_blob==="a815bf697cb5fd8d1c325e0b50b0b464b0258298");
 add("provenance.exact_map",H.pin(S.authorMap).git_blob==="2fb4f9f8896f72f3838e04c12c10a795e2c6a03c");
 add("provenance.exact_lexer",H.pin(S.authorLexer).git_blob==="bb6febb8f81ea43f256b0a7e317ee3671e53a5ef");
 add("provenance.288",ref.source_snapshot===I.base_commit&&ref.source_blobs.length===288&&new Set(ref.source_blobs.map(r=>r.git_blob)).size===288);
 const refs=new Map(ref.source_blobs.map(r=>[r.git_blob,r]));
 for(const[blob,row]of bodies)add("provenance.identity."+blob,eq(refs.get(blob),{git_blob:blob,bytes:row.bytes,sha256:row.sha256}));
 add("no_native_or_ref",I.runtime.native_actions===0&&I.runtime.ref_actions===0);
 return {schema:"p196-frozen607-independent-review-result-v1",status:checks.every(c=>c.pass)?"PASS_STATIC_SCOPE_RUNTIME_PENDING":"FINDINGS",passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length,checks,runtime:{python_unit_tests:"NOT_RUN_OFFLINE_REQUIRED_IN_MANDATORY_TOOLING_TESTS",native_actions:0,ref_actions:0,accepted_proofs_replayed:0},source_census:"Original288 acquisition and lexer derivation are author-owned retained provenance, not repeated as an independent source census."};
}
return review;
