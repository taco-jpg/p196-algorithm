return function check(I,H){
 const checks=[];function need(ok,name){checks.push({name,pass:!!ok});if(!ok)throw Error(name);}
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 need(H.pin(I.inventory_raw).git_blob==="f933fbd93e6b329c4b9f4c5ed448deb9fd0ceba4","exact original607 inventory");
 const inv=JSON.parse(I.inventory_raw),ledger=JSON.parse(I.ledger_raw),oldA=JSON.parse(I.old_activation),A=JSON.parse(I.activation);
 need(inv.files.length===607&&inv.unregistered_count===607,"original607 scope");
 need(ledger.files.length===607&&ledger.file_count===607,"selected607 scope");
 need(ledger.snapshot_commit==="cf4728ea95099162c42d3c51013b7abde02d32b2"&&ledger.snapshot_tree==="250115f118be146769a71da5d498bb70ec951c32","exact original snapshot");
 need(same(ledger.files.map(x=>x.path),inv.files.map(x=>x.path)),"complete ordered path set unchanged");
 need(new Set(inv.files.map(x=>x.git_blob)).size===288,"288 original source bodies");
 const original=new Map(inv.files.map(x=>[x.path,x]));
 for(const r of ledger.files){
  const pin=H.pin(I.sources[r.git_blob]),old=original.get(r.path);
  need(same({path:r.path,git_blob:r.git_blob,mode:r.mode,bytes:r.bytes},old),"literal original path/mode/blob/bytes "+r.path);
  need(pin.git_blob===r.git_blob&&pin.sha256===r.sha256&&pin.bytes===r.bytes,"whole source identity "+r.path);
  need(same(I.imports(I.sources[r.git_blob]),r.imports),"whole lexical imports "+r.path);
  need(r.mode==="100644"&&!r.path.startsWith("lean/"),"inert non-active path "+r.path);
 }
 need(ledger.classification==="frozen-original-input-custody-only"&&ledger.proof_acceptance_credit===0&&ledger.provider_adoptions===0&&ledger.native_actions===0,"no acceptance or execution promotion");
 const anchor="    return archived\n\n\ndef partition(";
 need(I.original_loader.split(anchor).length===2,"unique loader insertion");
 const exact=I.original_loader.replace(anchor,"    import catalog_frozen_lean\n    catalog_frozen_lean.load(root, paths, archived)\n    return archived\n\n\ndef partition(");
 need(I.loader===exact,"only83-byte original loader insertion");
 need(I.loader.slice(I.loader.indexOf("def partition("))===I.original_loader.slice(I.original_loader.indexOf("def partition(")),"partition and import checks literal");
 const expectedMaintenance=["docs/audit/frozen_lean_inputs.json","docs/audit/frozen_lean_inputs.original_inventory.json","tools/catalog_archived_lean.py","tools/catalog_frozen_lean.py","tools/test_catalog_frozen_lean.py"];
 need(same(Object.keys(A.reviewed_maintenance_files).sort(),expectedMaintenance),"exact five maintenance paths");
 const oldFileNames=Object.keys(oldA.reviewed_files).sort();
 need(same(Object.keys(A.reviewed_files).sort(),oldFileNames)&&oldFileNames.length===62,"same62 execution paths");
 for(const path of oldFileNames)if(!path.endsWith("/guard.py"))need(same(A.reviewed_files[path],oldA.reviewed_files[path]),"unchanged execution input "+path);
 need(same(A.unchanged_policy_files,oldA.unchanged_policy_files),"all10 policy files unchanged");
 need(same(A.reviewed_generated_outputs,oldA.reviewed_generated_outputs)&&Object.keys(A.reviewed_generated_outputs).length===0,"no generated output hand edits");
 need(same(A.unknown_prior_runs_untouched,["6697","30107","8810"]),"unknown original runs untouched");
 need(A.base_commit===ledger.snapshot_commit&&A.event_before===ledger.snapshot_commit&&same(A.parents,[ledger.snapshot_commit]),"exact parent/base/event.before");
 need(A.mode==="maintenance_only"&&A.independent_control_review.status==="PENDING","unactivated review-only candidate");
 need(I.commit.sha===I.candidate&&I.commit.tree.sha===I.tree&&same(I.commit.parents.map(x=>x.sha),A.parents),"actual candidate/tree/soleparent");
 const trailer=[...I.commit.message.matchAll(/^Terminal-CI-Manifest: ([0-9a-f]{40})$/gm)].map(x=>x[1]);
 need(same(trailer,[H.pin(I.activation).git_blob]),"one exact acyclic trailer");
 const paths=I.compare.files.map(x=>x.filename).sort();
 need(same(paths,A.delta.map(x=>x.path).sort())&&paths.length===6,"actual whole six-path delta");
 for(const file of I.compare.files){
  const d=A.delta.find(x=>x.path===file.filename);
  need(d.new.git_blob===file.sha&&d.new.mode==="100644","actual selected delta identity "+file.filename);
  need((d.old===null)===(file.status==="added"),"actual added/modified status "+file.filename);
 }
 need(!paths.some(x=>x.endsWith(".lean")),"no original source mutation");
 need(paths.every(x=>expectedMaintenance.includes(x)||x.endsWith("/terminal-three-ci/guard.py")),"no unrelated change");
 need(I.guard.includes('len(delta) <= 512')&&I.guard.includes('35 <= len(files) <= 256'),"original guard bounds retained");
 need(I.guard.includes('read_exact_tree_file(root, path, pin)')&&I.guard.includes('set(maintenance_files) == MAINTENANCE_INPUT_PATHS'),"whole reviewed maintenance identities required");
 const derived="Lean registry mismatch: unregistered=["+inv.files.map(x=>"'"+x.path+"'").join(", ")+"], missing=[]";
 need(derived.endsWith(I.actual_tail.trimEnd()),"entire original16384-byte suffix matches");
 const visible=[...I.actual_tail.matchAll(/'((?:research|historical|source|lean)\/[^'\n]+\.lean)'/g)].map(x=>x[1]);
 need(visible.length===129&&visible.every(p=>original.has(p)),"all129 visible actual paths match");
 need(I.tests.includes("def test_positive_keeps_rejected_and_source_only_as_custody")&&I.tests.includes("def test_actual_byte_change_rejected")&&I.tests.includes("def test_git_tree_identity_and_coverage_rejected")&&I.tests.includes("def test_snapshot_and_scope_mutations_rejected"),"positive and targeted negative Python tests supplied");
 return{schema:1,status:"PASS_SOURCE_AND_METADATA_CHECKS_PYTHON_TESTS_PENDING",candidate:I.candidate,tree:I.tree,activation:H.pin(I.activation),checks,passed:checks.length,failed:0,python_tests:"NOT_RUN: host offline; mandatory tooling-tests stage must execute and pass before native",native_actions:0,ref_actions:0,source_paths:607,unique_source_blobs:288,scope:"Exact source/text/metadata checks only. Original full catalog log remains unacquired; original whole-tree derivation was completed before reset and is retained by inventory f933. No original proof or provider-object replay."};
};