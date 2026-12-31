"use strict";
return function run(I,H){
 const checks=[];const ck=(name,ok,detail=null)=>checks.push({name,passed:!!ok,detail});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const samePin=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
 const files=I.files,M=JSON.parse(I.manifest),D=JSON.parse(files["EXACT_CONTROL_DELTA.json"]);
 const old=files["references/donor_runner.py"],src=files["HOSTED_RUNNER.py"];
 for(const row of M.files)ck("file:"+row.name,samePin(H.pin(files[row.name]),row.pin));
 ck("all23filepaths",M.files.length===23&&new Set(M.files.map(x=>x.name)).size===23&&Object.keys(files).length===23);
 ck("source-only-status",M.status==="UNACTIVATED_SOURCE_ONLY_PYTHON_TESTS_REQUIRED"&&M.activation===false&&M.native_actions===0);
 let rebuilt=old;
 for(const [i,e] of D.edits.entries()){ck("delta-forward-count:"+i,rebuilt.split(e.before).length-1===e.count);rebuilt=rebuilt.split(e.before).join(e.after);}
 ck("whole-forward",rebuilt===src);
 let inv=src;for(const [i,e] of [...D.edits].reverse().entries()){ck("delta-inverse-count:"+i,inv.split(e.after).length-1===e.count);inv=inv.split(e.after).join(e.before);}
 ck("whole-inverse",inv===old);
 ck("donor-pin",samePin(H.pin(old),D.donor.runner));
 ck("selected-pin",samePin(H.pin(src),D.selected_runner));
 const P=JSON.parse(files["SELECTED124_DEPENDENCY_PLAN.json"]),C=JSON.parse(files["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]);
 const originalP=JSON.parse(I.original_core_plan),T=JSON.parse(I.original_routes),A=JSON.parse(I.source_intake);
 ck("original-plan-literal",files["SELECTED124_DEPENDENCY_PLAN.json"]===I.original_core_plan);
 ck("counts",P.provider_count===124&&P.node_count===125&&P.project_import_edges===193&&P.target_count===1&&Object.keys(P.pending_providers).length===0);
 const originals=new Map(T.rows.map(x=>[x.module,x]));const rows=new Map(C.rows.map(x=>[x.module,x]));
 ck("closed124",C.provider_count===124&&rows.size===124&&C.rows.length===124);
 for(const [module,p] of Object.entries(P.providers)){
  const row=rows.get(module),o=originals.get(module);
  ck(module+":whole-original-route",eq(row,o));
  ck(module+":whole-original-provider",eq(row.selected_record,p));
  ck(module+":pair-and-imports",samePin(row.raw_source,p.source)&&samePin(row.raw_object,p.object)&&eq(row.imports,p.imports));
  ck(module+":source-path",row.destination.source.endsWith(module.replaceAll(".","/")+".lean"));
  ck(module+":object-path",row.destination.object.endsWith(module.replaceAll(".","/")+".olean"));
  ck(module+":original-receipt",!!row.observed_member_receipt&&!!row.original_authority&&row.current_receiver_bytes_verified===false);
 }
 ck("source-total",C.rows.reduce((s,r)=>s+r.raw_source.bytes,0)===1481532);
 ck("object-total",C.rows.reduce((s,r)=>s+r.raw_object.bytes,0)===97609120);
 ck("no-M203",eq(C.categories,{original334_actions:84,historical_physical_carriers:38,individual_accepted_archives:2,m203_ordinary_git_files:0}));
 ck("no-pending-or-extra",eq([...rows.keys()].sort(),Object.keys(P.providers).sort()));
 ck("all-physical-inputs-literal",eq(C.physical_git_inputs,T.physical_git_inputs)&&C.physical_git_inputs.length===90);
 const tree=JSON.parse(files["references/donor_carrier_tree.json"]);
 ck("complete-carrier-tree",tree.truncated===false&&tree.tree.length===91);
 for(const item of C.physical_git_inputs){
  const entry=tree.tree.find(x=>x.path==="git/"+item.pin.git_blob+".bin");
  ck("carrier:"+item.pin.git_blob,entry?.sha===item.pin.git_blob&&entry?.size===item.pin.bytes&&entry?.mode==="100644");
 }
 const artifact=JSON.parse(files["references/original_artifact_metadata.json"]).artifacts.find(x=>x.id===17973092001);
 ck("artifact-size-and-digest",artifact?.size_in_bytes===472674181&&artifact?.digest==="sha256:37e63e87654d43afbbe8aca517ea96f6b974f16fd799321ea52e5460935013dc"&&artifact?.expired===false);
 const target=JSON.parse(files["TARGETS.json"])[0],cfg=JSON.parse(files["CONFIG.unactivated.json"]);
 ck("one-target",JSON.parse(files["TARGETS.json"]).length===1&&target.module===A.module);
 const targetLiteral=src.match(/^TARGETS = json\.loads\((.*)\)$/m);
 ck("embedded-target-file-identical",!!targetLiteral&&JSON.parse(targetLiteral[1])===files["TARGETS.json"]);
 const selectedLiteral=src.match(/^SELECTED_PROVIDERS = (.*)$/m);
 ck("embedded124-list",!!selectedLiteral&&eq(JSON.parse(selectedLiteral[1]),P.topological_order.filter(x=>x!==target.module)));
 ck("embedded-core-plan-pin",src.includes('PHYSICAL_CUSTODY = ('+H.pin(files["SELECTED124_DEPENDENCY_PLAN.json"]).bytes+', "'+H.pin(files["SELECTED124_DEPENDENCY_PLAN.json"]).sha256+'")')&&src.includes('PHYSICAL_CUSTODY_GIT = "'+H.pin(files["SELECTED124_DEPENDENCY_PLAN.json"]).git_blob+'"'));

 ck("source-bytes",files[target.source_archive_path]===A.source.content);
 ck("full-audit-bytes",files[target.audit_archive_path]===A.full_audit.content);
 ck("import-audit-pin",samePin(H.pin(files[target.imported_axiom_archive_path]),A.imported_audit));
 ck("3-literal-declarations",(files[target.audit_archive_path].match(/^example\b/gm)||[]).length===3&&target.public_theorem_declarations===2&&target.predicate_declarations===1);
 const queryLines=b=>b.split("\n").filter(x=>x.trimStart().startsWith("#"));
 for(const kind of ["source","audit","imported_axiom"]){ck(kind+":three-commands",eq(queryLines(files[target[kind+"_archive_path"]]),target[kind+"_commands"])&&target[kind+"_queries"].length===3);}
 ck("source-peer",JSON.parse(files["CURRENT_SOURCE_REVIEW.json"]).selected.core_source.git_blob===target.source_git_sha1);
 ck("unactivated",cfg.enabled===false&&cfg.task===null&&cfg.current_control_review_pin===null&&cfg.required_actor.owner===null&&cfg.required_actor.agentNumber===null);
 ck("runner-config-pin",cfg.approved_runner_sha256===H.pin(src).sha256);
 ck("closed-config-pin",eq(cfg.closed_manifest_pin,[H.pin(files["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]).bytes,H.pin(files["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]).sha256]));
 ck("runtime-pins",cfg.standard_pins_sha256===H.pin(files["STANDARD_LIBRARY_PINS.json"]).sha256&&JSON.parse(files["STANDARD_LIBRARY_PINS.json"]).files.length===1471);
 ck("same-resource-envelope",eq(cfg.limits,JSON.parse(I.donor_activation).limits)&&cfg.runner_budget_seconds===750);
 ck("native59-distinct",cfg.resource_policy.native59_policy_not_relabelled.address_space_bytes===6442450944&&cfg.resource_policy.native59_policy_not_relabelled.seconds===1200);
 ck("official-runtime-archive",src.includes('bind_file(lean_archive, (343842845,')&&src.includes(I.owner_runtime_contract.archive.sha256)&&src.includes("lean_archive, 343842845)"));
 const R=JSON.parse(files["ACCEPTED1038.json"]),L=JSON.parse(files["CONSUMED710.json"]);
 ck("registry1038-no-overlap",R.length===1038&&!R.some(r=>rows.has(r.module)));
 ck("ledger710-unconsumed",L.count===710&&!L.consumed_source_ids.includes(target.source_git_sha1));
 ck("registry-pin",samePin(H.pin(files["ACCEPTED1038.json"]),cfg.accepted_registry_pin));
 ck("ledger-pin",samePin(H.pin(files["CONSUMED710.json"]),cfg.consumed_ledger_pin));
 function block(s,start,end){const a=s.indexOf(start),b=s.indexOf(end,a+start.length);if(a<0||b<0)throw Error("missing block");return s.slice(a,b);}
 const unchanged=[
 ["parse_queries","def parse_queries(","class Run:"],
 ["native_environment","    def native_environment(","    def stop_group("],
 ["stage","    def stage(","    def fetch_source("],
 ["zip_member","    def zip_member(","    def accepted_zip("],
 ["accepted_zip","    def accepted_zip(","    def decode_historical("],
 ["decode_historical","    def decode_historical(","    def restore_one("],
 ["restore_one","    def restore_one(","    def restore_providers("],
 ["four_target_actions",'        common = [str(lean), "-j1"','        self.report["status"] = "CORE_VERIFIED_PENDING_FINAL_BINDINGS"'],
 ["failure_excerpt","def emit_leaf_failure_excerpt(","def emit_public_admitted_evidence("],
 ["public_export","def emit_public_admitted_evidence(","def main("]
 ];
 for(const [name,start,end] of unchanged)ck("unchanged:"+name,block(old,start,end)===block(src,start,end));
 ck("fresh-carrier-fixed-commit",src.includes('CARRIER_COMMIT = "d8aa739bc89d3623152fb03df8ecd041d0022760"')&&src.includes("self.fetch_source(CARRIER_COMMIT,"));
 ck("no-old-attempt-attribution",!src.includes('"original6697_status"')&&!src.includes('"original30107_status"'));
 ck("new-review-required",src.includes('review.get("status") == "PASS_A0_CORE124_RECEIVER_CONTROL_REVIEW"'));
 ck("compile-protected-inputs",src.includes('protected = [*self.source_paths, *self.provider_paths, *native_paths, *verified_paths]'));
 ck("no-provider-stage-calls",!/self\.stage\([\s\S]{0,120}["']provider["']/.test(src));
 ck("new-source-object-readonly-paths",src.includes('exact_write(source, raw_source, 0o444)')&&src.includes('exact_write(target, raw_object, 0o444)'));
 const tests=files["test_receiver_context.py"],prep=files["prepare_receiver.py"];
 ck("9-tests",(tests.match(/^    def test_/gm)||[]).length===9);
 ck("prepare-runs-tests",prep.includes('sys.executable,"-I",str(root/"test_receiver_context.py")')&&prep.includes('need(result.returncode==0'));
 ck("preparation-clock-not-native-bootstrap",prep.includes('"evidence/control/PREPARATION_BOOTSTRAP.json"')&&!prep.includes('"evidence/control/BOOTSTRAP.json"'));
 ck("prepare-never-activates",prep.includes('config["enabled"] is False')&&prep.includes('config["current_control_review_pin"] is None')&&!prep.includes("run.execute()"));
 ck("prepare-verifies-all-files",prep.includes('need(pin(body)==row["pin"]')&&prep.includes('args.manifest_sha256'));
 ck("no-workflow-or-native-entry",!M.files.some(x=>x.name.endsWith(".yml")||x.name.endsWith(".yaml"))&&M.native_actions===0);
 ck("all-artifacts-English-docs",!/[^\x00-\x7F]/.test(files["README.md"]));
 return {schema:"p196.a0.receiver.author-checks.v1",status:checks.every(x=>x.passed)?"PASS_SOURCE_METADATA_PYTHON_PENDING":"FAIL",passed:checks.filter(x=>x.passed).length,failed:checks.filter(x=>!x.passed).length,checks,Python_tests:"NOT_RUN",native_actions:0,raw_object_acquisition:0,activation:false};
};