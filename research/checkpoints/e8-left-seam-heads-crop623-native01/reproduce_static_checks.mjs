export function verifyLeftNativeControls(ctx, H, G) {
 const checks=[], C=(label,pass,details={})=>checks.push({label,pass:!!pass,...details});
 const eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
 const A=ctx.artifacts, cfg=ctx.config, get=k=>A[k].json, txt=k=>A[k].text, pin=k=>A[k].pin;
 const outer=get("outer"), old=get("baseline_outer"), inv=get("inverse"), api=get("api");
 const plan=get("actual_plan"), desc=get("actual_source_descriptor"), required=get("actual_required");
 const crop=get("actual_crop623"), original=get("actual_original622"), freeze=get("actual_freeze");
 for(const [role,a]of Object.entries(A))C("ordinary-full-pin:"+role,eq(G.textPin(a.text),a.pin),{pin:a.pin});
 C("fixed-root144",cfg.parent==="6ca7d4e1003efd05a0d60fa03aa8aa226d6a71c9"&&cfg.parent_tree==="e7c2184158eef671033e37d5e663c777ba98c601");
 C("root-source-admission",get("source_root_admission").status==="ROOT_ACTUAL_SOURCE_ADMITTED_FOR_FIRST_NATIVE_GATE_UNCOMPILED");
 C("independent-source-recommendation",get("source_semantic_peer").check_count===1258&&get("source_semantic_peer").blockers.length===0);
 C("exact-actual-source-root",eq(get("source_root_admission").actual_source,get("source_semantic_peer").actual_source));
 for(const [key,beforeRole,afterRole]of [["wrapper","baseline_wrapper","wrapper"],["workflow","baseline_workflow","workflow"]]){
  const unit=inv[key];let s=txt(beforeRole);
  C(key+":baseline-pin",eq(pin(beforeRole),unit.baseline));C(key+":current-pin",eq(pin(afterRole),unit.current));
  for(const [i,g]of unit.groups.entries()){
   C(key+":group-input:"+i,eq(G.textPin(s),g.input));
   const positions=[];let j=0;while((j=s.indexOf(g.before,j))>=0){positions.push(j);j+=g.before.length;}
   C(key+":literal-count:"+i,g.before.length>0&&positions.length===g.occurrences&&g.regions.length===positions.length);
   for(const [k,pos]of positions.entries()){const r=g.regions[k];C(key+":region:"+i+":"+k,r.before_start_utf16===pos&&r.before_end_utf16===pos+g.before.length&&r.after_start_utf16===pos+k*(g.after.length-g.before.length)&&r.after_end_utf16===r.after_start_utf16+g.after.length);}
   s=s.split(g.before).join(g.after);C(key+":group-output:"+i,eq(G.textPin(s),g.output));
  }
  C(key+":complete-forward",s===txt(afterRole));
  for(const g of [...unit.groups].reverse()){for(const r of [...g.regions].reverse()){C(key+":inverse-slice:"+g.label+":"+r.after_start_utf16,s.slice(r.after_start_utf16,r.after_end_utf16)===g.after);s=s.slice(0,r.after_start_utf16)+g.before+s.slice(r.after_end_utf16);}}
  C(key+":complete-reverse",s===txt(beforeRole));
 }
 C("exact-wrapper-three-groups",inv.wrapper.groups.length===3);
 C("exact-workflow-eight-groups",inv.workflow.groups.length===8&&inv.workflow.groups.reduce((n,g)=>n+g.regions.length,0)===45);
 const j=inv.outer_json,b=JSON.parse(txt("baseline_outer")),v=JSON.parse(txt("outer"));
 C("outer-serialization-before",JSON.stringify(b,null,2)+"\n"===txt("baseline_outer"));
 C("outer-serialization-current",JSON.stringify(v,null,2)+"\n"===txt("outer"));
 C("outer-eight-roots",eq(j.roots.map(r=>r.key).sort(),["branch","helpers","proof","schema","scope","workflow_path","wrapper","cohort_id"].sort()));
 for(const r of j.roots){C("outer-before:"+r.key,eq(b[r.key],r.before));b[r.key]=r.after;C("outer-current:"+r.key,eq(v[r.key],r.after));v[r.key]=r.before;}
 C("outer-complete-forward",JSON.stringify(b,null,2)+"\n"===txt("outer"));
 C("outer-complete-reverse",JSON.stringify(v,null,2)+"\n"===txt("baseline_outer"));
 const spans=api.function_api.complete_baseline_and_current_spans;
 C("full-function-count",spans.length===65);C("only-common-changed",eq(spans.filter(s=>!s.unchanged).map(s=>[s.file,s.name]),[["wrapper","common"]]));
 for(const s of spans){const oldText=txt(s.file==="wrapper"?"baseline_wrapper":s.file),newText=txt(s.file);
  for(const [side,body]of [["baseline",oldText],["current",newText]]){const p=s[side];C("function-slice:"+s.file+":"+s.name+":"+side,body.slice(p.start_utf16,p.end_utf16)===p.text);C("function-pin:"+s.file+":"+s.name+":"+side,eq(G.textPin(p.text),p.pin));}
  C("function-identity:"+s.file+":"+s.name,s.unchanged?s.baseline.text===s.current.text:s.baseline.text.replace(old.schema,outer.schema)===s.current.text);
  C("function-signature:"+s.file+":"+s.name,s.baseline.text.split("\n")[0]===s.current.text.split("\n")[0]);
 }
 for(const h of inv.helper_whole_identity){C("helper-whole:"+h.role,eq(h.baseline,h.current)&&eq(h.current,pin(h.role))&&h.whole_byte_identical);}
 for(const [role,rows]of Object.entries(api.existing_supplier_API)){if(!Array.isArray(rows))continue;const key=role==="current_validator"?"validator":role;for(const s of rows){C("supplier-span:"+key+":"+s.name,txt(key).slice(s.start_utf16,s.end_utf16)===s.text&&eq(G.textPin(s.text),s.pin));}}
 C("pinned-contract-span-current",eq(api.call_contracts.pinned.complete_body,spans.find(s=>s.file==="wrapper"&&s.name==="pinned").current));
 C("pinned-description-not-strict-keys",api.call_contracts.pinned.exact_key_set_is_a_function_invariant===false);
 C("source-schema",outer.schema==="e8-hosted-native-fixed-crop623-left-seam-heads-wrapper-plan-v1"&&txt("wrapper").includes(JSON.stringify(outer.schema)));
 C("target-order-three",eq(outer.proof.target_order,desc.target_order)&&eq(plan.target_order,desc.target_order)&&desc.target_order.length===3);
 C("counts-three-eleven",outer.proof.target_count===3&&outer.proof.endpoint_count===11&&eq(outer.proof.endpoint_counts,[5,3,3])&&plan.target_counts.new_endpoints===11);
 C("scope-required100",outer.scope.accepted_dependency_count===100&&outer.scope.accepted_crop_dependency_count===0&&outer.scope.preserved_accepted_crop_count===1&&outer.scope.logical_closure_including_targets===103);
 C("current-root-source",eq(outer.scope.actual_source_root_acceptance,pin("source_root_admission")));
 C("same-actual-freeze",outer.proof.source_commit===freeze.source_commit&&outer.proof.source_tree===freeze.source_tree&&freeze.source_commit===cfg.local_source_commit&&freeze.source_tree===cfg.local_source_tree);
 C("actual-plan-pin",outer.proof.plan_sha256===pin("actual_plan").sha256&&outer.proof.plan_bytes===pin("actual_plan").bytes&&outer.proof.plan_path===freeze.source_plan.path&&eq(pin("actual_plan"),get("source_root_admission").actual_source.plan));
 C("actual-bundle-descriptor",outer.proof.source_bundle.sha256===freeze.bundle.sha256&&outer.proof.source_bundle.bytes===freeze.bundle.bytes&&outer.proof.source_bundle.path===cfg.control_dir+"/assets/left_seam_heads_crop623_source.bundle");
 C("source-local-remote-forbidden",get("source_root_admission").actual_source.remote_get_forbidden===true&&outer.scope.source_bundle_only.remote_source_object_fetch_permitted===false);
 const symbols=desc.target_order, modules=Object.fromEntries(desc.targets.map(t=>[t.module,t]));
 const closure=new Set(), pendingBy={};
 function visit(name,pending,seen){if(!name.startsWith("P196."))return;if(seen.has(name))return;seen.add(name);if(modules[name]){pending.add(name);for(const x of modules[name].imports)visit(x,pending,seen);}else{const r=crop[name];if(!r)throw Error("missing project import "+name);closure.add(name);for(const x of r.imports)visit(x,pending,seen);}}
 for(let i=0;i<3;i++){
  const t=desc.targets[i],src=txt("source_"+i),row=api.public_type_API[i],cfgModule=plan.modules[t.module],pending=new Set();
  for(const im of t.imports)visit(im,pending,new Set());pendingBy[t.module]=[...pending].sort();
  C("source-whole:"+i,eq(pin("source_"+i),{git_blob:t.git_blob,sha256:t.sha256,bytes:t.bytes})&&eq(row.source,pin("source_"+i)));
  C("source-no-raw-forbidden:"+i,!/\b(sorry|admit|axiom|native_decide|implemented_by)\b/.test(src));
  const imports=[...src.matchAll(/^import\s+(\S+)\s*$/gm)].map(m=>m[1]);
  C("source-imports:"+i,eq(imports,t.imports)&&eq(row.imports,t.imports));
  C("source-options:"+i,eq([...src.matchAll(/^set_option[^\n]*$/gm)].map(x=>x[0]),t.options)&&eq(row.options,t.options));
  const printed=[...src.matchAll(/^#print axioms\s+(\S+)\s*$/gm)].map(m=>m[1].includes(".")?m[1]:t.namespace+"."+m[1]);
  C("source-print-order:"+i,eq(printed,t.endpoints)&&eq(t.print_order,t.endpoints)&&eq(row.endpoints,t.endpoints));
  C("source-pending-ancestors:"+i,eq(pendingBy[t.module],symbols.slice(0,i).sort())&&eq(t.pending_same_cohort,symbols.slice(0,i)));
  C("source-plan-fields:"+i,["module","path","sha256","bytes","imports","endpoints","classification","definition_only","options","new_mathematical_credit"].every(k=>eq(cfgModule[k],t[k])));
  C("source-genuine-current:"+i,eq(row.source_review,pin("source_"+i+"_peer"))&&eq(row.source_custody,pin("source_"+i+"_custody"))&&eq(row.api,pin("source_"+i+"_api")));
  C("source-plan-absent-accepted:"+i,!crop[t.module]&&!original[t.module]);
  for(const [k,tpe]of t.intended_types.entries()){
   C("endpoint-header:"+i+":"+k,src.includes(tpe.source_header)&&src.indexOf(tpe.source_header)===src.lastIndexOf(tpe.source_header));
   C("endpoint-statement-pin:"+i+":"+k,eq(G.textPin(tpe.statement),tpe.statement_pin));
   C("endpoint-api:"+i+":"+k,eq(row.public_types[k],tpe)&&t.endpoints.includes(tpe.endpoint));
  }
 }
 C("exact-required-project-closure",eq([...closure].sort(),Object.keys(required.records).sort())&&closure.size===100);
 C("exact-pending-scope",eq(outer.scope.required_pending_predecessors,Object.fromEntries(symbols.map((m,i)=>[m,symbols.slice(0,i)]))));
 C("no-failed235-dependency",!closure.has("P196.NeutralNineCap.EightBulkSevenEightPrefixExclusion")&&!symbols.some(m=>m.includes("SevenEightPrefixExclusion")));
 C("all623-count",Object.keys(crop).length===623&&Object.keys(original).length===622);
 for(const [name,r]of Object.entries(original))C("all622-original-record:"+name,eq(r,crop[name]));
 const extra=Object.keys(crop).filter(n=>!original[n]);C("only-Crop-extra",eq(extra,["P196.NeutralNineCap.EightBulkLeftBoundaryCropClock"]));
 C("required-record-count",required.count===100&&Object.keys(required.records).length===100&&required.accepted_crop_count===0&&required.preserved_accepted_crop_count===1);
 for(const [name,r]of Object.entries(required.records))C("required-full-record:"+name,eq(r,crop[name])&&eq(r,original[name]));
 C("accepted-Crop-input-not-required",!!crop[extra[0]]&&!required.records[extra[0]]&&outer.scope.accepted_Crop_is_preserved_unselected_input===true);
 C("accepted-input-exact",eq(outer.accepted_input,old.accepted_input)&&eq(outer.accepted_input,plan.native_input)&&eq(outer.accepted_input,required.input)&&eq(outer.accepted_input,freeze.actual_input));
 for(const k of["intake_path","intake_sha256","utility_path","utility_sha256","legacy_intake_path","legacy_intake_sha256","runtime","limits"])C("restored-input-common:"+k,eq(plan[k],get("actual_crop_plan")[k]));
 C("current-gate",plan.runner_sha256===pin("gate").sha256&&outer.proof.controller_sha256===pin("gate").sha256);
 C("current-validator",plan.intake_sha256===pin("validator").sha256&&outer.proof.intake_sha256===pin("validator").sha256);
 C("current-utility",plan.utility_sha256===pin("utility").sha256&&outer.proof.utility_sha256===pin("utility").sha256);
 C("original465-evidence-dictionaries",eq(plan.evidence.slice(0,465),get("baseline_frozen_plan").evidence.slice(0,465)));
 C("original21-support-descriptors",eq(plan.support_files.slice(0,21),get("baseline_frozen_plan").support_files.slice(0,21)));
 C("current-evidence-support-counts",plan.evidence.length===508&&plan.support_files.length===28&&Object.keys(plan.modules).length===3);
 const obligations=[...plan.evidence,...plan.support_files,...Object.values(plan.modules)];
 C("frozen539-source-paths",obligations.length===539&&new Set(obligations.map(x=>x.path)).size===539);
 for(const [i,o]of obligations.entries())C("frozen-source-descriptor:"+i,typeof o.path==="string"&&!o.path.startsWith("/")&&!o.path.split("/").some(p=>p===".."||p===".")&&/^[a-f0-9]{64}$/.test(o.sha256)&&Number.isInteger(o.bytes)&&o.bytes>=0,{path:o.path,sha256:o.sha256,bytes:o.bytes});
 const changed=get("actual_changed_files").files,writes=get("actual_staging").writes,pub=get("actual_publication").files;
 C("actual57-changes54-writes",changed.length===57&&writes.length===54);
 for(const x of writes){const y=changed.find(y=>y.path===x.path);C("actual-stage-write:"+x.path,!!y&&x.sha256===y.sha256&&x.bytes===y.bytes);}
 for(const x of changed){const y=pub.find(y=>y.path===cfg.original_prefix+"/original_output/freeze/changed_files/"+x.path);C("original-changed-copy:"+x.path,!!y&&x.sha256===y.sha256&&x.bytes===y.bytes);}
 C("frozen-plan-original",pub.some(x=>x.path===cfg.original_prefix+"/original_output/freeze/left_seam_heads_crop623_source_pins.json"&&x.git_blob_sha===pin("actual_plan").git_blob&&x.sha256===pin("actual_plan").sha256&&x.bytes===pin("actual_plan").bytes));
 C("original-whole-audit-reused",get("actual_root_whole").check_count===4867&&get("actual_root_whole").failures.length===0);
 for(const role of["baseline_execution_bindings","parent_input_bindings"]){const bnd=get(role);C("canonical-bindings-no-missing:"+role,bnd.missing===0&&bnd.path_count===bnd.paths.length);for(const n of bnd.nodes)C("canonical-complete-node:"+role+":"+n.path,n.sha===n.complete_metadata.sha&&!n.complete_metadata.truncated&&G.treeHash(n.complete_metadata.tree)===n.sha);}
 const parentPaths=new Map(get("parent_input_bindings").paths.map(x=>[x.path,x])),oldSparse=get("baseline_sparse").paths;
 const sparse=txt("workflow").match(/sparse-checkout: \|\n([\s\S]*?)(?=\n      - name:)/)[1].split("\n").map(x=>x.trim()).filter(x=>x.startsWith("/")).map(x=>x.slice(1));
 C("87-sparse-paths",sparse.length===87&&new Set(sparse).size===87);
 C("sparse-noncone",txt("workflow").includes("sparse-checkout-cone-mode: false"));
 const expectedNew=new Map([[cfg.workflow_path,pin("workflow")],[cfg.control_dir+"/run_native.py",pin("wrapper")],[cfg.control_dir+"/wrapper_plan.json",pin("outer")],[cfg.control_dir+"/pack_native.py",pin("packer")],[cfg.control_dir+"/restore_crop623.py",pin("restore")],[cfg.control_dir+"/reassemble_crop623.py",pin("assembler")],[cfg.control_dir+"/display_original_failed_target_logs.py",pin("diagnostic")],...outer.scope.runtime_source_materialization.aliases.map(x=>[x.path,x.pin])]);
 for(const path of sparse){if(expectedNew.has(path)){C("new-runtime-leaf:"+path,true,{pin:expectedNew.get(path)});}else{const x=parentPaths.get(path),b=oldSparse.find(x=>x.path===path);C("inherited-runtime-leaf:"+path,!!x&&x.exists&&x.entry.type==="blob"&&!!b&&x.entry.sha===b.sha,{sha:x?.entry.sha});}}
 C("nine-new-runtime-leaves",expectedNew.size===9&&[...expectedNew.keys()].every(p=>sparse.includes(p)));
 for(const a of outer.scope.runtime_source_materialization.aliases){const x=parentPaths.get(a.origin_path);C("direct-alias-original:"+a.path,!!x&&x.entry.sha===a.pin.git_blob&&x.entry.size===a.pin.bytes&&sparse.includes(a.path));}
 C("preserved429-original-subtree",parentPaths.get(cfg.original_prefix)?.entry.sha===cfg.original_subtree);
 const partRows=get("crop_parts").parts;C("Crop57parts",partRows.length===57&&partRows.reduce((n,x)=>n+x.bytes,0)===236498828);
 for(const [i,x]of partRows.entries()){const e=parentPaths.get(x.path)?.entry;C("Crop-part-canonical:"+i,!!e&&e.sha===x.git_blob_sha&&e.size===x.bytes&&sparse.includes(x.path));}
 const base=get("base_parts"),bp=outer.intake_transport.parts_manifest.path.replace(/PARTS\.json$/,"");C("base13parts",base.parts.length===13&&base.parts.reduce((n,x)=>n+x.bytes,0)===50903004);
 for(const [i,x]of base.parts.entries()){const path=bp+x.path,e=parentPaths.get(path)?.entry,b=oldSparse.find(b=>b.path===path);C("base-part-canonical:"+i,!!e&&e.size===x.bytes&&e.sha===b?.sha&&sparse.includes(path));}
 C("current-part-manifest-pins",pin("crop_parts").sha256===outer.intake_transport.delta_parts_manifest.sha256&&pin("base_parts").sha256===outer.intake_transport.parts_manifest.sha256);
 C("same-transport",eq(outer.intake_transport,old.intake_transport));
 C("same-runtime-artifact",eq(outer.runtime_artifact,old.runtime_artifact));
 C("same-all-resource-limits",eq(outer.limits,old.limits));
 C("same-workflow-timeouts",eq([...txt("workflow").matchAll(/timeout-minutes:\s*(\d+)/g)].map(x=>x[1]),[...txt("baseline_workflow").matchAll(/timeout-minutes:\s*(\d+)/g)].map(x=>x[1])));
 C("workflow-current-wrapper-digest",txt("workflow").includes("plan['wrapper']['sha256']=='"+pin("wrapper").sha256+"'"));
 C("workflow-current-wrapper-byte-guard",txt("workflow").includes("plan['wrapper']['bytes']=="+pin("wrapper").bytes));
 C("workflow-current-plan-digest",txt("workflow").includes("WRAPPER_PLAN_SHA256: '"+pin("outer").sha256+"'"));
 C("current-branch-path-filter",txt("workflow").includes("branches: ["+cfg.branch+"]")&&txt("workflow").includes(cfg.control_dir+"/**")&&txt("workflow").includes(cfg.workflow_path));
 C("first-attempt-guard",api.first_attempt.run_attempt===1&&api.first_attempt.root_controls_activation&&txt("wrapper").includes('os.environ["GITHUB_RUN_ATTEMPT"] == "1"'));
 C("no-current-result-or-acceptance",outer.scope.actual_native_result===null&&outer.scope.native_context===null&&outer.scope.new_targets_verified===0&&outer.scope.new_gate_invoked===false&&outer.scope.new_mathematical_acceptance===false);
 C("root-exclusive-activation",outer.scope.dispatch.activation_owner==="ROOT"&&api.actions.ref_writes===0&&api.actions.workflow_dispatches===0);
 const failed=checks.filter(c=>!c.pass);
 return {schema:"p196.e8-left-seam-heads-native01-author-control-checks.v1",status:failed.length?"FAIL":"PASS",check_count:checks.length,failed:failed.length,checks,actions:{original_acquisitions:0,opaque_body_reads:0,compiler_invocations:0,checker_invocations:0,ref_writes:0}};
}
