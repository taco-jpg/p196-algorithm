function verifyHeadsNative03(x,H,G){
 const checks=[],test=(id,pass,detail=null)=>checks.push({id,pass:!!pass,detail}),eq=(a,z)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(z)),j=k=>JSON.parse(x.texts[k]),t=k=>x.texts[k],pin=k=>G.textPin(t(k));
 for(const [k,p] of Object.entries(x.pins))test("full-text-identity:"+k,eq(pin(k),p),p);
 const c=j("config"),o=j("outer"),bo=j("baseline_outer"),fp=j("actualSource03Plan"),fr=j("actualSource03Freeze"),ad=j("actualSource03Admission"),req=j("required102"),map=j("actualSeam625Map"),stage=j("actualSource03Staging"),api=j("API"),rt=j("runtime"),inv=j("inverse");
 const inputs={};for(const k of Object.keys(j("generatorInputs").roles)){const names={actual_admission:"actualSource03Admission",freeze:"actualSource03Freeze",frozen_plan:"actualSource03Plan",source:"source03",source_API:"sourceInterface03",native02_terminal:"native02Terminal"};inputs[k]=k==="config"?c:t(names[k]||k);}
 const derived=eval("("+t("generatorFinal")+")")(inputs,H,G);
 for(const k of["wrapper","outer","workflow"])test("exact-derived-control:"+k,derived[k]===t(k));
 for(const [role,u] of Object.entries(inv.units)){
  let a=t("baseline_"+role),z=t(role);
  test("inverse-before-pin:"+role,eq(G.textPin(a),u.before));test("inverse-after-pin:"+role,eq(G.textPin(z),u.after));
  if(role==="outer"){
   const obj=JSON.parse(a);
   for(const q of u.groups){const path=q.path.split(".");let parent=obj;for(const k of path.slice(0,-1))parent=parent[k];const key=path.at(-1);test("outer-before:"+q.path,q.before_exists?eq(parent[key],q.before):!Object.prototype.hasOwnProperty.call(parent,key));parent[key]=q.after;}
   test("outer-full-forward",JSON.stringify(obj,null,2)+"\n"===z);
   for(const q of [...u.groups].reverse()){const path=q.path.split(".");let parent=obj;for(const k of path.slice(0,-1))parent=parent[k];const key=path.at(-1);test("outer-after:"+q.path,eq(parent[key],q.after));if(q.before_exists)parent[key]=q.before;else delete parent[key];}
   test("outer-full-reverse",JSON.stringify(obj,null,2)+"\n"===a);
  }else{
   for(const q of u.groups){const offsets=[];let at=0;for(;;){const i=a.indexOf(q.before,at);if(i<0)break;offsets.push(i);at=i+q.before.length;}test(role+"-literal-group:"+q.name,offsets.length===q.occurrences&&eq(offsets,q.offsets_utf16));a=a.split(q.before).join(q.after);}
   test(role+"-full-forward",a===z);
   for(const q of [...u.groups].reverse()){test(role+"-reverse-count:"+q.name,z.split(q.after).length-1===q.occurrences);z=z.split(q.after).join(q.before);}
   test(role+"-full-reverse",z===t("baseline_"+role));
  }
 }
 test("literal-counts",inv.units.wrapper.group_count===2&&inv.units.workflow.group_count===6&&inv.units.outer.group_count===15);
 const parse=eval("("+t("definitionParser")+")");
 let tops=0,all=0,changed=[];
 for(const unit of api.controls){
  const before=t("baseline_"+unit.role),after=unit.role==="wrapper"?t("wrapper"):before;
  test("API-control-before-pin:"+unit.role,eq(unit.before,G.textPin(before)));
  test("API-control-after-pin:"+unit.role,eq(unit.after,G.textPin(after)));
  const bd=parse(before,G),nd=parse(after,G);test("API-declaration-count:"+unit.role,bd.length===unit.definitions.length&&nd.length===bd.length);
  unit.definitions.forEach((q,i)=>{
   all++;if(q.indent===0){tops++;if(!q.definition_unchanged)changed.push(unit.role+"."+q.name);}
   test("API-record-before:"+unit.role+"."+i,eq(q.before,bd[i]));
   test("API-record-after:"+unit.role+"."+i,eq(q.after,nd[i]));
   test("API-header:"+unit.role+"."+i,q.before.header===q.after.header&&q.header_unchanged===true);
   test("API-body-classification:"+unit.role+"."+i,q.definition_unchanged===(q.before.definition===q.after.definition));
   for(const [side,text] of [["before",before],["after",after]]){const d=q[side];test("API-span:"+unit.role+"."+i+"."+side,d.start_utf16<=d.header_end_utf16&&d.header_end_utf16<=d.end_utf16&&text.slice(d.start_utf16,d.header_end_utf16)===d.header&&text.slice(d.start_utf16,d.end_utf16)===d.definition);}
  });
 }
 test("all65-top72-definitions",tops===65&&all===72&&eq(changed,["wrapper.common"]));
 const helperRoles=["helper_10d","helper_df79","helper_c458","helper_runner","helper_utility","helper_installer","helper_base_transport","helper_reassemble","helper_download"];
 api.unchanged_complete_helpers.forEach((q,i)=>{
  const s=t(helperRoles[i]);test("unchanged-helper-full:"+helperRoles[i],eq(G.textPin(s),q.source));const ds=parse(s,G);test("unchanged-helper-count:"+helperRoles[i],ds.length===q.declarations.length);
  q.declarations.forEach((d,k)=>{test("unchanged-helper-declaration:"+helperRoles[i]+"."+k,eq(d,ds[k]));test("unchanged-helper-containment:"+helperRoles[i]+"."+k,d.header_end_utf16<=d.end_utf16&&s.slice(d.start_utf16,d.header_end_utf16)===d.header&&s.slice(d.start_utf16,d.end_utf16)===d.definition);});
 });
 const apiRefs=j("APIInputs"),ax={baseline_API:t("native02API"),source_API:t("sourceInterface03"),current_outer:t("outer"),frozen_plan:t("actualSource03Plan"),inverse:t("inverse"),config:t("config"),before:{},after:{},pins:apiRefs.other_bindings};
 for(const k of["wrapper","packer","assembler","transport","diagnostic"]){ax.before[k]=t("baseline_"+k);ax.after[k]=derived[k];}
 test("complete-API-reproduction",JSON.stringify(eval("("+t("APIGenerator")+")")(ax,G,parse),null,2)+"\n"===t("API"));
 const delta=eval("("+t("metadataDeltaGenerator")+")");
 for(const [name,before,after] of[["APIInverse","native02API","API"],["runtimeInverse","baselineCheckout","runtime"]])test("complete-metadata-forward-reverse:"+name,JSON.stringify(delta(t(before),t(after),G),null,2)+"\n"===t(name));
 const rgen=eval("("+t("runtimeGeneratorFinal")+")");test("complete-runtime-reproduction",JSON.stringify(rgen(j("baselineCheckout"),c,o,derived.pins,derived.runtime_paths,fp),null,2)+"\n"===t("runtime"));
 test("actual-source-root",ad.status==="ACTUAL_SOURCE03_ADMITTED_UNCOMPILED"&&ad.compiled===false&&ad.native_acceptance===null);
 test("full-source-identity",eq(pin("source03"),ad.source)&&eq(pin("source03"),c.source));
 test("full-source-plan-identity",eq(pin("actualSource03Plan"),ad.actual_source_plan)&&eq(pin("actualSource03Plan"),c.actual_source_plan));
 test("freeze-plan-length-digest",fr.source_plan.sha256===pin("actualSource03Plan").sha256&&fr.source_plan.bytes===pin("actualSource03Plan").bytes);
 test("freeze-source-local-identities",fr.source_commit===o.proof.source_commit&&fr.source_tree===o.proof.source_tree&&fr.source_commit===ad.actual_local_source.source_commit&&fr.source_tree===ad.actual_local_source.source_tree);
 test("distinct-historical-local-bundle-base",fp.base_commit==="8a4befbde3cb808e83ac470d0ae6cdf4e139331d"&&fr.parent_commit==="8e23fccf16d0e1326d8f7c7d0a2a8791f3c67d65"&&fr.bundle_base===o.proof.base_commit&&fr.bundle_base==="d788998ed6ac44d7ec5c3549ab48990e47ec417d");
 test("actual-bundle-metadata",fr.bundle.bytes===ad.actual_source_bundle.bytes&&fr.bundle.sha256===ad.actual_source_bundle.sha256&&fr.bundle.bytes===o.proof.source_bundle.bytes&&fr.bundle.sha256===o.proof.source_bundle.sha256);
 test("actual-staging-and-changed-bindings",fr.staging_review_sha256===pin("actualSource03Staging").sha256&&fr.changed_files_sha256===pin("actualSource03Changed").sha256);
 test("one-target-three-endpoints",fp.target_order.length===1&&eq(fp.target_order,o.proof.target_order)&&eq(fp.target_order,o.scope.target_order)&&fr.target_count===1&&fr.printed_endpoints===3);
 const target=fp.modules[fp.target_order[0]],sapi=j("sourceInterface03");
 test("exact-source-target",target.sha256===pin("source03").sha256&&target.bytes===pin("source03").bytes);
 test("exact-reviewed-types-options-imports",eq(sapi.printed_endpoints,target.endpoints)&&eq(sapi.public_types,api.source_contract.public_types)&&sapi.public_types.length===3&&eq(target.options,sapi.options)&&eq(target.imports,sapi.imports));
 test("full-current-source-API",eq(api.source_contract.full_API,sapi));
 test("reused-source-review",eq(c.source_genuine_handoff,pin("sourceGenuine03"))&&eq(c.source_root_adoption,pin("sourceRoot03"))&&api.source_contract.source_proof_review_repeated===false);
 test("same625-input-contract",eq(o.accepted_input,bo.accepted_input)&&eq(fp.native_input,o.accepted_input)&&eq(fr.actual_input,o.accepted_input)&&eq(stage.native_input,o.accepted_input));
 test("actual-map625-required102",Object.keys(map).length===625&&Object.keys(req.records).length===102&&req.record_count===102&&req.topological_order.length===102);
 test("actual-map-full-identity",eq(pin("actualSeam625Map"),ad.accepted_input.actual_map)&&o.accepted_input.modules_sha256===pin("actualSeam625Map").sha256);
 test("exact-required-authority",eq(pin("required102"),ad.required102)&&eq(pin("required102"),c.required102));
 const order=req.topological_order,pos=Object.fromEntries(order.map((n,i)=>[n,i]));
 for(const [name,r] of Object.entries(req.records)){
  test("complete-accepted-record:"+name,eq(r,map[name]));
  test("complete-staging-record:"+name,eq(r,stage.accepted_dependency_bindings[name]));
  test("topological-record:"+name,Number.isInteger(pos[name])&&r.imports.every(n=>!n.startsWith("P196.")||(Number.isInteger(pos[n])&&pos[n]<pos[name])));
 }
 test("stage102-exact-membership-and-no-pending",eq([...fp.heads_source03_seam625_staging.accepted_dependency_names].sort(),[...order].sort())&&fp.heads_source03_seam625_staging.accepted_dependency_count===102&&fp.heads_source03_seam625_staging.pending_external_source_dependencies.length===0);
 test("runtime102-dependency-first-order",eq(o.scope.required_project_dependency_names,order));
 test("current-helper-family",eq(c.helper_family,ad.helper_family)&&eq(c.helper_family,ad.accepted_input.helper_family));
 test("current-result-intake-exact",fp.intake_sha256===pin("helper_10d").sha256&&fp.required_result_intake.sha256===pin("helper_10d").sha256&&fp.required_result_intake.bytes===pin("helper_10d").bytes&&o.proof.intake_sha256===pin("helper_10d").sha256);
 test("all-nine-frozen-source-installations",eq(rt.frozen_source_helper_installations,fp.heads_source03_seam625_staging.source_control_installations)&&rt.frozen_source_helper_installations.length===9);
 for(const q of rt.frozen_source_helper_installations){const w=stage.writes.find(z=>z.path===q.path);test("actual-frozen-helper:"+q.path,w&&w.sha256===q.sha256&&w.bytes===q.bytes);}
 test("strict-helper-digests",fp.runner_sha256===pin("helper_runner").sha256&&fp.utility_sha256===pin("helper_utility").sha256&&o.proof.controller_sha256===fp.runner_sha256&&o.proof.utility_sha256===fp.utility_sha256);
 test("limits-identical",eq(o.limits,bo.limits)&&eq(fp.limits,o.limits.original_proof_stage_limits));
 test("proof-budget-exact",fp.limits.address_space_bytes===8589934592&&fp.limits.proof_action_cpu_seconds===1200&&fp.limits.proof_action_wall_seconds===1210&&fp.limits.cpu_affinity_count===1&&fp.limits.threads===1);
 test("input-transport-and-runtime-unchanged",eq(o.intake_transport,bo.intake_transport)&&eq(o.runtime_artifact,bo.runtime_artifact));
 test("compiler-checker-identities-preserved",o.proof.compiler_sha256===bo.proof.compiler_sha256&&o.proof.checker_sha256===bo.proof.checker_sha256);
 test("uncompiled-null-credit",c.current_native_result===null&&c.current_native_acceptance===null&&o.scope.actual_native_result===null&&o.scope.new_gate_invoked===false&&o.scope.new_targets_verified===0);
 test("no-accepted-source-recompile-or-replay",o.scope.accepted_sources_recompiled===false&&o.scope.accepted_objects_replayed===false);
 test("baseline-actual-failure-preserved",j("native02Terminal").run.conclusion==="failure"&&j("native02Terminal").job.conclusion==="failure"&&o.scope.historical_failed_Heads_source02.native_acceptance===null);
 const steps=j("native02Terminal").job.steps;
 test("baseline-compatible-restoration-passed",steps.some(z=>z.name==="Restore exact runtime, source bundle and admitted Seam625 forest ancestry"&&z.conclusion==="success"));
 test("baseline-old-source-strict-failed",steps.some(z=>z.name==="Heads SOURCE02, three endpoints through the unchanged strict gate"&&z.conclusion==="failure"));
 test("frozen-workflow-branch",o.branch===c.branch&&o.workflow_path===c.workflow&&t("workflow").includes("branches: ["+c.branch+"]")&&t("workflow").includes("refs/heads/"+c.branch));
 test("workflow-current-digest-guards",t("workflow").includes(pin("outer").sha256)&&t("workflow").includes(pin("wrapper").sha256));
 const paths=[...t("workflow").matchAll(/^            \/(.+)$/gm)].map(m=>m[1]);
 test("106-complete-declared-paths",paths.length===106&&eq([...paths].sort(),rt.rows.map(r=>r.path).sort())&&new Set(paths).size===106);
 test("runtime-current-inherited-counts",rt.current_paths===9&&rt.inherited_paths===97&&rt.rows.filter(r=>r.opaque).length===90);
 const byPath=Object.fromEntries(rt.rows.map(r=>[r.path,r]));
 for(const [name,h] of Object.entries(o.helpers)){const r=byPath[h.path];test("runtime-helper:"+name,r&&r.pin.sha256===h.sha256&&r.pin.bytes===h.bytes&&!r.opaque);}
 for(const a of o.scope.runtime_source_materialization.aliases){const r=byPath[a.path];test("current-alias-binding:"+a.path,r&&eq(r.pin,a.pin)&&r.origin_path===a.origin_path&&r.opaque===a.opaque&&a.origin_path.startsWith(c.original_graft.path+"/"));}
 test("runtime-original-graft-identity",eq(rt.actual_source_graft,c.original_graft)&&eq(rt.actual_source_graft,ad.original_graft));
 const ga=j("actualSource03GraftAudit");test("reused-root-graft-audit",ga.graft===c.original_graft.tree&&ga.file_count===379&&ga.check_count===424&&ga.recursive.truncated===false);
 for(const a of o.scope.runtime_source_materialization.aliases){const rel=a.origin_path.slice(c.original_graft.path.length+1),leaf=ga.recursive.tree.find(z=>z.path===rel);test("alias-original-metadata:"+a.path,leaf&&leaf.mode==="100644"&&leaf.type==="blob"&&leaf.sha===a.pin.git_blob&&leaf.size===a.pin.bytes);}
 test("contract-eighteen-obligations",j("contract").obligations.length===18&&j("contract").actual_native_result===null&&j("contract").activation_owner==="ROOT");
 test("reset-no-recreation",j("resetRecovery").resolved.every(z=>z.exact_deterministic_body_equal)&&j("resetRecovery").writes_repeated===0);
 const failures=checks.filter(z=>!z.pass);
 return{schema:"p196.e8-heads-source03-seam625-native03-author-static-checks.v1",status:failures.length?"FAIL":"PASS",passed:checks.length-failures.length,failed:failures.length,checks,qualifications:["Pure source/control verification only; no Python production helper or Lean was executed.","The prior native02 restoration succeeded and its SOURCE02 strict gate failed; no Heads acceptance is inherited.","SOURCE03 remains uncompiled; source math review and accepted dependency proofs are reused, not repeated.","Opaque leaves and LOCAL identities are metadata-only. Root exclusively owns first activation and acquisition."]};
}
