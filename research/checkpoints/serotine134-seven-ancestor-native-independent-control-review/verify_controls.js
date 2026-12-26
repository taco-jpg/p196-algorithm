function reviewSevenAncestorGate(I,U,D){
 const checks=[],C=(id,p,detail)=>checks.push({id,status:p?"PASS":"FAIL",...(detail===undefined?{}:{detail})});
 const stable=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(stable).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+stable(x[k])).join(",")+"}";
 const eq=(a,b)=>stable(a)===stable(b);
 const H=t=>{const b=U.utf8encode(t),g=D.gitCreate(b.length);D.update(g,b);return {bytes:b.length,sha256:U.sha256(b),git_blob:D.finish(g)};};
 const B=I.baseline,N=I.current,bc=B["prepare_head749_filter_arithmetic_gate.py"],nc=N["prepare_head749_filter_arithmetic_gate.py"],bw=B["research-serotine95-head749-filter-arithmetic.yml.txt"],nw=N["research-serotine95-head749-filter-arithmetic.yml.txt"],delta=I.delta,scope=JSON.parse(N["scope.json"]),project=JSON.parse(N["PROJECT_CLOSURE.json"]),oldProject=JSON.parse(B["PROJECT_CLOSURE.json"]),contract=JSON.parse(N["CONTROL_REVIEW_CONTRACT.json"]),target=scope.targets[0],review=JSON.parse(I.selectedReview),manifest=I.manifest,spans=JSON.parse(N["SEVEN_ANCESTOR_FUNCTION_BINDINGS.json"]);
 C("baseline_controller_selected_pin",H(bc).git_blob===I.priorReview.controller.git_blob&&H(bc).sha256===I.priorReview.controller.sha256&&H(bc).bytes===I.priorReview.controller.bytes);
 C("baseline_peer_genuine",I.priorReview.reviewed_commit===I.baselineCommit&&I.priorReview.schema==="p196-r95-head312-fourth-incoming-control-review-v1"&&I.priorReview.status==="CONTROL_SOURCE_PASS_NATIVE_PENDING"&&I.priorReview.checks_failed===0&&I.priorReview.blockers.length===0);
 function transform(name,before,after,patches,expectedCount){
  C(name+":count",patches.length===expectedCount);
  let x=before;
  for(let i=0;i<patches.length;i++){const p=patches[i],at=p.offset_utf16;C(name+":forward:"+i,x.slice(at,at+p.before.length)===p.before&&U.utf8encode(x.slice(0,at)).length===p.offset_utf8);x=x.slice(0,at)+p.after+x.slice(at+p.before.length);}
  C(name+":complete_forward",x===after);
  for(let i=patches.length-1;i>=0;i--){const p=patches[i],at=p.offset_utf16;C(name+":inverse:"+i,x.slice(at,at+p.after.length)===p.after);x=x.slice(0,at)+p.before+x.slice(at+p.after.length);}
  C(name+":complete_inverse",x===before);
 }
 for(const [name,before,after,count] of [["controller",bc,nc,17],["workflow",bw,nw,4]]){
  const d=delta[name];C(name+":before_pin",eq(H(before),d.before));C(name+":after_pin",eq(H(after),d.after));
  transform(name+":author_substitutions",before,after,d.sequential_patches,count);
  const f=d.complete_delta;C(name+":whole_diff_baseline",eq(H(before),f.baseline));C(name+":whole_diff_result",eq(H(after),f.result));
  transform(name+":whole_diff",before,after,f.patches,f.patch_count);
 }
 for(const [name,d] of Object.entries(delta.metadata)){
  C("metadata:"+name+":baseline_pin",eq(H(B[name]),d.baseline));C("metadata:"+name+":result_pin",eq(H(N[name]),d.result));transform("metadata:"+name,B[name],N[name],d.patches,d.patch_count);
 }
 function callables(s){
  const top=Array.from(s.matchAll(/^(def|class) ([A-Za-z_][A-Za-z0-9_]*)\b/gm)),out={};
  for(let i=0;i<top.length;i++){const m=top[i],end=i+1<top.length?top[i+1].index:s.length,text=s.slice(m.index,end);
   if(m[1]==="def")out[m[2]]=text;else{const ms=Array.from(text.matchAll(/^    def ([A-Za-z_][A-Za-z0-9_]*)\b/gm));for(let j=0;j<ms.length;j++)out[m[2]+"."+ms[j][1]]=text.slice(ms[j].index,j+1<ms.length?ms[j+1].index:text.length);}
  }return out;
 }
 const bs=callables(bc),ns=callables(nc);C("32_callable_inventory",Object.keys(bs).length===32&&eq(Object.keys(bs),Object.keys(ns)));
 const changed=Object.keys(bs).filter(k=>bs[k]!==ns[k]);C("exact_four_changed_callables",eq(changed,["load_scope","bind_control_review","preflight","NativeGate.execute"]));
 C("28_unchanged_callable_count",spans.unchanged.length===28);
 for(const p of spans.unchanged){C("unchanged:"+p.name,bs[p.name]===ns[p.name]);C("unchanged_pin:"+p.name,eq(H(ns[p.name]),{bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob}));}
 for(const p of spans.changed){C("changed_before_pin:"+p.name,eq(H(bs[p.name]),p.before));C("changed_after_pin:"+p.name,eq(H(ns[p.name]),p.after));}
 C("native_execute_only_endpoint_receipt_counts",bs["NativeGate.execute"].replace('"endpoint_count":2,"explicit_imported_types":2','"endpoint_count":4,"explicit_imported_types":4')===ns["NativeGate.execute"]);
 const parserStart='    for index,target in enumerate(scope["targets"]):',parserEnd='    for name in CONTROL_FILES:';
 C("full_source_review_parser_unchanged",bc.slice(bc.indexOf(parserStart),bc.indexOf(parserEnd,bc.indexOf(parserStart)))===nc.slice(nc.indexOf(parserStart),nc.indexOf(parserEnd,nc.indexOf(parserStart))));
 C("single_target",scope.targets.length===1&&scope.new_module_count===1&&scope.new_endpoint_count===4&&scope.new_native_stages===3&&scope.old_module_count===7);
 C("single_target_identity",target.module===I.sourceContract.module&&eq(target.endpoints,I.sourceContract.endpoints));
 C("Foundation_only_target",eq(target.imports,["P196.Foundations.LychrelDigitSums"]));
 C("old_records_exact",eq(project.old_modules,oldProject.old_modules));
 C("old_edges_exact",oldProject.old_modules.every(m=>eq(project.project_edges[m.module],oldProject.project_edges[m.module])));
 C("project_topology",eq(project.project_order,project.old_modules.map(x=>x.module).concat(target.module))&&eq(project.new_modules,[{module:target.module,imports:target.imports,endpoints:target.endpoints}]));
 C("project_counts",project.old_module_count===7&&project.new_module_count===1&&project.new_endpoint_count===4&&project.new_native_stages===3);
 C("six_contexts_retained_unused",eq(project.retained_unused_context_modules,project.old_modules.slice(1).map(x=>x.module))&&project.native_reexecution_of_old===0);
 C("actual_source_copy_exact",I.selectedSource===I.originalSource);
 C("actual_audit_copy_exact",I.selectedAudit===I.originalAudit);
 C("actual_review_copy_exact",I.selectedReview===I.originalReview);
 C("baseline_peer_copy_exact",N["reviews/Width19.BASELINE_CONTROL_REVIEW.json"]===I.priorReviewText);
 C("source_origin_genuine",target.source_origin_commit===I.sourceContract.source.commit&&target.source_origin_path===I.sourceContract.source.path);
 C("audit_origin_genuine",target.audit_origin_commit===I.sourceContract.audit.commit&&target.audit_origin_path===I.sourceContract.audit.path);
 for(const [role,body] of [["source",I.selectedSource],["audit",I.selectedAudit]]){
  const p=H(body);C(role+":all_actual_identity_fields",target[role+"_bytes"]===p.bytes&&target[role+"_sha256"]===p.sha256&&target[role+"_git_blob"]===p.git_blob);
  const r=review[role];C(role+":genuine_review_fields",r.commit===target[role+"_origin_commit"]&&r.path===target[role+"_origin_path"]&&r.bytes===p.bytes&&r.sha256===p.sha256&&r.git_blob_sha1===p.git_blob);
 }
 C("strict_source_review_schema",review.schema==="p196-independent-source-api-review-v1"&&review.status==="SOURCE_API_PASS_NATIVE_PENDING"&&review.reviewed_commit===target.source_origin_commit&&review.module===target.module&&eq(review.endpoints,target.endpoints)&&review.checks_failed===0&&eq(review.blockers,[])&&review.native_acceptance===false&&review.full_expanded_audit_matches_public_type_byte_for_byte===true);
 C("source_review_pin",eq(H(I.selectedReview),{bytes:target.original_source_review.bytes,sha256:target.original_source_review.sha256,git_blob:target.original_source_review.git_blob}));
 const full=JSON.parse(N["FULL_TYPE_INVENTORY.json"]);C("full_four_inventory",full.endpoint_count===4&&eq(full.types,review.full_public_types)&&eq(full.types,review.full_expanded_types));
 C("all_four_exact_axiom_commands",eq(Array.from(I.selectedSource.matchAll(/^#print axioms (.+)$/gm),m=>m[1]),target.endpoints)&&eq(Array.from(I.selectedAudit.matchAll(/^#print axioms (.+)$/gm),m=>m[1]),target.endpoints)&&eq(target.source_axiom_commands,target.endpoints)&&eq(target.audit_axiom_commands,target.endpoints)&&target.explicit_imported_types===4);
 for(const p of I.parserPrecheck.checks)C("parser_precheck:"+p.id,p.pass);
 const cj=stable(scope.targets).replace(/[\u007f-\uffff]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0")),targetHash=U.sha256(U.utf8encode(cj));
 C("exact_target_descriptor",targetHash===contract.target_descriptor_sha256&&targetHash===manifest.target_descriptor_sha256&&nc.includes('TARGET_DESCRIPTOR_SHA="'+targetHash+'"'));
 C("fresh_control_contract_counts",contract.required_review_schema==="p196-r95-head312-fourth-incoming-control-review-v1"&&contract.required_status==="CONTROL_SOURCE_PASS_NATIVE_PENDING"&&contract.new_module_count===1&&contract.new_endpoint_count===4&&contract.new_native_stages===3&&contract.old_module_count===7);
 C("historical_contract_correction_disclosed",contract.inherited_contract_correction.includes("older lower3")&&contract.generic_review_schema_changed===false);
 for(const [role,pin] of Object.entries(contract.required_roles)){const name=pin.path.slice(I.prefix.length+1),body=N[name]??B[name];C("actual_control_role:"+role,eq(H(body),{bytes:pin.bytes,sha256:pin.sha256,git_blob:pin.git_blob})&&eq(pin,manifest.roles[role]));}
 const start=nc.indexOf("INPUT_PINS=")+"INPUT_PINS=".length,end=nc.indexOf("\nCONTROL_PATHS=",start),pins=JSON.parse(nc.slice(start,end));
 for(const [name,pin] of Object.entries(pins)){
  const body=N[name]??B[name];
  if(body!==undefined)C("actual_INPUT_PIN:"+name,H(body).bytes===pin.bytes&&H(body).sha256===pin.sha256);
  else {const g=I.originalGrafts.find(x=>x.path===name);C("inherited_INPUT_PIN:"+name,!!g&&g.bytes===pin.bytes&&g.sha256===pin.sha256&&!I.comparison.files.some(f=>f.filename===I.prefix+"/"+name));}
 }
 C("strict_flags_exact",nc.includes('FLAGS=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]')&&nc.includes("CAP=8*1024**3")&&nc.includes("BUDGET=1200"));
 C("runtime_pin_constants_exact",["CLOSURE_SHA","PROVIDER_SHA","VERIFIER_SHA","ADAPTER_SHA","ADAPTER_BYTES"].every(k=>bc.match(new RegExp("^"+k+"=(.*)$","m"))[0]===nc.match(new RegExp("^"+k+"=(.*)$","m"))[0]));
 C("whole_runtime_restoration_exact",["provider_module","restore_original_imports","prepare","native_limits","child_limits"].every(k=>bs[k]===ns[k]));
 C("single_compile_replay_audit_exact",ns["NativeGate.execute"].includes('compiled=self.stage(index,"compile",target)')&&ns["NativeGate.execute"].includes('self.stage(index,"replay",target)')&&ns["NativeGate.execute"].includes('audited=self.stage(index,"audit",target)')&&ns["NativeGate.execute"].includes("assert len(self.receipts)==3 and len(self.accepted)==1"));
 C("same_object_and_warning_guards_preserved",bs["NativeGate.stage"]===ns["NativeGate.stage"]);
 C("official_checker_and_limits_preserved",ns["NativeGate.stage"].includes('command=[self.checker,"-v",module]')&&nw.includes('ulimit -v 8388608')&&nw.includes('timeout --signal=TERM --kill-after=10s 1200'));
 C("zero_old_native_and_14_files",ns["NativeGate.execute"].includes('"old_source_object_files_unchanged":14,"old_module_builds":0,"old_module_replays":0'));
 C("depth2_checkout",nw.includes("fetch-depth: 2")&&!nw.includes("fetch-depth: 0"));
 C("depth1_immutable_fetch",nc.includes('"fetch","--no-tags","--depth=1","origin",commit'));
 C("base_ancestry_guard_preserved",nc.includes('assert git("merge-base","--is-ancestor",base,"HEAD")==b""')&&nc.includes('assert git("diff","--exit-code",base,"--","lean","tools")==b""'));
 C("five_freeze_fields_exact",bc.match(/^FREEZE_FIELDS=.*$/m)[0]===nc.match(/^FREEZE_FIELDS=.*$/m)[0]);
 C("inactive_core_scope",scope.status==="UNFROZEN"&&scope.source_commit===null&&scope.activation_base===null&&scope.root_control_review===null&&scope.independent_control_review===null);
 C("activation_branch_exact",scope.activation_branch==="research/serotine95-seven-ancestor-zero-native-20261224"&&nc.includes('BRANCH="'+scope.activation_branch+'"')&&nw.includes("branches: ["+scope.activation_branch+"]"));
 C("workflow_permissions_and_concurrency",nw.includes("permissions:\n  contents: read\n  actions: read")&&nw.includes("group: p196-serotine95-seven-ancestor-zero-witness")&&nw.includes("cancel-in-progress: false"));
 C("baseline_to_core_exact17_paths",I.comparison.status==="ahead"&&I.comparison.ahead_by===1&&I.comparison.behind_by===0&&I.comparison.files.length===17&&I.comparison.files.every(f=>f.filename.startsWith(I.prefix+"/")));
 C("no_active_workflow_change",I.comparison.files.every(f=>!f.filename.startsWith(".github/workflows/")));
 C("59_original_grafts_exact",I.originalGrafts.length===59&&eq(manifest.original_grafts,I.originalGrafts)&&manifest.original_graft_count===59);
 for(const g of I.originalGrafts)C("unchanged_original_graft:"+g.path,!I.comparison.files.some(f=>f.filename===I.prefix+"/"+g.path));
 for(const [name,pin] of Object.entries(manifest.files)){const body=N[name];C("manifest_file:"+name,body!==undefined&&eq(H(body),pin));}
 const failed=checks.filter(c=>c.status!=="PASS");
 return {schema:"p196-seven-ancestor-zero-control-static-checks-v1",status:failed.length?"FAIL":"PASS",checks_passed:checks.length-failed.length,checks_failed:failed.length,checks,blockers:failed.map(c=>c.id),controller:H(nc),workflow:H(nw),target_descriptor_sha256:targetHash,changed_callables:changed,unchanged_callable_count:32-changed.length,core_snapshot:I.sourceSnapshot,baseline:I.baselineCommit,native_calls:0,python_execution:false,source_math_reverification:false,original_payload_requests:0,original_log_requests:0,original_validator_invocations:0};
}