function verifyLeading716(input,H,G){
 const m=input.manifest,txt=input.texts,meta=input.metadata,checks=[];
 const eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b)),pin=t=>G.textPin(t);
 const ck=(id,value,detail)=>{checks.push({id,pass:!!value,...(detail===undefined?{}:{detail})});};
 const T=k=>txt[m.roles[k].git_blob],J=k=>JSON.parse(T(k));
 const c=m.config,outer=J("outer"),oldOuter=J("baseline_outer"),plan=J("proof_plan"),oldPlan=J("original_local_plan"),api=J("control_api"),sa=J("source_api"),source=T("current_source"),spec=J("closed_source_descriptor"),inv=J("inverse"),runtime=J("runtime_checkout"),staticInput=J("static_inputs"),contract=J("contract"),actual=J("actual_map"),oldMap=J("original622_authority"),complete=J("complete101_binding");
 const bodyPins=new Map();
 for(const row of m.payloads){const b=txt[row.pin.git_blob];ck("ordinary_complete:"+row.path,typeof b==="string"&&eq(pin(b),row.pin),row.pin);bodyPins.set(row.pin.git_blob,row.pin);}
 ck("unique_full_body_count",bodyPins.size===m.unique_full_ordinary_bodies);
 ck("fresh_metadata_body",eq(pin(JSON.stringify(meta,null,2)+"\n"),m.fresh_metadata));
 const trees=meta.canonical_trees;
 for(const[sha,es]of Object.entries(trees)){ck("canonical_tree:"+sha,G.treeHash(es)===sha);ck("unique_entries:"+sha,new Set(es.map(e=>e.path)).size===es.length);}
 const candidate=meta.commits.candidate,baseline=meta.commits.baseline,closure=meta.commits.closure;
 ck("fixed_candidate",candidate.sha==="f36726598b6234ed9c8feb7f0e15b139a1769319"&&candidate.tree.sha==="3a55f6034183d14d911927437ec405dfb19e474b");
 ck("fixed_parent",eq(candidate.parents.map(x=>x.sha),[c.parent.commit])&&c.parent.commit==="e46bcbb9418d402b3a57fd15c2abf9d7b1104299"&&c.parent.tree==="2dc3a18798834bf4ba24b0bca2a1a6b5cd66b601");
 ck("executed_baseline_commit",baseline.sha===c.baseline_execution.commit&&baseline.tree.sha===c.baseline_execution.tree&&eq(baseline.parents.map(x=>x.sha),["fbfb3eba295b495c941e011e16ef4501c9ed8eb0"]));
 ck("author_detached_child",closure.sha==="9949747ae71dfc942bc8383cc8911a5a5b407fd5"&&closure.tree.sha==="859f649f16462fc654a8345e4f1e8012ea99b9f6"&&eq(closure.parents.map(x=>x.sha),[candidate.sha]));
 const norm=es=>es.map(({path,mode,type,sha})=>({path,mode,type,sha})).sort((a,b)=>a.path.localeCompare(b.path));
 function compareOverlay(label,beforeRoot,afterRoot,files,expectedNodes){
  const expected=new Map(files.map(x=>[x.path,x])),seen=new Set(),visited=[];
  function walk(before,after,p){
   visited.push(p);const old=before?trees[before]:[],cur=trees[after];
   ck(label+":complete_node:"+p,Array.isArray(old)&&Array.isArray(cur),{before,after});if(!Array.isArray(old)||!Array.isArray(cur))return;
   const o=new Map(old.map(x=>[x.path,x])),n=new Map(cur.map(x=>[x.path,x]));
   for(const name of [...new Set([...o.keys(),...n.keys()])].sort()){
    const a=o.get(name),b=n.get(name),full=p?p+"/"+name:name;
    if(a&&!b){ck(label+":no_delete:"+full,false);continue;}
    if(a&&b&&eq(norm([a]),norm([b]))){ck(label+":preserved:"+full,true);continue;}
    if(b?.type==="tree"){
     ck(label+":tree_only:"+full,(!a||a.type==="tree")&&b.mode==="040000"&&(!a||a.mode==="040000"));walk(a?.sha||null,b.sha,full);
    }else{
     const f=expected.get(full);ck(label+":exact_addition:"+full,!a&&!!f&&b?.type==="blob"&&b.mode==="100644"&&b.sha===f.git_blob&&b.size===f.bytes,{observed:b,expected:f});
     seen.add(full);
    }
   }
  }
  walk(beforeRoot,afterRoot,"");
  ck(label+":all_listed_files",eq([...seen].sort(),[...expected.keys()].sort()));
  ck(label+":node_count",visited.length===expectedNodes,visited.length);
  return{files:seen.size,nodes:visited.length};
 }
 const whole=J("tree_inputs"),authorClose=J("closure_evidence_prediction");
 const overlay=compareOverlay("candidate",c.parent.tree,candidate.tree.sha,whole.files,29);
 const authorOverlay=compareOverlay("author_closure",candidate.tree.sha,closure.tree.sha,authorClose.files,4);
 ck("71_exact_candidate_additions",whole.files.length===71&&overlay.files===71);
 ck("8_exact_author_evidence_additions",authorClose.files.length===8&&authorOverlay.files===8);
 for(const n of whole.nodes){ck("candidate_predicted_after:"+n.path,eq(norm(trees[n.after_sha]||[]),norm(n.after_entries)));ck("candidate_predicted_before:"+n.path,eq(norm(n.before_sha?trees[n.before_sha]||[]:[]),norm(n.before_entries)));}
 for(const n of authorClose.nodes)ck("author_predicted_after:"+n.path,eq(norm(trees[n.after_sha]||[]),norm(n.after_entries)));
 function resolve(root,path){let sha=root,e;for(const part of path.split("/")){e=(trees[sha]||[]).find(x=>x.path===part);if(!e)return null;sha=e.sha;}return e;}
 const runtimeRows=[...runtime.inherited_bindings,...runtime.new_runtime_files],runtimeSet=new Map(runtimeRows.map(x=>[x.path,x]));
 ck("runtime_scope_116_85_31",runtimeRows.length===116&&runtimeSet.size===116&&runtime.inherited_bindings.length===85&&runtime.new_runtime_files.length===31);
 const sparse=[...T("workflow").matchAll(/^            \/([^\n]+)$/gm)].map(x=>x[1]);
 ck("literal_sparse_inventory",eq(sparse,runtime.selected_paths)&&eq([...runtimeSet.keys()].sort(),[...sparse].sort())&&sparse.length===116);
 for(const row of runtimeRows){const e=resolve(candidate.tree.sha,row.path);ck("current_checkout:"+row.path,!!e&&e.mode==="100644"&&e.type==="blob"&&e.sha===row.git_blob&&e.size===row.bytes,{git_blob:row.git_blob,bytes:row.bytes});}
 for(const row of runtime.inherited_bindings){const e=resolve(c.parent.tree,row.path);ck("inherited_parent:"+row.path,!!e&&e.mode==="100644"&&e.sha===row.git_blob&&e.size===row.bytes);}
 const expectedBaseline=[
  [".github/workflows/research-e8-prefix-clock-crop623-source-prepare01.yml","baseline_workflow"],
  ["research/ci/e8_prefix_clock_crop623_source_prepare01_v1/hosted_primitive_two_prepare.py","baseline_driver"],
  ["research/ci/e8_prefix_clock_crop623_source_prepare01_v1/plan.json","baseline_outer"],
  ["research/ci/e8_prefix_clock_crop623_source_prepare01_v1/STATIC_FILES.json","baseline_static"]];
 for(const[path,key]of expectedBaseline){const e=resolve(baseline.tree.sha,path);ck("deployed_baseline:"+key,e?.sha===m.roles[key].git_blob&&e.mode==="100644"&&e.size===m.roles[key].bytes);}
 const baselineBinding=J("baseline_original_binding"),baselineAdmission=J("baseline_source_admission");
 ck("executed_baseline_producer",eq(baselineBinding.producer,{head:baseline.sha,run:52177884080,job:161348171619,attempt:1}));
 ck("executed_baseline_success_output",baselineBinding.status==="COMPLETE_ORIGINALS_SAVED_AND_WHOLE_TREE_BOUND"&&baselineAdmission.status==="ADMITTED_ACTUAL_FROZEN_SOURCE_ONLY_UNCOMPILED"&&eq(baselineAdmission.actual_input.native_input,outer.accepted_input));
 ck("baseline_originals_consumed",baselineBinding.all_originals_and_own_log==="CONSUMED_FOREVER");
 function defs(text){const starts=[...text.matchAll(/^def ([A-Za-z_][A-Za-z0-9_]*)\([^\n]*\):\r?$/gm)];return starts.map((s,i)=>({name:s[1],header:s[0],start:s.index,end:i+1<starts.length?starts[i+1].index:text.length}));}
 const fd=defs(T("driver")),bd=defs(T("baseline_driver"));
 ck("42_complete_signatures",fd.length===42&&bd.length===42&&eq(fd.map(x=>x.name),api.functions.map(x=>x.name))&&eq(fd.map(x=>x.header),bd.map(x=>x.header)));
 let unchanged=0;
 for(let i=0;i<api.functions.length;i++){
  const f=api.functions[i],a=bd[i],b=fd[i];if(!a||!b){ck("missing_function:"+f.name,false);continue;}
  for(const[which,d,body]of[["baseline",a,T("baseline_driver")],["current",b,T("driver")]]){
   const r=f[which];ck("function_coordinates:"+which+":"+f.name,r.start_utf16===d.start&&r.end_utf16===d.end&&body.slice(d.start,d.end)===r.body);
   ck("function_complete_pin:"+which+":"+f.name,eq(pin(r.body),r.pin));
   ck("function_exact_header:"+which+":"+f.name,f.header===d.header&&r.body.startsWith(f.header+"\n"));
  }
  const same=f.baseline.body===f.current.body;if(same)unchanged++;ck("function_delta_flag:"+f.name,f.whole_unchanged===same);
 }
 ck("35_unchanged_7_explicit_changes",unchanged===35&&eq(api.functions.filter(x=>!x.whole_unchanged).map(x=>x.name),["common","validate_static","build_actual_specification","validate_primitive_plan","prepare","checked_staging","freeze"]));
 for(const key of["driver","workflow"]){
  const item=inv[key];let f=T("baseline_"+key),r=T(key),regions=0;
  for(const g of item.groups){
   ck(key+":before_group:"+g.label,eq(pin(f),g.before_text)&&g.regions.length===g.count);
   let offset=0,last=-1;
   for(const q of g.regions){ck(key+":region_coordinates:"+g.label+":"+q.start,q.start>=last&&q.end===q.start+g.before.length&&q.new_start===q.start+offset&&q.new_end===q.new_start+g.after.length&&f.slice(q.start,q.end)===g.before);last=q.end;offset+=g.after.length-g.before.length;regions++;}
   for(const q of [...g.regions].reverse())f=f.slice(0,q.start)+g.after+f.slice(q.end);
   ck(key+":after_group:"+g.label,eq(pin(f),g.after_text));
  }
  for(const g of [...item.groups].reverse()){
   ck(key+":reverse_group_identity:"+g.label,eq(pin(r),g.after_text));
   for(const q of [...g.regions].reverse()){ck(key+":reverse_region:"+g.label+":"+q.new_start,r.slice(q.new_start,q.new_end)===g.after);r=r.slice(0,q.new_start)+g.before+r.slice(q.new_end);}
   ck(key+":reverse_group_result:"+g.label,eq(pin(r),g.before_text));
  }
  ck(key+":whole_bidirectional",f===T(key)&&r===T("baseline_"+key));ck(key+":group_counts",item.groups.length===(key==="driver"?30:7)&&regions===(key==="driver"?45:51),regions);
 }
 const jk={outer_plan:["baseline_outer","outer"],static_inputs:["baseline_static","static_inputs"],source_descriptor:["baseline_descriptor","closed_source_descriptor"],proof_plan:["baseline_plan","proof_plan"]};
 for(const family of inv.json_families){
  const[oldKey,newKey]=jk[family.label],a=J(oldKey),b=J(newKey);
  const changed=[...new Set([...Object.keys(a),...Object.keys(b)])].filter(k=>!eq(a[k],b[k])||Object.hasOwn(a,k)!==Object.hasOwn(b,k));
  ck("JSON_exact_changed_roots:"+family.label,eq(changed.sort(),family.groups.map(x=>x.key).sort()),changed);
  for(const g of family.groups){ck("JSON_complete_before:"+family.label+":"+g.key,Object.hasOwn(a,g.key)===g.old_present&&(!g.old_present||eq(a[g.key],g.before)));ck("JSON_complete_after:"+family.label+":"+g.key,Object.hasOwn(b,g.key)===g.new_present&&(!g.new_present||eq(b[g.key],g.after)));}
  for(const forward of[true,false]){const obj=JSON.parse(JSON.stringify(forward?a:b));for(const g of family.groups){if(forward?g.new_present:g.old_present)obj[g.key]=forward?g.after:g.before;else delete obj[g.key];}const ordered={};for(const k of forward?family.new_keys:family.old_keys)ordered[k]=obj[k];ck("JSON_full_direction:"+family.label+":"+forward,JSON.stringify(ordered,null,2)+"\n"===T(forward?newKey:oldKey));}
 }
 function literal(name){
  const line=T("driver").split("\n").find(x=>x.startsWith(name+" = "));if(!line)throw Error("missing literal "+name);
  let s=line.slice(name.length+3),out="",i=0;
  while(i<s.length){const ch=s[i];if(ch==='"'){const start=i++;for(;i<s.length;i++){if(s[i]==="\\"){i++;continue;}if(s[i]==='"'){i++;break;}}out+=s.slice(start,i);continue;}
   const w=/^(True|False|None)\b/.exec(s.slice(i));if(w){out+=({True:"true",False:"false",None:"null"})[w[1]];i+=w[1].length;}else{out+=ch;i++;}}
  return JSON.parse(out);
 }
 for(const[name,value]of Object.entries({BRANCH:c.branch,WORKFLOW:c.workflow,C11:c.ci,INPUT_CHECKPOINT:c.checkpoint,STATIC_INPUTS:outer.staging.static_inputs,STAGING:outer.staging,ACCEPTED:outer.accepted_input,TARGET_ORDER:plan.target_order,TARGET_BINDINGS:plan.modules,EXPECTED_COUNTS:plan.target_counts,EXPECTED_SCOPE:plan.scope,SOURCE_CONTROL_BINDINGS:outer.staging.source_control_bindings,NEW_PLAN:c.source_plan_path,LOCAL_BRANCH:c.local_branch,COHORT_ID:c.cohort}))ck("driver_literal:"+name,eq(literal(name),value));
 ck("outer_runtime_unchanged",eq(outer.helpers,oldOuter.helpers)&&eq(outer.artifacts,oldOuter.artifacts)&&eq(outer.source,oldOuter.source)&&eq(outer.original_intake,oldOuter.original_intake)&&eq(outer.accepted_input,oldOuter.accepted_input)&&eq(outer.limits,oldOuter.limits));
 ck("runner_bound_exactly",outer.runner.path===c.ci+"/hosted_primitive_two_prepare.py"&&outer.runner.sha256===m.roles.driver.sha256&&outer.runner.bytes===m.roles.driver.bytes);
 ck("workflow_digest",T("workflow").includes("FOUNDATION_PLAN_SHA256: '"+m.roles.outer.sha256+"'"));
 ck("checkout_literal_agrees",T("driver").includes('repo == controls / "e8-seven-sixteen-crop623-checkout"')&&T("workflow").includes("path: e8-seven-sixteen-crop623-checkout")&&[...T("workflow").matchAll(/--source-repo "\$GITHUB_WORKSPACE\/([^"]+)"/g)].every(x=>x[1]==="e8-seven-sixteen-crop623-checkout")&&[...T("workflow").matchAll(/--source-repo "/g)].length===3);
 ck("workflow_first_attempt_and_push",T("workflow").includes("assert os.environ['GITHUB_RUN_ATTEMPT']=='1'")&&T("workflow").includes("assert os.environ['GITHUB_EVENT_NAME']=='push'")&&T("driver").includes('need(os.environ.get("GITHUB_RUN_ATTEMPT") == "1"'));
 ck("workflow_preserve_and_receipt_gate",T("workflow").includes("cancel-in-progress: false")&&T("workflow").includes('test "$RESTORE_OUTCOME" = success')&&T("workflow").includes('test "$PREPARE_OUTCOME" = success')&&T("workflow").includes('test "$FREEZE_OUTCOME" = success')&&T("workflow").includes('test "$ARCHIVE_OUTCOME" = success')&&T("workflow").includes('test "$RECEIPT_OUTCOME" = success'));
 ck("workflow_zero_proof_flags",T("workflow").includes("proof_actions=0,runtime_downloads=0,original_accepted_proofs_retried=False,original_intake_main_calls=0,new_targets_uncompiled=True,new_acceptance_claimed=False"));
 ck("read_only_workflow_permissions",T("workflow").includes("permissions:\n  contents: read\n  actions: read")&&!/\b(?:git push|workflow_dispatch|pull_request_target)\b/.test(T("workflow")));
 ck("unchanged_resource_caps",eq(outer.limits,{address_space_bytes:8589934592,cpu_affinity_count:1,cpu_seconds:1200,wall_seconds:1260})&&T("workflow").includes("timeout-minutes: 100")&&[...T("workflow").matchAll(/1260s python3/g)].length===3);
 for(const[key,role]of Object.entries({base_parts:"base_parts",base_content:"base_content",delta_parts:"delta_parts",delta_content:"delta_content"})){const b=outer.helpers[key];ck("helper_exact_body:"+key,m.payloads.some(x=>x.path===b.path&&x.pin.git_blob===m.roles[role].git_blob&&x.pin.sha256===b.sha256&&x.pin.bytes===b.bytes));}
 for(const row of outer.staging.source_control_bindings){const f=m.payloads.find(x=>x.path===row.control_path);ck("installed_control_selected:"+row.role,!!f&&f.pin.sha256===row.sha256&&f.pin.bytes===row.bytes&&runtimeSet.has(row.control_path));}
 ck("seven_unchanged_installed_controls",eq(outer.staging.source_control_bindings,oldOuter.staging.source_control_bindings)&&outer.staging.source_control_bindings.length===7);
 ck("current_c458_and_48add",m.roles.input_validator.git_blob==="c45838dcea434ff52728e78acfd5a5039999550d"&&m.roles.delta_content.git_blob==="48add92f70cab692fe1da801a2eaf7677b4e9805"&&outer.staging.native_result_intake.sha256===m.roles.input_validator.sha256);
 ck("historical_ebb307_retained",outer.staging.historical_Crop_native_result_intake.git_blob==="ea5b53ba4df14b96149687affd4cd36ce0b9162e"&&runtimeSet.has(c.checkpoint+"/bundle/history/intake_after_scalar_moving622_ebb307.py")&&plan.historical_Crop_native_required_result_intake.sha256==="ebb3076341e7c565131e893d14e77f4d9577433e9edb264465c7ba8bb1afcbc2");
 ck("no_df79_restore_substitution",outer.helpers.delta_content.sha256===oldOuter.helpers.delta_content.sha256&&api.functions.find(x=>x.name==="restore").whole_unchanged&&api.functions.find(x=>x.name==="original_recovered").whole_unchanged);
 for(const kind of["base","delta"]){
  const item=outer.artifacts[kind],row=m.payloads.find(x=>x.path===item.parts_manifest.path),p=JSON.parse(txt[row.pin.git_blob]);
  let offset=0;for(const part of p.parts){const path=kind==="base"?item.parts_manifest.path.slice(0,item.parts_manifest.path.lastIndexOf("/")+1)+part.path:part.path,r=runtimeSet.get(path);ck("saved_part_selected:"+kind+":"+offset,!!r&&r.opaque===true&&r.bytes===part.bytes&&r.sha256===part.sha256&&(!part.git_blob_sha||r.git_blob===part.git_blob_sha)&&(!Object.hasOwn(part,"offset")||part.offset===offset));offset+=part.bytes;}
  ck("saved_part_total:"+kind,offset===item.archive.bytes&&(p.archive_sha256||p.original_member_sha256)===item.archive.sha256);
 }
 ck("one_source_two_endpoints",eq(plan.target_order,[c.module])&&Object.keys(plan.modules).length===1&&plan.target_counts.modules===1&&plan.target_counts.printed_endpoints===2&&spec.scope.target_count===1&&spec.scope.endpoint_count===2);
 ck("source_exact_root_reviewed",eq(pin(source),sa.source)&&eq(J("source_review").source,sa.source)&&J("source_review").status==="PASS_SOURCE_GENUINE_CLOSED_UNCOMPILED"&&J("source_review").verification.total===2065);
 ck("source_review_bound_by_descriptor",eq(spec.current_source_review,m.roles.source_review)&&eq(spec.current_source_custody,m.roles.source_custody)&&eq(spec.current_source_checks,m.roles.source_checks));
 ck("accepted_crop_import_only",eq(sa.imports,["P196.NeutralNineCap.EightBulkLeftBoundaryCropClock"])&&eq(plan.modules[c.module].imports,sa.imports));
 ck("source_option_lines",eq([...source.matchAll(/^set_option .+$/gm)].map(x=>x[0]),plan.modules[c.module].options));
 let ns=null,printed=[],namespaceCount=0,endCount=0;
 for(const line of source.split("\n")){let x;if(x=/^\s*namespace\s+(\S+)\s*$/.exec(line)){ck("namespace_open",ns===null&&x[1]===c.namespace);ns=x[1];namespaceCount++;}else if(x=/^\s*end\s+(\S+)\s*$/.exec(line)){ck("namespace_close",ns===x[1]);ns=null;endCount++;}else if(x=/^\s*#print\s+axioms\s+(\S+)\s*$/.exec(line)){const full=x[1].includes(".")?x[1]:ns+"."+x[1];ck("actual_scoped_endpoint:"+x[1],ns===c.namespace&&full.startsWith(c.namespace+".")&&/^[A-Za-z_][A-Za-z0-9_]*$/.test(full.slice(c.namespace.length+1)));printed.push(full);}else if(/^\s*#print\b/.test(line))ck("unsupported_print",false);}
 ck("exact_namespace_and_endpoints",namespaceCount===1&&endCount===1&&ns===null&&eq(printed,plan.modules[c.module].endpoints)&&new Set(printed).size===2);
 ck("source_forbidden_token_guard",!/\b(sorry|admit|axiom|native_decide|implemented_by)\b/.test(source)&&T("driver").includes('r"\\b(sorry|admit|axiom|native_decide|implemented_by)\\b"'));
 for(const d of sa.declarations){ck("own_source_span:"+d.name,source.slice(d.start_utf16,d.end_utf16)===d.definition&&source.slice(d.start_utf16,d.type_end_utf16)===d.header&&eq(pin(d.definition),d.definition_pin)&&eq(pin(d.header),d.header_pin));}
 for(const p of sa.public_types){ck("public_type:"+p.name,source.slice(p.start_utf16,p.end_utf16)===p.statement&&eq(pin(p.statement),p.pin)&&T("historical_source").includes(p.statement));}
 ck("complete_two_type_projection",eq(sa.public_types.map(x=>x.statement),spec.targets[0].intended_types.map(x=>x.source_header))&&eq(sa.public_types.map(x=>x.name),plan.modules[c.module].endpoints));
 ck("single_actual_crop623_input",Object.keys(actual).length===623&&outer.accepted_input.pairs===623&&m.roles.actual_map.sha256===outer.accepted_input.modules_sha256&&eq(complete.input,outer.accepted_input)&&complete.canonical_map_created===false);
 const crop="P196.NeutralNineCap.EightBulkLeftBoundaryCropClock";
 ck("original622_plus_only_crop",Object.keys(oldMap).length===622&&eq(Object.keys(actual).filter(x=>!(x in oldMap)),[crop]));
 for(const[name,row]of Object.entries(oldMap))ck("complete_original_record:"+name,eq(actual[name],row));
 for(const[name,row]of Object.entries(complete.records))ck("complete_current_required_record:"+name,eq(actual[name],row));
 const seen=new Set();function visit(name){if(seen.has(name))return;seen.add(name);if(!actual[name]){ck("missing_actual_import:"+name,false);return;}for(const ch of actual[name].imports)if(ch.startsWith("P196."))visit(ch);}
 for(const name of plan.modules[c.module].imports)visit(name);
 ck("exact_dependency_closure101",seen.size===101&&eq([...seen].sort(),Object.keys(complete.records).sort())&&eq([...seen].sort(),outer.staging.required_project_dependency_names));
 ck("no_pending_provider_or_recompile",eq(spec.scope.same_cohort_imports,[])&&eq(outer.staging.same_cohort_imports,[])&&eq(spec.scope.pending_external_source_dependencies,[])&&!seen.has(c.module)&&!(c.module in actual)&&plan.scope.accepted_sources_recompiled===false&&plan.scope.accepted_sources_replayed===false);
 const deps=J("source_dependencies");
 ck("required_records_match_source_closure",eq(complete.records,{...deps.original100_records,[crop]:deps.accepted_crop.complete_record})&&deps.accepted_dependency_count===101&&deps.pending_provider_count===0);
 for(const s of sa.supplier_sources){const b=txt[s.source.git_blob];ck("supplier_complete_accepted_source:"+s.module,typeof b==="string"&&eq(pin(b),s.source)&&actual[s.module].source_sha256===s.source.sha256);}
 for(const d of sa.consumed_supplier_spans){const s=sa.supplier_sources.find(s=>s.module===d.module),b=txt[s.source.git_blob];ck("supplier_exact_span:"+d.module+"."+d.name,b.slice(d.start_utf16,d.end_utf16)===d.definition&&b.slice(d.start_utf16,d.type_end_utf16)===d.header&&eq(pin(d.definition),d.definition_pin)&&eq(pin(d.header),d.header_pin));}
 const oldEvidence=oldPlan.evidence,newEvidence=plan.evidence;
 ck("evidence_and_support_counts",oldEvidence.length===465&&newEvidence.length===489&&oldPlan.support_files.length===21&&plan.support_files.length===28);
 for(let i=0;i<oldEvidence.length;i++)ck("unchanged_original_evidence:"+i,eq(oldEvidence[i],newEvidence[i]));
 for(let i=0;i<oldPlan.support_files.length;i++)ck("unchanged_original_support:"+i,eq(oldPlan.support_files[i],plan.support_files[i]));
 const strips=rows=>rows.map(({path,sha256,bytes})=>({path,sha256,bytes}));
 ck("exact_evidence_append",eq(newEvidence.slice(465),strips([...outer.staging.evidence_copies,...outer.staging.actual_metadata])));
 ck("exact_support_append",eq(plan.support_files.slice(21),strips(outer.staging.source_control_bindings)));
 ck("static_bundle_count23",staticInput.bundle_file_count===23&&staticInput.bundle_files.length===23&&outer.staging.original_bundle_members===23);
 let total=0;for(const row of staticInput.bundle_files){const full=c.checkpoint+"/"+row.path,r=m.payloads.find(x=>x.path===full);ck("bundle_body:"+row.path,!!r&&r.pin.sha256===row.sha256&&r.pin.bytes===row.bytes&&runtimeSet.has(full));total+=row.bytes;}ck("bundle_byte_total",total===staticInput.bundle_bytes);
 const writes=[...Object.values(plan.modules).map(x=>x.path),c.source_plan_path,...outer.staging.evidence_copies.map(x=>x.path),...outer.staging.actual_metadata.map(x=>x.path)];
 ck("fresh_write_counts26plus7",writes.length===26&&new Set(writes).size===26&&outer.staging.fresh_data_write_count===26&&outer.staging.fresh_write_count===33&&new Set([...writes,...outer.staging.source_control_bindings.map(x=>x.path)]).size===33);
 ck("strict_freeze_preservation_guards",T("driver").includes('need(not os.path.lexists(object_path), "New target object already exists')&&T("driver").includes('need(not os.path.lexists(destination), "Preserve every existing source or evidence destination')&&T("driver").includes('need(git_status(c, "exact-staged-inputs") == {item["path"]: "??" for item in writes}')&&T("driver").includes('record["writes"] == expected_writes'));
 ck("future_actuals_remain_null",Object.values(contract.source_freeze_actuals).every(x=>x===null)&&contract.native_result===null&&spec.actual_source_freeze===null&&spec.native_result===null);
 const manifest=J("author_manifest"),custody=J("author_custody");
 ck("all76_primary_payloads",manifest.primary_payload_count===76&&manifest.artifacts.length===76&&manifest.primary_bytes===9695021&&manifest.artifacts.reduce((a,x)=>a+x.bytes,0)===9695021);
 for(const row of manifest.artifacts)ck("author_full_inventory:"+row.path,m.payloads.some(x=>x.kind==="complete_author_primary"&&x.path===row.path&&eq(x.pin,{git_blob:row.git_blob,sha256:row.sha256,bytes:row.bytes})));
 ck("author_custody_binding",eq(custody.manifest,m.roles.author_manifest)&&eq(custody.packet,m.roles.author_packet)&&custody.primary_payload_count===76&&custody.primary_bytes===9695021&&custody.source_status==="UNCOMPILED"&&custody.accepted===false);
 ck("review_actions_read_only",Object.values(m.actions).every(x=>x===0)&&meta.original_requests===0&&meta.opaque_body_reads===0&&meta.local_source_commit_reads===0);
 return{schema:"p196.e8.leading716-preparation.genuine-independent-checks.v1",status:checks.every(x=>x.pass)?"PASS_COMPLETE_CONTROLS_CUSTODY":"FAIL_REVIEW_REQUIRED",subject:{candidate:candidate.sha,tree:candidate.tree.sha,parent:c.parent.commit,source:m.roles.current_source},check_count:checks.length,pass_count:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),checks,counts:{canonical_trees:Object.keys(trees).length,ordinary_bodies:bodyPins.size,primary_payloads:76,changed_candidate_nodes:overlay.nodes,added_candidate_files:overlay.files,runtime_leaves:116,signatures:42,unchanged_functions:unchanged,accepted_suppliers:101,target_modules:1,endpoints:2},source_status:"UNCOMPILED",actual_source_freeze:null,native_result:null,original_requests:0,opaque_reads:0,local_source_commit_reads:0,runtime_calls:0,ref_actions:0};
}
