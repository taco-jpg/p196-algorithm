// Static current32 integration. No Python/native/network/source entries.
function checkFamilyRepairFourIntegration(B,H,U){
 const J=k=>JSON.parse(B[k].text),m=J("manifest"),c=J("catalog"),p=J("providers"),spec=J("target_specs"),drivers=J("driver_specs"),budget=J("budget"),meta=J("control_metadata"),F=U.pythonFunctionSpans(B.controller.text);
 const canon=v=>Array.isArray(v)?v.map(canon):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,canon(v[k])])):v,eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b)),clone=x=>JSON.parse(JSON.stringify(x));
 const checks=[],negatives=[],ck=(label,a,b=true)=>{const pass=eq(a,b);checks.push({label,pass});if(!pass)throw Error(label);};
 const ids=c.sources.map(t=>t.source_identity.git_blob),rows=[...p.accepted_pairs,...p.compiled_proof_providers],selected=new Map(c.sources.map((t,i)=>[t.module,{t,index:i+1}])),initial=new Map(rows.map(t=>[t.module,t]));
 ck("four exact selected source identities",ids,["0692c93f15b5126aa19731925ed20be868b6da77","c41e3172ca2f2e0df5b23d9ebc7ed01612d0146a","2cdea3cdf22c084f1923c41770e45eb50d04a9cd","2bbb2ad5dcc60e70531c8ede6a1fa94e553d99a2"]);
 ck("copied cardinalities",[p.count,p.accepted_pairs.length,p.compiled_proof_providers.length,p.native_inline_providers.length,p.donors.length],[32,12,20,0,0]);
 ck("source/type/audit vectors",[c.source_count,c.copied_context_count,c.imported_full_type_vector,c.audit_vector,c.imported_audit_vector],[4,32,[9,8,3,6],[5,8,3,3],[5,8,3,3]]);
 ck("unique copy modules",initial.size,32);
 ck("sole selected edge4<-1",c.selected_target_dependencies,[{consumer_index:4,provider_index:1,module:spec[0].module,source:spec[0].source,required_status:"REQUIRE_FULL_PASS"}]);
 for(const [key,name]of [["controller_identity","controller"],["source_catalog","catalog"],["provider_catalog","providers"],["launcher_identity","launcher"],["action_identity","action"],["workflow_identity","workflow"]])ck("manifest "+name,m[key],H(B[name].text));
 ck("source review map",m.review_evidence.source_review,J("source_review_map"));
 for(const [name,key]of [["TARGET_SPECS","target_specs"],["TYPED_DRIVER_SPECS","driver_specs"],["SOURCE_REVIEW_SPEC","source_review_map"]])ck("embedded "+name,U.pythonJSONConstant(B.controller.text,name).value,J(key));
 ck("owner/prefix/claim",[m.owner_anchor,m.prefix,m.claim_marker],[8308936759,meta.prefix,meta.claim]);
 const oldF=U.pythonFunctionSpans(B.basis_controller.text);
 ck("91 current and88 basis declarations",[Object.keys(F).length,Object.keys(oldF).length],[91,88]);
 ck("eight live bodies adapted",Object.keys(F).filter(k=>oldF[k]&&F[k].text!==oldF[k].text),["preflight","upload_package","preserve_initial_context","root_file_creation_authority","await_root_bindings","main","validate_legacy_copy_catalog","hydrate_providers"]);
 ck("three added function declarations",Object.keys(F).filter(k=>!oldF[k]),["validate_original30_copy_authority","validate_repair_parent_originals","validate_repair_parent_physical_copies"]);
 ck("80 inherited complete function bodies literal",Object.keys(F).filter(k=>oldF[k]&&F[k].text===oldF[k].text).length,80);
 const oldp=J("basis_providers"),oldrows=[...oldp.accepted_pairs,...oldp.compiled_proof_providers];
 ck("literal first30 complete copy rows",rows.slice(0,30),oldrows);
 ck("exact appended accepted parents",rows.slice(30),J("parent_rows"));
 ck("whole current30 selector donor",F.validate_original30_copy_authority.text,B.original30_selector.text+"\n");
 ck("whole original pair helper",F.validate_repair_parent_originals.text,B.original_helper.text+"\n");
 ck("whole physical pair helper",F.validate_repair_parent_physical_copies.text,B.physical_helper.text+"\n");
 ck("whole current32 selector",F.validate_legacy_copy_catalog.text,B.current32_selector.text);
 ck("Root scoped helper review",m.review_evidence.repair_parent_scoped_Root_review,B.helper_Root_peer.identity);
 ck("selector qualification order",["available = validate_original30_copy_authority()","original = validate_repair_parent_originals(available)","validate_repair_parent_physical_copies(original)","if REPAIR_PARENT_COPIES_VALIDATED is not True:","available.update(p[\"module\"] for p in REPAIR_PARENT_PROVIDER_SPECS)"].map(x=>F.validate_legacy_copy_catalog.text.indexOf(x)).every((v,i,a)=>v>=0&&(i===0||v>a[i-1])));
 for(const name of ["REPAIR_PARENT_ORIGINAL_PINS","REPAIR_PARENT_PHYSICAL_PINS","REPAIR_PARENT_COPY_POLICY_PIN","REPAIR_PARENT_COPY_POLICY","REPAIR_PARENT_PROVIDER_SPECS","CURRENT32_COPY_AUTHORITY_PINS","CURRENT32_PROVIDER_SPECS","ORIGINAL30_MANIFEST","ORIGINAL30_AUTHORITY_CATALOG","REPAIR_PARENT_COPIES_VALIDATED"])ck("one current global assignment "+name,Array.from(B.controller.text.matchAll(new RegExp("^"+name+"\\s*=","gm"))).length,1);
 ck("helper complete embedded original pins",U.pythonJSONConstant(B.controller.text,"REPAIR_PARENT_ORIGINAL_PINS").value,J("helper_input_map").original_records);
 ck("helper complete embedded physical pins",U.pythonJSONConstant(B.controller.text,"REPAIR_PARENT_PHYSICAL_PINS").value,J("physical_pins"));
 ck("literal historical policy",U.pythonJSONConstant(B.controller.text,"REPAIR_PARENT_COPY_POLICY").value,J("parent_policy"));
 ck("exact current32 concatenation",B.controller.text.includes("CURRENT32_PROVIDER_SPECS = FAMILY_CURRENT_PROVIDER_SPECS + REPAIR_PARENT_PROVIDER_SPECS\n"));
 ck("exact current32 embedded rows",U.pythonJSONConstant(B.controller.text,"FAMILY_CURRENT_PROVIDER_SPECS").value.concat(U.pythonJSONConstant(B.controller.text,"REPAIR_PARENT_PROVIDER_SPECS").value),rows);
 ck("manifest current32 catalogue authorities",m.provider_policy.authorities,p.authorities);
 ck("zero replay copied model",[m.provider_policy.count,m.provider_policy.required_union,m.provider_policy.retained_unused,m.provider_policy.full_union_after_all_selected_PASS],[32,32,0,36]);
 const union=J("union"),projection=rows.map(r=>Object.fromEntries(["module","source","object","imports"].map(k=>[k,r[k]])));
 ck("exact union projection",union.ordered_owners,projection);ck("exact current32 closure",[union.count,union.required_union,union.unused_providers,p.project_edges.length],[32,32,0,40]);
 ck("original consumed and held subjects excluded",JSON.parse(B.basis_catalog.text).sources.every(t=>m.excluded_prior_source_ids.includes(t.source_identity.git_blob)));
 ck("exact measured original history",m.review_evidence.measured_predecessor_evidence,B.history.identity);
 ck("literal driver builder",F.build_imported_audit.text.includes('return driver["text"]')&&F.build_imported_audit.text.includes('target["full_imported_type_assertions"] != driver["full_type_assertions"]'));
 const seen=new Set(rows.map(r=>r.module)),seenHashes=new Set(),protectedIds=new Set([...m.never_enter_source_ids,...m.legacy_unknown_source_ids,...m.excluded_prior_source_ids,...rows.map(r=>r.source.git_blob)]);
 for(let i=0;i<4;i++){
  const t=c.sources[i],s=spec[i],d=drivers[t.module],n="source"+(i+1)+" ";
  ck(n+"full source bytes",H(t.full_source_utf8),t.source_identity);
  ck(n+"whole source/spec tuple",[t.module,t.source_identity,t.exact_ordered_audit_names,t.verification_scope,t.proof_claim,t.predecessor,t.original_catalog_sequence,t.full_topological_sequence],[s.module,s.source,s.audits,s.verification_scope,s.proof_claim,s.predecessor,null,i+1]);
  ck(n+"fresh selected native0",[t.entry_kind,t.native_entries_at_preparation,seen.has(t.module),seenHashes.has(t.source_identity.git_blob),protectedIds.has(t.source_identity.git_blob)],["FRESH_ORIGINAL_FIRST_COMPILATION",0,false,false,false]);
  ck(n+"literal imports/path",[Array.from(t.full_source_utf8.matchAll(/^import\s+(\S+)\s*$/gm),x=>x[1]),t.imports,t.relative_source],[s.imports,s.imports,t.module.replaceAll(".","/")+".lean"]);
  ck(n+"topological import availability",t.imports.filter(x=>x.startsWith("P196.")).every(x=>seen.has(x)));
  const directives=Array.from(t.full_source_utf8.matchAll(/^\s*(#print\s+axioms\s+\S+)\s*$/gm),x=>x[1]);
  ck(n+"grouped directives without LF",directives,t.literal_audit_directives);
  ck(n+"public audit counts",[directives.length,t.expected_audit_count,t.audit_bindings.length,t.audit_bindings.every(x=>x.declaration_visibility==="public")],[s.audits.length,s.audits.length,s.audits.length,true]);
  ck(n+"literal binding directives",t.audit_bindings.map(x=>x.source_directive),directives);
  ck(n+"driver full bytes",H(t.imported_audit_source_utf8),t.imported_audit_source_identity);
  ck(n+"all builder tuple comparisons",[t.audit_bindings,t.expected_imported_audit_count,t.exact_ordered_imported_audit_names,t.imported_api_bindings,t.imported_type_check_names,t.full_imported_type_assertions,t.imported_audit_source_utf8,t.imported_audit_source_identity,t.data_only],[d.bindings,s.imported_audits.length,s.imported_audits,[],s.type_checks,d.full_type_assertions,d.text,d.identity,s.data_only]);
  ck(n+"complete assertion spec",t.full_imported_type_assertions,s.full_imported_type_assertions);
  ck(n+"full type names",t.full_imported_type_assertions.map(x=>x.name),s.type_checks);
  ck(n+"full type command identities",t.full_imported_type_assertions.every(x=>eq(H(x.command),x.command_identity)&&eq(H(x.header),x.header_identity)&&d.text.includes(x.command)));
  const nss=Array.from(d.text.matchAll(/^namespace\s+(\S+)\s*$/gm),x=>x[1]);
  const imported=Array.from(d.text.matchAll(/^\s*#print\s+axioms\s+(\S+)\s*$/gm),x=>x[1]).map(x=>x.includes(".")?x:nss.length===1?nss[0]+"."+x:x);
  ck(n+"actual imported wrapper namespaces",imported,s.imported_audits);
  ck(n+"diagnostic exact whitelist",[Array.from(t.full_source_utf8.matchAll(/^[ \t]*(#check[^\r\n]*)$/gm),x=>x[1]),t.literal_diagnostic_directives,t.ordered_diagnostic_names],[s.diagnostic_directives,s.diagnostic_directives,s.diagnostic_names]);
  ck(n+"inherited source scanner",/\b(sorry|admit|native_decide|unsafe|run_cmd|run_elab|implemented_by|axiom)\b/.test(t.full_source_utf8)||/^\s*#(?:eval|reduce)\b/m.test(t.full_source_utf8),false);
  seen.add(t.module);seenHashes.add(t.source_identity.git_blob);
 }
 ck("flattened inline names",c.ordered_inline_audits,c.sources.flatMap(t=>t.exact_ordered_audit_names));ck("flattened imported names",c.ordered_imported_audits,c.sources.flatMap(t=>t.exact_ordered_imported_audit_names));ck("final union cardinality",seen.size,36);
 ck("actual preflight len4",F.preflight.text.includes('len(TARGETS) != 4 or len(TARGET_SPECS) != 4'));
 ck("actual hydration/wait len32",F.hydrate_providers.text.includes("len(PROVIDER_PINS) != 32 or len(INITIAL_PROVIDER_MODULES) != 32")&&F.await_root_bindings.text.includes("len(INITIAL_PROVIDER_MODULES) != 32"));
 ck("hydration selects only current32 rows",F.hydrate_providers.text.includes("enumerate(CURRENT32_PROVIDER_SPECS, 1)"));
 const cap=Number(F.root_file_creation_authority.text.match(/if len\(ids\) > (\d+)/)[1]);ck("actual Python admission cap",cap,4);
 ck("actual unique/selected ID guard",F.root_file_creation_authority.text.includes('len(ids) != len(set(ids)) or any(source not in TARGET_SOURCES for source in ids)'));
 for(const name of [...new Set(B.controller.text.match(/\bORIGINAL[A-Z0-9_]*_CATALOG_PIN\b/g)||[])])ck("one assignment "+name,Array.from(B.controller.text.matchAll(new RegExp("^"+name+"\\s*=","gm"))).length,1);
 const render=Function(B.renderer.text+";return renderFamilyRepairFourAuthority;")();
 const frozen=clone(m);frozen.status="ROOT_FROZEN_FOR_ONE_EXECUTION";frozen.review_evidence.current_distinct_control_review={git_blob:"1".repeat(40),bytes:1,sha256:"1".repeat(64),fixture_only:true};frozen.review_evidence.Root_freeze_review={git_blob:"2".repeat(40),bytes:1,sha256:"2".repeat(64),fixture_only:true};
 const mt=JSON.stringify(frozen,null,2)+"\n",mid=H(mt),run={id:900001,run_attempt:1,status:"in_progress",event:"push",head_branch:"main",repository:{full_name:m.repository},path:m.workflow_path,workflow_id:900002,head_sha:"3".repeat(40)},jobs={total_count:1,jobs:[{id:900003,run_id:900001,status:"in_progress",name:m.workflow_job_name,head_sha:"3".repeat(40)}]};
 const artifact=(id,suffix)=>({id,expired:false,workflow_run:{id:run.id,head_sha:run.head_sha},name:meta.stem+"-"+run.id+"-"+suffix});
 const input={prepared_manifest:m,manifest:frozen,manifest_utf8:mt,manifest_identity:mid,catalog:c,catalog_utf8:B.catalog.text,providers:p,provider_catalog_utf8:B.providers.text,run,jobs,probe:artifact(900004,"audit-probe"),context:artifact(900005,"initial-context-metadata")};
 const first=render(input,H);ck("actual renderer four files/no actions",[first.files.length,first.repository_mutations_performed,first.native_processes_performed],[4,0,0]);
 const fields=["schema","status","repository","branch","run_id","run_attempt","head","workflow_id","workflow_path","job_id","job_name","owner_anchor","claim_marker","manifest","controller","source_catalog","provider_catalog","module","source","ordered_audits","verification_scope","proof_claim","max_original_compiler_entries","probe_artifact","initial_context_artifact","direct_project_dependency_plan","fresh_dependency_policy","excluded_prior_sources","prior_http403_not_resolved_or_retried","root_create_only_file_required","global_entry_path"].sort();
 // Exact root_binding_expected/direct_dependency_plan translation, using genuine source metadata and synthetic run authority.
 for(let i=0;i<4;i++){
  const t=spec[i],f=first.files[i],path=m.global_source_entry_prefix+"/"+t.source.git_blob+".json",plan=t.imports.filter(x=>x.startsWith("P196.")).map(module=>{if(initial.has(module)){const r=initial.get(module);return{kind:"COPIED_EXACT_PROVIDER",module,source:r.source,object:r.object};}const q=selected.get(module);if(!q||q.index>=i+1)throw Error("forward edge");return{kind:"PLANNED_EARLIER_FRESH_TARGET",module,source:q.t.source_identity,target_index:q.index,ordered_audits:q.t.exact_ordered_audit_names,verification_scope:q.t.verification_scope,required_status:"REQUIRE_FULL_PASS",object_resolution:"CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY"};});
  const expected={schema:"FFBA_ROOT_CONNECTOR_CONDITIONAL_SOURCE_FILE_BINDING_V2",status:"ROOT_CREATE_ONLY_RESERVED_FOR_THIS_RUN_ATTEMPT",repository:m.repository,branch:m.branch,run_id:String(run.id),run_attempt:1,head:run.head_sha,workflow_id:run.workflow_id,workflow_path:m.workflow_path,job_id:jobs.jobs[0].id,job_name:m.workflow_job_name,owner_anchor:m.owner_anchor,claim_marker:m.claim_marker,manifest:mid,controller:m.controller_identity,source_catalog:m.source_catalog,provider_catalog:m.provider_catalog,module:t.module,source:t.source,ordered_audits:t.audits,verification_scope:t.verification_scope,proof_claim:t.proof_claim,max_original_compiler_entries:1,probe_artifact:input.probe.id,initial_context_artifact:input.context.id,direct_project_dependency_plan:plan,fresh_dependency_policy:m.fresh_dependency_policy,excluded_prior_sources:m.excluded_prior_source_ids,prior_http403_not_resolved_or_retried:true,root_create_only_file_required:true,global_entry_path:path};
  ck("binding"+(i+1)+" exact31 fields",Object.keys(f.binding).sort(),fields);ck("binding"+(i+1)+" Python constructor translation",f.binding,expected);ck("binding"+(i+1)+" UTF8/scalar types",[JSON.parse(f.content_utf8),H(f.content_utf8),f.path,typeof f.binding.run_id,typeof f.binding.run_attempt],[expected,f.content_identity,path,"string","number"]);
 }
 input.original_successes=first.files.map((f,i)=>{const commit=String(i+4).repeat(40);return{source_git_blob:ids[i],tool:"mcp__codex_apps__github_create_file",arguments:{repository_full_name:m.repository,branch:"main",path:f.path,message:"SYNTHETIC STATIC FIXTURE ONLY",content:f.content_utf8},original_response:{isError:false,structuredContent:{commit_sha:commit}},full_creation_commit:{sha:commit,parents:[{sha:"8".repeat(40)}],files:[{filename:f.path,status:"added",sha:f.content_identity.git_blob}]}};});
 const output=render(input,H),admission=output.admission;
 ck("actual renderer seven-field admission",Object.keys(admission).sort(),["schema","repository","run_id","run_attempt","head","manifest","entries"].sort());ck("renderer four successes vs Python cap",admission.entries.length,cap);
 ck("unique raw delimiters",[(output.raw_admission.match(/<!-- FFBA_ROOT_QUIET_GAP_FAMILY_REPAIR02_FOUR_CURRENT32_FIRST_ENTRY_ADMISSIONS_V1 -->/g)||[]).length,(output.raw_admission.match(/<!-- \/FFBA_ROOT_QUIET_GAP_FAMILY_REPAIR02_FOUR_CURRENT32_FIRST_ENTRY_ADMISSIONS_V1 -->/g)||[]).length,output.raw_admission.includes(String.fromCharCode(96).repeat(3))],[1,1,false]);
 function pyAdmission(q,i){
  if(!eq(Object.keys(q).sort(),["schema","repository","run_id","run_attempt","head","manifest","entries"].sort())||typeof q.run_id!=="string"||!Number.isInteger(q.run_attempt)||!Array.isArray(q.entries))throw Error("typed7");
  if(q.schema!==meta.admission||q.repository!==m.repository||q.run_id!==String(run.id)||q.run_attempt!==1||q.head!==run.head_sha||!eq(q.manifest,mid))throw Error("run");
  const got=q.entries.map(e=>e.source_git_blob);if(got.length>cap||got.length!==new Set(got).size||got.some(x=>!ids.includes(x)))throw Error("ids");
  const match=q.entries.filter(e=>e.source_git_blob===ids[i]);if(match.length!==1)throw Error("match");
  const e=match[0],f=first.files[i],commit=input.original_successes[i].full_creation_commit,req={repository_full_name:m.repository,branch:"main",path:f.path,content_identity:f.content_identity,sha_argument_supplied:false};
  if(e.tool!=="mcp__codex_apps__github_create_file"||!eq(e.request,req)||e.response_disposition!=="ORIGINAL_SUCCESS_RESULT_COLLECTED"||!eq(Object.keys(e.response),["commit_sha"])||!/^[0-9a-f]{40}$/.test(e.response.commit_sha))throw Error("create");
  if(commit.sha!==e.response.commit_sha||commit.parents.length!==1||commit.files.length!==1||commit.files[0].filename!==f.path||commit.files[0].status!=="added"||commit.files[0].sha!==f.content_identity.git_blob)throw Error("solecommit");return true;
 }
 for(let i=0;i<4;i++)ck("Python admission accepts actual rendered target"+(i+1),pyAdmission(admission,i));
 function reject(label,fn){let rejected=false;try{fn();}catch(e){rejected=true;}negatives.push({label,rejected});if(!rejected)throw Error("Accepted negative "+label);}
 function alter(label,fn){const q=clone(input);fn(q);reject(label,()=>render(q,H));}
 alter("owner frozen-field mutation",q=>{q.manifest.owner_anchor=8297535583;q.manifest_utf8=JSON.stringify(q.manifest,null,2)+"\n";q.manifest_identity=H(q.manifest_utf8);});
 alter("second attempt",q=>q.run.run_attempt=2);alter("wrong workflow",q=>q.run.path="other.yml");alter("wrong job head",q=>q.jobs.jobs[0].head_sha="a".repeat(40));alter("old artifact stem",q=>q.probe.name=q.probe.name.replace("four","three"));alter("expired context",q=>q.context.expired=true);
 alter("manifest bytes",q=>q.manifest_utf8+=" ");alter("catalog bytes",q=>q.catalog_utf8+=" ");alter("provider bytes",q=>q.provider_catalog_utf8+=" ");alter("three successes",q=>q.original_successes.pop());alter("five successes",q=>q.original_successes.push(q.original_successes[0]));alter("duplicate source",q=>q.original_successes[3].source_git_blob=ids[0]);alter("overwrite SHA",q=>q.original_successes[0].arguments.sha="a".repeat(40));alter("wrong content",q=>q.original_successes[0].arguments.content+=" ");alter("unsupported success",q=>q.original_successes[0].original_response.structuredContent.sha="a".repeat(40));alter("multi-file commit",q=>q.original_successes[0].full_creation_commit.files.push(q.original_successes[0].full_creation_commit.files[0]));alter("modified file",q=>q.original_successes[0].full_creation_commit.files[0].status="modified");
 for(const [label,fn]of [["Python cap5",q=>q.entries.push(q.entries[0])],["Python duplicate",q=>q.entries[3]=q.entries[0]],["Python unknown source",q=>q.entries[3].source_git_blob="a".repeat(40)],["Python numeric run",q=>q.run_id=run.id],["Python string attempt",q=>q.run_attempt="1"],["Python extra field",q=>q.extra=true],["Python wrong schema",q=>q.schema="OLD"],["Python wrong path",q=>q.entries[0].request.path="other.json"],["Python uncollected",q=>q.entries[0].response_disposition="PENDING"],["Python wrong binding hash",q=>q.entries[0].request.content_identity.git_blob="a".repeat(40)]]){const q=clone(admission);fn(q);reject(label,()=>pyAdmission(q,0));}
 ck("workflow ACTIVATE exact",B.workflow.text.includes(meta.prefix+"/ACTIVATE.json"));ck("workflow local action",B.workflow.text.includes("./"+meta.prefix));ck("workflow fallback",B.workflow.text.includes(meta.stem+"-"+"$"+"{{ github.run_id }}-"+"$"+"{{ github.run_attempt }}-fallback"));
 ck("uploader exact current stem",F.upload_package.text.includes('name = "'+meta.stem+'-" + RUN + "-" + label'));
 ck("artifact caps",[m.maximum_artifacts,F.upload_package.text.includes(">= 15")],[16,true]);ck("native finite limits",[m.limits,m.cohort_budget_seconds,m.job_timeout_seconds],[{address_space_bytes:8589934592,per_process_seconds:1200,threads:1},19800,21600]);ck("deadline formula",F.configure_deadline.text.includes("target_reserve = 3 * 1200 + 2 * upload + 120 + 120"));ck("HTTP reserve",B.controller.text.includes("API_REQUESTS + 150 > 750"));
 let maxProcesses=0,maxArtifacts=0,blockedChild=0;const cases=[];
 for(let a=0;a<4;a++)for(let b=0;b<4;b++)for(let d=0;d<4;d++)for(let e=0;e<4;e++)for(let cut=0;cut<=4;cut++){
  const shape=[a,b,d,e],status=[],stages=[];let processes=0,entered=0;
  for(let i=0;i<4;i++){if(i>=cut){status.push("UNENTERED_BUDGET");stages.push(0);continue;}if(i===3&&status[0]!=="PASS"){status.push("UNENTERED_BLOCKED");stages.push(0);blockedChild++;continue;}entered++;const n=shape[i]===0?3:shape[i];processes+=n;stages.push(n);status.push(shape[i]===0?"PASS":"REJECTED");}
  const artifacts=3+2*entered;maxProcesses=Math.max(maxProcesses,processes);maxArtifacts=Math.max(maxArtifacts,artifacts);if(processes>12||artifacts>11||(stages[3]>0&&status[0]!=="PASS"))throw Error("budget");cases.push({shape,cut,status,stages,processes,artifacts});
 }
 ck("budget case count",cases.length,1280);ck("budget maxima",[maxProcesses,maxArtifacts,maxArtifacts+1],[12,11,12]);ck("reserve/cutoff",[budget.target_reserve_seconds,budget.final_reserve_seconds,budget.entry_cutoff_after_actual_job_start],[5260,1010,13530]);
 return{schema:"P196_FAMILY_REPAIR02_FOUR_CURRENT32_INTEGRATION_REPLAY_V1",qualification:"Pure JavaScript exact metadata and Python-predicate translation; Python/native/network/claims unexecuted.",checks,negatives,comparison_count:checks.length,negative_count:negatives.length,findings:0,binding_fields:output.files.map(f=>Object.keys(f.binding).length),admission_fields:Object.keys(admission).length,selected_edges:c.selected_target_dependencies,budget:{cases:cases.length,maximum_native_processes:maxProcesses,maximum_controller_artifacts:maxArtifacts,maximum_total_artifacts:maxArtifacts+1,child_blocked_cases:blockedChild,outcome_table_identity:H(JSON.stringify(cases)+"\n")},fixture:{synthetic:true,manifest:mid,run_id:run.id,source_entries_performed:0,files:output.files.map(f=>({target_index:f.target_index,path:f.path,content_identity:f.content_identity})),raw_admission_identity:H(output.raw_admission)},input_identities:Object.fromEntries(Object.entries(B).map(([k,v])=>[k,v.identity]))};
}
