function validate486(x, h) {
 const checks=[], check=(name,pass)=>checks.push({name,pass:!!pass});
 const canon=v=>Array.isArray(v)?v.map(canon):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,canon(v[k])])):v;
 const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
 const c=x.config, old=x.baselineConfig, tree=x.frozenTree, binding=x.frozenBinding;
 check("current adapter hash",h.sha256(x.adapter)==="1f5437bde66c6c72cf9410648b3f8fbf08837c99a0400302fdf4beaaa830635a");
 check("baseline adapter hash",h.sha256(x.baselineAdapter)==="77e5df81871f46580db0ea3e2587b24bb9ba8712fe5fc775d558ef64371533a0");
 const prior=new Map(x.baselineBinding.files.map(r=>[r.relative_path,r]));
 check("845 prior controls",prior.size===845&&Object.keys(c.prior470_files).length===845);
 for(const [p,r] of Object.entries(c.prior470_files)){const a=prior.get(p);check("prior control "+p,!!a&&a.sha256===r.sha256&&a.bytes===r.bytes);}
 for(const [p,r] of Object.entries(old.prior_history_members))check("old history "+p,eq(c.prior_history_members[p],r));
 for(const [p,r] of Object.entries(old.cohort.files)){const a=c.prior_history_members["prior_completion32/"+p];check("old cohort "+p,!!a&&a.sha256===r.sha256&&a.bytes===r.bytes);}
 check("470 and486 tuple counts",x.oldCore.pairs.length===470&&x.core.pairs.length===486);
 for(let i=0;i<470;i++)check("old tuple "+i,eq(x.core.pairs[i],x.oldCore.pairs[i]));
 const fields=["module","source_sha256","object_sha256","imports"],project=r=>Object.fromEntries(fields.map(k=>[k,r[k]]));
 for(let i=0;i<16;i++)check("original addition "+i,eq(x.core.pairs[470+i],project(c.new_original_tuple_receipts[i])));
 check("new pass order",eq(c.new_original_tuple_receipts.map(r=>r.module),c.cohort.passed));
 check("38 preserved audits",c.new_original_tuple_receipts.reduce((n,r)=>n+r.endpoints.length,0)===38);
 const accepted=new Set(x.core.pairs.map(r=>r.module));check("486 unique tuples",accepted.size===486);
 for(const name of [...c.cohort.failed,...c.cohort.blocked])check("unaccepted absent "+name,!accepted.has(name));
 const actual=new Map(tree.tree.filter(r=>r.type==="blob").map(r=>[r.path,r])), bound=new Map(binding.files.map(r=>[r.relative_path,r]));
 check("untruncated894 frozen scope",tree.truncated===false&&actual.size===894&&bound.size===894);
 check("71231334 frozen bytes",binding.total_bytes===71231334&&binding.files.reduce((n,r)=>n+r.bytes,0)===71231334);
 for(const r of binding.files){const a=actual.get(r.relative_path);check("actual frozen blob "+r.relative_path,!!a&&a.sha===r.git_blob_sha&&a.size===r.bytes&&r.actual_subtree_blob_and_size_exact===true);}
 for(const r of x.baselineBinding.files){const a=bound.get("prior470/"+r.relative_path);check("prior immutable blob "+r.relative_path,!!a&&a.git_blob_sha===r.git_blob_sha&&a.sha256===r.sha256&&a.bytes===r.bytes);}
 check("self-excluded manifest",x.manifest.file_count_including_self===894&&x.manifest.file_count_excluding_self===893&&x.manifest.self_excluded===true);
 for(const r of (Array.isArray(x.manifest.files)?x.manifest.files:Object.entries(x.manifest.files).map(([path,pin])=>({path,...pin})))){const a=bound.get(r.path);check("frozen manifest pin "+r.path,!!a&&a.sha256===r.sha256&&a.bytes===r.bytes);}
 const evidence=Object.fromEntries(Object.entries(c.prior470_files).map(([p,r])=>["prior470/"+p,r.sha256]));
 Object.assign(evidence,{"cohort_binding.json":x.pins.config,"accepted486_core.json":c.core486_sha256,"original_completion33_bindings.json":c.preserved_original_bindings_sha256,"intake_reuse486.py":h.sha256(x.adapter)});
 Object.assign(evidence,Object.fromEntries(Object.entries(c.supplemental_git_files).map(([p,r])=>[p,r.sha256])));
 check("860 evidence pins",Object.keys(evidence).length===860);
 for(const [p,sha] of Object.entries(evidence))check("emitted evidence "+p,bound.get(p)?.sha256===sha);
 for(const key of ["PARSER_RELATIVE","BUILDER_RELATIVE"]){const read=s=>s.match(new RegExp("^"+key+' = "([^"]+)"',"m"))?.[1];const p=read(x.adapter);check(key+" exact prior chain",p==="prior470/"+read(x.baselineAdapter)&&bound.has(p));}
 const files=x.sourceFiles, st=c.source_tree_contract, m=JSON.parse(files["manifest.json"]), registry=JSON.parse(files["registry.json"]), aggregate=JSON.parse(files["source_interface_review.json"]), targets=m.targets;
 check("321 original source files",Object.keys(files).length===321&&st.actual_tree_file_readbacks.length===321);
 check("4933002 original source bytes",Object.values(files).reduce((n,s)=>n+h.utf8(s).length,0)===4933002);
 for(const [p,s] of Object.entries(files)){const pin=c.cohort.files["source_publication/"+p];check("original source "+p,!!pin&&pin.sha256===h.sha256(s)&&pin.bytes===h.utf8(s).length);}
 for(const r of st.actual_tree_file_readbacks){const s=files[r.relative_path];check("source tree alias "+r.relative_path,typeof s==="string"&&r.path===st.source_prefix+"/"+r.relative_path&&r.exact===true&&r.sha256===r.source_sha256&&r.git_blob_sha===r.git_blob&&h.sha256(s)===r.sha256&&h.utf8(s).length===r.utf8_bytes);}
 const reg=registry[c.cohort.registry_key],eps=targets.flatMap(t=>t.endpoints),deps=new Set(targets.flatMap(t=>t.imports)),roots=reg.modules.filter(n=>!deps.has(n));
 check("33/68/503 original targets",m.new_module_count===33&&m.endpoint_audit_count===68&&m.total_module_count===503&&targets.length===33&&eps.length===68);
 check("original manifest status",m.schema==="p196-completion33-source-manifest/v1"&&m.status==="FROZEN_SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING");
 check("manifest accepted470",m.accepted_count===470&&m.accepted470_core_sha256===c.core470_sha256);
 check("registry module order",eq(reg.modules,targets.map(t=>t.module)));
 check("registry audit order",eq(reg.endpoints,eps)&&new Set(eps).size===68);
 check("registry audit modules",eq(reg.endpoint_modules,Object.fromEntries(targets.flatMap(t=>t.endpoints.map(e=>[e,t.module])))));
 check("four exact roots",roots.length===4&&eq([...roots].sort(),[...c.new_registry_roots].sort())&&eq(c.new_registry_roots,st.new_registry_roots));
 const available=new Set(x.oldCore.pairs.map(r=>r.module));
 for(const t of targets){check("original DAG "+t.module,!available.has(t.module)&&t.target_source_path===t.module.replaceAll(".","/")+".lean"&&t.imports.every(d=>!d.startsWith("P196.")||available.has(d)));available.add(t.module);}
 const cols=["module","source_path","target_source_path","source_sha256","source_utf8_bytes","imports","endpoints"];
 check("aggregate seven-field projection",eq(aggregate.source_bindings,targets.map(t=>Object.fromEntries(cols.map(k=>[k,t[k]])))));
 check("aggregate status",aggregate.status==="PASS_CLOUD_SOURCE_TRANSPORT_AND_INTERFACE_PENDING_IMMUTABLE_TREE_BINDING");
 check("source accepted context",eq(aggregate.accepted_context,m.accepted_context)&&eq(aggregate.accepted_context,c.accepted_context));
 check("source complete scope",eq(aggregate.scope,m.scope)&&eq(aggregate.scope,c.source_scope));
 check("18 direct tuples",aggregate.accepted_direct_dependencies.length===18&&eq(aggregate.accepted_direct_dependencies,m.accepted_direct_dependencies)&&eq(aggregate.accepted_direct_dependencies,st.accepted_direct_dependencies));
 const oldByName=new Map(x.oldCore.pairs.map(r=>[r.module,r]));
 for(const row of aggregate.accepted_direct_dependencies)check("direct accepted tuple "+row.module,eq(oldByName.get(row.module),row));
 const gate=x.gate, ready=new Set(x.oldCore.pairs.map(r=>r.module)),passed=[],failed=[],blocked=[];
 check("original gate scope",gate.schema==="p196-new-cohort-independent-target-gate/v1"&&gate.status==="FAILED_INDIVIDUAL_RESULTS_PRESERVED"&&gate.accepted_object_pairs_unchanged===470&&gate.new_objects_checked===16&&gate.endpoint_audits_checked===38&&gate.requested_endpoint_audits===68&&gate.targets.length===33);
 check("no accepted reexecution",gate.accepted_dependency_compilations_in_this_gate===0&&gate.accepted_dependency_replays===0);
 check("original plan/intake pins",gate.plan_sha256===c.cohort.files["plan.json"].sha256&&gate.intake_receipt_sha256===c.cohort.files["intake.json"].sha256);
 check("requested target order",eq(gate.requested_new_modules,targets.map(r=>r.module)));
 for(let i=0;i<targets.length;i++){const row=targets[i],rec=gate.targets[i],missing=row.imports.filter(d=>d.startsWith("P196.")&&!ready.has(d));
  check("original target record "+row.module,rec.module===row.module&&rec.source_sha256===row.source_sha256&&eq(rec.endpoints,row.endpoints));
  if(rec.status==="PASSED"){check("pass imports "+row.module,missing.length===0);passed.push([row,rec]);ready.add(row.module);}
  else if(rec.status==="FAILED_NOT_ACCEPTED"){check("failed imports "+row.module,missing.length===0);failed.push(row.module);}
  else if(rec.status==="BLOCKED_MISSING_ACCEPTED_IMPORTS"){check("blocked imports "+row.module,missing.length>0&&eq(missing,rec.missing_imports));blocked.push(row.module);}
  else check("complete target "+row.module,false);
 }
 check("exact original terminal partition",eq(passed.map(v=>v[0].module),c.cohort.passed)&&eq(failed,c.cohort.failed)&&eq(blocked,c.cohort.blocked)&&eq(failed,gate.failed_modules)&&eq(blocked,gate.blocked_modules));
 for(let i=0;i<passed.length;i++){const [row,rec]=passed[i],b=c.new_original_tuple_receipts[i];check("exact new receipt "+row.module,["module","source_sha256","source_utf8_bytes","imports","endpoints"].every(k=>eq(b[k],row[k]))&&b.object_sha256===rec.object_sha256&&b.receipt_sha256===rec.builder_receipt_sha256&&b.imported_audit_log_sha256===rec.imported_endpoint_audit.log_sha256);}
 check("original bindings",x.originalBindings.schema==="p196-original-completion33-individual-outcomes/v1"&&x.originalBindings.accepted470_core_sha256===c.core470_sha256&&x.originalBindings.accepted486_core_sha256===c.core486_sha256&&x.originalBindings.gate_sha256===c.cohort.files["gate_receipt.json"].sha256&&x.originalBindings.run===c.run&&x.originalBindings.job===c.job&&x.originalBindings.source_commit===c.source_commit);
 check("original binding partition",x.originalBindings.individual_passes===16&&x.originalBindings.individual_endpoint_audits===38&&eq(x.originalBindings.failed_modules,failed)&&eq(x.originalBindings.blocked_modules,blocked)&&eq(x.originalBindings.accepted_new_modules,c.cohort.passed));
 const wrap=x.peer,narrow=x.narrow,pub=x.publication,origin=x.origin;
 check("actual source-tree contract",eq(x.sourceTreeActual,c.source_tree_contract));
 check("actual full peer contract",eq(wrap,c.peer_review_contract));
 check("actual narrow peer contract",eq(narrow,c.narrow_peer_review_contract));
 check("actual publication contract",eq(pub,c.controller_publication_contract));
 check("actual supplemental origin",eq(origin,c.supplemental_origin_contract));
 check("seven activation and three later records",origin.archive_members===false&&origin.activation_record_count===7&&origin.acceptance_custody_record_count===3&&Object.keys(origin.files).length===10&&Object.keys(c.supplemental_git_files).length===11);
 check("original controller candidate",wrap.candidate.commit==="090f50b7630f4329af73abc68a4fad7710f7b145"&&wrap.candidate.tree==="ec2b37d63a02fc2f52fb3ddf2fb12c4bbb8afacc"&&wrap.candidate.sole_parent===st.source_commit&&pub.commit===wrap.candidate.commit&&pub.sole_parent===st.source_commit);
 check("original peer scope",eq(wrap.scope,{accepted_pairs:470,new_modules:33,endpoint_audits:68,roots:4,direct_accepted_dependencies:18,source_files:321,intake_files:845,published_controller_history_files:27,existing_downloader_files:1,current_closure_files:1194,execution_input_files:1175}));
 check("original publication closure",pub.file_count===27&&pub.files.length===27&&pub.utf8_bytes===4478884&&pub.execution_inputs===1175&&pub.complete_current_review_closure===1194);
 for(const [key,path] of [["runner","original_controller.py"],["validator","original_hosted_validator.py"],["control_manifest","original_control_manifest.json"],["workflow","original_workflow.yml"]]){const a=wrap.critical_pins[key],b=c.cohort.files[path];check("original executable "+key,a.sha256===b.sha256&&a.utf8_bytes===b.bytes&&eq(a,pub.critical_pins[key])&&eq(narrow.critical_pins[key],{git_blob:a.blob,sha256:a.sha256,utf8_bytes:a.utf8_bytes}));}
 for(const r of pub.files){const rel=r.path===".github/workflows/ffba-completion33.yml"?"workflow.yml.txt":r.path.slice(pub.prefix.length+1),pin=c.cohort.files["control_publication/"+rel];check("original control publication "+rel,!!pin&&pin.sha256===r.sha256&&pin.bytes===r.utf8_bytes&&r.actual_tree_exact===true&&r.content_readback_exact===true);}
 check("narrow source and intake links",narrow.source_binding.sha256===c.cohort.files["source_tree_binding.json"].sha256&&eq(narrow.source_binding.roots,st.new_registry_roots)&&eq(narrow.source_binding.accepted_direct_dependencies,st.accepted_direct_dependencies)&&narrow.intake.publication_commit==="656d69f7dc8b62a53dfd50bfe0719f13bc1d2703"&&narrow.intake.core_sha256===c.core470_sha256);
 check("historical narrow review result",narrow.status==="PASS_STATIC_NARROW_WORKFLOW_SCHEMA_AND_ACTUAL_TREE_BINDING"&&narrow.validation.final_delta_checks===36&&narrow.validation.prior_narrow_checks_adopted===63&&narrow.validation.all_final_checks_pass===true);
 check("historical complete review result",wrap.status==="PASS_STATIC_ACTUAL_SOURCE_INTAKE_CONTROLLER_AND_WORKFLOW"&&wrap.validation.checks===1300&&wrap.validation.all_pass===true);
 for(const [p,r] of Object.entries(c.cohort.files)){const a=x.currentMetadata[r.member];check("actual original metadata "+p,!!a&&a.sha256===r.sha256&&a.bytes===r.bytes);}
 for(const [p,r] of Object.entries(c.prior_history_members)){const a=x.historyMetadata[p];check("actual history metadata "+p,!!a&&a.sha256===r.sha256&&a.bytes===r.bytes);}
 for(const [p,r] of Object.entries(x.originalReceiptPins)){const a=x.currentMetadata[p];check("actual stdout receipt "+p,!!a&&a.sha256===r.sha256&&a.bytes===r.bytes);}
 check("4954 history and1340 current metadata",Object.keys(x.historyMetadata).length===4954&&Object.keys(x.currentMetadata).length===1340);
 const s=x.actualStatic;
 check("actual original hosted static scope",s.schema==="p196-completion33-hosted-static-validation/v1"&&s.status==="PASS_HOSTED_STATIC_SOURCE_CONTROL_AND_INTERFACE"&&s.input_files===1175&&s.source_files===321&&s.intake_files===845&&s.accepted_pairs===470&&s.new_modules===33&&s.endpoints===68&&s.accepted_direct_dependencies===18&&s.workflow_python_blocks===5);
 check("original static had zero proof",s.prepare_calls===0&&s.read_intake_calls===0&&s.artifact_downloads===0&&s.subprocess_calls===0&&s.proof_execution===false&&s.p196_decided===false);
 function bodies(text){const lines=text.split("\n"),out={};for(let i=0;i<lines.length;i++){const m=/^def ([A-Za-z0-9_]+)\(/.exec(lines[i]);if(!m)continue;let e=i+1;while(e<lines.length&&(lines[e]===""||/^\s/.test(lines[e])||/^#/.test(lines[e])))e++;out[m[1]]=lines.slice(i,e).join("\n").trimEnd();}return out;}
 function normalize(text){const pins=[];text=text.replace(/\b(?:[0-9a-f]{64}|[0-9a-f]{40})\b/g,v=>"__PIN_"+(pins.push(v)-1)+"__");const map={470:"486",461:"470",completion32:"completion33",Completion32:"Completion33",original32:"original33",Original32:"Original33",ORIGINAL32:"ORIGINAL33",completion31:"completion32",Completion31:"Completion32",original31:"original32",Original31:"Original32",ORIGINAL31:"ORIGINAL32"};return text.replace(/470|461|completion32|Completion32|original32|Original32|ORIGINAL32|completion31|Completion31|original31|Original31|ORIGINAL31/g,k=>map[k]).replace(/__PIN_(\d+)__/g,(_,i)=>pins[+i]);}
 const current=bodies(x.adapter), baseline=bodies(x.baselineAdapter);
 const names=["bootstrap_pin","json_pin","history","file_pin","copy_prior_history","verify_prior_history","verify_prior470_intake","check_context","evidence_pins","prepare","read_intake","main"];
 const protectedBodies=names.map(name=>{const prior=name.replace("470","461"),a=current[name],b=baseline[prior];check("protected exact body "+name,a===normalize(b));return {name,baseline_name:prior,current_sha256:h.sha256(a),baseline_sha256:h.sha256(b),normalized_baseline_sha256:h.sha256(normalize(b)),exact:a===normalize(b)};});
 check("zero proof-call imports",!/^(?:import|from)\s+(?:subprocess|os|requests|urllib)\b/m.test(x.adapter));
 check("unchanged prepare/read_intake signatures",current.prepare.startsWith("def prepare(args):")&&current.read_intake.startsWith("def read_intake(work, intake_sha256):"));
 return {schema:"p196-accepted486-independent-cloud-validation/v1",status:checks.every(c=>c.pass)?"PASS_STATIC_SOURCE_METADATA_AND_PROTECTED_MECHANISMS":"FAIL_STATIC_SOURCE_METADATA",check_count:checks.length,all_pass:checks.every(c=>c.pass),checks,protected_bodies:protectedBodies,compiler_calls:0,python_calls:0,adapter_imports:0,prepare_calls:0,read_intake_calls:0,accepted_proof_reruns:0,object_member_reads:0,artifact_downloads:0};
}

