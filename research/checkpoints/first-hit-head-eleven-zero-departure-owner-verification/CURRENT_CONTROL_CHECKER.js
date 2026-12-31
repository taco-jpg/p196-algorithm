return function review(I,H){
 const checks=[]; const J=x=>JSON.parse(x), eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const check=(name,fn)=>{try{checks.push({name,pass:fn()===true});}catch(e){checks.push({name,pass:false,error:String(e)});}};
 const pinok=(raw,p)=>{const f=H.fingerprint(raw);return f.bytes===p.bytes&&f.sha256===p.sha256&&f.git_blob_sha1===p.git_blob_sha1};
 const C=I.current,B=I.baseline,D=J(C.delta),desc=J(C.descriptor),A=J(C.author);
 const T=J(C.template),M=J(C.manifest),G=J(C.closure),P=J(C.installation);
 const Tb=J(B.template),Mb=J(B.manifest),Gb=J(B.closure),Pb=J(B.installation);
 const targetLine=x=>x.split("\n").find(l=>l.startsWith("TARGETS = "));
 const target=x=>J(J(targetLine(x).slice("TARGETS = json.loads(".length,-1)));
 const ts=target(C.runner),oldts=target(B.runner),t=ts[0],old=oldts[0];
 const S=J(C.source_peer),F=J(C.failure),R=J(C.receipt),BP=J(B.peer);
 for(const [k,p]of Object.entries(I.pins.current))check("whole current body "+k,()=>pinok(C[k],p));
 for(const k of ["runner","workflow","template","manifest","closure","installation"])check("delta baseline whole "+k,()=>pinok(B[k],k in D.metadata?D.metadata[k].before:D[k].before));
 check("genuine baseline control authority",()=>BP.reviewer==="/root/cap_continuation"&&BP.control_author==="/root/uniform_gluing"&&BP.current_comparisons===151&&BP.current_assessments===16&&pinok(B.peer,A.baseline.current_control_peer));
 function replace(raw,ops,inv){for(const o of inv?[...ops].reverse():ops){const from=inv?o.after:o.before,to=inv?o.before:o.after;if(raw.split(from).length!==2)throw Error("nonunique context "+o.label);raw=raw.replace(from,to);}return raw;}
 for(const k of ["runner","workflow"]){check(k+" whole forward",()=>replace(B[k],D[k].operations,false)===C[k]);check(k+" whole inverse",()=>replace(C[k],D[k].operations,true)===B[k]);}
 check("exact one runner and four workflow groups",()=>D.runner.operations.length===1&&D.workflow.operations.length===4);
 check("every executable runner byte outside TARGETS unchanged",()=>C.runner.replace(targetLine(C.runner),"TARGETS = <current>")===B.runner.replace(targetLine(B.runner),"TARGETS = <current>"));
 check("one complete JSON-safe target",()=>ts.length===1&&targetLine(C.runner).startsWith('TARGETS = json.loads("'));
 const changed=Object.keys(t).filter(k=>!eq(t[k],old[k]));
 check("only thirteen current authority fields change",()=>eq(changed,["source_pin","source_git_sha1","source_review_blob","source_review_scope","source_status","source_publication","source_review_publication","source_review_path","source_origin_publication","source_origin_root","source_origin","source_review_origin","physical_audit_alias_qualification"]));
 function changeJson(raw,ops,inverse){
  let root=J(raw);
  for(const o of inverse?[...ops].reverse():ops){
   const path=o.path;if(!path.length)throw Error("root mutation");let parent=root;for(const p of path.slice(0,-1))parent=parent[p];const key=path[path.length-1];
   const typ=inverse?(o.op==="add"?"remove":o.op==="remove"?"add":"replace"):o.op;
   const before=inverse?o.after:o.before,after=inverse?o.before:o.after;
   if(typ==="replace"){if(!eq(parent[key],before))throw Error("wrong preimage "+path.join("."));parent[key]=after;}
   else if(typ==="remove"){if(!eq(parent[key],before))throw Error("wrong removal "+path.join("."));if(Array.isArray(parent))parent.splice(Number(key),1);else delete parent[key];}
   else if(typ==="add"){
    if(Array.isArray(parent))parent.splice(Number(key),0,after);
    else{if(Object.prototype.hasOwnProperty.call(parent,key))throw Error("existing addition");const entries=Object.entries(parent);entries.splice(o.insert_at===undefined?entries.length:o.insert_at,0,[key,after]);for(const k of Object.keys(parent))delete parent[k];Object.assign(parent,Object.fromEntries(entries));}
   }else throw Error("unknown operation "+typ);
  }
  return JSON.stringify(root,null,2)+"\n";
 }
 for(const k of ["manifest","closure","template","installation"]){
  const d=D.metadata[k];
  check(k+" whole metadata forward",()=>changeJson(B[k],d.operations,false)===C[k]);
  check(k+" whole metadata inverse",()=>changeJson(C[k],d.operations,true)===B[k]);
  check(k+" metadata has only nonroot value changes",()=>d.operations.every(o=>o.path.length>0&&["add","remove","replace"].includes(o.op))&&d.property_order_operations===0&&d.root_value_replacements===0);
 }
 check("111 metadata operations",()=>Object.values(D.metadata).reduce((n,d)=>n+d.operations.length,0)===111);
 check("all accepted provider rows unchanged",()=>eq(M.objects,Mb.objects)&&M.objects.length===214);
 check("all accepted import records unchanged",()=>eq(M.accepted_imports,Mb.accepted_imports));
 check("all five archive records unchanged",()=>eq(M.archives,Mb.archives)&&Object.keys(M.archives).length===5);
 check("all historical identities byte exact",()=>C.identities===B.identities&&pinok(C.identities,desc.critical_files.identities));
 check("provider counts unchanged",()=>eq(M.selected_provider_counts,Mb.selected_provider_counts)&&eq(M.selected_provider_counts,desc.counts));
 check("closed graph and order unchanged",()=>eq(G.graph,Gb.graph)&&eq(G.topological_order,Gb.topological_order)&&eq(G.direct_imports,Gb.direct_imports)&&eq(G.external,Gb.external));
 check("standard runtime and narrow PrivateName unchanged",()=>C.standard===B.standard&&eq(T.protected_standard_import,Tb.protected_standard_import));
 check("no provider execution permission",()=>eq(t.provider_scope,old.provider_scope)&&t.provider_scope.provider_execution_permitted===false&&T.provider_restoration.provider_compile_count===0&&T.provider_restoration.provider_replay_count===0);
 for(const k of ["limits","runner_budget_seconds","provider_restoration","required_leaf_actions","target_order","maximum_new_targets","physical_custody_sha256","standard_pins_sha256","workflow_path","required_activation_status","provider_transport","current_authority_transport","failed_receipt_export"])check("unchanged operational template "+k,()=>eq(T[k],Tb[k]));
 check("exact three mandatory gates",()=>eq(t.required_leaf_stage_order,["compile","default_replay","full_literal_audit"])&&t.required_leaf_stage_count===3);
 for(const k of ["source_imports","audit_imports","source_commands","source_queries","audit_commands","audit_queries","source_relative_path","audit_relative_path","source_archive_path","audit_archive_path","literal_declarations","public_theorem_declarations","predicate_declarations"])check("unchanged target interface "+k,()=>eq(t[k],old[k]));
 check("exact six source and six literal outputs",()=>t.source_commands.length===6&&t.audit_commands.length===6&&t.literal_declarations===3);
 check("source and full audit physical pins",()=>pinok(C.source,desc.critical_files.source)&&pinok(C.audit,desc.critical_files.audit)&&eq(t.source_pin,[desc.critical_files.source.bytes,desc.critical_files.source.sha256])&&t.source_git_sha1===desc.critical_files.source.git_blob_sha1&&t.audit_git_sha1===desc.critical_files.audit.git_blob_sha1);
 check("unchanged full literal audit",()=>C.audit===B.audit&&eq(t.audit_pin,old.audit_pin));
 check("current genuine source review author separation",()=>S.reviewer==="/root"&&S.author==="/root/cap_continuation"&&S.current_comparisons===76&&S.current_assessments===8&&eq(S.source,desc.critical_files.source)&&eq(S.full_literal_audit,desc.critical_files.audit));
 check("source peer joined across all operative fields",()=>t.source_review_blob===desc.critical_files.source_peer.git_blob_sha1&&eq(T.current_source_authority.source_peer,desc.critical_files.source_peer)&&eq(M.source_authority.source_peer,desc.critical_files.source_peer)&&eq(G.source_peer,desc.critical_files.source_peer)&&eq(P.current_source_review,desc.critical_files.source_peer));
 check("current source joined across all operative fields",()=>eq(T.current_source_authority.source,desc.critical_files.source)&&eq(M.source_authority.source,desc.critical_files.source)&&eq(G.source,desc.critical_files.source));
 for(const k of ["source_origin","source_review_origin"]){
  const o=t[k],fetch=I.origins[k];
  check("immutable physical "+k,()=>fetch.sha===o.blob_sha&&H.fingerprint(fetch.content).git_blob_sha1===o.blob_sha&&o.commit==="f3ab605374272bcd2c81ab73da1266f55968e772");
 }
 check("current source and peer origins agree everywhere",()=>eq(t.source_origin,T.current_source_authority.source_origin)&&eq(t.source_origin,M.source_authority.source_origin)&&eq(t.source_origin,P.source_origin)&&eq(t.source_review_origin,T.current_source_authority.source_review_origin)&&eq(t.source_review_origin,M.source_authority.source_review_origin)&&eq(t.source_review_origin,P.source_peer_origin));
 check("unchanged complete audit original origin",()=>eq(t.audit_origin,old.audit_origin)&&eq(T.current_source_authority.audit_origin,Tb.current_source_authority.audit_origin));
 check("derived runner and workflow template hashes",()=>T.approved_runner_sha256===desc.critical_files.runner.sha256&&T.approved_workflow_sha256===desc.critical_files.workflow.sha256);
 check("manifest and closure cross bindings",()=>eq(T.closed_manifest_pin,[desc.critical_files.manifest.bytes,desc.critical_files.manifest.sha256])&&eq(T.closed_manifest,desc.critical_files.manifest)&&eq(T.exact_selected_closure,desc.critical_files.closure)&&eq(G.manifest,desc.critical_files.manifest));
 const sha=desc.critical_files.source.sha256,root=desc.root;
 check("fresh source-keyed activation path",()=>T.activation_path===root+"/activations/"+sha+".json"&&P.operative_activation_path===T.activation_path&&C.workflow.includes(T.activation_path)&&C.workflow.includes('activation_raw=fetch(packet+"/activations/'+sha+'.json",262144)'));
 check("fresh permanent source claim path",()=>T.claim_path==="research/checkpoints/owner-native-verification/claims/"+sha+".json"&&P.operative_permanent_claim_path===T.claim_path&&T.claim_path!==Tb.claim_path);
 check("same guarded workflow identity",()=>T.workflow_path===desc.workflow&&T.workflow_path===Tb.workflow_path);
 check("disabled source and activation",()=>t.enabled===false&&t.activation_authority==="NONE_DISABLED_DESCRIPTOR_ONLY"&&T.enabled===false&&/DISABLED/.test(T.status)&&/NATIVE_PENDING/.test(t.source_status));
 for(const k of ["activation_id","approved_preparation_commit","current_control_review_pin","owner_authorization","authority_delta_review","operative_ledger","source_consumption_record","current_root_ledger","current_genuine_control_review","physical_installation","prior_accounting"])check("fresh null template "+k,()=>T[k]===null);
 check("dedup must be supplied freshly",()=>eq(T.deduplication,Tb.deduplication)&&T.deduplication.selected_target_scope_checked===false&&T.deduplication.no_other_selected_target_launch_active===false&&T.deduplication.no_observed_selected_target_acceptance===false);
 for(const k of ["preparation_commit","actual_head","owner_authorization","activation","ledger","current_review_body"])check("fresh null installation "+k,()=>P[k]===null);
 check("fresh review ledger and activation aliases remain null",()=>P.required_fresh_files.length===3&&P.required_fresh_files.every(f=>f.pin===null)&&P.required_fresh_files[2].path===T.activation_path);
 check("all ten required physical aliases preserved",()=>P.files.length===10&&P.files.every((f,i)=>f.kind===Pb.files[i].kind&&f.path===Pb.files[i].path&&f.required===true));
 for(const f of P.files)check("physical current "+f.kind+" alias pin",()=>eq(f.pin,desc.critical_files[f.kind]));
 check("whole actual original failure and receipt pin",()=>pinok(C.failure,D.complete_original_failure)&&pinok(C.receipt,D.complete_original_receipt)&&pinok(C.log,D.complete_original_log));
 check("exact original run head and attempt",()=>F.run===52918929178&&F.job===163834103416&&F.head==="b1310d866e3c5048ec8681a8eb8ae02f84e6d986"&&R.github.GITHUB_RUN_ID===String(F.run)&&R.github.GITHUB_SHA===F.head&&R.github.GITHUB_RUN_ATTEMPT==="1");
 check("original source and failed engine preserved",()=>eq(F.source,A.history.source)&&eq(T.current_zero_departure_original_failure.runner,A.baseline.runner)&&eq(T.current_zero_departure_original_failure.workflow,A.baseline.workflow)&&eq(T.current_zero_departure_original_failure.genuine_control_peer,A.baseline.current_control_peer));
 const leaves=R.stages.filter(s=>s.role==="leaf");
 check("exact one failed compile and no later gates",()=>leaves.length===1&&leaves[0].label==="01_"+t.module+"_compile"&&leaves[0].returncode===1&&leaves[0].stage_elapsed_seconds==="3.808050958"&&leaves[0].timed_out===false&&R.accepted_modules.length===0&&F.actual_failure.default_replay_entered===false&&F.actual_failure.full_literal_audit_entered===false);
 check("no original provider compilation or replay",()=>R.accepted_provider_replays_started===0&&R.accepted_provider_stage_reruns_started===0&&R.accepted_source_recompilations_started===0);
 check("whole measured failure counted once",()=>R.current_runner_charge_seconds==="65.880876874"&&F.whole_seconds_added_once===R.current_runner_charge_seconds&&T.current_zero_departure_original_failure.whole_seconds_already_charged_once===R.current_runner_charge_seconds&&T.accounting_prerequisites.zero_departure_original_whole_seconds_already_counted_once===R.current_runner_charge_seconds);
 check("old consumed claim preserved and current not entered",()=>T.current_zero_departure_original_failure.source_claim_remains_consumed===true&&F.source_claim_remains_consumed===true&&T.current_target_attempt_status==="DISABLED_REPAIRED_SOURCE_NOT_ENTERED");
 check("failure pins shared by template manifest installation",()=>eq(T.current_zero_departure_original_failure.failure_record,D.complete_original_failure)&&eq(M.current_zero_departure_two_body_proof_repair.original_failure,T.current_zero_departure_original_failure)&&eq(P.original_failed_target,T.current_zero_departure_original_failure));
 check("actual control author remains independent",()=>A.author==="/root/uniform_gluing"&&T.current_source_authority.current_control_author==="Uniform952");
 return {schema:"p196-cap-least-departure-repair01-current-control-evidence-v1",reviewer:"/root/cap_continuation",control_author:"/root/uniform_gluing",targets:[t.module],checks,current_comparisons:checks.length,all_passed:checks.every(x=>x.pass),failed:checks.filter(x=>!x.pass),scope:{runner_groups:1,workflow_groups:4,metadata_operations:111,property_order_operations:0},execution:{old_suite:0,author_suite:0,native:0,provider:0,refs:0}};
};
