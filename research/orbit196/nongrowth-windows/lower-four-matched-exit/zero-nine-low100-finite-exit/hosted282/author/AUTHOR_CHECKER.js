/* Current native282 author DATA checker. No Python, Lean, provider, workflow or ref execution.
Required fingerprint helper: f999607630ca0350ea1db745389275f62ae5eb7f.
The Python literal converter is retained text-only logic; all source/control baseline suites remain uncalled. */
function replacePythonConstants(text,toPython) {
 let out="",inside=false,escaped=false;
 for(let i=0;i<text.length;){
  const c=text[i];
  if(inside){out+=c;i++;if(escaped)escaped=false;else if(c==="\\")escaped=true;else if(c==='"')inside=false;continue;}
  if(c==='"'){inside=true;out+=c;i++;continue;}
  const rules=toPython?[["true","True"],["false","False"],["null","None"]]:[["True","true"],["False","false"],["None","null"]];
  let replaced=false;
  for(const [a,b] of rules){if(text.slice(i,i+a.length)===a&&!/[A-Za-z0-9_]/.test(text[i-1]||"")&&!/[A-Za-z0-9_]/.test(text[i+a.length]||"")){out+=b;i+=a.length;replaced=true;break;}}
  if(!replaced){out+=c;i++;}
 }
 if(inside)throw Error("Unclosed string");
 return out;
}

function checkNative282(I,H,py){
 const rows=[],J=x=>JSON.stringify(x),eq=(a,b)=>J(a)===J(b);
 const add=(name,ok,detail)=>rows.push({id:rows.length+1,name,pass:!!ok,...(detail?{detail}:{})});
 const R=I.runner.body,B=I.baselineRunner.body,W=I.workflow.body,T=JSON.parse(I.template.body);
 const M=JSON.parse(I.manifest.body),Ids=JSON.parse(I.identities.body),OM=JSON.parse(I.baselineManifest.body),OI=JSON.parse(I.baselineIdentities.body);
 const D=JSON.parse(I.executableDelta.body),MD=JSON.parse(I.metadataDelta.body),C=JSON.parse(I.closure.body),A=JSON.parse(I.addon.body),P=JSON.parse(I.sourcePeer.body);
 function val(line,prefix){const found=line.split("\n").filter(x=>x.startsWith(prefix));if(found.length!==1)throw Error(prefix);return found[0].slice(prefix.length);}
 const targets=JSON.parse(py(val(R,"TARGETS = "),false)),target=targets[0],providers=JSON.parse(val(R,"SELECTED_PROVIDERS = "));
 for(const [name,x] of Object.entries(I).filter(([,x])=>x&&typeof x.body==="string"&&x.pin)){
  add("whole fingerprint "+name,eq(H.fingerprint(x.body),x.pin));
 }
 function transform(body,groups,inverse){
  let value=body;
  for(const g of inverse?[...groups].reverse():groups){
   const before=inverse?g.after:g.before,after=inverse?g.before:g.after;
   if(value.split(before).length-1!==g.count)throw Error("span precondition "+g.label);
   value=value.split(before).join(after);
  }return value;
 }
 for(let i=0;i<2;i++){
  const d=D.files[i],old=i?I.baselineWorkflow:I.baselineRunner,cur=i?I.workflow:I.runner;
  add("executable preimage/candidate pins "+i,eq(d.preimage,old.pin)&&eq(d.candidate,cur.pin));
  add("executable complete forward "+i,transform(old.body,d.groups,false)===cur.body);
  add("executable complete inverse "+i,transform(cur.body,d.groups,true)===old.body);
  add("exact group count "+i,d.group_count===(i?11:16)&&d.groups.length===d.group_count);
  for(const g of d.groups)add("contextual replacement "+i+"/"+g.label,old.body.split(g.before).length-1===g.count&&cur.body.split(g.after).length-1>=g.count);
 }
 function metadataApply(body,name,inverse){
  let root=JSON.parse(body);
  const get=path=>path.reduce((a,k)=>a[k],root);
  const put=(path,x)=>{if(!path.length){root=x;return;}get(path.slice(0,-1))[path.at(-1)]=x;};
  const clone=x=>JSON.parse(J(x));
  const operations=MD.operations.filter(x=>x.document===name);if(inverse)operations.reverse();
  for(const op of operations){
   if(op.kind==="append"){
    const arr=get(op.path);
    if(inverse){if(arr.length!==op.index+1||!eq(arr[op.index],op.value))throw Error("metadata append inverse");arr.pop();}
    else{if(arr.length!==op.index)throw Error("metadata append");arr.push(clone(op.value));}
    continue;
   }
   const mode=inverse?(op.kind==="add"?"delete":op.kind==="delete"?"add":op.kind):op.kind;
   const before=inverse?op.after:op.before,after=inverse?op.before:op.after;
   const parent=get(op.path.slice(0,-1)),key=op.path.at(-1),exists=Object.prototype.hasOwnProperty.call(parent,key);
   if(mode==="add"){if(exists)throw Error("metadata add");parent[key]=clone(after);}
   else{if(!exists||!eq(parent[key],before))throw Error("metadata preimage");if(mode==="delete")delete parent[key];else parent[key]=clone(after);}
  }
  for(const order of MD.orders.filter(x=>x.document===name).sort((a,b)=>b.path.length-a.path.length)){
   const old=get(order.path),keys=inverse?order.before:order.after;
   if(keys.length!==Object.keys(old).length||keys.some(k=>!(k in old)))throw Error("metadata key order");
   put(order.path,Object.fromEntries(keys.map(k=>[k,old[k]])));
  }return JSON.stringify(root,null,2)+"\n";
 }
 const docs=[
  ["ACCEPTED_OBJECT_IDENTITIES_61.json",I.baselineIdentities,I.identities],
  ["CLOSED_ACCEPTED_OBJECT_MANIFEST.json",I.baselineManifest,I.manifest],
  ["ACTIVATION.TEMPLATE.json",I.baselineTemplate,I.template]
 ];
 for(const [name,old,cur] of docs){
  const d=MD.documents.find(x=>x.name===name);
  add("metadata binding "+name,!!d&&eq(d.preimage,old.pin)&&eq(d.candidate,cur.pin));
  add("metadata whole forward "+name,metadataApply(old.body,name,false)===cur.body);
  add("metadata whole inverse "+name,metadataApply(cur.body,name,true)===old.body);
 }
 add("metadata operation/order inventory",MD.operation_count===247&&MD.operations.length===247&&MD.order_group_count===14&&MD.orders.length===14);
 const constantNames=["REPOSITORY","BRANCH","STANDARD_PINS","LEAN_SHA","CHECKER_REF","ALLOWED_AXIOMS","RUNNER_BUDGET_NS","FINAL_RESERVE_NS","CHUNK"];
 for(const n of constantNames)add("unchanged runtime constant "+n,val(R,n+" = ")===val(B,n+" = "));
 function block(text,name,indent){
  const ls=text.split("\n"),start=ls.findIndex(x=>x.startsWith(" ".repeat(indent)+"def "+name+"("));
  if(start<0)throw Error("missing block "+name);
  let end=start+1;
  while(end<ls.length){const x=ls[end];if(x.trim()&&!x.startsWith(" ".repeat(indent+1))&&!x.startsWith("#"))break;end++;}
  return ls.slice(start,end).join("\n");
 }
 for(const [name,indent] of [["parse_queries",0],["check_lease",4],["download",4],["native_environment",4],["stop_group",4],["stage",4],["fetch_source",4],["emit_leaf_failure_excerpt",0],["emit_public_admitted_evidence",0]]){
  add("unchanged protected body "+name,block(R,name,indent)===block(B,name,indent));
 }
 add("runner limits unchanged",R.slice(R.indexOf("LIMITS = "),R.indexOf("RUNNER_BUDGET_NS = "))===B.slice(B.indexOf("LIMITS = "),B.indexOf("RUNNER_BUDGET_NS = ")));
 add("single current target",targets.length===1&&target.module==="OneEightLow111ZeroNineLow100FiniteExitCore");
 add("source exact pin",eq(target.source_pin,[I.source.pin.bytes,I.source.pin.sha256])&&target.source_git_sha1===I.source.pin.git_blob_sha1);
 add("audit exact pin",eq(target.audit_pin,[I.audit.pin.bytes,I.audit.pin.sha256])&&target.audit_git_sha1===I.audit.pin.git_blob_sha1);
 for(const [kind,body] of [["source",I.source.body],["audit",I.audit.body]]){
  const cmds=body.split("\n").filter(x=>x.trimStart().startsWith("#"));
  const imports=[...body.matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1]);
  add("exact current "+kind+" command inventory",eq(cmds,target[kind+"_commands"])&&cmds.length===4);
  add("exact current "+kind+" imports",eq(imports,target[kind+"_imports"]));
  add("current "+kind+" query binding",target[kind+"_queries"].length===4&&target[kind+"_queries"].every((q,i)=>q[0]===(i%2?"axioms":"check")&&q[1].split(".").at(-1)===cmds[i].split(" ").at(-1)));
 }
 add("full literal declaration count",(I.audit.body.match(/^(?:theorem|example)\s+(?:literal_[A-Za-z0-9_]+)?/gm)||[]).length===2&&target.literal_declarations===2);
 add("source peer exact target/publication",target.source_review_blob===I.sourcePeer.pin.git_blob_sha1&&target.source_review_publication===I.peerOrigin.commit&&target.source_review_path===I.peerOrigin.path);
 add("source peer current interfaces retained",eq(P.counts.public_arities,[18,22])&&eq(P.counts.full_literal_arities,[18,22])&&P.counts.current_comparisons===168&&P.counts.assessments===18);
 add("source peer binds exact current pair",eq(P.source,I.source.pin)&&eq(P.full_literal_audit,I.audit.pin));
 add("source/audit/source-peer physical origins whole-read",[I.sourceOrigin,I.auditOrigin,I.peerOrigin].every(x=>x.whole_read===true));
 add("fixed source peer alias resolution",JSON.parse(I.aliasObservation.body).status==="RESOLVED_BY_ROOT_BYTE_IDENTICAL_OPERATIVE_ALIAS");
 add("provider selection joins prior current closure",eq(providers,C.selected_providers)&&C.graph_exact_union&&C.counts.providers===57);
 add("prior56 carrier rows unchanged",eq(M.objects.slice(0,56),OM.objects)&&M.objects.length===57);
 add("prior60 identity rows unchanged",eq(Ids.objects.slice(0,60),OI.objects)&&Ids.objects.length===61);
 add("sole appended carrier and identity exact",eq(M.objects[56],A.carrier)&&eq(Ids.objects[60],A.identity));
 add("all prior accepted edges unchanged",Object.keys(OM.accepted_imports).every(k=>eq(M.accepted_imports[k],OM.accepted_imports[k])));
 add("sole new accepted edge exact",Object.keys(M.accepted_imports).length===Object.keys(OM.accepted_imports).length+1&&eq(M.accepted_imports.OneEightLow111FiveFourNineZeroOrLowerReturnCore,A.accepted_imports.OneEightLow111FiveFourNineZeroOrLowerReturnCore));
 add("minimal source closure retained",eq(C.source_imports,target.source_imports)&&C.no_target_in_provider_graph&&!providers.includes(target.module));
 add("closure count joins",eq(C.counts,{providers:57,identities:61,parts:232,decoded_bytes:124407840})&&T.required_selected_providers===57&&T.required_historical_identities===61&&T.final_encoded_parts===232&&T.final_decoded_bytes===124407840);
 add("provider DATA-only closure actions",C.provider_payload_fetches===0&&C.provider_decodes===0&&C.provider_executions===0);
 add("manifest physical custody binding",M.physical_custody_sha256===I.identities.pin.sha256&&T.physical_custody_sha256===I.identities.pin.sha256);
 add("manifest target and disabled status",eq(M.target_order,[target.module])&&M.activation_enabled===false&&M.complete===true&&M.unresolved.length===0);
 add("template current manifest binding",eq(T.closed_manifest_pin,[I.manifest.pin.bytes,I.manifest.pin.sha256]));
 add("template current executable bindings",T.approved_runner_sha256===I.runner.pin.sha256&&T.approved_workflow_sha256===I.workflow.pin.sha256);
 add("template source authority exact",eq(T.current_source_authority.source,I.source.pin)&&eq(T.current_source_authority.audit,I.audit.pin)&&eq(T.current_source_peer,I.sourcePeer.pin));
 add("template actual baseline joins",eq(T.current_executed_baseline,I.actualBaseline)&&I.actualBaseline.head==="ababf01766cd8d21d1b50432e2159e5a4a6bd2c0"&&I.actualBaseline.run===52774115695&&I.actualBaseline.job===163346113076);
 add("baseline controls retained without rerun",I.actualBaseline.genuine_control_comparisons===42&&I.actualBaseline.genuine_control_assessments===12&&I.actualBaseline.prior_suites_rerun===0);
 add("template current scope",T.scope_id==="282core"&&T.current_revision==="282core"&&eq(T.target_order,[target.module])&&T.maximum_new_targets===1);
 add("template disabled",T.enabled===false&&T.status==="DISABLED_CURRENT_ROOT_CONTROL_REVIEW_REQUIRED");
 for(const k of ["activation_id","approved_preparation_commit","current_control_review_pin","approved_task_id","task","deduplication","required_actual_actor","required_current_control_review"])add("fresh authority null "+k,T[k]===null);
 add("fresh accounting remains unbound",T.prior_accounting.prior_consumed_seconds===null&&T.prior_accounting.all_column50_seconds===null&&T.latest_root_accounting_observation.operative_ledger===false&&T.latest_root_accounting_observation.exact_total_seconds===null&&T.latest_root_accounting_observation.known_lower_bound_seconds===null);
 add("unknown70705 preserved",T.prior_accounting.old70705_status==="INTERRUPTED_UNKNOWN"&&T.prior_accounting.unknown_historical_remainder==="UNQUANTIFIED");
 add("provider compile/replay remains zero",eq(T.provider_restoration,{mode:"EXACT_ACCEPTED_OBJECT_BYTES_ONLY",accepted_modules:57,provider_compile_count:0,provider_replay_count:0,new_provider_mathematical_credit:0}));
 add("all resource metadata unchanged",eq(T.limits,JSON.parse(I.baselineTemplate.body).limits)&&T.runner_budget_seconds===750);
 add("whole prior failure histories retained",eq(T.historical_original280_failure,JSON.parse(I.baselineTemplate.body).historical_original280_failure)&&eq(T.historical_original273_failure,JSON.parse(I.baselineTemplate.body).historical_original273_failure));
 add("current provider already admitted once",eq(T.required_actual_parent280_admission.admission,I.admission.pin)&&T.required_actual_parent280_admission.whole_runner_charge_seconds==="101.524547011"&&T.required_actual_parent280_admission.provider_compile_count===0&&T.required_actual_parent280_admission.provider_replay_count===0);
 add("current receipt actual public path",T.required_actual_parent280_admission.public_receipt_path.endsWith("/public/LEAN_VERIFICATION.redacted.json"));
 add("operative current peer alias",T.operative_peer_alias===I.root+"/CURRENT_CONTROL_REVIEW.json");
 add("operative source peer alias",T.required_source_publication_binding.genuine_peer_required_installation_alias===I.root+"/CURRENT_SOURCE_REVIEW.json");
 add("workflow exact current runner hash twice",W.split(I.runner.pin.sha256).length-1===2);
 add("workflow current identity pin",W.includes('len(custody)=='+I.identities.pin.bytes)&&W.includes(I.identities.pin.sha256)&&!W.includes("ACCEPTED_OBJECT_IDENTITIES_60.json"));
 add("workflow current routes",W.includes(I.root+"/ACTIVATION.json")&&W.includes('workflow=fetch("'+I.workflowPath+'",100000)'));
 add("workflow unchanged main route/permissions/deadlines",W.includes("      - main\n")&&W.includes("permissions: {}\n")&&W.includes("timeout-minutes: 14")&&W.includes("timeout-minutes: 13")&&W.includes('assert os.environ["GITHUB_RUN_ATTEMPT"]=="1"')&&W.includes("started+120*10**9"));
 const recipe=JSON.parse(I.aliasRecipe.body);
 add("eight exact operative current aliases",recipe.required_current_files.length===8&&recipe.required_current_files.every(x=>x.pin&&x.origin));
 add("fresh Root-only final aliases unbound",recipe.fresh_root_only_files.length===2&&recipe.fresh_root_only_files.every(x=>x.pin===null));
 add("unchanged standard pin alias contract",recipe.required_unchanged_runtime_file.bytes===298950&&recipe.required_unchanged_runtime_file.sha256===T.standard_pins_sha256);
 add("required audit filename follows runtime suffix",recipe.required_current_files.some(x=>x.path===I.root+"/source/"+target.module+"Audit.lean.txt"&&eq(x.pin,I.audit.pin)));
 const failed=rows.filter(x=>!x.pass);
 return{schema:"p196-native282-current-author-comparisons-v1",status:failed.length?"FAIL_CURRENT_AUTHOR_CHECKS":"PASS_CURRENT_AUTHOR_CHECKS",counts:{comparisons:rows.length,passed:rows.length-failed.length,failed:failed.length},rows,source_proof_suite_rerun:0,old_control_suite_rerun:0,provider_payload_execution:0,native_execution:0,ref_mutation:0,qualification:"Current control/metadata/origin DATA comparisons only. Existing closure graph result and source168/18 authority are bound, not credited as newly rerun proofs or independent current controls."};
}
