/* Bounded pure-JS transcript-parser replacement; the historical helper was not recovered.
 * API: verifyNativeTranscript(input, evidenceUtilities). No I/O or native execution.
 */
function nativeTranscriptSupport(U) {
  if (!U || typeof U.utf8encode !== "function" || typeof U.sha256 !== "function") throw Error("Evidence utilities required");
  const keys = x => x && typeof x === "object" && !Array.isArray(x) ? Object.keys(x).sort() : [];
  const eq = (a,b) => {
    if(a===b)return true;
    if(a===null||b===null||typeof a!=="object"||typeof b!=="object")return false;
    if(Array.isArray(a)||Array.isArray(b))return Array.isArray(a)&&Array.isArray(b)&&a.length===b.length&&a.every((v,i)=>eq(v,b[i]));
    const ka=keys(a),kb=keys(b);return ka.length===kb.length&&ka.every((k,i)=>k===kb[i]&&eq(a[k],b[k]));
  };
  const hex=(s,n=64)=>typeof s==="string"&&new RegExp("^[0-9a-f]{"+n+"}$").test(s);
  const positive=n=>Number.isSafeInteger(n)&&n>0;
  const moduleName=s=>typeof s==="string"&&/^[A-Za-z_][A-Za-z_0-9]*(?:\.[A-Za-z_][A-Za-z_0-9]*)*$/.test(s);
  const binding=b=>b&&eq(keys(b),["bytes","sha256"])&&positive(b.bytes)&&hex(b.sha256);
  const hash=t=>U.sha256(U.utf8encode(t));
  const ptr=(path,k)=>path+"/"+String(k).replace(/~/g,"~0").replace(/\//g,"~1");
  function parseRecord(text) {
    let i=0;const numbers=Object.create(null);
    const ws=()=>{while(i<text.length&&/[ \t\r\n]/.test(text[i]))i++;};
    function string(){
      const start=i++;
      while(i<text.length){const c=text[i++];if(c==='"')return JSON.parse(text.slice(start,i));if(c==="\\")i++;}
      throw Error("Unterminated JSON string");
    }
    function value(path,depth){
      if(depth>64)throw Error("Record nesting exceeds 64");
      ws();const c=text[i];
      if(c==='"')return string();
      if(c==="{"){
        i++;ws();const out=Object.create(null),seen=new Set();
        if(text[i]==="}"){i++;return out;}
        for(;;){
          ws();if(text[i]!=='"')throw Error("Expected object key");const k=string();
          if(seen.has(k))throw Error("Duplicate JSON key: "+k);seen.add(k);
          ws();if(text[i++]!==":")throw Error("Expected colon");
          out[k]=value(ptr(path,k),depth+1);ws();const end=text[i++];
          if(end==="}")return out;if(end!==",")throw Error("Expected object comma");
        }
      }
      if(c==="["){
        i++;ws();const out=[];if(text[i]==="]"){i++;return out;}
        for(;;){out.push(value(ptr(path,out.length),depth+1));ws();const end=text[i++];if(end==="]")return out;if(end!==",")throw Error("Expected array comma");}
      }
      for(const [token,out]of[["true",true],["false",false],["null",null]])if(text.slice(i,i+token.length)===token){i+=token.length;return out;}
      const m=text.slice(i).match(/^-?(?:0|[1-9][0-9]*)(?:\.[0-9]+)?(?:[eE][+-]?[0-9]+)?/);
      if(!m)throw Error("Invalid JSON value");i+=m[0].length;const out=Number(m[0]);
      if(!Number.isFinite(out)||(!/[.eE]/.test(m[0])&&!Number.isSafeInteger(out)))throw Error("Unsafe JSON number");
      numbers[path]=m[0];return out;
    }
    const parsed=value("",0);ws();if(i!==text.length)throw Error("Trailing JSON bytes");
    return {value:parsed,numbers};
  }
  const quote=t=>JSON.stringify(t).replace(/[\u007f-\uffff]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0"));
  function pythonRecord(v,numbers,path="",depth=0){
    if(v===null)return"null";
    if(typeof v==="string")return quote(v);
    if(typeof v==="boolean")return v?"true":"false";
    if(typeof v==="number"){if(!(path in numbers))throw Error("Missing original number token");return numbers[path];}
    const pad="  ".repeat(depth),inner=pad+"  ";
    if(Array.isArray(v))return v.length?"[\n"+v.map((x,i)=>inner+pythonRecord(x,numbers,ptr(path,i),depth+1)).join(",\n")+"\n"+pad+"]":"[]";
    const kk=keys(v);return kk.length?"{\n"+kk.map(k=>inner+quote(k)+": "+pythonRecord(v[k],numbers,ptr(path,k),depth+1)).join(",\n")+"\n"+pad+"}":"{}";
  }
  const allowed=["Classical.choice","Quot.sound","propext"];
  function axioms(text){
    const values=Object.create(null),duplicates=[];
    const put=(n,v)=>{if(Object.prototype.hasOwnProperty.call(values,n))duplicates.push(n);values[n]=v.sort();};
    for(const m of text.matchAll(/'([^']+)' depends on axioms:\s*\[([^\]]*)\]/g))put(m[1],m[2].split(",").map(x=>x.trim()).filter(Boolean));
    for(const m of text.matchAll(/'([^']+)' does not depend on any axioms/g))put(m[1],[]);
    return{values,duplicates,allowed:Object.values(values).every(v=>v.every(a=>allowed.includes(a)))};
  }
  function normalizeLine(line,i){
    if(i===0&&line.charCodeAt(0)===0xfeff)line=line.slice(1);
    return line.replace(/^\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}(?:\.\d+)?Z /,"");
  }
  return{keys,eq,hex,positive,moduleName,binding,hash,parseRecord,pythonRecord,axioms,normalizeLine,allowed};
}

function nativeTranscriptSetup(S) {
  const {input:I,H,check:C}=S,{keys,eq,hex,positive,moduleName,binding}=H;
  if(!I||typeof I.log!=="string"||!I.scope||!I.fullTypes||!I.identity||!I.originalMetadata)throw Error("Missing required transcript inputs");
  const scope=I.scope,types=I.fullTypes,id=I.identity,M=I.originalMetadata;
  const bytes=S.U.utf8encode(I.log);S.terminalBytes=bytes.length;S.terminalHash=S.U.sha256(bytes);
  C("terminal_exact_bytes_and_sha256",I.terminalPin?.bytes===S.terminalBytes&&I.terminalPin?.sha256===S.terminalHash);
  C("identity_exact_ids_and_head",hex(id.head,40)&&positive(id.run_id)&&positive(id.job_id)&&positive(id.run_attempt));
  C("original_run_identity",M.run?.id===id.run_id&&M.run?.head_sha===id.head&&M.run?.run_attempt===id.run_attempt&&M.run?.head_branch===scope.activation_branch);
  C("original_job_identity",M.job?.id===id.job_id&&M.job?.run_id===id.run_id);
  C("original_metadata_completed",M.run?.status==="completed"&&M.job?.status==="completed");
  C("original_conclusions_consistent",M.run?.conclusion===M.job?.conclusion&&["success","failure","cancelled","timed_out"].includes(M.job?.conclusion));
  C("scope_frozen_and_source_bound",scope.status==="FROZEN"&&hex(scope.source_commit,40)&&hex(scope.activation_base,40));
  C("scope_strict_mode",scope.mode==="standalone-strict-compile-official-same-object-replay-expanded-type-and-axiom-audit");
  C("scope_no_old_or_canonical_work",scope.old_builds===0&&scope.old_replays===0&&scope.new_tool_builds===0&&scope.new_trace_files===0&&scope.new_ledger_entries===0&&scope.canonical_verifier_invoked===false);
  C("scope_original_sources_and_receipts",scope.target_sources_unchanged===true&&scope.authentic_original_receipt_binding===true);
  const targets=scope.targets;S.targets=Array.isArray(targets)?targets:[];
  if(!Array.isArray(targets)||!targets.length||targets.length>64)throw Error("Scope must contain 1..64 targets");
  const modules=targets.map(t=>t.module),endpoints=targets.flatMap(t=>t.endpoints||[]);
  S.modules=modules;
  C("scope_unique_modules",modules.every(moduleName)&&new Set(modules).size===modules.length);
  C("scope_unique_endpoints",endpoints.every(moduleName)&&new Set(endpoints).size===endpoints.length);
  C("scope_exact_counts",scope.new_module_count===targets.length&&scope.new_endpoint_count===endpoints.length&&scope.new_native_stages===3*targets.length);
  C("full_type_inventory_counts",types.new_module_count===targets.length&&types.new_endpoint_count===endpoints.length&&Array.isArray(types.modules)&&types.modules.length===targets.length);
  const old=I.expectedOldObjects;
  C("old_object_scope_exact_count",!!old&&keys(old).length===scope.old_module_count&&keys(old).every(m=>moduleName(m)&&!modules.includes(m)&&binding(old[m])));
  if(!old||typeof old!=="object")throw Error("Expected original object bindings required");
  C("official_checker_pin",hex(I.expectedCheckerSha256));
  S.expectedObjects=Object.fromEntries(modules.map(m=>[m,null]));
  for(let i=0;i<targets.length;i++){
    const t=targets[i],tm=types.modules?.[i],tag="target_"+(i+1);
    C(tag+"_source_audit_pins",positive(t.source_bytes)&&hex(t.source_sha256)&&hex(t.source_git_blob,40)&&positive(t.audit_bytes)&&hex(t.audit_sha256)&&hex(t.audit_git_blob,40)&&hex(t.source_origin_commit,40)&&hex(t.audit_origin_commit,40));
    C(tag+"_endpoint_inventory",Array.isArray(t.endpoints)&&t.endpoints.length>0&&t.endpoints.every(e=>e.startsWith(t.module+"."))&&t.explicit_imported_types===t.endpoints.length);
    C(tag+"_axiom_print_inventory",eq(t.source_axiom_resolved_endpoints,t.endpoints)&&eq(t.audit_axiom_commands,t.endpoints));
    C(tag+"_source_not_edited",t.source_or_audit_edited===false);
    C(tag+"_full_type_module",tm?.module===t.module&&eq(tm?.endpoints,t.endpoints));
    for(const role of["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types"])C(tag+"_"+role+"_keys",eq(keys(tm?.[role]),[...t.endpoints].sort()));
    C(tag+"_full_types_exact",!!tm&&t.endpoints.every(e=>typeof tm.raw_public_types?.[e]==="string"&&typeof tm.raw_expanded_types?.[e]==="string"&&tm.raw_public_types[e].trim().length>0&&tm.raw_public_types[e].trim()===tm.raw_expanded_types[e].trim()&&tm.full_public_types?.[e]===tm.raw_public_types[e].trim()&&tm.full_expanded_types?.[e]===tm.raw_expanded_types[e].trim()));
    C(tag+"_direct_import_order",Array.isArray(t.imports)&&new Set(t.imports).size===t.imports.length&&t.imports.every(m=>m==="Std"||Object.prototype.hasOwnProperty.call(old,m)||modules.slice(0,i).includes(m)));
    S.expectedSources[t.module]=t.source_sha256;
    for(const kind of["compile","replay","audit"])S.planned.push({name:String(i+1).padStart(2,"0")+"-"+kind,kind,module:t.module,target:t,index:i+1});
  }
}

function nativeTranscriptStage(S,event) {
  const {input:I,H,check:C}=S,{eq,keys,hex,binding,axioms,hash,pythonRecord}=H;
  const s=event.decoded.value,expected=S.planned[S.stages.length],begin=S.checks.length;
  S.stages.push(s);
  const tag=typeof s.name==="string"?s.name:"malformed_stage_"+S.stages.length;
  const required=["name","status","module","kind","command","cwd","environment","returncode","timed_out","interrupted","failure","warning_seen","elapsed_seconds","aggregate_wall_seconds","source_hashes_before","source_hashes_after","object_hashes_before","object_hashes_after","dependency_context_sha256","direct_dependency_bindings","log_sha256","cpu_affinity","address_space_limit_bytes"].sort();
  C(tag+"_record_fields",eq(keys(s),required));
  C(tag+"_ordered_identity",!!expected&&s.name===expected.name&&s.kind===expected.kind&&s.module===expected.module);
  C(tag+"_no_duplicate",!S.seenStages.has(s.name));S.seenStages.add(s.name);
  C(tag+"_not_after_failure",!S.explicitFailure);
  if(!expected)throw Error("More stages than frozen scope");
  if(expected.kind==="compile"&&expected.index>1)C(tag+"_prior_module_accepted",!!S.acceptedMap[S.targets[expected.index-2].module]);
  const ax=axioms(event.segment);
  C(tag+"_source_before",eq(s.source_hashes_before,S.expectedSources));
  C(tag+"_objects_before",eq(s.object_hashes_before,S.expectedObjects));
  C(tag+"_context_hash",hex(s.dependency_context_sha256)&&(S.contextHash===null||S.contextHash===s.dependency_context_sha256));
  if(S.contextHash===null)S.contextHash=s.dependency_context_sha256;
  C(tag+"_log_pin",hex(s.log_sha256));
  C(tag+"_strict_resources",s.address_space_limit_bytes===8589934592&&Array.isArray(s.cpu_affinity)&&s.cpu_affinity.length===1&&Number.isSafeInteger(s.cpu_affinity[0])&&s.cpu_affinity[0]>=0);
  C(tag+"_timing_fields",Number.isFinite(s.elapsed_seconds)&&s.elapsed_seconds>=0&&Number.isFinite(s.aggregate_wall_seconds)&&s.aggregate_wall_seconds>=s.elapsed_seconds&&s.aggregate_wall_seconds>=S.previousAggregate);
  S.previousAggregate=s.aggregate_wall_seconds;
  const env=s.environment,requiredEnv=["LEAN_PATH","LEAN_SYSROOT","PATH","LC_ALL","LEAN_NUM_THREADS","KERNEL_REPLAY_JOBS","KERNEL_REPLAY_BATCH_SIZE","TMPDIR"].sort();
  C(tag+"_environment_keys",eq(keys(env).filter(k=>k!=="RUNNER_TRACKING_ID"),requiredEnv)&&(!("RUNNER_TRACKING_ID" in(env||{}))||typeof env.RUNNER_TRACKING_ID==="string"));
  C(tag+"_single_thread_environment",env?.LC_ALL==="C"&&env?.LEAN_NUM_THREADS==="1"&&env?.KERNEL_REPLAY_JOBS==="1"&&env?.KERNEL_REPLAY_BATCH_SIZE==="1");
  C(tag+"_standalone_context_paths",typeof s.cwd==="string"&&s.cwd.startsWith("/")&&s.cwd.endsWith("/context")&&env?.LEAN_PATH===s.cwd&&env?.LEAN_SYSROOT===s.cwd.slice(0,-8)+"/runtime-extraction/runtime/toolchain"&&env?.PATH===env.LEAN_SYSROOT+"/bin:/bin:/usr/bin"&&typeof env?.TMPDIR==="string"&&env.TMPDIR.startsWith("/"));
  if(S.firstContext===null){S.firstContext=s.cwd;S.firstEnv=env;}
  C(tag+"_stable_context_environment",s.cwd===S.firstContext&&eq(env,S.firstEnv));
  const lean=env?.LEAN_SYSROOT+"/bin/lean",checker=s.cwd?.slice(0,-8)+"/runtime-extraction/runtime/checker/.lake/build/bin/lean4checker",file=expected.module.replace(/\./g,"/");
  const flags=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"];
  const cmd=expected.kind==="compile"?[lean,...flags,"-o",file+".olean",file+".lean"]:expected.kind==="replay"?[checker,"-v",expected.module]:[lean,...flags,"ImportedAudit"+expected.index+".lean"];
  C(tag+"_exact_strict_command",eq(s.command,cmd));
  const direct=Object.create(null),old=I.expectedOldObjects;
  for(const dep of expected.target.imports)direct[dep]=dep==="Std"?"7d3771da25b893da62564bf8198487ff28f01af5cbd410be88d493a4921b2bb1":Object.prototype.hasOwnProperty.call(old,dep)?old[dep]:S.acceptedMap[dep]?.object||null;
  C(tag+"_exact_direct_dependencies",Object.values(direct).every(v=>v!==null)&&eq(s.direct_dependency_bindings,direct));
  const pass=s.returncode===0&&s.timed_out===false&&s.interrupted===false&&s.failure===null&&s.warning_seen===false;
  C(tag+"_status_equation",["PASS","FAILED"].includes(s.status)&&(s.status==="PASS")===pass&&typeof s.timed_out==="boolean"&&typeof s.interrupted==="boolean"&&typeof s.warning_seen==="boolean"&&(s.failure===null||typeof s.failure==="string")&&(s.returncode===null||Number.isSafeInteger(s.returncode)));
  if(s.status==="PASS"){
    C(tag+"_within_total_wall_budget",s.aggregate_wall_seconds<=1200);
    C(tag+"_source_after",eq(s.source_hashes_after,S.expectedSources));
    C(tag+"_object_after_keys",eq(keys(s.object_hashes_after),[...S.modules].sort()));
    const after=s.object_hashes_after||{};
    C(tag+"_other_objects_unchanged",S.modules.filter(m=>m!==expected.module).every(m=>eq(after[m],S.expectedObjects[m])));
    if(expected.kind==="compile")C(tag+"_fresh_object",S.expectedObjects[expected.module]===null&&binding(after[expected.module]));
    else C(tag+"_same_object",eq(after,S.expectedObjects)&&binding(after[expected.module]));
    if(expected.kind!=="replay"){
      C(tag+"_axiom_output_unique",ax.duplicates.length===0);
      C(tag+"_axiom_output_exact_endpoints",eq(keys(ax.values),[...expected.target.endpoints].sort()));
      C(tag+"_only_standard_axioms",ax.allowed);
    }else C(tag+"_official_replay_output",event.segment.split("\n").some(l=>l==="replaying "+expected.module));
    S.expectedObjects=after;
  }else{
    S.explicitFailure=true;
    C(tag+"_failure_not_clean_success",!pass);
    C(tag+"_failed_after_source_honest",s.source_hashes_after===null?typeof s.failure==="string"&&s.failure.startsWith("integrity:"):eq(s.source_hashes_after,S.expectedSources));
    C(tag+"_failed_after_objects_honest",s.object_hashes_after===null?typeof s.failure==="string"&&s.failure.startsWith("integrity:"):eq(keys(s.object_hashes_after),[...S.modules].sort())&&S.modules.filter(m=>m!==expected.module).every(m=>eq(s.object_hashes_after[m],S.expectedObjects[m])));
    S.failedAxiomDiagnostics.push({stage:s.name,observed_axioms:ax.values,duplicates:ax.duplicates,contains_unapproved_axioms:!ax.allowed,accepted:false});
  }
  const receipt=Object.fromEntries(Object.entries(s).filter(([key])=>key!=="name"));
  S.details.push({name:s.name,line:event.line,raw_segment_start_line:event.startLine,receipt_sha256:hash(pythonRecord(receipt,event.decoded.numbers)+"\n"),observed_axioms:ax.values,status:s.status,checks_passed:S.checks.slice(begin).every(c=>c.pass)});
  S.lastEvent={type:"stage",module:s.module,name:s.name,line:event.line};
}

function nativeTranscriptAccept(S,event) {
  const {input:I,H,check:C}=S,{eq,keys,binding}=H;
  const a=event.decoded.value,expected=S.targets[S.accepted.length],begin=S.checks.length;
  S.accepted.push(a);const tag="accepted_"+S.accepted.length;
  const required=["status","module","source_commit","original_source_packet_commit","source_sha256","source_bytes","object","trace","canonical_replay_key","endpoints","explicit_imported_types","observed_axioms","stage_receipts","dependency_context_sha256","checker","old_module_builds","old_module_replays","old_mathematical_credit","canonical_verifier_invoked","ledger_written"].sort();
  C(tag+"_record_fields",eq(keys(a),required));
  C(tag+"_ordered_module",!!expected&&a.module===expected.module);
  C(tag+"_no_duplicate",!S.seenModules.has(a.module));S.seenModules.add(a.module);
  C(tag+"_after_own_audit",S.lastEvent?.type==="stage"&&S.lastEvent.module===a.module&&S.lastEvent.name===String(S.accepted.length).padStart(2,"0")+"-audit"&&!S.explicitFailure);
  if(!expected)throw Error("More accepted modules than frozen scope");
  const own=S.stages.slice(-3),details=S.details.slice(-3);
  C(tag+"_exact_three_pass_stages",S.stages.length===3*S.accepted.length&&own.length===3&&own.every((s,i)=>s.module===a.module&&s.kind===["compile","replay","audit"][i]&&s.status==="PASS")&&details.every(d=>d.checks_passed));
  C(tag+"_actual_heads",a.source_commit===I.identity.head&&a.original_source_packet_commit===I.scope.source_commit);
  C(tag+"_status_and_source",a.status==="STANDALONE_ACCEPTED_MODULE"&&a.source_sha256===expected.source_sha256&&a.source_bytes===expected.source_bytes);
  C(tag+"_exact_endpoint_count_and_names",eq(a.endpoints,expected.endpoints)&&a.explicit_imported_types===expected.endpoints.length);
  C(tag+"_axiom_coverage",eq(keys(a.observed_axioms),[...expected.endpoints].sort()));
  C(tag+"_allowed_axioms",keys(a.observed_axioms).every(e=>Array.isArray(a.observed_axioms[e])&&a.observed_axioms[e].every(x=>H.allowed.includes(x))&&eq(a.observed_axioms[e],[...a.observed_axioms[e]].sort())));
  C(tag+"_compile_audit_axioms_agree",details.length===3&&eq(details[0].observed_axioms,details[2].observed_axioms)&&eq(a.observed_axioms,details[2].observed_axioms));
  C(tag+"_same_accepted_object",binding(a.object)&&eq(a.object,S.expectedObjects[a.module])&&own.every(s=>eq(s.object_hashes_after?.[a.module],a.object)));
  C(tag+"_three_original_receipt_hashes",eq(a.stage_receipts,details.map(d=>({name:d.name,sha256:d.receipt_sha256,status:"PASS"}))));
  C(tag+"_same_dependency_context",a.dependency_context_sha256===S.contextHash&&own.every(s=>s.dependency_context_sha256===a.dependency_context_sha256));
  C(tag+"_official_checker_binding",a.checker?.sha256===I.expectedCheckerSha256&&a.checker?.path===S.firstContext?.slice(0,-8)+"/runtime-extraction/runtime/checker/.lake/build/bin/lean4checker"&&eq(keys(a.checker),["path","sha256"]));
  C(tag+"_no_old_native_credit",a.old_module_builds===0&&a.old_module_replays===0&&a.old_mathematical_credit===0);
  C(tag+"_standalone_no_trace_or_ledger",a.trace===null&&a.canonical_replay_key===null&&a.canonical_verifier_invoked===false&&a.ledger_written===false);
  S.modulePassedChecks[a.module]=S.checks.slice(begin).every(c=>c.pass);
  S.acceptedMap[a.module]=a;S.lastEvent={type:"accepted",module:a.module,line:event.line};
}

function verifyNativeTranscript(input,U) {
  "use strict";
  const S={input,U,H:nativeTranscriptSupport(U),checks:[],stages:[],accepted:[],details:[],targets:[],modules:[],planned:[],expectedSources:Object.create(null),expectedObjects:Object.create(null),acceptedMap:Object.create(null),modulePassedChecks:Object.create(null),failedAxiomDiagnostics:[],seenStages:new Set(),seenModules:new Set(),explicitFailure:false,lastEvent:null,contextHash:null,firstContext:null,firstEnv:null,previousAggregate:-1,terminalHash:null,terminalBytes:null};
  S.check=(name,pass,detail)=>{const row={name,pass:pass===true};if(detail!==undefined)row.detail=detail;S.checks.push(row);return row.pass;};
  try {
    nativeTranscriptSetup(S);
    const stagePrefix="R95_HEAD117_STAGE ",acceptPrefix="R95_HEAD117_MODULE_ACCEPTED ";
    const lines=input.log.split("\n").map(S.H.normalizeLine);
    let start=0;
    for(let i=0;i<lines.length;i++){
      const line=lines[i];
      if(line.startsWith(stagePrefix)){
        const event={decoded:S.H.parseRecord(line.slice(stagePrefix.length)),segment:lines.slice(start,i).join("\n"),line:i+1,startLine:start+1};
        nativeTranscriptStage(S,event);start=i+1;
      }else if(line.startsWith(acceptPrefix)){
        nativeTranscriptAccept(S,{decoded:S.H.parseRecord(line.slice(acceptPrefix.length)),line:i+1});start=i+1;
      }else if(/^R95_HEAD117_(?:STAGE|MODULE_ACCEPTED)(?:\s|$)/.test(line))S.check("malformed_native_marker_line_"+(i+1),false);
    }
    S.check("stage_count_bounded",S.stages.length<=S.planned.length);
    S.check("acceptance_count_bounded",S.accepted.length<=S.targets.length);
    S.check("explicit_failure_is_last_stage",S.stages.every((s,i)=>s.status!=="FAILED"||i===S.stages.length-1));
    const allDone=S.accepted.length===S.targets.length&&S.stages.length===S.planned.length&&S.stages.every(s=>s.status==="PASS");
    S.check("success_requires_full_cohort",input.originalMetadata.job.conclusion!=="success"||allDone);
    S.check("failed_stage_requires_non_success_job",!S.stages.some(s=>s.status==="FAILED")||input.originalMetadata.job.conclusion!=="success");
    S.check("accepted_modules_form_prefix",S.accepted.every((a,i)=>a.module===S.targets[i]?.module));
  }catch(error){S.check("parser_rejected_malformed_or_unsupported_input",false,String(error?.message||error));}
  const acceptedNames=S.accepted.map(a=>a.module),failedNames=S.targets.filter(t=>S.stages.some(s=>s.module===t.module&&s.status==="FAILED")).map(t=>t.module),attempted=new Set(S.stages.map(s=>s.module));
  const incomplete=S.targets.filter(t=>attempted.has(t.module)&&!acceptedNames.includes(t.module)&&!failedNames.includes(t.module)).map(t=>t.module),unattempted=S.targets.filter(t=>!attempted.has(t.module)).map(t=>t.module);
  const failures=S.checks.filter(c=>!c.pass),valid=failures.length===0;
  const full=valid&&input.originalMetadata?.job?.conclusion==="success"&&S.accepted.length===S.targets.length&&S.stages.length===S.planned.length&&S.stages.every(s=>s.status==="PASS");
  return{
    schema:"p196-root95-original-native-transcript-review-v1",
    parser_schema:"p196-pure-js-native-transcript-parser-recovery-v1",
    status:valid?full?"TRANSCRIPT_VALID_FULL_NATIVE_RESULT":S.accepted.length?"TRANSCRIPT_VALID_PARTIAL_NATIVE_RESULT":"TRANSCRIPT_VALID_NO_ACCEPTED_MODULE":"TRANSCRIPT_VALIDATION_FAILED",
    identity:input?.identity||null,original_job_conclusion:input?.originalMetadata?.job?.conclusion||null,
    stages:S.stages,accepted:S.accepted,stage_record_bindings:S.details,
    checks:S.checks,checks_passed:S.checks.length-failures.length,checks_failed:failures.length,blockers:failures.map(c=>c.name),
    transcript_valid:valid,full_cohort_native_acceptance:full,partial_acceptance_verified:valid&&S.accepted.length>0&&!full,
    native_stage_count:S.stages.length,accepted_module_count:S.accepted.length,accepted_endpoint_count:S.accepted.reduce((n,a)=>n+(Array.isArray(a.endpoints)?a.endpoints.length:0),0),
    failed_stages:S.stages.filter(s=>s.status==="FAILED").map(s=>s.name),
    partition:{accepted:acceptedNames,failed:failedNames,incomplete_unaccepted:incomplete,unattempted},
    verified_accepted_modules:valid?acceptedNames.filter(m=>S.modulePassedChecks[m]):[],
    failed_stage_axiom_diagnostics:S.failedAxiomDiagnostics,
    terminal_log_bytes:S.terminalBytes,terminal_log_sha256:S.terminalHash,
    supplied_scope_compact_json_sha256:input?.scope?S.H.hash(JSON.stringify(input.scope)):null,
    supplied_full_types_compact_json_sha256:input?.fullTypes?S.H.hash(JSON.stringify(input.fullTypes)):null,
    identity_assurance:"Run/job/attempt and conclusion are checked against caller-supplied original metadata. Accepted markers bind activation HEAD and original source snapshot. A terminal alone does not independently authenticate a GitHub job ID.",
    receipt_assurance:"Stage receipt SHA256 uses the original marker number tokens with the executed controller's sorted, indented ASCII JSON encoding. Stage log SHA256 remains a declared original receipt pin; GitHub output is not claimed to be the exact per-stage file.",
    source_and_object_assurance:"Checks authenticate recorded source/object identities and same-object stages. This parser reads no .olean and reruns no Lean, checker, proof, original artifact, or byte-intake validator.",
    input_hash_assurance:"Compact object hashes preserve supplied insertion order and are not repository-file SHA256s.",
    fresh_native_execution:false,new_mathematical_credit:false,original_endpoint_requests:0,
    original196_status:"UNRESOLVED; this transcript parser does not prove or disprove P196."
  };
}


/* Fixed eight selected actual196 history modules / union141 wrapper. The preceding generic parser is literal.
 * Pure function only: no network, filesystem, native process or one-shot latch.
 * Root supplies the one actual saved original and owns its external intake latch.
 */
const NEXT_EIGHT_SELECTED_HISTORY_STATIC_PIN = {"bytes":262030,"sha256":"1fc32735ba5f6afed5688b20d8d335d908ddbd95016b8b218f8ec18e9018dc9b","git_blob":"19c61d15692174a82c82e97044ceec4026ab92e3"};
const NEXT_EIGHT_SELECTED_HISTORY_BASELINE_PIN = {"bytes":25151,"sha256":"5bf976e42cf9ede69ad4d98a908ea1a163a062224d9beb86c333e3cd314159e5","git_blob":"30c6a501955854458c77529902222c84b7fa877c"};

function verifyNextEightSelectedHistoryNativeTranscript(input, staticText, U) {
  "use strict";
  const checks = [];
  const check = (name, pass, detail) => {
    const row = {name, pass: pass === true};
    if (detail !== undefined) row.detail = detail;
    checks.push(row);
    return row.pass;
  };
  let fixed = null, base = null, bundle = null, terminal = null;
  let suppliedMetadata = null, suppliedOrigin = null, suppliedCommit = null;
  try {
    if (!U || typeof U.gitBlob !== "function") throw Error("Complete portable evidence utilities required");
    const H = nativeTranscriptSupport(U);
    const pin = text => {
      const bytes = U.utf8encode(text);
      return {bytes: bytes.length, sha256: U.sha256(bytes), git_blob: U.gitBlob(bytes)};
    };
    const exactPin = x => x && H.eq(H.keys(x), ["bytes","git_blob","sha256"]) &&
      H.positive(x.bytes) && H.hex(x.sha256) && H.hex(x.git_blob,40);
    const relative = x => typeof x === "string" && x.length > 0 &&
      !x.includes("\\") && !/[\u0000-\u001f\u007f]/.test(x) &&
      !x.startsWith("/") && x.split("/").every(v => v !== "" && v !== "." && v !== "..");
    const origin = x => x && H.hex(x.commit,40) && relative(x.path) &&
      exactPin({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob});
    if (typeof staticText !== "string" || !H.eq(pin(staticText), NEXT_EIGHT_SELECTED_HISTORY_STATIC_PIN))
      throw Error("The complete fixed static packet must match its compiled pin");
    check("static_packet_complete_pin", true);
    fixed = H.parseRecord(staticText).value;
    check("static_schema", fixed.schema === "p196-next-eight-selected-history-union141-parser-static-v1");
    check("fixed_current_counts", H.eq(fixed.fixed_counts,
      {modules:8,endpoints:19,native_stages:24,retained_providers:141,prospective_modules:149}));
    check("fixed_current_source", fixed.source_core === "b88c78ea6bfeb4a709ba7288b5891fe1e8827f1c");
    check("literal_strict_stage_pin", fixed.native_stage_pin.bytes === 5290 &&
      fixed.native_stage_pin.sha256 === "70080dd2d6620a526914134aa1823674e0bb9be56857b2817c4f62e409ff6edc");
    if (!input || input.schema !== "p196-next-eight-selected-history-union141-original-input-v1")
      throw Error("Current actual-input schema required");
    if (typeof input.log !== "string") throw Error("Complete saved original text required");
    terminal = pin(input.log);
    check("bounded_original_text", terminal.bytes > 0 &&
      terminal.bytes <= fixed.parser_limits.max_log_bytes);
    check("actual_terminal_pin", H.eq(input.terminalPin,
      {bytes:terminal.bytes,sha256:terminal.sha256}));
    suppliedOrigin = input.terminalOrigin || null;
    suppliedCommit = input.terminalCommit || null;
    check("saved_original_complete_origin", origin(suppliedOrigin) &&
      suppliedOrigin.bytes === terminal.bytes && suppliedOrigin.sha256 === terminal.sha256 &&
      suppliedOrigin.git_blob === terminal.git_blob);
    check("saved_original_commit_and_tree", suppliedCommit &&
      H.hex(suppliedCommit.sha,40) && H.hex(suppliedCommit.tree?.sha,40) &&
      suppliedCommit.sha === suppliedOrigin?.commit &&
      suppliedCommit.tree.sha === suppliedOrigin?.tree);
    const id = input.identity, M = input.originalMetadata, scope = input.scope;
    suppliedMetadata = M || null;
    check("actual_identity_fields", id && H.hex(id.head,40) &&
      H.positive(id.run_id) && H.positive(id.job_id) && H.positive(id.run_attempt));
    if (!scope || typeof scope !== "object" || Array.isArray(scope))
      throw Error("Actual frozen scope required");
    const stripFreeze = value => Object.fromEntries(Object.entries(value)
      .filter(([key]) => !fixed.freeze_fields.includes(key)));
    check("only_five_activation_fields_changed",
      H.eq(stripFreeze(scope), stripFreeze(fixed.scope_template)));
    check("actual_frozen_current_source", scope.status === "FROZEN" &&
      scope.source_commit === fixed.source_core && H.hex(scope.activation_base,40));
    check("actual_current_control_origins", origin(scope.root_control_review) &&
      origin(scope.independent_control_review) &&
      (scope.root_control_review.commit !== scope.independent_control_review.commit ||
       scope.root_control_review.path !== scope.independent_control_review.path));
    check("actual_workflow_identity", M?.run?.path === fixed.expected_workflow_path &&
      M.run.name === fixed.expected_workflow_name &&
      M.job?.name === fixed.expected_job_name &&
      (M.run.repository === undefined ||
       M.run.repository.full_name === "taco-jpg/p196-algorithm"));
    const steps = Array.isArray(M?.job?.steps) ? M.job.steps : [];
    const named = name => steps.filter(step => step.name === name);
    for (const role of ["preflight","prepare","native","collect"]) {
      check("one_named_" + role + "_step", named(fixed.expected_step_names[role]).length === 1);
    }
    const preflight = named(fixed.expected_step_names.preflight)[0];
    const prepare = named(fixed.expected_step_names.prepare)[0];
    const native = named(fixed.expected_step_names.native)[0];
    const collect = named(fixed.expected_step_names.collect)[0];
    check("ordered_native_workflow_steps", [preflight,prepare,native,collect]
      .every(step => step && H.positive(step.number)) &&
      preflight.number < prepare.number && prepare.number < native.number &&
      native.number < collect.number);
    const lines = input.log.split("\n").map(H.normalizeLine);
    const nativeLines = lines.filter(line =>
      /^R95_HEAD117_(?:STAGE|MODULE_ACCEPTED)(?:\s|$)/.test(line));
    check("bounded_native_marker_lines", nativeLines.every(line =>
      U.utf8encode(line).length <= fixed.parser_limits.max_marker_bytes));
    const cleanStep = step => step?.status === "completed" && step.conclusion === "success";
    check("native_events_require_completed_preflight_and_restoration",
      nativeLines.length === 0 || (cleanStep(preflight) && cleanStep(prepare)));
    const bundleLines = lines.filter(line => /^R95_HEAD117_BUNDLE(?:\s|$)/.test(line));
    check("at_most_one_original_bundle_marker", bundleLines.length <= 1);
    if (bundleLines.length === 1) {
      const line = bundleLines[0];
      if (!line.startsWith("R95_HEAD117_BUNDLE ") ||
          U.utf8encode(line).length > fixed.parser_limits.max_marker_bytes)
        throw Error("Malformed or oversized original bundle marker");
      const value = H.parseRecord(line.slice("R95_HEAD117_BUNDLE ".length)).value;
      check("original_bundle_marker_fields",
        H.eq(H.keys(value), ["bytes","mode","sha256"]) && H.positive(value.bytes) &&
        H.hex(value.sha256) && value.mode === "standalone");
      bundle = {member:fixed.transport_member, ...value};
    }
    if (checks.some(row => !row.pass)) throw Error("Current static/original binding checks failed");
    base = verifyNativeTranscript({
      log:input.log, scope, fullTypes:fixed.fullTypes, identity:id,
      originalMetadata:M, terminalPin:input.terminalPin,
      expectedOldObjects:fixed.expectedOldObjects,
      expectedCheckerSha256:fixed.expectedCheckerSha256
    }, U);
    check("native_step_success_requires_all_selected_admissions",
      native?.conclusion !== "success" ||
      (base.verified_accepted_modules.length === 8 && base.native_stage_count === 24));
    check("failed_stage_requires_failed_native_step",
      base.failed_stages.length === 0 ||
      (native?.status === "completed" &&
       ["failure","cancelled","timed_out"].includes(native.conclusion)));
    check("successful_job_has_literal_restoration_native_and_collection",
      M.job?.conclusion !== "success" ||
      (cleanStep(preflight) && cleanStep(prepare) && cleanStep(native) &&
       cleanStep(collect) && bundle !== null));
    check("native_event_step_completed", base.native_stage_count === 0 ||
      native?.status === "completed");
  } catch (error) {
    check("current_parser_rejected_input", false, String(error?.message || error));
  }
  const allChecks = checks.concat(base?.checks || []);
  const failures = allChecks.filter(row => !row.pass);
  const valid = failures.length === 0 && base?.transcript_valid === true;
  const verifiedNames = valid ? base.verified_accepted_modules : [];
  const accepted = valid ? base.accepted.filter(row => verifiedNames.includes(row.module)) : [];
  const full = valid && base.full_cohort_native_acceptance === true;
  const modules = fixed?.scope_template?.targets?.map(t => t.module) || [];
  const authority = accepted.map(record => {
    const target = fixed.scope_template.targets.find(t => t.module === record.module);
    const types = fixed.fullTypes.modules.find(t => t.module === record.module);
    return {
      module:record.module, acceptance_kind:"ORIGINAL_STANDALONE_NATIVE_ACCEPTANCE",
      accepted_record:record,
      source_origin:{commit:target.source_origin_commit,path:target.source_origin_path,
        bytes:target.source_bytes,sha256:target.source_sha256,git_blob:target.source_git_blob},
      audit_origin:{commit:target.audit_origin_commit,path:target.audit_origin_path,
        bytes:target.audit_bytes,sha256:target.audit_sha256,git_blob:target.audit_git_blob},
      source_review:target.original_source_review, full_type_inventory:types,
      imports:target.imports,
      source_packet_commit:fixed.source_core,
      source_controller_pin:fixed.controller_pin,
      retained_provider_union_pin:fixed.provider_union_pin,
      original_stage_records:base.stages.filter(s => s.module === record.module),
      original_stage_record_bindings:base.stage_record_bindings.filter(s =>
        record.stage_receipts.some(r => r.name === s.name)),
      object:record.object, dependency_context_sha256:record.dependency_context_sha256,
      terminal_origin:suppliedOrigin, received_carrier:null
    };
  });
  return {
    schema:"p196-next-eight-selected-history-union141-original-result-v1",
    parser_schema:"p196-next-eight-selected-history-union141-pinned-transcript-wrapper-v1",
    status:valid ? base.status : "TRANSCRIPT_VALIDATION_FAILED",
    transcript_valid:valid, source_core:fixed?.source_core || null,
    fixed_counts:fixed?.fixed_counts || null, static_packet_pin:NEXT_EIGHT_SELECTED_HISTORY_STATIC_PIN,
    literal_baseline_parser_pin:NEXT_EIGHT_SELECTED_HISTORY_BASELINE_PIN,
    identity:input?.identity || null,
    original_metadata:suppliedMetadata, terminal_origin:suppliedOrigin,
    terminal_commit:suppliedCommit, terminal_log_pin:terminal,
    original_job_conclusion:base?.original_job_conclusion ||
      suppliedMetadata?.job?.conclusion || null,
    original_inner_bundle:bundle,
    full_cohort_native_acceptance:full,
    all_selected_modules_admitted:valid && accepted.length === 8,
    partial_acceptance_verified:valid && accepted.length > 0 && !full,
    native_stage_count:base?.native_stage_count || 0,
    accepted_module_count:accepted.length,
    accepted_endpoint_count:accepted.reduce((n,row) => n + row.endpoints.length,0),
    verified_accepted_modules:verifiedNames, accepted,
    accepted_authority:authority,
    partition:valid ? base.partition : null,
    reported_partition:base?.partition || null,
    unverified_module_scope:valid ? [] : modules,
    reported_accepted_markers:base?.accepted || [],
    reported_accepted_module_count:base?.accepted_module_count || 0,
    stages:base?.stages || [], stage_record_bindings:base?.stage_record_bindings || [],
    failed_stages:base?.failed_stages || [],
    failed_stage_axiom_diagnostics:base?.failed_stage_axiom_diagnostics || [],
    checks:allChecks, checks_passed:allChecks.length - failures.length,
    checks_failed:failures.length, blockers:failures.map(row => row.name),
    full_type_inventory:fixed?.fullTypes || null,
    provider_union_pin:fixed?.provider_union_pin || null,
    complete_expected_old_objects:fixed?.expectedOldObjects || null,
    declared_checker_sha256:fixed?.expectedCheckerSha256 || null,
    receipt_assurance:base?.receipt_assurance ||
      "Original numeric tokens are required for Python-compatible receipt hashes.",
    identity_assurance:"Actual run/job/attempt, frozen source, caller-supplied terminal metadata and the complete saved-original Git pin are checked. This pure parser does not independently fetch or authenticate GitHub metadata or Git ancestry.",
    partition_assurance:"Unattempted means no original stage record was observed for that suffix. A process interrupted before its first marker cannot be distinguished from a process never started solely by this transcript.",
    acceptance_assurance:"Only the globally validated ordered prefix with compile, official same-object replay and full-type/standard-axiom audit is authoritative. Invalid input yields zero accepted authority. Failure-stage sorryAx is diagnostic only.",
    custody_assurance:"No object body is read. Native acceptance does not itself assert a received carrier or increase the retained provider pool.",
    one_shot_assurance:"Root owns the external original-acquisition/parser latch. This pure function cannot independently enforce that an external caller invokes it only once.",
    retained_provider_count:141, provider_retention_performed:false,
    original_endpoint_requests:0, artifact_requests:0, opaque_body_reads:0,
    native_processes:0, accepted_proof_replays:0, ref_mutations:0,
    actual_original_invocation_claimed_by_this_source:false,
    original196_status:"UNRESOLVED; this parser does not prove or disprove P196."
  };
}

module.exports = {
  verifyNextEightSelectedHistoryNativeTranscript,
  NEXT_EIGHT_SELECTED_HISTORY_STATIC_PIN,
  NEXT_EIGHT_SELECTED_HISTORY_BASELINE_PIN
};
