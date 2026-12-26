
function utf8(s) {
  const b=[];for(const c of s){const n=c.codePointAt(0);if(n<128)b.push(n);
  else if(n<2048)b.push(192|(n>>6),128|(n&63));
  else if(n<65536)b.push(224|(n>>12),128|((n>>6)&63),128|(n&63));
  else b.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return b;
}
function sha1Bytes(bytes) {
  const a=bytes.slice(), bit=bytes.length*8; a.push(128);while(a.length%64!==56)a.push(0);
  const high=Math.floor(bit/4294967296),low=bit>>>0;
  for(let k=3;k>=0;k--)a.push((high>>>(k*8))&255);
  for(let k=3;k>=0;k--)a.push((low>>>(k*8))&255);
  let h0=0x67452301,h1=0xefcdab89,h2=0x98badcfe,h3=0x10325476,h4=0xc3d2e1f0;
  const rol=(x,n)=>(x<<n)|(x>>>(32-n));
  for(let off=0;off<a.length;off+=64){
    const w=new Array(80);for(let t=0;t<16;t++)w[t]=(a[off+t*4]<<24)|(a[off+t*4+1]<<16)|(a[off+t*4+2]<<8)|a[off+t*4+3];
    for(let t=16;t<80;t++)w[t]=rol(w[t-3]^w[t-8]^w[t-14]^w[t-16],1);
    let A=h0,B=h1,C=h2,D=h3,E=h4;
    for(let t=0;t<80;t++){let f,k;if(t<20){f=(B&C)|(~B&D);k=0x5a827999;}else if(t<40){f=B^C^D;k=0x6ed9eba1;}else if(t<60){f=(B&C)|(B&D)|(C&D);k=0x8f1bbcdc;}else{f=B^C^D;k=0xca62c1d6;}
      const x=(rol(A,5)+f+E+k+w[t])|0;E=D;D=C;C=rol(B,30);B=A;A=x;}
    h0=(h0+A)|0;h1=(h1+B)|0;h2=(h2+C)|0;h3=(h3+D)|0;h4=(h4+E)|0;
  }return [h0,h1,h2,h3,h4].map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");
}
function gitBlob(s) {const b=utf8(s);return sha1Bytes([...utf8("blob "+b.length+"\0"),...b]);}

function verifyNinePrefixCompanions(input) {
  const checks=[]; const ck=(name,ok,detail=null)=>{if(!ok)throw Error(name);checks.push({name,pass:true,detail});};
  const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const setOf=(s,re)=>[...new Set([...s.matchAll(re)].map(m=>m[1]))].sort();
  const C=input.contract, P=input.preflight, R=input.runner, J=input.inverse;
  const assignments=[...input.constants_source.matchAll(/^([A-Z][A-Z_0-9]*) = /gm)], K={};
  for(let i=0;i<assignments.length;i++){
    const match=assignments[i], end=i+1<assignments.length?assignments[i+1].index:input.constants_source.length;
    K[match[1]]=JSON.parse(input.constants_source.slice(match.index+match[0].length,end).trim());
  }

  const ps=input.baseline_preflight, rs=input.baseline_runner;
  ck("exact input Git identities", Object.entries(input.pins).every(([k,v])=>gitBlob(input[k])===v));
  ck("target identifiers", C.packet==="research/checkpoints/serotine90-zero-gap-predecessor/actual-four-incoming-prefix-exclusions" && C.runtime==="serotine90-actual-four-incoming-prefix-exclusions" && C.project==="serotine90_actual_four_incoming_prefix_exclusions");
  ck("nine ordered modules and eight old imports", C.ordered_sources.length===9 && C.closure.actual_old_import_count===8 && C.closure.retained_count===45);
  ck("complete custody dimensions", C.closure.old_products===315 && C.closure.old_installed_with_ledger===316 && C.closure.new_products===63 && C.closure.final_products===378 && C.closure.owner_count===24);
  const endpoints=C.ordered_sources.flatMap(s=>s.api_endpoint_types);
  ck("thirteen endpoint argument vector",equal(endpoints.map(e=>e.args),[23,10,10,23,10,10,10,23,10,10,23,10,10]) && endpoints.reduce((n,e)=>n+e.args,0)===182);
  ck("no future producer or base is fabricated",C.provider_identity===null && C.base_commit===null && C.not_a_native_acceptance===true);
  const inverseResults=[];
  for(const f of J.files){
    let forward=f.before_source;
    const stageRows=[];
    for(const s of f.stages){
      if(gitBlob(forward)!==s.before_git_blob)throw Error("stage input "+s.label);
      let next=forward;
      for(const at of [...s.positions].reverse()){
        if(next.slice(at,at+s.old.length)!==s.old)throw Error("old slice "+s.label);
        next=next.slice(0,at)+s.new+next.slice(at+s.old.length);
      }
      if(gitBlob(next)!==s.after_git_blob)throw Error("stage output "+s.label);
      stageRows.push({label:s.label,before:s.before_git_blob,after:s.after_git_blob,occurrences:s.positions.length});
      forward=next;
    }
    if(forward!==f.after_source)throw Error("full forward");
    let reverse=f.after_source;
    for(const s of [...f.stages].reverse()){
      if(gitBlob(reverse)!==s.after_git_blob)throw Error("reverse input");
      for(let i=s.positions.length-1;i>=0;i--){
        const at=s.positions[i]+i*(s.new.length-s.old.length);
        if(reverse.slice(at,at+s.new.length)!==s.new)throw Error("new slice");
        reverse=reverse.slice(0,at)+s.old+reverse.slice(at+s.new.length);
      }
      if(gitBlob(reverse)!==s.before_git_blob)throw Error("reverse output");
    }
    if(reverse!==f.before_source)throw Error("full inverse");
    inverseResults.push({path:f.path,before:gitBlob(reverse),after:gitBlob(forward),stages:stageRows});
  }
  ck("two complete positioned forward and inverse derivations",inverseResults.length===2);
  ck("15 stages and 17 exact occurrences",J.stage_count===15 && J.occurrence_count===17 && J.files.reduce((n,f)=>n+f.stages.length,0)===15 && J.files.reduce((n,f)=>n+f.stages.reduce((a,s)=>a+s.positions.length,0),0)===17);
  ck("inverse selects complete actual files",J.files[0].after_source===P && J.files[1].after_source===R && J.files[0].before_source===ps && J.files[1].before_source===rs);
  const pApis=setOf(P,/\bt\.([A-Za-z_]\w*)/g),rApis=setOf(R,/\bt\.([A-Za-z_]\w*)/g);
  ck("preflight API names unchanged",equal(pApis,setOf(ps,/\bt\.([A-Za-z_]\w*)/g)));
  ck("runner API names unchanged",equal(rApis,setOf(rs,/\bt\.([A-Za-z_]\w*)/g)));
  const manifestFields=setOf(P,/manifest\["([^"]+)"\]/g);
  ck("preflight manifest field names unchanged",equal(manifestFields,setOf(ps,/manifest\["([^"]+)"\]/g)));
  ck("sole continuation producer and live ledger",P.includes('t.PRODUCER_TAGS == ["continuation202"]') && P.includes('manifest["live_ledger_donor"] == "continuation202"'));
  ck("authentic absence and membership policy preserved",P.includes('manifest["known_absent_accepted_ledger_keys"] == t.APPLICATION_KNOWN_ABSENT_KEYS') && P.includes('manifest["additional_ledger_membership"] == "OBSERVE_AUTHENTICATED_ORIGINAL_LEDGER_NO_INSERTION"'));
  ck("all twelve helper pins and ownership pins checked",P.includes("assert len(t.APPLICATION_AUTHORITY_HELPERS) == 12") && P.includes('git("hash-object", row["path"]) == row["git_blob"]') && P.includes("len(t.APPLICATION_OWNER_PINS) == 24") && P.includes('git("hash-object", name) == blob'));
  ck("only nine fresh roots and registry absent at base",P.includes('active == expected') && P.includes('base + ":" + name') && P.includes('manifest["expected_fresh_modules"] == manifest["expected_fresh_replays"] == 9'));
  const protectedStart='protected = [',protectedEnd='assert manifest["ownership_file_blobs"]';
  ck("full protected-path command unchanged",P.slice(P.indexOf(protectedStart),P.indexOf(protectedEnd))===ps.slice(ps.indexOf(protectedStart),ps.indexOf(protectedEnd)));
  ck("full source and imported declaration guards preserved",P.includes('text.count(header + " := by") == 1') && R.includes('source.count(header + " := by") == 1') && P.includes('t.require_application_audit_contract(manifest, module, source)'));
  const sourceRows=[];
  for(const s of C.ordered_sources){
    const body=input.sources[s.source_git_blob],audit=input.audits[s.imported_audit.git_blob];
    if(gitBlob(body)!==s.source_git_blob || gitBlob(audit)!==s.imported_audit.git_blob)throw Error("source/audit hash");
    const foundImports=[...body.matchAll(/^import (.+)$/gm)].map(m=>m[1]);
    if(!equal(foundImports,s.imports))throw Error("imports");
    const prints=[...body.matchAll(/^\s*#print\s+axioms\s+([A-Za-z0-9_.]+)\s*$/gm)].map(m=>m[1].startsWith(s.module+".")?m[1]:s.module+"."+m[1]);
    const names=s.api_endpoint_types.map(e=>e.endpoint);
    if(!equal(prints,K.APPLICATION_SOURCE_AUDITS[s.module]))throw Error("print map");
    if(!equal(names,s.imported_audit.endpoints))throw Error("endpoint map");
    for(const e of s.api_endpoint_types){
      if(body.split(e.header+" := by").length-1!==1)throw Error("source full header");
      const header=e.header.replace(/^theorem\s+[A-Za-z0-9_]+/,"example");
      if(audit.split(header+" := by").length-1!==1)throw Error("audit full header");
    }
    sourceRows.push({module:s.module,source:s.source_git_blob,audit:s.imported_audit.git_blob,endpoints:names,args:s.api_endpoint_types.map(e=>e.args),source_prints:prints});
  }
  ck("all nine exact source and audit bodies bind all thirteen full headers",sourceRows.length===9);
  ck("selected endpoint order and all source print maps exact",equal(sourceRows.flatMap(r=>r.endpoints),K.APPLICATION_AUDITS));
  ck("full registry roots and endpoint mapping",equal(input.registry[C.project].roots,K.APPLICATION_MODULES) && equal(input.registry[C.project].modules,K.APPLICATION_MODULES) && equal(input.registry[C.project].endpoints,K.APPLICATION_AUDITS));
  ck("runner exact schema and result status",R.includes('p196-actual-four-incoming-prefix-exclusions-full-imported-audits-v1') && R.includes('ALL_THIRTEEN_FULL_IMPORTED_EXAMPLES_PASSED'));
  ck("runner protects all 378 full product fingerprints",R.includes("assert len(before) == 378") && R.includes('"all378_product_fingerprints_before":before') && R.includes('receipt["all378_product_fingerprints_after"] = after') && R.includes("assert after == before"));
  ck("runner uses post-canonical ledger byte identity",R.includes("ledger_before = t.regular_bytes(root, t.LEDGER)") && R.includes("assert t.regular_bytes(root,t.LEDGER) == ledger_before"));
  ck("900 total and 60 per-file budget unchanged",R.includes('limits["imported_audit_wall_seconds"] == 900 and limits["audit_file_wall_seconds"] == 60') && R.includes('timeout=min(limits["audit_file_wall_seconds"], remaining)'));
  ck("exact imported command has no object output",R.includes('command = ["lake", "env", "lean", str(local)]') && !R.includes('"-o"') && !R.includes('"-c"'));
  ck("actual source/log records and per-file return codes preserved",R.includes('"source_git_blob":row["git_blob"]') && R.includes('"log":t.record(completed.stdout)') && R.includes("assert completed.returncode == 0"));
  ck("current output-directory allowlist preserved",R.includes("assert {path.name for path in work.iterdir()} == expected_files") && R.includes("assert all(path.is_file() and not path.is_symlink() for path in work.iterdir())"));
  ck("failure receipt remains fail closed",R.includes('receipt["status"]="FAILED_CLOSED"') && R.includes('receipt["error"]={"type":type(error).__name__,"message":str(error)}') && R.trimEnd().endsWith("raise"));
  ck("zero historical proof and kernel actions in runner contract",R.includes('"accepted_input_compilations":0, "kernel_replay_invocations":0'));
  const allApis=[...new Set([...pApis,...rApis])].sort();
  ck("38 exact caller APIs and 26 manifest fields",allApis.length===38 && manifestFields.length===26);
  ck("fresh argument/output counts are complete",R.includes('"files":9,"examples":13,"protected_products":378') && R.includes('[23,10,10,23,10,10,10,23,10,10,23,10,10]'));


  const expectedConstants={
    APPLICATION_PACKET:C.packet,APPLICATION_RUNTIME:C.runtime,APPLICATION_PROJECT:C.project,
    APPLICATION_WORKFLOW:input.baseline_contract.constants.APPLICATION_WORKFLOW,
    APPLICATION_SUCCESS:input.baseline_contract.constants.APPLICATION_SUCCESS,
    APPLICATION_MODULES:C.ordered_sources.map(s=>s.module),
    APPLICATION_BLOBS:Object.fromEntries(C.ordered_sources.map(s=>[s.module,s.source_git_blob])),
    APPLICATION_IMPORTS:Object.fromEntries(C.ordered_sources.map(s=>[s.module,s.imports])),
    APPLICATION_ENDPOINTS:Object.fromEntries(C.ordered_sources.map(s=>[s.module,s.api_endpoint_types.map(e=>e.endpoint)])),
    APPLICATION_AUDITS:C.ordered_sources.flatMap(s=>s.api_endpoint_types.map(e=>e.endpoint)),
    APPLICATION_SOURCE_AUDITS:Object.fromEntries(sourceRows.map(s=>[s.module,s.source_prints])),
    APPLICATION_STANDARD_IMPORTS:[...new Set(C.ordered_sources.flatMap(s=>s.imports.filter(m=>m==="Std"||m==="Lean")))].sort(),
    APPLICATION_FRESH_DEPENDENCIES:Object.fromEntries(C.ordered_sources.map(s=>[s.module,s.imports.filter(m=>C.ordered_sources.some(r=>r.module===m))])),
    APPLICATION_PUBLIC_TYPES:Object.fromEntries(C.ordered_sources.flatMap(s=>s.api_endpoint_types.map(e=>[e.endpoint,e.header]))),
    APPLICATION_EXPLICIT_ARGUMENT_COUNTS:Object.fromEntries(C.ordered_sources.flatMap(s=>s.api_endpoint_types.map(e=>[e.endpoint,e.args]))),
    APPLICATION_RESULT_TYPES:Object.fromEntries(C.ordered_sources.flatMap(s=>s.api_endpoint_types.map(e=>[e.endpoint,e.result]))),
    APPLICATION_IMPORTED_MODULES:C.closure.actual_old_imports,
    APPLICATION_IMPORTED_AUDIT_INPUTS:C.ordered_sources.map(s=>s.imported_audit)
  };
  ck("all eighteen exact literal constant maps match the full contract",Object.keys(K).length===18 && equal(K,expectedConstants) && gitBlob(input.constants_source)===C.constants.git_blob);
  ck("thirteen complete endpoint headers are nonempty",endpoints.length===13 && endpoints.every(e=>typeof e.header==="string" && e.header.length>0 && e.header.startsWith("theorem ")));
  ck("nine imported files preserve all thirteen endpoint orders",K.APPLICATION_IMPORTED_AUDIT_INPUTS.length===9 && equal(K.APPLICATION_IMPORTED_AUDIT_INPUTS.flatMap(x=>x.endpoints),K.APPLICATION_AUDITS));
  const retained=input.baseline_contract.closure;
  ck("all original custody maps and module order unchanged",["retained_old_modules","retained_not_imported","actual_old_imports","owners"].every(k=>equal(C.closure[k],retained[k])));
  const allFresh=K.APPLICATION_MODULES, oldSources=input.old_sources;
  const seenOld=new Set(), visited=new Set();
  function visit(module){
    if(visited.has(module))return;
    visited.add(module);
    if(module==="P196.Foundations.LychrelDigitSums"){seenOld.add(module);return;}
    let body;
    if(allFresh.includes(module)){body=input.sources[K.APPLICATION_BLOBS[module]];}
    else {if(!(module in oldSources))throw Error("Unrecorded dependency "+module);seenOld.add(module);body=oldSources[module].source;if(gitBlob(body)!==oldSources[module].git_blob)throw Error("Old dependency source identity");}
    for(const match of body.matchAll(/^import (.+)$/gm))visit(match[1]);
  }
  for(const module of allFresh)visit(module);
  ck("recursive fresh dependency closure contains exactly the eight original imports",equal([...seenOld].sort(),[...C.closure.actual_old_imports].sort()) && seenOld.size===8);
  ck("no added helper API or manifest field",equal(allApis,input.baseline_interface.APIs) && equal(manifestFields,input.baseline_interface.manifest_fields));


  ck("contract and registry are the exact authenticated JSON bodies",equal(C,JSON.parse(input.contract_source)) && equal(input.registry,JSON.parse(input.registry_source)) && gitBlob(input.registry_source)===C.registry.git_blob);
  ck("complete fresh closure list is the exact nine-module order",equal(C.closure.fresh,K.APPLICATION_MODULES));
  ck("stable companion schema and receipt fields agree",C.companion_interface.schema==="p196-actual-four-incoming-prefix-exclusions-full-imported-audits-v1" && C.companion_interface.status==="ALL_THIRTEEN_FULL_IMPORTED_EXAMPLES_PASSED" && equal(C.companion_interface.imported_fingerprint_fields,["all378_product_fingerprints_before","all378_product_fingerprints_after"]));
  ck("corrected original continuation identity remains distinct from future success",C.corrected_continuation_authority.helper==="a98c4482e1e198ae16debbeccdb4aefd1d226fc7" && C.corrected_continuation_authority.nested_original202_view==="original/original205/original/original202/" && C.corrected_continuation_authority.successful_provider_identity===null && C.companion_interface.future_identity_null===true);
  ck("exact companion and baseline source bindings",C.companion_interface.selected_preflight===gitBlob(P) && C.companion_interface.selected_imported_runner===gitBlob(R) && C.companion_interface.baseline_preflight===gitBlob(ps) && C.companion_interface.baseline_imported_runner===gitBlob(rs));
  ck("all twelve existing helper paths remain pinned with corrected parent and target",Object.keys(C.companion_interface.helper_paths).length===12 && C.companion_interface.helper_paths["research/checkpoints/serotine90-zero-gap-predecessor/actual-incoming-prefix-exclusions/continue_original202.py"]===C.corrected_continuation_authority.helper && C.companion_interface.helper_paths[C.constants.path]===C.constants.git_blob);

  ck("baseline custody and interface records are exact authenticated JSON",equal(input.baseline_contract,JSON.parse(input.baseline_contract_source)) && equal(input.baseline_interface,JSON.parse(input.baseline_interface_source)));
  return {schema:"p196-nine-prefix-two-companion-author-mechanical-v1",status:"STATIC_SOURCE_PASS_NO_EXECUTION",check_count:checks.length,checks,inverses:inverseResults,source_audit_bindings:sourceRows,caller_APIs:allApis,manifest_fields:manifestFields,limits:{python_execution:false,lean_execution:false,native_execution:false,provider_acquisition:false,full_future_CORE_interface:"same 38 inherited names and stable contract only; final concrete CORE peer remains required"}};
}
