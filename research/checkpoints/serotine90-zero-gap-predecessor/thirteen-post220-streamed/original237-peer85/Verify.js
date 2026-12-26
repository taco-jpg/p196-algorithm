
function utf8(s){const a=[];for(const ch of s){const c=ch.codePointAt(0);if(c<128)a.push(c);else if(c<2048)a.push(192|(c>>>6),128|(c&63));else if(c<65536)a.push(224|(c>>>12),128|((c>>>6)&63),128|(c&63));else a.push(240|(c>>>18),128|((c>>>12)&63),128|((c>>>6)&63),128|(c&63));}return a;}
function sha1(bytes){const a=bytes.slice(),l=a.length; a.push(128);while(a.length%64!==56)a.push(0);const hi=Math.floor(l/0x20000000),lo=(l*8)>>>0;for(let i=3;i>=0;i--)a.push((hi>>>(i*8))&255);for(let i=3;i>=0;i--)a.push((lo>>>(i*8))&255);let h0=0x67452301,h1=0xefcdab89,h2=0x98badcfe,h3=0x10325476,h4=0xc3d2e1f0;const rol=(n,b)=>(n<<b)|(n>>>(32-b));for(let z=0;z<a.length;z+=64){const w=new Int32Array(80);for(let i=0;i<16;i++)w[i]=(a[z+4*i]<<24)|(a[z+4*i+1]<<16)|(a[z+4*i+2]<<8)|a[z+4*i+3];for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let A=h0,B=h1,C=h2,D=h3,E=h4;for(let i=0;i<80;i++){let f,k;if(i<20){f=(B&C)|((~B)&D);k=0x5a827999;}else if(i<40){f=B^C^D;k=0x6ed9eba1;}else if(i<60){f=(B&C)|(B&D)|(C&D);k=0x8f1bbcdc;}else{f=B^C^D;k=0xca62c1d6;}const t=(rol(A,5)+f+E+k+w[i])|0;E=D;D=C;C=rol(B,30);B=A;A=t;}h0=(h0+A)|0;h1=(h1+B)|0;h2=(h2+C)|0;h3=(h3+D)|0;h4=(h4+E)|0;}return[h0,h1,h2,h3,h4].map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function gitBlob(s){const b=utf8(s);return sha1(utf8("blob "+b.length+"\0").concat(b));}


function verifyFinal13(input) {
  const rows = [];
  function check(name, ok, detail) {
    if (!ok) throw new Error(name + (detail === undefined ? "" : ": " + JSON.stringify(detail)));
    rows.push({name, status:"PASS", ...(detail === undefined ? {} : {detail})});
  }
  const equal = (a,b) => JSON.stringify(a) === JSON.stringify(b);
  const sameKeys = (a,b) => equal(Object.keys(a).sort(),Object.keys(b).sort());
  const allText = (s,parts) => parts.every(p => s.includes(p));
  function parseAssignments(s) {
    const ms=[...s.matchAll(/^([A-Z][A-Z0-9_]*) = /gm)],out={};
    for(let i=0;i<ms.length;i++) out[ms[i][1]]=JSON.parse(s.slice(ms[i].index+ms[i][0].length,i+1<ms.length?ms[i+1].index:s.length).trim());
    return out;
  }
  function literal(s,name) {
    const m=new RegExp("^"+name+" = ","m").exec(s);
    if(!m)throw new Error("literal "+name);
    const start=m.index+m[0].length,open=s[start],close=open==="{"?"}":"]";
    let depth=0,quote=null,escape=false;
    for(let i=start;i<s.length;i++){
      const c=s[i];
      if(quote){if(escape)escape=false;else if(c==="\\")escape=true;else if(c===quote)quote=null;continue;}
      if(c==='"'){quote=c;continue;}
      if(c===open)depth++;
      if(c===close&&--depth===0)return JSON.parse(s.slice(start,i+1));
      if(c!==close&&c!==open)continue;
    }
    throw new Error("unclosed "+name);
  }
  function functions(s) {
    const ms=[...s.matchAll(/^def (\w+)\(/gm)],r={};
    for(let i=0;i<ms.length;i++)r[ms[i][1]]=s.slice(ms[i].index,i+1<ms.length?ms[i+1].index:s.length);
    return r;
  }
  function applyStage(before,st) {
    if(gitBlob(before)!==st.before_git_blob)throw new Error("stage before "+st.label);
    if(st.positions.length!==st.occurrences)throw new Error("stage occurrence "+st.label);
    let after=before;
    for(const p of [...st.positions].reverse()){
      if(after.slice(p,p+st.old_text.length)!==st.old_text)throw new Error("stage span "+st.label);
      after=after.slice(0,p)+st.new_text+after.slice(p+st.old_text.length);
    }
    if(gitBlob(after)!==st.after_git_blob)throw new Error("stage after "+st.label);
    let back=after;
    const dp=st.new_text.length-st.old_text.length;
    for(let i=st.positions.length-1;i>=0;i--){
      const p=st.positions[i]+i*dp;
      if(back.slice(p,p+st.new_text.length)!==st.new_text)throw new Error("inverse span "+st.label);
      back=back.slice(0,p)+st.old_text+back.slice(p+st.new_text.length);
    }
    if(back!==before)throw new Error("stage inverse "+st.label);
    return after;
  }
  function explicitArgs(header){
    const intro=/^theorem\s+[A-Za-z0-9_]+/.exec(header);
    if(!intro)throw new Error("theorem header prefix");
    let count=0,i=intro[0].length;
    for(;i<header.length;i++){
      const c=header[i];
      if(c===":")break;
      if(c!=="("&&c!=="{"&&c!=="[")continue;
      const end=c==="("?")":c==="{"?"}":"]";
      let depth=1,j=i+1;
      for(;j<header.length&&depth;j++){
        if(header[j]===c)depth++;
        if(header[j]===end)depth--;
      }
      if(depth)throw new Error("unbalanced header");
      const body=header.slice(i+1,j-1);
      if(c==="("){
        const colon=body.indexOf(":");
        if(colon<0)throw new Error("untyped explicit binder");
        count+=body.slice(0,colon).trim().split(/\s+/).filter(Boolean).length;
      }
      i=j-1;
    }
    return count;
  }
  const inv=input.inverse;
  check("Pinned complete saved inverse",gitBlob(input.inverse_raw)===input.inverse_git_blob&&equal(JSON.parse(input.inverse_raw),inv));
  check("Complete fifteen-file source scope",inv.files.length===15&&new Set(inv.files.map(x=>x.key)).size===15);
  const F={};let stages=0,positions=0;
  for(const file of inv.files){
    check("Whole source identities: "+file.key,gitBlob(file.before)===file.before_git_blob&&gitBlob(file.after)===file.after_git_blob);
    let value=file.before;
    for(const st of file.stages){value=applyStage(value,st);stages++;positions+=st.positions.length;}
    if(value!==file.after)throw new Error("complete after "+file.key);
    F[file.key]=file;
  }
  check("Every positioned forward and inverse stage",stages===91&&positions===105,{files:15,stages,positions});
  const tc=inv.token_boundary_correction;
  let tcOut=tc.before;
  for(const st of tc.stages)tcOut=applyStage(tcOut,st);
  check("Exact two-stage live-token correction",tc.stages.length===2&&tcOut===tc.after&&tcOut===F.admission.after&&gitBlob(tc.before)===tc.before_pin);
  let componentStages=0;
  for(const [name,component] of Object.entries(inv.components.admission)){
    const oldName=name, before=functions(F.admission.before)[oldName];
    let value=before;
    for(const st of component.stages){value=applyStage(value,st);componentStages++;}
    if(value!==component.text)throw new Error("component "+name);
  }
  for(const name of ["collector_physical","collector_raw_transport"]){
    const component=inv.components[name];
    let value=component.text;
    for(const st of [...component.stages].reverse()){
      const dp=st.new_text.length-st.old_text.length;
      if(gitBlob(value)!==st.after_git_blob)throw new Error("component after "+name);
      for(let i=st.positions.length-1;i>=0;i--){
        const p=st.positions[i]+i*dp;
        if(value.slice(p,p+st.new_text.length)!==st.new_text)throw new Error("component span "+name);
        value=value.slice(0,p)+st.old_text+value.slice(p+st.new_text.length);
      }
      if(gitBlob(value)!==st.before_git_blob)throw new Error("component before "+name);
      componentStages++;
    }
  }
  check("Additional function-level and collector component journals",componentStages>0,{stages:componentStages});
  const T=parseAssignments(F.targets.after),oldT=parseAssignments(F.targets.before),S=JSON.parse(F.carrier_spec.after),oldS=JSON.parse(F.carrier_spec.before);
  const M=JSON.parse(F.manifest.after),oldM=JSON.parse(F.manifest.before),stream=JSON.parse(F.stream_spec.after),oldStream=JSON.parse(F.stream_spec.before);
  const A=functions(F.admission.after),oldA=functions(F.admission.before),C=functions(F.core.after),oldC=functions(F.core.before),R=functions(F.resume.after);
  check("All fifteen historical restorer function bodies unchanged",sameKeys(C,oldC)&&Object.keys(C).length===15&&Object.keys(C).every(k=>C[k]===oldC[k]));
  check("Only the target helper pin changes in the restorer",F.core.stages.length===1&&F.core.stages[0].old_text===F.targets.before_git_blob&&F.core.stages[0].new_text===F.targets.after_git_blob);
  check("Nineteen target constants and only one changed field",Object.keys(T).length===19&&sameKeys(T,oldT)&&equal(Object.keys(T).filter(k=>!equal(T[k],oldT[k])),["APPLICATION_BLOBS"]));
  const delta=S.current_source_delta,module=delta.module;
  const changedModules=Object.keys(T.APPLICATION_BLOBS).filter(m=>T.APPLICATION_BLOBS[m]!==oldT.APPLICATION_BLOBS[m]);
  check("Only reviewed FiveRow source replacement",equal(changedModules,[module])&&oldT.APPLICATION_BLOBS[module]===delta.historical_git_blob&&T.APPLICATION_BLOBS[module]===delta.current_git_blob&&delta.public_types_changed===false&&delta.resources_changed===false&&delta.compiled===false);
  check("Historical source map remains exact",equal(S.historical_sources,oldS.sources)&&equal(S.sources.map(x=>x.module),T.APPLICATION_MODULES)&&S.sources.every(x=>x.git_blob===T.APPLICATION_BLOBS[x.module]&&equal(x.imports,T.APPLICATION_IMPORTS[x.module])));
  check("Historical source map differs only at selected FiveRow",equal(S.historical_sources.map(x=>({...x,git_blob:x.module===module?delta.current_git_blob:x.git_blob})),S.sources));
  check("Exactly thirteen targets and twenty audited endpoint headers",T.APPLICATION_MODULES.length===13&&T.APPLICATION_AUDITS.length===20&&Object.keys(T.APPLICATION_PUBLIC_TYPES).length===20&&new Set(T.APPLICATION_AUDITS).size===20);
  const arities=T.APPLICATION_AUDITS.map(e=>explicitArgs(T.APPLICATION_PUBLIC_TYPES[e]));
  check("Full headers independently count to373 explicit arguments",equal(arities,[12,23,22,26,0,30,12,21,23,26,0,28,12,19,12,27,28,28,12,12])&&arities.reduce((a,b)=>a+b,0)===373&&T.APPLICATION_AUDITS.every((e,i)=>arities[i]===T.APPLICATION_EXPLICIT_ARGUMENT_COUNTS[e]),{explicit_arguments:arities,total:373});
  check("Thirteen imported audit rows retain every full endpoint and arity",T.APPLICATION_IMPORTED_AUDIT_INPUTS.length===13&&equal(T.APPLICATION_IMPORTED_AUDIT_INPUTS.map(x=>x.module),T.APPLICATION_MODULES)&&equal(T.APPLICATION_IMPORTED_AUDIT_INPUTS.flatMap(x=>x.endpoints),T.APPLICATION_AUDITS)&&equal(T.APPLICATION_IMPORTED_AUDIT_INPUTS.flatMap(x=>x.explicit_arguments),arities));
  check("All selected full types and audit identities unchanged",equal(T.APPLICATION_PUBLIC_TYPES,oldT.APPLICATION_PUBLIC_TYPES)&&equal(T.APPLICATION_RESULT_TYPES,oldT.APPLICATION_RESULT_TYPES)&&equal(T.APPLICATION_IMPORTED_AUDIT_INPUTS,oldT.APPLICATION_IMPORTED_AUDIT_INPUTS)&&equal(T.APPLICATION_SOURCE_AUDITS,oldT.APPLICATION_SOURCE_AUDITS));
  const selected=S.retained_product_sets.map(x=>x.module),products=Object.assign({},...S.retained_product_sets.map(x=>x.products));
  check("Five complete original sets supply exactly35 distinct product records",selected.length===5&&new Set(selected).size===5&&S.retained_product_sets.every(x=>Object.keys(x.products).length===7)&&Object.keys(products).length===35&&S.retained_product_sets.every(x=>x.official_replay_or_mathematical_acceptance_claim===false));
  check("Reused source identities remain unchanged and exclude FiveRow replacement",!selected.includes(module)&&S.retained_product_sets.every(x=>x.source.computed_git_blob===T.APPLICATION_BLOBS[x.module]&&x.source.computed_git_blob===oldT.APPLICATION_BLOBS[x.module]));
  check("Eight remaining builds exactly partition current thirteen",S.pending_modules.length===8&&equal([...selected,...S.pending_modules].sort(),[...T.APPLICATION_MODULES].sort())&&new Set([...selected,...S.pending_modules]).size===13);
  const ready=new Set(selected);
  for(const m of S.pending_modules){if(!T.APPLICATION_IMPORTS[m].every(dep=>!T.APPLICATION_MODULES.includes(dep)||ready.has(dep)))throw new Error("build DAG "+m);ready.add(m);}
  check("Selected build order resolves every fresh dependency",ready.size===13);
  check("Old38/import29/266/267/23 and301/357 scope is exact",equal(S.scope,{old_modules:38,old_imports:29,old_products:266,old_installed_files:267,owners:23,reused_modules:5,reused_products:35,remaining_builds:8,before_products:301,first_replays:13,full_endpoints:20,explicit_arguments:373,final_products:357})&&T.APPLICATION_IMPORTED_MODULES.length===29);
  check("Original6535 ledger and unaccepted product facts preserved",equal(S.original_ledger,oldS.original_ledger)&&S.original_ledger.bytes===6535&&S.original_ledger.computed_git_blob==="4e6549d572829c80184a6505df0ac37a6a87938a"&&equal(S.retained_product_sets,oldS.retained_product_sets)&&equal(S.pending_modules,oldS.pending_modules));
  check("Original historical source and receipt fields remain exact",Object.keys(oldS).filter(k=>!["schema","current_core_git_blob","current_targets_git_blob","stream_spec_unbound_git_blob","sources"].includes(k)).every(k=>equal(S[k],oldS[k])));
  check("Current source authority pins resolve to actual current files",S.current_core_git_blob===F.core.after_git_blob&&S.current_targets_git_blob===F.targets.after_git_blob&&S.stream_source_git_blob===F.stream.after_git_blob&&S.stream_spec_unbound_git_blob===F.stream_spec.after_git_blob);
  const expectedM=JSON.parse(JSON.stringify(oldM));
  for(const row of expectedM.targets)if(row.module===module)row.source_git_blob=delta.current_git_blob;
  const helperPath=T.APPLICATION_PACKET+"/target_constants.py";
  expectedM.authority_helper_blobs[helperPath]=F.targets.after_git_blob;
  expectedM.restorer_source_git_blob=F.core.after_git_blob;
  check("All37 NULL-manifest fields equal the exact three-field overlay",Object.keys(M).length===37&&equal(M,expectedM)&&M.base_commit===null);
  check("Manifest target and full audit interfaces match constants",equal(M.targets,T.APPLICATION_MODULES.map(m=>({module:m,source_path:"lean/"+m.replaceAll(".","/")+".lean",source_git_blob:T.APPLICATION_BLOBS[m],source_checkpoint_path:T.APPLICATION_PACKET+"/"+m.split(".").at(-1)+".lean.txt",imports:T.APPLICATION_IMPORTS[m],endpoints:T.APPLICATION_ENDPOINTS[m]})))&&equal(M.endpoints,T.APPLICATION_AUDITS)&&equal(M.audit_public_types,T.APPLICATION_PUBLIC_TYPES)&&equal(M.audit_explicit_argument_counts,T.APPLICATION_EXPLICIT_ARGUMENT_COUNTS));
  check("Unchanged registry, imported runner and process-safe streamed builder",["registry","imported","stream"].every(k=>F[k].before===F[k].after&&F[k].stages.length===0));
  check("Stream spec only selects current FiveRow; remains NULL-base",F.stream_spec.stages.length===1&&stream.base_commit===null&&equal(stream.sources,S.sources)&&equal(stream.retained_product_sets,S.retained_product_sets)&&equal(stream.pending_modules,S.pending_modules)&&equal(stream.original_ledger,S.original_ledger));
  check("No resource increase across source scopes",equal(S.resources,oldS.resources)&&equal(stream.resources,oldStream.resources)&&equal(M.resource_limits,oldM.resource_limits)&&equal(S.resources,{overall_wall_seconds:1800,internal_work_seconds:1790,child_terminate_grace_seconds:5,virtual_memory_kib:8388608,lean_num_threads:1}));
  const orig=literal(F.fetch.after,"ORIGINAL"),binding=literal(F.fetch.after,"BINDING_PIN");
  check("One current237 fetch binds exact original run, artifact and binding",orig.source_commit===S.original237.source_commit&&orig.run_id===S.original237.run_id&&orig.job_id===S.original237.job_id&&orig.run_attempt===1&&equal(orig.artifact,S.original237.artifact)&&equal(binding,S.binding237)&&F.fetch.after.includes("EXPECTED_PAYLOADS = "+S.expected237_payloads));
  check("Complete current and nested payload counts retained",S.expected237_payloads===20810&&S.expected233_payloads===19995&&S.expected226_payloads===19527&&S.expected220_payloads===19494&&S.exact233_missing.length===61);
  check("Exact nested physical archive paths",S.nested233_prefix==="original/original233/"&&S.nested226_prefix==="original/compiled226/"&&S.nested220_prefix==="original/original220/"&&S.nested213_prefix==="original/compiled213/"&&S.nested194_prefix==="original/compiled194/");
  const resumePins=literal(F.resume.after,"PINS"),preflightPins=literal(F.preflight.after,"continuation_pins"),byName=Object.fromEntries(Object.values(F).map(x=>[x.filename,x.after_git_blob]));
  check("Every resume and preflight exact helper pin resolves",Object.entries(resumePins).every(([n,p])=>byName[n]===p)&&Object.entries(preflightPins).every(([n,p])=>byName[n]===p)&&Object.keys(resumePins).length===5&&Object.keys(preflightPins).length===7);
  check("Workflow pins every executable selected helper",["preflight","checker","collector","admission","resume","fetch","core","targets","imported","stream"].every(k=>F.workflow.after.includes(F[k].after_git_blob)));
  check("Current helper specification hash is exact",F.admission.after.includes(F.carrier_spec.after_git_blob)&&allText(F.admission.after,["SPEC[\"current_core_git_blob\"]","SPEC[\"current_targets_git_blob\"]","original237-carrier-spec.json"]));
  check("New admission has four bounded outer-source validators",["validate_original233_download","load_original233_core","validate_original233_before","authenticate_original237"].every(k=>A[k]&&!oldA[k])&&Object.keys(A).length===21);
  const preservedAdmission=["full_record","load_historical","read_bound","stream_member","read_binding","require_nested","validate_original220_before","validate_original220_intake","validate_current_intake","snapshot_current301","validate_current_preservation","validate_streamed_completion"];
  check("Twelve preserved admission function bodies are byte-exact",preservedAdmission.every(k=>A[k]===oldA[k]),{functions:preservedAdmission});
  check("Outer validation authenticates complete bindings before minting token",allText(A.authenticate_original237,["read_binding(",'SPEC["expected237_payloads"], c, True)',"validate_original233_before(","authenticate_nested_original226(","live[\"live_context_token\"] = c._LIVE_CONTEXT_TOKEN"])&&A.authenticate_original237.lastIndexOf("live[\"live_context_token\"]")>A.authenticate_original237.lastIndexOf("validate_original233_before(")&&!A.authenticate_nested_original226.includes("live_context_token")&&!A.read_completed_intake.includes("live_context_token"));
  check("Historical source overlay explicitly permits only reviewed non-reused module",allText(A.require_route_overlay,["expected == SPEC220[\"source_blobs\"]","expected[delta[\"module\"]] == delta[\"historical_git_blob\"]","delta[\"module\"] not in SELECTED","expected[delta[\"module\"]] = delta[\"current_git_blob\"]","c.APPLICATION_BLOBS == expected"]));
  check("Single live prepare restoration invocation",allText(F.resume.after,["authenticate_original237(","_LIVE_CONTEXT_TOKEN","prepare_restore_admit"])&&C.main.includes("live_context_token")&&C.main.includes(" is _LIVE_CONTEXT_TOKEN"));
  check("Read-only later validation cannot issue restoration token",!A.read_completed_intake.includes("_LIVE_CONTEXT_TOKEN")&&!A.validate_current_preservation.includes("write_bytes")&&!A.validate_current_preservation.includes("c.install(")&&!A.validate_streamed_completion.includes("write_bytes"));
  check("Before phase requires exact original ledger bytes",allText(A.validate_current_preservation,["if after:","ledger_raw == context[\"ledger_raw\"] and ledger == context[\"ledger\"]","for module in SPEC[\"pending_modules\"]","not c.safe_path(root, name).exists()"]));
  check("After phase requires exactly old ledger plus13 derived object/trace keys",allText(A.validate_current_preservation,["c.replay_key(c.regular_bytes(root, stem + \".olean\"), c.regular_bytes(root, stem + \".trace\"))","set(ledger) == set(context[\"ledger\"]) | set(keys)","not (set(context[\"ledger\"]) & set(keys))","all(ledger[m] == key for m,key in context[\"ledger\"].items())","all(ledger[m] == key for m,key in keys.items())","keys[m] == key for m,key in prior[\"original_pending_module_keys\"].items()"]));
  check("Fresh before301 and final357 fingerprints include source/control/absence protection",allText(A.validate_current_preservation,["len(accepted) == 266","len(pending) == 35","c.installed_file_fingerprint(root, name) == fingerprint","snapshot[\"protected_checkout_files\"]","snapshot[\"protected_absent_agents_files\"]","len(products) == len(fingerprints) == 357"]));
  check("Current original-data metadata retains exactly35 products and56 absent paths",S.data237_product_metadata_value.product_count===35&&S.data237_product_metadata_value.missing_product_paths.length===56&&S.data237_product_metadata_value.pending_keys_created===0&&S.data237_product_metadata_value.mathematical_acceptance_claim===false);
  check("Historical233 failure does not become a completed verification",S.original233_stream_progress.status==="FAILED_OR_INTERRUPTED_NO_ACCEPTANCE"&&S.original233_stream_progress.steps.length===2&&S.original233_stream_progress.steps[0].returncode===0&&S.original233_stream_progress.steps[1].returncode===1&&S.original233_stream_progress.active_step===null&&S.historical_after294_claimed===false);
  check("Complete raw233 data identities are mandatory",Object.keys(S.raw233).length===11&&A.validate_original233_before.includes("SPEC[\"raw233\"]")&&A.authenticate_original237.includes("SPEC[\"data237_product_metadata_value\"]"));
  check("Current canonical stage requires all13 FIRSTs and20 endpoint audits",allText(A.validate_streamed_completion,["len(progress[\"steps\"]) == 10","replay[\"module_count\"] == replay[\"requested_replay_count\"] == 13","replay[\"accepted_unchanged_count\"] == replay[\"incomplete_count\"] == 0","replay[\"accepted_module_keys\"] == preserved[\"final_new_module_keys\"]","report[\"phases\"][\"axioms\"][\"endpoint_entries_checked\"] == 20"]));
  check("Original accepted and reused compilations remain forbidden",allText(A.validate_streamed_completion,["forbidden = c.APPLICATION_ACCEPTED_MODULES + SELECTED","Built ","Rebuilt ","Building ","Compiling ","c.require(not repeats"]));
  check("Imported audits enforce complete declaration boundaries",F.imported.after.includes('source.count(header + " := by") == 1')&&F.imported.after.includes('len(re.findall(r"^example\\b"'));
  check("Imported runner retains every full example and final ledger/stat epoch",allText(F.imported.after,["ALL_TWENTY_FULL_IMPORTED_EXAMPLES_PASSED","all357_product_fingerprints_before","all357_product_fingerprints_after","assert after == before","t.regular_bytes(root,t.LEDGER) == ledger_before","assert sum(n for row in inputs for n in row[\"explicit_arguments\"]) == 373"]));
  check("Imported runner emits no object files and retains900/60 limits",allText(F.imported.after,['command = ["lake", "env", "lean", str(local)]','limits["imported_audit_wall_seconds"] == 900','limits["audit_file_wall_seconds"] == 60'])&&!F.imported.after.includes('"--o"')&&!F.imported.after.includes('"-o"'));
  check("Final checker binds actual replay and imported-audit receipt scope",allText(F.checker.after,['replay["module_count"] == replay["requested_replay_count"] == 13','report["phases"]["axioms"]["endpoint_entries_checked"]','ALL_TWENTY_FULL_IMPORTED_EXAMPLES_PASSED','all357_product_fingerprints_before','all357_product_fingerprints_after',F.resume.after_git_blob]));
  check("Final acceptance retains full JSON and compact identity stdout",allText(F.checker.after,["-acceptance.json","COMPACT_ACCEPTANCE","computed_git_blob"])&&!F.checker.after.includes("print(json.dumps(result, sort_keys=True))"));
  const patterns = text => text.split("sparse-checkout: |\n")[1].split("      - name:")[0].split("\n").map(x=>x.trim()).filter(Boolean);
  check("All22 original sparse routes remain exact",patterns(F.workflow.after).length===22&&equal(patterns(F.workflow.after),patterns(F.workflow.before)));
  check("Preflight requires13 canonical additions plus registry after retirement",allText(F.preflight.after,['expected = {t.source_path(module) for module in t.APPLICATION_MODULES} | {manifest["registry_path"]}','assert active == expected','base + ":" + name','== "A", name','git("rev-parse", "HEAD^")']));
  const activation=[...M.targets.map(x=>x.source_path),M.registry_path,M.workflow_path,T.APPLICATION_PACKET+"/candidate-inputs.json",T.APPLICATION_PACKET+"/streamed-build-spec.json"];
  check("Exact17 activation paths remain separate from14 retired canonical inputs",activation.length===17&&new Set(activation).size===17);
  check("Workflow retains source gates and one actual237 fetch",F.workflow.after.split("fetch_original237.py").length-1===2&&allText(F.workflow.after,["cancel-in-progress: false","timeout-minutes: 60",'LEAN_NUM_THREADS: "1"','KERNEL_REPLAY_JOBS: "1"','KERNEL_REPLAY_BATCH_SIZE: "1"']));
  check("Collector preserves complete237 tree and immutable nested originals",allText(F.collector.after,["original/compiled237/","original/original233/","original/compiled226/","original/original220/","original/compiled213/","original/compiled194/"]));
  check("Failed extraction retains authenticated whole ZIP separately",allText(F.collector.after,["original237_raw_zip_custody","original237_partial_directory_diagnostics","ORIGINAL237_RAW_ZIP_CUSTODY","os.link("]));
  check("Collector keeps raw receipt transport independent of semantic acceptance",allText(F.collector.after,['"chunk_raw_bytes": 49152','"file_raw_bytes": 32 * 1024 * 1024','"total_raw_bytes": 64 * 1024 * 1024','"mathematical_acceptance_claim": False','"json_reserialization": False','"complete_artifact_files_authoritative": True','"PARTIAL_CURRENT_RAW_VISIBILITY_FILES_RETAINED"']));
  check("Carrier, manifest and streamed specification remain inactive",M.base_commit===null&&stream.base_commit===null&&S.base_commit===null&&input.runtime_execution===false);

  const X=input.fixtures;
  check("Author selected map resolves all fifteen reviewed sources",equal(X.selected,Object.fromEntries(Object.entries(F).map(([k,f])=>[k,f.after_git_blob]))));
  for(const audit of T.APPLICATION_IMPORTED_AUDIT_INPUTS) {
    const raw=X.audits[audit.module];
    if(typeof raw!=="string"||gitBlob(raw)!==audit.git_blob)throw new Error("audit bytes "+audit.module);
    if((raw.match(/^example\b/gm)||[]).length!==audit.endpoints.length)throw new Error("audit declaration count");
    for(const endpoint of audit.endpoints){
      const header=T.APPLICATION_PUBLIC_TYPES[endpoint].replace(/^theorem\s+[A-Za-z0-9_]+/,"example")+" := by";
      if(raw.split(header).length-1!==1)throw new Error("full audit header "+endpoint);
    }
  }
  check("All thirteen literal audit bodies match every complete declaration boundary",Object.keys(X.audits).length===13,{audit_files:13,full_examples:20,explicit_arguments:373});
  const kernel=JSON.parse(X.kernel_api);
  check("Reviewed kernel-mode source contract preserves its full closed endpoint",kernel.source_git_blob===delta.current_git_blob&&kernel.historical_source_git_blob===delta.historical_git_blob&&kernel.selected_endpoint.full_public_type===T.APPLICATION_PUBLIC_TYPES[kernel.selected_endpoint.name]&&kernel.unchanged_imported_audit===delta.unchanged_imported_audit&&kernel.modification.new_axiom_requested===false&&kernel.modification.new_census===0);
  check("Literal original233 bound manifest and streamed spec identities",gitBlob(X.original233_manifest)===S.original233_manifest_git_blob&&gitBlob(X.original233_stream_spec)===S.original233_stream_spec_git_blob);
  const histM=JSON.parse(X.original233_manifest),histStream=JSON.parse(X.original233_stream_spec);
  check("Historical233 selected source remains old a1e3",histM.targets.find(x=>x.module===module).source_git_blob===delta.historical_git_blob&&equal(histStream.sources,S.historical_sources));
  check("Four saved raw233 small receipts preserve full byte identities",Object.keys(X.original233_raw).length===4&&Object.values(X.original233_raw).every(x=>gitBlob(x.body)===x.git_blob&&x.git_blob===S.raw233[x.member].computed_git_blob&&utf8(x.body).length===S.raw233[x.member].bytes));
  check("Derived product metadata structural fixture equals pinned specification value",equal(JSON.parse(X.derived_products),S.data237_product_metadata_value));
  check("Author activation contract exactly matches independently derived17 paths",equal([...X.activation_paths].sort(),[...activation].sort()));
  const reproduced=JSON.parse(input.author_reproduction.reproduced_result_raw);
  check("All476 author checks reproduced with exact result byte identity",gitBlob(input.author_reproduction.reproduced_result_raw)===input.author_reproduction.expected_result_git_blob&&reproduced.checks===476&&reproduced.status==="ALL_SOURCE_CHECKS_PASSED");

  return {schema:"p196-independent-original237-successor13-source-peer-v1",status:"PASS_SOURCE_ONLY",check_count:rows.length,checks:rows,scope:S.scope,files:Object.values(F).map(f=>({key:f.key,path:f.filename,git_blob:f.after_git_blob,bytes:utf8(f.after).length})),inverse:{git_blob:input.inverse_git_blob,files:15,stages,positions},activation_paths:activation,limitations:["Static source, metadata and inverse review only; no Python, Lean, controller, provider, archive or original-log execution.","Original carrier bytes and all native acceptance remain runtime obligations; published receipt identities are not claimed as newly acquired payload.","Selected FiveRow mitigation is source-reviewed; native performance and stack-overflow localization are not established by this review."]};
}

return verifyFinal13(input);
