// Pure JavaScript source, identity, interface and inverse checks only.
// No Python, Lean, controller, subprocess, network or provider invocation.
function verifyPost220(input) {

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




  const checks = [];
  const stable = value => JSON.stringify(value);
  const equal = (a,b) => stable(a) === stable(b);
  const require = (condition, message="check failed") => { if (!condition) throw Error(message); };
  const test = (name, body) => {
    try { const detail=body(); checks.push({name,status:"PASS",detail:detail??null}); }
    catch(error) { checks.push({name,status:"FAIL",error:String(error.message||error)}); }
  };
  const F=input.files, source=role=>F[role].source, pin=role=>F[role].git_blob;
  const m=JSON.parse(source("manifest")), spec=JSON.parse(source("carrier_spec")), stream=JSON.parse(source("stream_spec"));
  const parseConstants = src => {
    const positions=[...src.matchAll(/^([A-Z][A-Z0-9_]*)\s*=\s*/gm)], values={};
    for(let i=0;i<positions.length;i++) {
      const row=positions[i], end=i+1<positions.length?positions[i+1].index:src.length;
      values[row[1]]=JSON.parse(src.slice(row.index+row[0].length,end).trim());
    }
    return values;
  };
  const t=parseConstants(source("targets")), oldt=parseConstants(input.baselines["target_constants.py"].source);
  const pyfn=(src,name)=>{
    const m=new RegExp("^def "+name+"\\(","m").exec(src);require(m,"missing function "+name);
    const rest=src.slice(m.index),end=/\n(?=def \w+\(|if __name__)/.exec(rest);
    return rest.slice(0,end?end.index:rest.length);
  };
  const names=src=>[...src.matchAll(/^def (\w+)\(/gm)].map(x=>x[1]);
  const lexical=src=>{
    const stack=[], pairs={")":"(","]":"[","}":"{"};
    for(let i=0;i<src.length;i++) {
      const c=src[i];
      if(c==="#") {while(i<src.length&&src[i]!=="\n")i++;continue;}
      if(c==="'"||c==='"') {
        const delimiter=src.slice(i,i+3)===c.repeat(3)?c.repeat(3):c;
        i+=delimiter.length;let closed=false;
        for(;i<src.length;i++){
          if(src[i]==="\\"){i++;continue;}
          if(src.slice(i,i+delimiter.length)===delimiter){i+=delimiter.length-1;closed=true;break;}
        }
        require(closed,"unterminated string");continue;
      }
      if("([{".includes(c))stack.push(c);
      else if(pairs[c])require(stack.pop()===pairs[c],"unmatched delimiter at "+i);
    }
    require(stack.length===0,"unclosed delimiters");
  };
  const has=(role,...needles)=>needles.every(s=>source(role).includes(s));
  const fnHas=(role,name,...needles)=>needles.every(s=>pyfn(source(role),name).includes(s));
  const count=(src,needle)=>src.split(needle).length-1;
  const allFiles=Object.values(F);
  test("All selected immutable source identities",()=>{
    require(allFiles.length===15);
    for(const f of allFiles){require(gitBlob(f.source)===f.git_blob,f.filename);require(utf8(f.source).length===f.utf8_bytes,f.filename+" size");}
    return {files:allFiles.length};
  });
  test("Complete 14-file, 95-stage, 183-position forward and inverse",()=>{
    let stages=0,positions=0;
    for(const f of input.inverse.files) {
      let s=input.sources_by_blob[f.baseline_git_blob];require(typeof s==="string",f.filename+" baseline");
      const original=s;require(utf8(s).length===f.baseline_utf8_bytes);
      for(const st of f.stages) {
        require(gitBlob(s)===st.before_git_blob,f.filename+" before");
        require(st.positions.length>0,"empty stage");
        for(const p of [...st.positions].sort((a,b)=>b-a)){
          require(s.slice(p,p+st.old_text.length)===st.old_text,f.filename+" original span");
          s=s.slice(0,p)+st.new_text+s.slice(p+st.old_text.length);
        }
        require(gitBlob(s)===st.after_git_blob,f.filename+" after");
      }
      require(gitBlob(s)===f.final_git_blob && utf8(s).length===f.final_utf8_bytes);
      require(s===input.sources_by_blob[f.final_git_blob],f.filename+" exact output");
      for(const st of [...f.stages].reverse()) {
        for(let i=st.positions.length-1;i>=0;i--){
          const p=st.positions[i]+i*(st.new_text.length-st.old_text.length);
          require(s.slice(p,p+st.new_text.length)===st.new_text,f.filename+" reverse span");
          s=s.slice(0,p)+st.old_text+s.slice(p+st.new_text.length);
        }
        require(gitBlob(s)===st.before_git_blob,f.filename+" reverse identity");
      }
      require(s===original,f.filename+" full inverse");
      stages+=f.stages.length;positions+=f.stages.reduce((n,x)=>n+x.positions.length,0);
    }
    require(input.inverse.files.length===14&&stages===95&&positions===183);
    return {files:14,stages,positions};
  });
  test("Python sources have balanced lexical delimiters, not an execution claim",()=>{
    let n=0;for(const f of allFiles.filter(f=>f.filename.endsWith(".py"))){lexical(f.source);n++;}return {files:n};
  });
  test("Fourteen inherited restorer functions remain byte-exact",()=>{
    const old=input.baselines["restore_inputs.py"].source;
    const inherited=names(old).filter(n=>n!=="main");
    require(inherited.length===14&&names(source("core")).length===15);
    for(const n of inherited)require(pyfn(old,n)===pyfn(source("core"),n),n);
    return inherited;
  });
  test("Only current routes and imported-example locations change target declarations",()=>{
    const expected=JSON.parse(stable(oldt));
    expected.APPLICATION_PACKET=t.APPLICATION_PACKET;expected.APPLICATION_RUNTIME=t.APPLICATION_RUNTIME;
    expected.APPLICATION_WORKFLOW=t.APPLICATION_WORKFLOW;
    expected.APPLICATION_IMPORTED_AUDIT_INPUTS=expected.APPLICATION_IMPORTED_AUDIT_INPUTS.map(row=>({...row,path:row.path.replace(oldt.APPLICATION_PACKET,t.APPLICATION_PACKET)}));
    require(equal(expected,t));require(Object.keys(t).length===19);
  });
  test("Full thirteen-source, twenty-endpoint, 373-argument inventory",()=>{
    require(t.APPLICATION_MODULES.length===13&&t.APPLICATION_AUDITS.length===20);
    const arities=Object.values(t.APPLICATION_EXPLICIT_ARGUMENT_COUNTS);
    require(equal(arities,[12,23,22,26,0,30,12,21,23,26,0,28,12,19,12,27,28,28,12,12]));
    require(arities.reduce((a,b)=>a+b,0)===373);
    for(const n of t.APPLICATION_AUDITS)require(typeof t.APPLICATION_PUBLIC_TYPES[n]==="string"&&t.APPLICATION_PUBLIC_TYPES[n].length>30&&typeof t.APPLICATION_RESULT_TYPES[n]==="string"&&t.APPLICATION_RESULT_TYPES[n].length>0,n);
    return {sources:13,endpoints:20,arguments:373};
  });
  test("Exact current source pins, imports and selected endpoint maps",()=>{
    require(equal(spec.sources.map(x=>x.module),t.APPLICATION_MODULES));
    for(const row of spec.sources){
      require(row.git_blob===t.APPLICATION_BLOBS[row.module]);
      require(equal(row.imports,t.APPLICATION_IMPORTS[row.module]));
    }
    require(equal(m.audit_public_types,t.APPLICATION_PUBLIC_TYPES)&&equal(m.audit_result_types,t.APPLICATION_RESULT_TYPES));
    require(equal(m.audit_explicit_argument_counts,t.APPLICATION_EXPLICIT_ARGUMENT_COUNTS));
    require(equal(m.source_audit_declarations,t.APPLICATION_SOURCE_AUDITS));
  });
  test("All thirteen complete imported-example mappings retained",()=>{
    require(t.APPLICATION_IMPORTED_AUDIT_INPUTS.length===13);
    require(equal(m.imported_audit_inputs,t.APPLICATION_IMPORTED_AUDIT_INPUTS));
    require(equal(t.APPLICATION_IMPORTED_AUDIT_INPUTS.flatMap(x=>x.endpoints),t.APPLICATION_AUDITS));
    require(equal(t.APPLICATION_IMPORTED_AUDIT_INPUTS.flatMap(x=>x.explicit_arguments),Object.values(t.APPLICATION_EXPLICIT_ARGUMENT_COUNTS)));
  });
  test("All 37 manifest fields derived from the unchanged historical manifest",()=>{
    const old=JSON.parse(input.baselines["candidate-inputs.json"].source);
    const map=v=>Array.isArray(v)?v.map(map):v&&typeof v==="object"?Object.fromEntries(Object.entries(v).map(([k,x])=>[map(k),map(x)])):typeof v==="string"?v.split(oldt.APPLICATION_PACKET).join(t.APPLICATION_PACKET).split(oldt.APPLICATION_RUNTIME).join(t.APPLICATION_RUNTIME):v;
    const expected=map(old);
    expected.base_commit=null;expected.restorer_source_git_blob=pin("core");
    expected.authority_helper_blobs[t.APPLICATION_PACKET+"/target_constants.py"]=pin("targets");
    require(Object.keys(m).length===37&&equal(expected,m));
    return {fields:37,base:m.base_commit};
  });
  test("Both activation-bound files are NULL and resources remain unchanged",()=>{
    require(m.base_commit===null&&stream.base_commit===null&&spec.base_commit===null);
    require(equal(m.resource_limits,{restore_wall_seconds:300,native_wall_seconds:1800,native_cpu_seconds:1800,virtual_memory_kib:8388608,imported_audit_wall_seconds:900,audit_file_wall_seconds:60,lean_num_threads:1}));
    require(equal(stream.resources,{overall_wall_seconds:1800,internal_work_seconds:1790,child_terminate_grace_seconds:5,virtual_memory_kib:8388608,lean_num_threads:1}));
    require(equal(stream.resources,spec.resources)&&stream.controller_integration_complete===true);
  });
  test("Actual import, restoration, owner and authority counts",()=>{
    require(m.expected_imported_project_modules===29&&m.expected_restored_project_modules===38);
    require(m.expected_original_product_count===266&&m.expected_installed_file_count===267);
    require(Object.keys(m.ownership_file_blobs).length===23&&Object.keys(m.authority_helper_blobs).length===9);
    require(Object.keys(m.accepted_dependencies).length===38&&Object.keys(m.imported_dependencies).length===29);
    require(m.live_ledger_donor==="centralone"&&m.additional_ledger_membership==="OBSERVE_AUTHENTICATED_ORIGINAL_LEDGER_NO_INSERTION");
  });


  test("Exact DATA226 producer and authenticated outer binding",()=>{
    require(spec.original226.source_commit==="de9abecd9236070ec56dc535d1d87af15e9f682f");
    require(spec.original226.run_id===51921126532&&spec.original226.run_attempt===1);
    require(spec.original226.artifact.id===17901178292&&spec.original226.artifact.bytes===1595963780);
    require(spec.original226.artifact.sha256==="435c0e5c8c1ead306801d3430f8a2ed1bac6715ed18cb0160209ba88de8971f8");
    require(spec.expected226_payloads===19527&&spec.binding226.bytes===7724777);
    require(spec.binding226.computed_git_blob==="4e9536e724344a9c1794daf823cc13b57e6e44bb");
    require(spec.binding226.sha256==="6b2391677834959d0a70a840f52e07dbc68fa28e511420485c4a80ba6440791e");
  });
  test("Original220/213/194 nesting and no duplicate physical donors",()=>{
    require(spec.expected220_payloads===19494&&spec.original220.run_id===51911546745);
    require(spec.binding220.computed_git_blob==="42c7c53c1d07562c129a2df6572bba5723fc3caf");
    require(spec.nested220_prefix==="original/original220/"&&spec.nested213_prefix==="original/compiled213/"&&spec.nested194_prefix==="original/compiled194/");
    require(fnHas("admission","authenticate_original226",'carrier.validate_carrier213(d213, root, admission, historical)','require_nested(outer["files"]','require_nested(files, SPEC["nested213_prefix"]'));
    require(count(pyfn(source("admission"),"authenticate_original226"),"carrier.validate_carrier213(")===1);
  });
  test("All supplied actual220 and actual226 source-route fixtures match exact pins",()=>{
    let n=0;
    for(const row of input.actual220_source_fixtures){
      require(gitBlob(row.source)===row.git_blob,row.path);
      require(spec.fixed220[row.path]===row.git_blob,row.path+" expected original220");n++;
    }
    for(const row of input.actual226_source_fixtures){
      require(gitBlob(row.source)===row.git_blob,row.path);
      require(spec.fixed226[row.path]===row.git_blob,row.path+" expected original226");n++;
    }
    require(n===19);return {actual_tree_routes:n};
  });
  test("Original220 report remains exact incomplete/rules-only evidence",()=>{
    const raw=input.original_report_raw, report=JSON.parse(raw);
    require(gitBlob(raw)==="fbda3aae5e76bd89cca3566c8419e75109fa6a14"&&utf8(raw).length===822818);
    require(report.status==="incomplete"&&equal(report.phases,{rules:{errors:[],status:"passed"}})&&equal(report.errors,[]));
    require(spec.original220_failed_module===null&&spec.original220_compiler_location===null&&spec.historical_after294_claimed===false);
    require(fnHas("admission","authenticate_original226",'report["phases"] == {"rules": {"errors": [], "status": "passed"}}','"compiled-prefix-after.json"'));
  });
  test("Original220 completed28-copy progress is retained without an after294 claim",()=>{
    const p=JSON.parse(input.original_progress_raw);
    require(gitBlob(input.original_progress_raw)==="498f7558ec98b238255d218955d248ab2cc4da8a");
    require(p.status==="EXACT28_COPY_AND294_SNAPSHOT_COMPLETE"&&p.expected_products===28&&p.copied_paths.length===28);
    require(p.acceptance_claimed===false&&p.carrier_run_id===51904249085&&p.compiled_origin_run_id===51881813141);
    require(has("admission",'"historical_after294_claimed": False')&&has("collector",'"historical_original220_failed_module": None'));
  });
  test("All five source and35 product metadata records match the retained sets",()=>{
    const md=JSON.parse(input.original_products_raw);
    require(gitBlob(input.original_products_raw)==="6582ff5ee31a6511b5da5bde867eb117ab4eee98");
    require(md.selected_modules.length===5&&md.product_count===35&&md.pending_keys_created===0&&md.mathematical_acceptance_claim===false);
    const mapped=md.selected_modules.map(x=>({module:x.module,source_path:x.source_path,source:x.source,products:x.products}));
    for(let i=0;i<5;i++){
      const row=md.selected_modules[i], actual=spec.retained_product_sets.find(x=>x.module===row.module);
      require(actual&&equal(actual.products,row.products),row.module);
      require(row.source.computed_git_blob===t.APPLICATION_BLOBS[row.module]&&Object.keys(row.products).length===7);
      for(const p of Object.values(row.products))require(p.bytes>0&&/^[0-9a-f]{64}$/.test(p.sha256)&&/^[0-9a-f]{40}$/.test(p.computed_git_blob));
      require(row.official_replay_or_mathematical_acceptance_claim===false);
    }
    require(md.selected_modules.filter(x=>x.classification==="ORIGINAL194_COMPLETE_SET_RETAINED_IN220").length===4);
    require(md.selected_modules.some(x=>x.source.computed_git_blob==="dec2fcc3358dbc7ca0fbaa8f3e4d8043d9ca4338"));
  });
  test("Exactly eight missing sets and a dependency-safe provisional build order",()=>{
    const retained=new Set(spec.retained_product_sets.map(x=>x.module)), available=new Set(retained), modules=new Set(t.APPLICATION_MODULES);
    require(retained.size===5&&spec.pending_modules.length===8&&new Set(spec.pending_modules).size===8);
    for(const module of spec.pending_modules) {
      require(!retained.has(module)&&modules.has(module));
      require(t.APPLICATION_IMPORTS[module].every(d=>!modules.has(d)||available.has(d)),module);
      available.add(module);
    }
    require(available.size===13&&equal(spec.sources,stream.sources)&&equal(spec.retained_product_sets,stream.retained_product_sets));
    require(equal(spec.pending_modules,stream.pending_modules));
  });
  test("Genuine6535 baseline remains separate from archived6517",()=>{
    require(spec.original_ledger.bytes===6535&&spec.original_ledger.computed_git_blob==="4e6549d572829c80184a6505df0ac37a6a87938a");
    require(equal(spec.original_ledger,stream.original_ledger));
    require(has("core",'install[LEDGER] = original_ledger_raw','"installed_live": tag == "centralone"'));
    require(has("checker",'preserved_original_ledgers','actual1359'));
    require(!/ledger\.update|ledger\s*\|=/.test(source("admission")+source("resume")));
  });
  test("Restoration requires a non-serializable authenticated live token",()=>{
    const body=pyfn(source("core"),"main");
    require(source("core").includes("_LIVE_CONTEXT_TOKEN = object()"));
    require(body.includes('verified_context.get("live_context_token") is _LIVE_CONTEXT_TOKEN'));
    require(body.indexOf('_LIVE_CONTEXT_TOKEN')<body.indexOf('install_exact(root, name, data)'));
    require(!body.includes("validate_original_producer(")&&!body.includes("read_original_producer("));
    require(body.includes('authorities, parser = verified_context["authorities"], verified_context["parser"]'));
    require(body.includes('install[LEDGER] = original_ledger_raw')&&body.includes('len(install) == 267'));
  });
  test("Single live invocation authenticates before accepted restoration and35 admission",()=>{
    const b=pyfn(source("resume"),"prepare_restore_admit");
    const auth=b.indexOf("a.authenticate_original226("),restore=b.indexOf("c.main(live)"),copy=b.indexOf("c.install_exact("),snap=b.indexOf("a.snapshot_current301(");
    require(auth>=0&&auth<restore&&restore<copy&&copy<snap);
    require(count(b,"a.authenticate_original226(")===1&&count(b,"c.main(live)")===1);
    require(b.includes('live["live_context_token"] is c._LIVE_CONTEXT_TOKEN')&&b.includes('after=False'));
    require(b.includes('"-compiled-prefix-progress.json"')&&b.includes('"-compiled-prefix-failure.json"'));
  });
  test("Complete outer members and nested raw bindings are authenticated before installation",()=>{
    require(fnHas("admission","authenticate_original226",'19527, c, True)','19494, c)','require_nested(','for name, pin in SPEC["fixed220"].items()'));
    require(fnHas("admission","read_binding",'authenticate_members','stream_member','rglob'));
    require(fnHas("admission","require_nested",'expected = {prefix + name: pin for name, pin in child_files.items()}','child_binding_raw','if name.startswith(prefix)} == expected'));
    require(fnHas("fetch","main",'set(entries) == set(files) | {"artifact-bindings.json"}','directory.mkdir()','digest.hexdigest() == identity["sha256"]'));
  });
  test("Historical source comparison and control/AGENTS protections stay explicit",()=>{
    require(fnHas("admission","require_route_overlay",'APPLICATION_PUBLIC_TYPES','APPLICATION_OWNER_PINS','APPLICATION_ACCEPTANCE_AUTHORITIES'));
    require(fnHas("admission","validate_current_preservation",'protected_checkout_files','protected_absent_agents_files','not c.safe_path(root, name).exists()'));
    require(fnHas("core","main",'agent_snapshots','protected_checkout_files','protected_absent_agents_files'));
  });
  test("Read-only completion context cannot authorize installation",()=>{
    const b=pyfn(source("admission"),"read_completed_intake");
    require(!b.includes("_LIVE_CONTEXT_TOKEN")&&!b.includes("install_exact(")&&!b.includes("write_receipt(")&&!b.includes(".main("));
    require(!b.includes("validate_carrier213(")&&!b.includes("validate_original194(")&&!b.includes("validate_original_producer("));
    require(b.includes("validate_current_intake(")&&b.includes("read_binding(")&&b.includes("require_nested("));
    require(b.includes('original_keys[module] = c.replay_key('));
  });
  test("Current301 bytes and full stat fingerprints are independently remeasured",()=>{
    require(fnHas("admission","validate_current_preservation",'len(accepted) == 266','len(pending) == 35','c.installed_file_fingerprint(root, name) == fingerprint','c.check_record(c.regular_bytes(root, name), expected','"source_overwrites"'));
    require(fnHas("admission","snapshot_current301",'installed_file_fingerprint','original_pending_module_keys','historical_after294_claimed'));
  });
  test("Before phase checks exact baseline bytes and absence of all56 remaining products",()=>{
    const b=pyfn(source("admission"),"validate_current_preservation");
    const e=b.slice(b.indexOf("\n    else:"));
    require(e.includes('ledger_raw == context["ledger_raw"] and ledger == context["ledger"]'));
    require(e.includes('for module in SPEC["pending_modules"]')&&e.includes('not c.safe_path(root, name).exists()'));
  });
  test("After phase requires baseline plus13 actual object/trace keys, without synthesis",()=>{
    const b=pyfn(source("admission"),"validate_current_preservation"),a=b.slice(b.indexOf("\n    if after:"),b.indexOf("\n    else:"));
    require(a.includes("len(products) == len(fingerprints) == 357")&&a.includes('c.replay_key('));
    require(a.includes('set(ledger) == set(context["ledger"]) | set(keys)')&&a.includes('not (set(context["ledger"]) & set(keys))'));
    require(a.includes('all(ledger[m] == key for m,key in context["ledger"].items())'));
    require(a.includes('all(keys[m] == key for m,key in prior["original_pending_module_keys"].items())'));
    require(!a.includes('ledger_raw == context["ledger_raw"]'));
  });


  test("All ten streamed stages and complete raw-log identities are checked",()=>{
    const b=pyfn(source("admission"),"validate_streamed_completion");
    require(b.includes('len(progress["steps"]) == 10')&&b.includes('step["status"] == "PASSED" and step["returncode"] == 0'));
    require(b.includes('full_record(raw, c) == step["raw_log_identity"]'));
    require(b.includes('SPEC["pending_modules"][i - 1]')&&b.includes('step["command"] == ["lake", "build", module]'));
    require(b.includes('["-B", "tools/verify.py", "--rules-only", "--report-json"'));
    require(b.includes('["-B", "tools/verify.py", "--changed", context["manifest"]["base_commit"]'));
  });
  test("Canonical current-head thirteen FIRSTs and twenty standard-axiom audits are mandatory",()=>{
    require(fnHas("admission","validate_streamed_completion",
      'c.validate_report(report, os.environ["GITHUB_SHA"])',
      'replay["module_count"] == replay["requested_replay_count"] == 13',
      'replay["accepted_unchanged_count"] == replay["incomplete_count"] == 0',
      'replay["accepted_module_keys"] == preserved["final_new_module_keys"]',
      'report["phases"]["axioms"]["endpoint_entries_checked"] == 20',
      'set(a) <= c.AXIOMS','report["source_modules_sha256"][module]'));
    require(has("checker",'replay["module_count"] == replay["requested_replay_count"] == 13',
      'replay["accepted_unchanged_count"] == replay["incomplete_count"] == 0',
      'set(axioms) <= t.AXIOMS'));
  });
  test("Accepted38 and reused5 recompilations are rejected from full stage logs",()=>{
    require(fnHas("admission","validate_streamed_completion",
      "forbidden = c.APPLICATION_ACCEPTED_MODULES + SELECTED",
      '("Built ", "Rebuilt ", "Building ", "Compiling ")',
      'c.require(not repeats'));
  });
  test("Read-only after hooks recompute completion and preserve canonical raw receipt bytes",()=>{
    require(fnHas("resume","completion_result","validate_streamed_completion("));
    require(fnHas("resume","validate_resume","if not after:","completion_result(","canonical-verification.json"));
    require(fnHas("resume","main",'output.write(raw)','assert c.regular_bytes(temporary, destination_name) == raw','verification.json','verification.log','09.log'));
    require(has("checker","resume.validate_resume(root, tmp, after=True, current_core=t)"));
  });
  test("Imported runner remains byte-exact except its current checkpoint route",()=>{
    const old=input.baselines["run_imported_audits.py"].source;
    require(source("imported")===old.split(oldt.APPLICATION_PACKET).join(t.APPLICATION_PACKET));
    require(has("imported",'source.count(header + " := by") == 1','ALL_TWENTY_FULL_IMPORTED_EXAMPLES_PASSED',
      'all357_product_fingerprints_before','all357_product_fingerprints_after','assert after == before',
      't.regular_bytes(root,t.LEDGER) == ledger_before'));
  });
  test("Full imported example command has no output flags,900 total and60 per file",()=>{
    require(has("imported",'command = ["lake", "env", "lean", str(local)]',
      'limits["imported_audit_wall_seconds"] == 900','limits["audit_file_wall_seconds"] == 60',
      'timeout=min(limits["audit_file_wall_seconds"], remaining)','len(before) == 357'));
    require(!source("imported").includes('"--o"')&&!source("imported").includes('"--i"'));
  });
  test("Final checker verifies complete examples and actual357 fingerprints",()=>{
    require(has("checker",'ALL_TWENTY_FULL_IMPORTED_EXAMPLES_PASSED',
      'all357_product_fingerprints_before','all357_product_fingerprints_after',
      'full_example_count','text.count(header + " := by") == 1'));
    require(has("checker",'installed_file_fingerprint','source_git_blob','explicit_arguments'));
  });
  test("Current checker retains old3 shared-source routes and separate extra4 donor authority",()=>{
    require(has("checker",'t.APPLICATION_SHARED_DONOR_TAGS == ["uniform", "history", "centralone"]',
      'actual1359','1976','28','APPLICATION_ACCEPTANCE_AUTHORITIES'));
    require(!source("checker").includes("t.validate_original_producer("));
  });
  test("Complete acceptance bytes remain the artifact authority; stdout is bounded compact index",()=>{
    const b=source("checker");
    require(b.indexOf('-acceptance.json").write_text(json.dumps(result, indent=2)')<b.indexOf("compact_acceptance ="));
    require(b.includes('"COMPACT_ACCEPTANCE_THIRTEEN_SOURCE_V1"')&&b.includes('"STDOUT_INDEX_OF_COMPLETE_ARTIFACT_ACCEPTANCE"'));
    require(b.includes('len(compact_stdout.encode("utf-8")) < 200000')&&b.includes('print(compact_stdout)'));
    require(b.includes('"runtime_receipt_pins": compact_pins')&&b.includes('"computed_git_blob": t.git_blob(raw_receipt)'));
    require(!b.includes("print(json.dumps(result, sort_keys=True))"));
  });
  test("Collector preserves the complete226 payload exactly once",()=>{
    require(has("collector",'original/compiled226/','EXACT_ORIGINAL226_ZIP_AND_COMPLETE_MEMBERS_VERIFIED',
      '19527','artifact-bindings.json','preserved_original_view_prefixes'));
    require(has("collector",'original/original220/','original/compiled213/','original/compiled194/'));
  });
  test("Authenticated failed-extraction ZIP and partial diagnostics remain retained",()=>{
    require(has("collector",'1595963780','435c0e5c8c1ead306801d3430f8a2ed1bac6715ed18cb0160209ba88de8971f8',
      'raw_zip_custody','partial_original_files','original226.zip','os.link('));
    require(has("collector",'hashlib.sha256()','raw_zip_custody','original226_raw_zip_custody'));
  });
  test("Collector retains all owned stream bytes and raw current receipts on failure",()=>{
    require(has("collector",'streamed_directory.rglob("*")','"streamed-build/" + relative',
      '"prepare.log", "after.log", "check.log", "native-wrapper.log"',
      '"historical_original220_failed_module": None','"historical_original220_compiler_location": None'));
    require(has("collector",'"compiled-prefix-intake.json"')||has("collector",'"-compiled-prefix-intake.json"'));
  });
  test("Streaming cleanup is the exact three-hunk repair with unchanged interface",()=>{
    require(pin("stream")==="182eed4f2074b0cc81ffab4bcbd9a8c8957428b7");
    const row=input.inverse.files.find(x=>x.filename==="streamed_build.py");require(row.stages.length===3);
    require(row.baseline_git_blob==="8d62155365a4ec01f878497d421f277a4220c5fe");
    require(has("stream",'os.killpg(proc.pid, 0)','os.killpg(proc.pid, signal.SIGTERM)','os.killpg(proc.pid, signal.SIGKILL)',
      'reaped_by = time.monotonic() + 1.0','finally:','group_survived = terminate('));
    require(has("stream",'"PASSED" if code == 0 and not group_survived else "FAILED"','step["returncode"] = code'));
  });
  test("Selected cleanup pin propagates through all six required host files",()=>{
    require(spec.stream_source_git_blob===pin("stream"));
    require(source("admission").includes(pin("carrier_spec")));
    for(const role of ["admission","carrier_spec","stream"])require(source("resume").includes(pin(role)));
    require(source("checker").includes(pin("resume")));
    for(const role of ["core","targets","admission","fetch","resume","carrier_spec","stream"])require(source("preflight").includes(pin(role)));
    for(const role of ["core","targets","admission","fetch","resume","checker","preflight","collector","imported","stream"])require(source("workflow").includes(pin(role)));
  });
  test("Workflow performs one carrier extraction and one authenticated restoration invocation",()=>{
    const w=source("workflow"),p=t.APPLICATION_PACKET;
    require(count(w,"timeout 300 python3 -B "+p+"/fetch_original226.py")===1);
    require(count(w,"resume_compiled220.py prepare_restore_admit")===1);
    require(!w.includes("actions/download-artifact"));
    const needles=["/fetch_original226.py\n","resume_compiled220.py prepare_restore_admit","streamed_build.py 2>&1","run_imported_audits.py\n","resume_compiled220.py after","check.py 2>&1","collect_evidence.py\n"];
    const loc=needles.map(x=>w.indexOf(x));require(loc.every(x=>x>=0)&&loc.every((x,i)=>i===0||loc[i-1]<x));
  });
  test("Workflow unchanged native/imported/cleanup resource caps and serial policy",()=>{
    require(has("workflow",'timeout-minutes: 60','LEAN_NUM_THREADS: "1"','KERNEL_REPLAY_JOBS: "1"','KERNEL_REPLAY_BATCH_SIZE: "1"',
      'ulimit -v 8388608','ulimit -t 1800','timeout 1800 python3 -B','timeout 900 python3 -B'));
    require(has("stream",'spec["resources"]["internal_work_seconds"]','"internal_work_seconds": 1790'));
    require(count(source("workflow"),"if: always()")===2);
  });
  test("Pinned toolchain installer block remains byte-exact",()=>{
    const extract=s=>{const a=s.indexOf('          installer="$RUNNER_TEMP/serotine90-elan-init.sh"'),b=s.indexOf('      - name:',a);require(a>=0&&b>a);return s.slice(a,b);};
    require(extract(source("workflow"))===extract(input.baselines["workflow.yml"].source));
  });
  test("Exact22 sparse routes cover canonical controls and required ancestor AGENTS paths",()=>{
    const w=source("workflow"),a=w.indexOf("          sparse-checkout: |\n"),b=w.indexOf("      - name:",a);
    const paths=w.slice(a,b).split("\n").slice(1).filter(x=>x.trim()).map(x=>x.trim());
    require(equal(paths,input.sparse_paths.map(p=>"/"+p))&&paths.length===22&&new Set(paths).size===22);
    require(w.includes("sparse-checkout-cone-mode: false"));
    require(paths.includes("/lean/")&&paths.includes("/tools/")&&paths.includes("/"+t.APPLICATION_PACKET+"/"));
    for(const p of ["/AGENTS.md","/research/AGENTS.md","/research/checkpoints/AGENTS.md","/research/checkpoints/serotine90-zero-gap-predecessor/AGENTS.md","/.github/AGENTS.md","/.github/workflows/AGENTS.md"])require(paths.includes(p),p);
    for(const p of Object.keys(m.authority_helper_blobs))require(paths.some(x=>x==="/"+p||x.endsWith("/")&&("/"+p).startsWith(x)),p);
  });
  test("Strict retirement base requires all13 canonical sources plus registry absent",()=>{
    const pre=source("preflight");
    require(pre.includes('active == expected')&&pre.includes('base + ":" + name')&&pre.includes('returncode != 0'));
    require(pre.includes('git("diff", "--name-status", base, "HEAD", "--", name).split("\\t", 1)[0] == "A"'));
    require(input.retired_canonical_paths.length===14&&new Set(input.retired_canonical_paths).size===14);
    require(equal(input.retired_canonical_paths,m.targets.map(x=>x.source_path).concat(m.registry_path)));
  });
  test("Complete seventeen-path activation includes canonical entries and both bound JSON files",()=>{
    const expected=m.targets.map(x=>x.source_path).concat(m.registry_path,
      t.APPLICATION_PACKET+"/candidate-inputs.json",t.APPLICATION_PACKET+"/streamed-build-spec.json",t.APPLICATION_WORKFLOW);
    require(equal(input.minimum_activation_paths,expected)&&expected.length===17&&new Set(expected).size===17);
    require(source("preflight").includes('stream["base_commit"] == base'));
    require(m.targets.every(x=>x.source_checkpoint_path.startsWith(t.APPLICATION_PACKET+"/")));
  });
  test("All current Python authority references are immutable in workflow/preflight",()=>{
    const wf=source("workflow").match(/          pins=(\{[^\n]+\})/);require(wf);
    const pins=JSON.parse(wf[1]);require(Object.keys(pins).length===10);
    for(const [name,blob] of Object.entries(pins)){
      const f=allFiles.find(x=>x.filename===name);require(f&&f.git_blob===blob,name);
    }
    require(source("workflow").includes("ast.parse(raw.decode('utf-8'),filename=name)"));
  });
  test("No source-level host author action executes native, provider or ref operations",()=>{
    require(input.performed_actions.python===0&&input.performed_actions.lean===0&&input.performed_actions.controller===0);
    require(input.performed_actions.provider_archive_acquisitions===0&&input.performed_actions.provider_log_acquisitions===0&&input.performed_actions.ref_writes===0);
    require(input.inverse.native_actions===0&&input.inverse.provider_acquisitions===0);
  });
  const failed=checks.filter(x=>x.status!=="PASS");
  return {schema:"p196-post220-host-author-source-checks-v1",
    status:failed.length?"FAIL":"PASS_SOURCE_ONLY_NATIVE_PENDING",
    checks,passed:checks.length-failed.length,total:checks.length,failed:failed.length,
    scope:{sources:13,reused_modules:5,reused_products:35,new_builds:8,first_replays:13,
      endpoints:20,explicit_arguments:373,accepted_products:266,before_products:301,final_products:357},
    limits:{python_execution:false,lean_execution:false,controller_execution:false,
      native_fit_established:false,provider_acquisitions:0,ref_writes:0}};
}
