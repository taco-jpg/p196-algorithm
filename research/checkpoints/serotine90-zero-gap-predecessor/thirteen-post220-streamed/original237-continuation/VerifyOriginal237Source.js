"use strict";
function utf8(text) {
  const raw = unescape(encodeURIComponent(text));
  const bytes = new Uint8Array(raw.length);
  for (let i=0;i<raw.length;i++) bytes[i]=raw.charCodeAt(i);
  return bytes;
}
function sha1Bytes(bytes) {
  const length=bytes.length, size=Math.ceil((length+9)/64)*64, data=new Uint8Array(size);
  data.set(bytes);data[length]=128;
  const bits=BigInt(length)*8n;
  for(let i=0;i<8;i++)data[size-1-i]=Number((bits>>BigInt(i*8))&255n);
  let h0=0x67452301,h1=0xefcdab89,h2=0x98badcfe,h3=0x10325476,h4=0xc3d2e1f0;
  const w=new Uint32Array(80),rol=(x,n)=>(x<<n)|(x>>>(32-n));
  for(let off=0;off<size;off+=64){
    for(let i=0;i<16;i++)w[i]=((data[off+4*i]<<24)|(data[off+4*i+1]<<16)|(data[off+4*i+2]<<8)|data[off+4*i+3])>>>0;
    for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1)>>>0;
    let a=h0,b=h1,c=h2,d=h3,e=h4;
    for(let i=0;i<80;i++){
      const f=i<20?(b&c)|(~b&d):i<40?b^c^d:i<60?(b&c)|(b&d)|(c&d):b^c^d;
      const k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6;
      const t=(rol(a,5)+f+e+k+w[i])>>>0;e=d;d=c;c=rol(b,30)>>>0;b=a;a=t;
    }
    h0=(h0+a)>>>0;h1=(h1+b)>>>0;h2=(h2+c)>>>0;h3=(h3+d)>>>0;h4=(h4+e)>>>0;
  }
  return [h0,h1,h2,h3,h4].map(x=>x.toString(16).padStart(8,"0")).join("");
}
function gitBlob(text){
  const bytes=utf8(text), prefix=utf8("blob "+bytes.length+"\0"), all=new Uint8Array(prefix.length+bytes.length);
  all.set(prefix);all.set(bytes,prefix.length);return sha1Bytes(all);
}
function pyfn(source,name) {
  const m=new RegExp("^def "+name+"\\(","m").exec(source);
  if(!m)throw Error("Missing function "+name);
  const r=/^(?:def |if __name__)/gm;r.lastIndex=m.index+1;
  const end=r.exec(source);
  return source.slice(m.index,end?end.index:source.length);
}
function pyConstants(source){
  const ms=[...source.matchAll(/^([A-Z_0-9]+)\s*=\s*/gm)],out={};
  for(let i=0;i<ms.length;i++){
    const m=ms[i],raw=source.slice(m.index+m[0].length,ms[i+1]?.index??source.length).trim();
    out[m[1]]=JSON.parse(raw);
  }
  return out;
}
function splitHeader(header){
  const lead=/^theorem ([A-Za-z0-9_'.]+)/.exec(header);
  if(!lead)throw Error("Missing theorem");
  const names=[];let i=lead[0].length;
  while(i<header.length){
    while(/\s/.test(header[i]||""))i++;
    if(header[i]===":")return {name:lead[1],args:names,result:header.slice(i+1).trim()};
    if(header[i]!=="(")throw Error("Unexpected binder "+i);
    const start=++i;let depth=1;
    for(;i<header.length&&depth;i++){if(header[i]==="(")depth++;if(header[i]===")")depth--;}
    if(depth)throw Error("Unbalanced binder");
    const body=header.slice(start,i-1),colon=body.indexOf(":");
    if(colon<1)throw Error("Missing binder type");
    names.push(...body.slice(0,colon).trim().split(/\s+/));
  }
  throw Error("No theorem result");
}
function runPair(before,after,stages){
  let f=before;
  for(const s of stages){
    if(gitBlob(f)!==s.before_git_blob)throw Error("Stage before "+s.label);
    if(s.occurrences!==s.positions.length)throw Error("Stage count "+s.label);
    for(const p of [...s.positions].reverse()){
      if(f.slice(p,p+s.old_text.length)!==s.old_text)throw Error("Stage old "+s.label);
      f=f.slice(0,p)+s.new_text+f.slice(p+s.old_text.length);
    }
    if(gitBlob(f)!==s.after_git_blob)throw Error("Stage after "+s.label);
  }
  if(f!==after)throw Error("Full forward");
  let b=after;
  for(const s of [...stages].reverse()){
    if(gitBlob(b)!==s.after_git_blob)throw Error("Reverse before");
    const delta=s.new_text.length-s.old_text.length,positions=s.positions.map((p,i)=>p+i*delta);
    for(const p of [...positions].reverse()){
      if(b.slice(p,p+s.new_text.length)!==s.new_text)throw Error("Inverse new "+s.label);
      b=b.slice(0,p)+s.old_text+b.slice(p+s.new_text.length);
    }
    if(gitBlob(b)!==s.before_git_blob)throw Error("Reverse after");
  }
  if(b!==before)throw Error("Full inverse");
  return true;
}
function verify237Source(input){
  const results=[];
  const canonical=v=>Array.isArray(v)?v.map(canonical):(v!==null&&typeof v==="object")?Object.fromEntries(Object.keys(v).sort().map(k=>[k,canonical(v[k])])):v;
  const eq=(a,b)=>JSON.stringify(canonical(a))===JSON.stringify(canonical(b));
  const count=(s,n)=>n?s.split(n).length-1:0;
  const test=(name,ok)=>{if(!ok)throw Error("FAIL: "+name);results.push({name,status:"PASS"});};
  const exact=(label,body,pin)=>test(label,gitBlob(body)===pin);
  const fnNames=s=>Array.from(s.matchAll(/^def ([A-Za-z_]\w*)\(/gm),m=>m[1]);
  const I=input.inverse,P=Object.fromEntries(I.files.map(f=>[f.key,f]));
  const B=Object.fromEntries(I.files.map(f=>[f.key,f.before])),C=Object.fromEntries(I.files.map(f=>[f.key,f.after]));
  const selected=input.selected;
  test("Exactly fifteen frozen file pairs",I.files.length===15&&Object.keys(P).length===15);
  let stages=0,positions=0,changed=0;
  for(const f of I.files){
    exact("Baseline bytes "+f.key,f.before,f.before_git_blob);
    exact("Selected bytes "+f.key,f.after,selected[f.key]);
    test("Full forward and inverse "+f.key,runPair(f.before,f.after,f.stages));
    for(const s of f.stages){
      test("Complete stage positions "+f.key+"/"+s.label,s.positions.length===s.occurrences&&s.positions.every((p,i)=>Number.isSafeInteger(p)&&p>=0&&(i===0||p>s.positions[i-1])));
      stages++;positions+=s.positions.length;
    }
    changed+=+(f.before!==f.after);
  }
  test("91 stages /105 positions /12 changed files",stages===91&&positions===105&&changed===12);
  test("Three unchanged full files",["imported","stream","registry"].every(k=>B[k]===C[k]));
  const S=JSON.parse(C.carrier_spec),OS=JSON.parse(B.carrier_spec),M=JSON.parse(C.manifest),OM=JSON.parse(B.manifest);
  const ST=JSON.parse(C.stream_spec),OST=JSON.parse(B.stream_spec),T=pyConstants(C.targets),OT=pyConstants(B.targets);
  const module="P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenFiveRowCertificates";
  const oldSource="a1e3f417cfde612cce04f7634c3698af9a5e6f7c",newSource="0d5e9df118bdcb0bd0e3707c71fe2cb57244f50b";
  const arities=[12,23,22,26,0,30,12,21,23,26,0,28,12,19,12,27,28,28,12,12];
  for(const [k,v] of Object.entries(OT)){
    test("Target constant preservation "+k,eq(T[k],k==="APPLICATION_BLOBS"?{...v,[module]:newSource}:v));
  }
  test("Only reviewed current source differs",T.APPLICATION_BLOBS[module]===newSource&&OT.APPLICATION_BLOBS[module]===oldSource);
  test("Full thirteen module order",T.APPLICATION_MODULES.length===13&&eq(T.APPLICATION_MODULES,S.sources.map(x=>x.module)));
  test("Twenty full endpoints /373 binders",T.APPLICATION_AUDITS.length===20&&eq(Object.values(T.APPLICATION_EXPLICIT_ARGUMENT_COUNTS),arities)&&arities.reduce((a,b)=>a+b,0)===373);
  test("Historical source map untouched",eq(S.historical_sources,OS.sources)&&S.historical_sources.find(x=>x.module===module).git_blob===oldSource);
  test("Current source and import map complete",S.sources.every(x=>T.APPLICATION_BLOBS[x.module]===x.git_blob&&eq(T.APPLICATION_IMPORTS[x.module],x.imports)));
  test("Stream/source maps agree",eq(ST.sources,S.sources));
  const order=new Map(T.APPLICATION_MODULES.map((x,i)=>[x,i]));
  for(const m of T.APPLICATION_MODULES){
    const row=T.APPLICATION_IMPORTED_AUDIT_INPUTS.find(x=>x.module===m),body=input.audits[m];
    exact("Complete imported audit "+m,body,row.git_blob);
    test("Exact imported audit module "+m,new RegExp("^import "+m.replaceAll(".","\\.")+"$","m").test(body));
    test("Exact audit mapping "+m,eq(row.endpoints,T.APPLICATION_ENDPOINTS[m])&&eq(row.explicit_arguments,row.endpoints.map(e=>T.APPLICATION_EXPLICIT_ARGUMENT_COUNTS[e])));
    test("Fresh import order "+m,T.APPLICATION_IMPORTS[m].filter(x=>order.has(x)).every(x=>order.get(x)<order.get(m)));
    for(const ep of row.endpoints){
      const header=T.APPLICATION_PUBLIC_TYPES[ep],p=splitHeader(header);
      const example=header.replace(/^theorem [A-Za-z0-9_'.]+/,"example")+" := by";
      const compact=s=>s.replace(/\s+/g," ").trim();
      test("Complete declaration/proof boundary "+ep,count(compact(body),compact(example))===1);
      test("Exact full binders and result "+ep,p.args.length===T.APPLICATION_EXPLICIT_ARGUMENT_COUNTS[ep]&&p.result===T.APPLICATION_RESULT_TYPES[ep]);
      test("Optional check and exact imported axiom print "+ep,body.split("\n").filter(x=>x.trim()==="#check @"+ep).length<=1&&body.split("\n").filter(x=>x.trim()==="#print axioms "+ep).length===1);
      test("Selected endpoint call "+ep,new RegExp("\\bexact\\s+@?(?:"+ep.replaceAll(".","\\.")+"|"+p.name+")\\b").test(body));
    }
  }
  const K=JSON.parse(input.kernel_api);
  exact("Kernel mitigation API",input.kernel_api,"a16265f1b168298fbeccc5f2f9cf7506218c84e2");
  test("Uncompiled mitigation boundary",K.status==="UNCOMPILED_MITIGATION_NOT_NATIVE_ACCEPTANCE"&&K.source_git_blob===newSource&&K.historical_source_git_blob===oldSource);
  test("Closed full output remains twelve conjuncts",K.selected_endpoint.explicit_argument_count===0&&K.selected_endpoint.complete_result_conjuncts===12&&K.selected_endpoint.full_public_type===T.APPLICATION_PUBLIC_TYPES[K.selected_endpoint.name]);
  test("No fresh scalar/census/math change",K.modification.new_census===0&&K.modification.source_stages===2&&K.modification.tactic_occurrences===11826);
  test("Kernel source full audit unchanged",K.unchanged_imported_audit===T.APPLICATION_IMPORTED_AUDIT_INPUTS.find(x=>x.module===module).git_blob);
  test("Five retained modules and eight pending",S.retained_product_sets.length===5&&S.pending_modules.length===8&&eq(S.pending_modules,T.APPLICATION_MODULES.filter(m=>!S.retained_product_sets.some(x=>x.module===m))));
  test("Five complete sets exact and changed source excluded",eq(S.retained_product_sets,OS.retained_product_sets)&&!S.retained_product_sets.some(x=>x.module===module));
  const products=S.retained_product_sets.flatMap(x=>Object.keys(x.products));
  test("Thirty-five unique retained products",products.length===35&&new Set(products).size===35);
  for(const x of S.retained_product_sets){
    test("Retained module source "+x.module,x.source.computed_git_blob===T.APPLICATION_BLOBS[x.module]&&S.historical_sources.find(r=>r.module===x.module).git_blob===T.APPLICATION_BLOBS[x.module]);
    test("Complete seven-product set "+x.module,Object.keys(x.products).length===7&&Object.values(x.products).every(r=>Number.isSafeInteger(r.bytes)&&r.bytes>0&&/^[0-9a-f]{40}$/.test(r.computed_git_blob)&&/^[0-9a-f]{64}$/.test(r.sha256)));
  }
  const derived=JSON.parse(input.derived_products);
  exact("Recovered product metadata semantic record",input.derived_products,"39e6f8cf8f859ca45afd70e5eb4633dfac75f62e");
  test("Derived metadata is exact semantic input without invented acceptance",eq(S.data237_product_metadata_value,derived)&&derived.product_count===35&&derived.pending_keys_created===0&&derived.mathematical_acceptance_claim===false);
  for(const x of derived.selected_modules){
    const old=S.retained_product_sets.find(r=>r.module===x.module);
    test("Derived retained source and bytes "+x.module,!!old&&eq(x.source,old.source)&&eq(x.products,old.products)&&x.source_path===old.source_path);
  }
  for(const name of fnNames(B.core))test("Unchanged CORE function "+name,pyfn(B.core,name)===pyfn(C.core,name));
  test("Same fifteen CORE functions",fnNames(C.core).length===15);
  const changedAdmission=new Set(["require_current","require_route_overlay","validate_download","authenticate_original226","read_completed_intake"]);
  for(const name of fnNames(B.admission))if(!changedAdmission.has(name))test("Unchanged admission helper "+name,pyfn(B.admission,name)===pyfn(C.admission,name));
  test("Twenty-one admission helpers",fnNames(C.admission).length===21);
  for(const name of ["validate_original233_download","load_original233_core","validate_original233_before","authenticate_original237"])test("Required new helper "+name,fnNames(C.admission).includes(name));
  for(const [name,part] of Object.entries(I.components.admission))test("Full helper derivation "+name,runPair(pyfn(B.admission,name),part.text,part.stages));
  test("Retained token-boundary correction full pair",gitBlob(I.token_boundary_correction.before)===I.token_boundary_correction.before_pin&&runPair(I.token_boundary_correction.before,I.token_boundary_correction.after,I.token_boundary_correction.stages)&&I.token_boundary_correction.after===C.admission);
  const nested=pyfn(C.admission,"authenticate_nested_original226"),outer=pyfn(C.admission,"authenticate_original237"),reader=pyfn(C.admission,"read_completed_intake");
  test("Only complete237 validation grants installation token",count(C.admission,"= c._LIVE_CONTEXT_TOKEN")===1&&!nested.includes("_LIVE_CONTEXT_TOKEN")&&!reader.includes("_LIVE_CONTEXT_TOKEN"));
  test("Token follows full original233 and DATA checks",outer.indexOf('live["live_context_token"] = c._LIVE_CONTEXT_TOKEN')>outer.indexOf("archived = validate_original233_before(")&&outer.indexOf('live["live_context_token"] = c._LIVE_CONTEXT_TOKEN')>outer.indexOf('progress == SPEC["original233_stream_progress"]'));
  test("One live authentication then restore266 then35",count(C.resume,"a.authenticate_original237(")===1&&pyfn(C.resume,"prepare_restore_admit").indexOf("c.main(live)")<pyfn(C.resume,"prepare_restore_admit").indexOf("c.install_exact(root, name, raw)"));
  test("Read-only postvalidation lacks token and installation",!reader.includes("install_exact")&&!reader.includes("live_context_token")&&!reader.includes("authenticate_original237("));
  test("CORE installation requires same in-memory token",pyfn(C.core,"main").includes('verified_context.get("live_context_token") is _LIVE_CONTEXT_TOKEN'));
  test("Historical source and current delta separate",pyfn(C.admission,"require_route_overlay").includes('expected == SPEC220["source_blobs"]')&&pyfn(C.admission,"require_route_overlay").includes('delta["module"] not in SELECTED'));
  test("Original233 definitions load archived-only and never main",pyfn(C.admission,"load_original233_core").includes('c.safe_path(directory, SPEC["packet"] + "/restore_inputs.py")')&&pyfn(C.admission,"load_original233_core").includes('h.__name__ != "__main__"'));
  test("Original233 source-byte comparison uses historical map",pyfn(C.admission,"validate_original233_before").includes('c.git_blob(raw) == SPEC220["source_blobs"][m]'));
  const changedSpec=new Set(["schema","current_core_git_blob","current_targets_git_blob","stream_spec_unbound_git_blob","sources"]);
  for(const key of Object.keys(OS))if(!changedSpec.has(key))test("Unchanged historical specification "+key,eq(S[key],OS[key]));
  test("Current helper pins exactly selected",S.current_core_git_blob===selected.core&&S.current_targets_git_blob===selected.targets&&S.stream_source_git_blob===selected.stream&&S.stream_spec_unbound_git_blob===selected.stream_spec);
  test("Actual237 run source and artifact",S.original237.source_commit==="e8403346fad64923719fb5bbada01cb3fcceda06"&&S.original237.run_id===51934057440&&S.original237.job_id===160569420275&&S.original237.run_attempt===1&&S.original237.artifact.id===17906942833&&S.original237.artifact.bytes===1642941145&&S.original237.artifact.sha256==="19359a9baee5967aed12048ed9808a947e21310eb038a7279fc0ffbc6ec7ed32");
  test("Actual237 complete binding and count",S.expected237_payloads===20810&&S.binding237.bytes===8783257&&S.binding237.computed_git_blob==="64141d3b65b30e92db82f3f0f3c82d345f688d57"&&S.binding237.sha256==="a2c7d3fdee8b413dbabcacbf028743d31ce102d02e5d9651588f6222866dedbb");
  test("Actual233 prior source and run",S.original233.source_commit==="3b6508a2213406f5669c73d72f2217643e8fc541"&&S.original233.run_id===51928242777&&S.original233.job_id===160551109099&&S.original233.run_attempt===1);
  test("Actual233 binding and full missing set",S.expected233_payloads===19995&&S.binding233.computed_git_blob==="ca2d31a5fe5f3e3e25fdaea12f11c028bbec9a77"&&S.exact233_missing.length===61);
  test("Historical original233 full source map",Object.keys(S.fixed233).length===16&&S.fixed233[S.packet+"/candidate-inputs.json"]==="2a89819529fb138b0fd3d0e31e671822741d8962"&&S.fixed233[S.packet+"/streamed-build-spec.json"]==="48f96a4e66568afd7e1aa699e0b64f5e9fe437bc");
  for(const f of I.files){
    const path=f.key==="registry"?f.before_filename:S.packet+"/"+f.before_filename;
    const boundPin=f.key==="manifest"?"2a89819529fb138b0fd3d0e31e671822741d8962":f.key==="stream_spec"?"48f96a4e66568afd7e1aa699e0b64f5e9fe437bc":f.before_git_blob;
    test("All original233 fixed source pins "+f.key,S.fixed233[path]===boundPin);
  }
  exact("Known bound original233 manifest",input.original233_manifest,"2a89819529fb138b0fd3d0e31e671822741d8962");
  exact("Known bound original233 stream spec",input.original233_stream_spec,"48f96a4e66568afd7e1aa699e0b64f5e9fe437bc");
  test("Original233 complete bound manifest projection",eq(JSON.parse(input.original233_manifest),{...OM,base_commit:S.original233.base_commit}));
  test("Original233 complete bound stream projection",eq(JSON.parse(input.original233_stream_spec),{...OST,base_commit:S.original233.base_commit}));
  test("Only whole237 then nested233/226",S.nested233_prefix==="original/original233/"&&S.nested226_prefix==="original/compiled226/"&&outer.includes('directory / SPEC["nested233_prefix"]')&&nested.includes('d233 / SPEC["nested226_prefix"]'));
  test("Original220/213/194 historical prefixes exact",S.nested220_prefix==="original/original220/"&&eq(S.nested213_prefix,OS.nested213_prefix)&&eq(S.nested194_prefix,OS.nested194_prefix));
  test("All eleven raw233 records pinned",Object.keys(S.raw233).length===11&&Object.values(S.raw233).every(r=>r.bytes>0&&/^[0-9a-f]{40}$/.test(r.computed_git_blob)&&/^[0-9a-f]{64}$/.test(r.sha256)));
  for(const [name,e] of Object.entries(input.original233_raw)){
    exact("Actual recovered raw record "+name,e.body,e.git_blob);
    test("Raw record width and selected pin "+name,S.raw233[e.member].computed_git_blob===e.git_blob&&S.raw233[e.member].bytes===utf8(e.body).length);
  }
  test("Actual interrupted progress remains exact",eq(S.original233_stream_progress,JSON.parse(input.original233_raw.stream_progress.body)));
  test("Actual35 copy progress remains exact",eq(S.original233_copy_progress,JSON.parse(input.original233_raw.copy_progress.body)));
  test("Observed stage boundary no inferred timeout or FIRST",S.original233_stream_progress.steps.length===2&&S.original233_stream_progress.steps[0].returncode===0&&S.original233_stream_progress.steps[1].returncode===1&&S.original233_stream_progress.steps[1].requested_module===module&&S.original233_stream_progress.status==="FAILED_OR_INTERRUPTED_NO_ACCEPTANCE");
  test("No invented original233 after301",outer.includes('"historical_original233_after301_claimed": False')&&reader.includes('prior["historical_original233_after301_claimed"] is False'));
  test("Original233 snapshot epoch explicitly historical",pyfn(C.admission,"validate_original233_before").includes('snapshot["current_source_commit"] == SPEC["original233"]["source_commit"]'));
  test("Current snapshot freshly measures actual301",pyfn(C.resume,"prepare_restore_admit").includes("snapshot = a.snapshot_current301(root, c, live, manifest, manifest_raw)")&&pyfn(C.admission,"snapshot_current301")===pyfn(B.admission,"snapshot_current301"));
  test("Original before and after fingerprint protection remains literal",pyfn(C.admission,"validate_current_preservation")===pyfn(B.admission,"validate_current_preservation"));
  test("Ledger before unchanged, after exactly thirteen actual keys",pyfn(C.admission,"validate_current_preservation").includes('ledger_raw == context["ledger_raw"]')&&pyfn(C.admission,"validate_current_preservation").includes("exactly thirteen actual FIRST keys"));
  test("Genuine live6535 ledger identity remains literal",eq(S.original_ledger,OS.original_ledger)&&S.original_ledger.bytes===6535&&S.original_ledger.computed_git_blob==="4e6549d572829c80184a6505df0ac37a6a87938a");
  test("Thirty-seven ordered manifest fields",Object.keys(M).length===37&&eq(Object.keys(M),Object.keys(OM)));
  const wantedM=JSON.parse(JSON.stringify(OM));
  wantedM.targets.find(x=>x.module===module).source_git_blob=newSource;
  wantedM.restorer_source_git_blob=selected.core;
  wantedM.authority_helper_blobs[S.packet+"/target_constants.py"]=selected.targets;
  test("Complete manifest only three identity changes",eq(M,wantedM));
  const wantedST=JSON.parse(JSON.stringify(OST));wantedST.sources.find(x=>x.module===module).git_blob=newSource;
  test("Complete stream spec only one source change",eq(ST,wantedST));
  test("Both current base fields remain NULL",M.base_commit===null&&ST.base_commit===null&&S.base_commit===null);
  test("Native/resources unchanged",eq(M.resource_limits,OM.resource_limits)&&eq(ST.resources,OST.resources)&&M.resource_limits.restore_wall_seconds===300&&M.resource_limits.native_wall_seconds===1800&&M.resource_limits.imported_audit_wall_seconds===900&&M.resource_limits.audit_file_wall_seconds===60&&ST.resources.internal_work_seconds===1790&&ST.resources.virtual_memory_kib===8388608);
  test("Exact reviewed group-cleanup streamer unchanged",C.stream===B.stream);
  test("Single physical downloader237 command",count(C.workflow,"fetch_original237.py\n")===1&&!C.workflow.includes("python3 -B "+S.packet+"/fetch_original226.py")&&!C.workflow.includes("python3 -B "+S.packet+"/fetch_original233.py"));
  test("One prepare restore admit workflow command",count(C.workflow,"resume_compiled220.py prepare_restore_admit")===1);
  test("Full after/imported/acceptance sequence retained",C.workflow.includes("run_imported_audits.py\n")&&C.workflow.includes("resume_compiled220.py after")&&C.workflow.includes("/check.py 2>&1"));
  const sparse=s=>s.split("          sparse-checkout: |\n")[1].split("      - name:")[0].split("\n").map(x=>x.trim()).filter(Boolean);
  test("Exact same22 sparse worktree patterns",eq(sparse(B.workflow),sparse(C.workflow))&&sparse(C.workflow).length===22);
  test("Same60min job/serial toolchain resources",C.workflow.includes("timeout-minutes: 60")&&C.workflow.includes('LEAN_NUM_THREADS: "1"')&&C.workflow.includes('KERNEL_REPLAY_JOBS: "1"')&&C.workflow.includes("timeout 1800 python3 -B")&&C.workflow.includes("timeout 900 python3 -B"));
  test("Collector original237 complete physical view",C.collector.includes('"original/compiled237/"')&&C.collector.includes("original/compiled237/original/original233/original/compiled226/original/original220/"));
  test("Collector actual237 whole identity",C.collector.includes("20810")&&C.collector.includes(S.binding237.computed_git_blob)&&C.collector.includes(S.original237.artifact.sha256));
  test("Current native failure records retained",C.collector.includes('"-compiled-prefix-failure.json"')&&C.collector.includes('"compiled-prefix-progress.json"'));
  test("Fourteen expected current raw records",C.collector.includes("if len(current_raw_files) == 14")&&C.collector.includes("range(10)")&&C.collector.includes('"streamed-build/streamed-build-progress.json"'));
  test("Literal raw-byte base64 transport",C.collector.includes("encoded = base64.b64encode(chunk)")&&C.collector.includes("current_raw = current_path.read_bytes()")&&C.collector.includes('"json_reserialization": False'));
  test("Bounded export partial visibility is explicit",C.collector.includes("PARTIAL_CURRENT_RAW_VISIBILITY_FILES_RETAINED")&&C.collector.includes('"complete_artifact_files_authoritative": True')&&C.collector.includes('"unavailable": current_raw_unavailable'));
  test("Full imported357 fingerprint guards unchanged",C.imported===B.imported&&C.imported.includes("all357_product_fingerprints_before")&&C.imported.includes("all357_product_fingerprints_after"));
  test("Expected live admission helper pins all consistent",C.resume.includes(selected.core)&&C.resume.includes(selected.admission)&&C.resume.includes(selected.fetch)&&C.resume.includes(selected.carrier_spec)&&C.resume.includes(selected.stream));
  for(const key of ["core","targets","preflight","checker","collector","admission","resume","fetch","stream","imported"]){
    test("Workflow selected helper pin "+key,C.workflow.includes(selected[key]));
  }
  test("Current filenames match single selected237 carrier",C.resume.includes('"fetch_original237.py"')&&C.resume.includes('"original237-carrier-spec.json"')&&!C.resume.includes('load_exact(packet, "fetch_original226.py"'));
  test("Seventeen expected activation paths",input.activation_paths.length===17&&new Set(input.activation_paths).size===17&&input.activation_paths.filter(x=>x.startsWith("lean/P196/")).length===13);
  return {schema:"p196-original237-thirteen-source-author-checks-v1",status:"ALL_SOURCE_CHECKS_PASSED",checks:results.length,
    inverse_counts:{files:15,changed,stages,positions},scope:{source_modules:13,first_replays:13,full_endpoints:20,explicit_arguments:373,
      reused_modules:5,reused_products:35,pending_builds:8,before_products:301,final_products:357},
    qualifications:["Source-only review; no Python/Lean/provider/archive execution.",
      "Three raw DATA237 result records and three large original233 receipts remain exact guarded runtime inputs.",
      "0d5 kernel-mode source is uncompiled; mitigation efficacy is unverified.",
      "Exact full original233 stage log reports stack overflow with no narrower source location."],
    base_commit:null,results};
}
