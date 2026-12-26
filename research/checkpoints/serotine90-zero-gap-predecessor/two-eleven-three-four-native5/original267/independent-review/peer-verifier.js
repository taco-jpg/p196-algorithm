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



function sha256Text(text) {
 const bytes=utf8(text), K=[
  0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
  0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
  0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
  0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
  0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
  0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
  0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
  0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2
 ], state=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];
 const pad=new Uint8Array(Math.ceil((bytes.length+9)/64)*64);
 pad.set(bytes); pad[bytes.length]=0x80;
 const hi=Math.floor(bytes.length/0x20000000),lo=(bytes.length*8)>>>0;
 for(let i=0;i<4;i++){pad[pad.length-8+i]=(hi>>>(24-8*i))&255;pad[pad.length-4+i]=(lo>>>(24-8*i))&255;}
 const w=new Uint32Array(64),ror=(x,n)=>(x>>>n)|(x<<(32-n));
 for(let base=0;base<pad.length;base+=64) {
  for(let i=0;i<16;i++)w[i]=((pad[base+4*i]<<24)|(pad[base+4*i+1]<<16)|(pad[base+4*i+2]<<8)|pad[base+4*i+3])>>>0;
  for(let i=16;i<64;i++){const a=w[i-15],b=w[i-2];w[i]=(w[i-16]+(ror(a,7)^ror(a,18)^(a>>>3))+w[i-7]+(ror(b,17)^ror(b,19)^(b>>>10)))>>>0;}
  let [a,b,c,d,e,f,g,h]=state;
  for(let i=0;i<64;i++) {
   const t1=(h+(ror(e,6)^ror(e,11)^ror(e,25))+((e&f)^(~e&g))+K[i]+w[i])>>>0;
   const t2=((ror(a,2)^ror(a,13)^ror(a,22))+((a&b)^(a&c)^(b&c)))>>>0;
   h=g;g=f;f=e;e=(d+t1)>>>0;d=c;c=b;b=a;a=(t1+t2)>>>0;
  }
  [a,b,c,d,e,f,g,h].forEach((x,i)=>state[i]=(state[i]+x)>>>0);
 }
 return state.map(x=>x.toString(16).padStart(8,"0")).join("");
}



function reviewOriginal267Evidence(input) {
  const checks=[], fail=[];
  const stable=x=>JSON.stringify(x&&typeof x==="object"?Array.isArray(x)?x.map(y=>JSON.parse(stable(y))):Object.fromEntries(Object.keys(x).sort().map(k=>[k,JSON.parse(stable(x[k]))])):x);
  const eq=(a,b)=>stable(a)===stable(b);
  const ck=(name,ok,detail=null)=>{const row={name,pass:!!ok};if(detail!==null)row.evidence=detail;checks.push(row);if(!ok)fail.push(name);};
  const need=(name,ok,detail=null)=>{ck(name,ok,detail);if(!ok)throw Error("Required evidence failed: "+name);};
  const validRecord=r=>r&&Number.isSafeInteger(r.bytes)&&r.bytes>0&&/^[0-9a-f]{40}$/.test(r.computed_git_blob)&&/^[0-9a-f]{64}$/.test(r.sha256);
  const evidencePins={
    whole_log:"6bd2240bbad7cc5b8c2d248cfed1bda1b2ab61ba",
    provider:"7615bdf66802721c9f40bcf59aa19048ef7bbafd",
    bound_manifest:"27bdcb15fac69d437472f5e2bd9a62c706112aa2",
    reservation:"d325c538ee3f50d7653dc1b38cfcffec106ee006",
    compact_acceptance:"97c024fde8f4a02fcc0eb6d050aac80ceb124109",
    collector:"c1e97da667fca909494c6b4f652b54e5f94575fd"
  };
  for(const [name,pin] of Object.entries(evidencePins)){
    const r=input.evidence[name];
    need("saved raw identity: "+name,r&&r.git_blob===pin&&gitBlob(r.body)===pin&&utf8(r.body).length===r.bytes&&sha256Text(r.body)===r.sha256);
  }
  const protocolPins={entry:"e22773103521a56673ade25826dc0a6536b484f7",source_review:"b5cb60c87e1dfb44c66574ba4c39c2e394a7d680",detailed_source_review:"2fff6a0e139b19b4c2ed7b55cab188e8133000c7"};
  for(const [name,pin] of Object.entries(protocolPins)){
    const r=input.protocol[name];
    need("fixed source protocol identity: "+name,r&&r.git_blob===pin&&gitBlob(r.body)===pin&&utf8(r.body).length===r.bytes&&sha256Text(r.body)===r.sha256);
  }
  const E=JSON.parse(input.protocol.entry.body), review=JSON.parse(input.protocol.source_review.body);
  const P=JSON.parse(input.evidence.provider.body), R=JSON.parse(input.evidence.reservation.body), M=JSON.parse(input.evidence.bound_manifest.body);
  const savedCompact=JSON.parse(input.evidence.compact_acceptance.body),savedCollector=JSON.parse(input.evidence.collector.body);
  const C={source:"33095983e81afc144fb31f8e02edbfb55d9c4154",base:"0ae5394ebd99878477ce01c37553e74c34880e78",tree:"69f0675e73ff23be61718168df6ae96f53a579a3",run:51973228699,job:160692674355,attempt:1,artifact:17922041228,artifact_bytes:2319119255,artifact_sha256:"b223f26d4f8bd881f06de58dc951aa29db336739b45a9849c6cc6505467fb9ad"};
  const runtime="serotine90-two-eleven-three-four-native5",packet="research/checkpoints/serotine90-zero-gap-predecessor/two-eleven-three-four-native5";
  const modules=E.targets.map(x=>x.module),endpoints=E.imported_audits.flatMap(x=>x.endpoints),arities=E.imported_audits.flatMap(x=>x.explicit_arguments);
  const arityMap=Object.fromEntries(endpoints.map((e,i)=>[e,arities[i]]));
  need("source entry remains unbound historical preparation",Object.values(E.future_original_evidence).every(x=>x===null));
  ck("complete prior source peer scope",review.independent.passed===278&&review.independent.failed===0&&review.author_reproduction.passed===527&&review.file_count===39);
  ck("five complete fixed endpoints and 59 arguments",modules.length===5&&new Set(modules).size===5&&endpoints.length===5&&new Set(endpoints).size===5&&eq(arities,[13,9,10,17,10])&&arities.reduce((a,b)=>a+b,0)===59);
  ck("saved provider context",P.source_commit===C.source&&P.base===C.base&&P.tree===C.tree&&P.saved_original_log===evidencePins.whole_log);
  ck("root saved original once without acquiring current artifact",P.original_log_requests===1&&P.original_artifact_requests_by_root===0&&P.whole_archive_independently_acquired_by_root===false);
  const run=P.run;
  ck("exact original run identity",run.id===C.run&&run.run_attempt===1&&run.head_sha===C.source&&run.event==="push");
  ck("terminal run success",run.status==="completed"&&run.conclusion==="success");
  ck("exact workflow path",run.path===".github/workflows/"+runtime+".yml");
  ck("provider commit and tree",run.head_commit.id===C.source&&run.head_commit.tree_id===C.tree);
  need("single original job",P.jobs.total_count===1&&P.jobs.jobs.length===1);
  const job=P.jobs.jobs[0];
  ck("exact original job identity",job.id===C.job&&job.run_id===C.run&&job.run_attempt===1&&job.head_sha===C.source);
  ck("terminal job success",job.status==="completed"&&job.conclusion==="success");
  const expectedStepNames=[
   "Set up job","Run actions/checkout@v4",
   "Check every pinned native5 source before any parent intake",
   "Require the exact eight-path activation and five full public statements",
   "Install the pinned Lean toolchain manager",
   "Record the exact compiler version and both raw streams before any parent intake",
   "Acquire original263 once and authenticate its exact retained257 and all local input views",
   "Authenticate complete263 custody and retained257 and Clock acceptance before restoring28 products",
   "Run unchanged canonical verification for five builds and five FIRST replays",
   "Check all five full imported statements without writing product objects",
   "Freshly reauthenticate original inputs and preserve28 old and63 final products",
   "Retain the complete original263 ZIP and all raw compiler and current evidence",
   "Upload complete original custody and native5 evidence"
  ];
  for(let n=1;n<=13;n++){
    const s=job.steps.find(x=>x.number===n);
    ck("actual step "+n+" completed",s&&s.name===expectedStepNames[n-1]&&s.status==="completed"&&s.conclusion==="success",{name:s&&s.name,start:s&&s.started_at,end:s&&s.completed_at});
  }
  ck("post and completion steps passed",job.steps.length===15&&job.steps.filter(x=>x.number>13).every(x=>x.status==="completed"&&x.conclusion==="success"));
  need("single current artifact",P.artifacts.total_count===1&&P.artifacts.artifacts.length===1);
  const artifact=P.artifacts.artifacts[0];
  ck("current artifact identity",artifact.id===C.artifact&&artifact.size_in_bytes===C.artifact_bytes&&artifact.digest==="sha256:"+C.artifact_sha256);
  ck("artifact bound to actual original run",artifact.workflow_run.id===C.run&&artifact.workflow_run.head_sha===C.source&&artifact.name===runtime+"-evidence-"+C.run+"-1"&&artifact.expired===false);
  ck("reservation binds exact source parent tree",R.source_commit===C.source&&R.base===C.base&&R.tree===C.tree&&R.prior_runs===0);
  ck("reservation fixes selected author peer and entry",R.author_index==="cadc1a251dff68b9b588f2b891a36a303120de98"&&R.independent_index===protocolPins.source_review&&R.retry_acceptance_entry===protocolPins.entry);
  ck("reservation remains a pre-activation record",R.native_acceptance===false&&R.future_run===null&&R.future_job===null);
  ck("manifest binding identity",R.manifest_template===E.exact_manifest_template&&R.bound_manifest===evidencePins.bound_manifest&&M.base_commit===C.base);
  const template=input.runtime_files["candidate-inputs.json"];
  need("exact one-span base binding",input.evidence.bound_manifest.body===template.replace('"base_commit": null','"base_commit": "'+C.base+'"')&&[...template.matchAll(/^  "base_commit": null,$/gm)].length===1);
  const M0=JSON.parse(template);
  ck("59-field projection changes only immediate base",Object.keys(M).length===59&&eq({...M,base_commit:null},M0)&&M.current_runtime_authority.ready===false&&M.current_runtime_authority.keys===null);
  const expectedActivation=E.expected_activation.map(x=>({path:x.path,mode:"100644",type:"blob",sha:x.git_blob||evidencePins.bound_manifest}));
  ck("exact eight activation paths",R.activation.length===8&&eq(R.activation,expectedActivation));
  const treeMap=new Map(R.tree_checks.map(x=>[x.path,x]));
  ck("250 unique saved tree comparisons",R.tree_checks.length===250&&treeMap.size===250&&R.tree_checks.every(x=>x.pass===true&&eq(x.actual,x.expected)));
  need("39 selected files present in fixture",Object.keys(input.runtime_files).length===39);
  for(const f of review.files){
    const body=input.runtime_files[f.name],t=treeMap.get(f.path);
    ck("exact frozen file and saved source-tree pin: "+f.name,typeof body==="string"&&gitBlob(body)===f.git_blob&&utf8(body).length===f.bytes&&sha256Text(body)===f.sha256&&t&&t.actual===(f.name==="candidate-inputs.json"?evidencePins.bound_manifest:f.git_blob));
  }
  const raw=input.evidence.whole_log.body,lines=raw.split(/\r?\n/);
  const strip=line=>line.replace(/^\d{4}-\d\d-\d\dT\d\d:\d\d:\d\d\.\d+Z /,"").replace(/\x1b\[[0-9;]*m/g,"");
  const clean=lines.map(strip),cleanText=clean.join("\n");
  ck("whole log checks out actual source",cleanText.includes("[command]/usr/bin/git log -1 --format=%H\n"+C.source));
  const pinsMatch=/^pins = (\{[\s\S]*?^\})/m.exec(cleanText);
  need("actual source-gate pin map is present",!!pinsMatch);
  const observedPins=JSON.parse(pinsMatch[1]);
  ck("actual 27 pinned runtime inputs",Object.keys(observedPins).length===27);
  ck("actual complete helper map equals bound manifest",eq(observedPins,{"restore_inputs.py":M.restorer_source_git_blob,...M.helper_blobs}));
  ck("actual preflight emitted exact scope",cleanText.includes("Exact native5 activation:8 paths;5 new roots/FIRSTs;5 full statements/59 arguments;4 retained modules/28 products;final63."));
  ck("actual unchanged native resource command",cleanText.includes("ulimit -v 8388608")&&cleanText.includes("ulimit -t 1800")&&cleanText.includes('timeout 1800 python3 -B tools/verify.py --changed "$BASE_COMMIT"')&&cleanText.includes("  LEAN_NUM_THREADS: 1")&&cleanText.includes("  KERNEL_REPLAY_JOBS: 1")&&cleanText.includes("  KERNEL_REPLAY_BATCH_SIZE: 1"));
  const records=[];
  for(let i=0;i<lines.length;i++){
    const m=lines[i].match(/^(\d{4}-\d\d-\d\dT\d\d:\d\d:\d\d\.\d+Z) (\{.*\})$/);
    if(m){let value;try{value=JSON.parse(m[2]);}catch{continue;}records.push({line:i+1,time:m[1],raw:m[2],value});}
  }
  need("eleven complete emitted JSON objects",records.length===11);
  const compiler=records[0],download=records[1],restore=records[2];
  const auditRows=records.slice(3,8),auditSummary=records[8],acceptance=records[9],collector=records[10];
  const A=acceptance.value,K=collector.value;
  need("saved compact is the exact emitted JSON byte sequence",input.evidence.compact_acceptance.body===acceptance.raw+"\n");
  need("saved collector is the exact emitted JSON byte sequence",input.evidence.collector.body===collector.raw+"\n");
  ck("monotonic observed record order",records.every((r,i)=>i===0||r.line>records[i-1].line&&r.time>records[i-1].time));
  const epoch=s=>Date.parse(s.replace(/\.(\d{3})\d*Z/,".$1Z"));
  const inStep=(rec,n)=>{const s=job.steps.find(x=>x.number===n);return epoch(rec.time)>=epoch(s.started_at)&&epoch(rec.time)<epoch(s.completed_at)+1000;};
  ck("compiler observation inside actual pre-intake step",inStep(compiler,6));
  ck("single-intake observation inside actual download step",inStep(download,7));
  ck("restoration observation inside actual installation step",inStep(restore,8));
  ck("five complete imported rows and summary in actual audit step",auditRows.every(x=>inStep(x,10))&&inStep(auditSummary,10));
  ck("acceptance inside actual final-check step",inStep(acceptance,11));
  ck("custody summary inside actual collection step",inStep(collector,12));

  ck("strict before-acquisition compiler observation",compiler.value.schema==="COMPACT_NATIVE5_COMPILER_OBSERVATION_V1"&&compiler.value.status==="EXACT_COMPILER_VERSION_PASSED"&&compiler.value.source_commit===C.source&&compiler.value.compiler_version==="Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)"&&compiler.value.acceptance_claimed===false&&validRecord(compiler.value.observation));
  ck("exact original263 input archive observed",download.value.status==="COMPLETE263_AND_RETAINED257_255_251_239_RAW_VIEWS_AUTHENTICATED"&&download.value.archive.bytes===E.original263_input.bytes&&download.value.archive.sha256===E.original263_input.sha256&&validRecord(download.value.archive));
  ck("single acquisition and zero older provider requests",download.value.current_parent_acquisitions===1&&download.value.old_provider_acquisitions===0&&download.value.acceptance_claimed===false);
  ck("actual download and raw-selection receipt identities",validRecord(download.value.receipt)&&validRecord(download.value.selection));
  ck("exact restored28 scope before fresh work",restore.value.status==="EXACT_ACCEPTED_FOUR_MODULES_28_PRODUCTS_READY"&&restore.value.retained_modules===4&&restore.value.retained_products===28&&restore.value.genuine_ledger_bytes===10474&&restore.value.foundation_ledger_key_present===false);
  ck("fresh scope was pending before native",restore.value.fresh_builds_pending===5&&restore.value.first_replays_pending===5&&restore.value.full_endpoints_pending===5&&restore.value.explicit_arguments===59);
  const retainedNative2=Object.fromEntries(Object.entries(E.ledger.retained_keys).filter(([m])=>/TenThirteenFourteenEighteenFourIncomingExclusion$/.test(m)));
  ck("both actual native2 keys retained in restoration",eq(restore.value.retained_native2_keys,retainedNative2)&&Object.keys(retainedNative2).length===2);
  const canonical=clean.slice(restore.line,auditRows[0].line-1).join("\n");
  ck("canonical changed-mode exact five scope",canonical.includes("[changed] against "+C.base+": 5 new/changed Lean file(s), 0 removed module(s); building 5 module(s); auditing 1 project(s)"));
  ck("actual rules and serial build passed",/\[rules\] \d+ Lean files, \d+ projects, OK/.test(canonical)&&canonical.includes("[build] up to 1 Lean file(s) at a time")&&canonical.includes("Build completed successfully.")&&canonical.includes("[build] OK"));
  const buildMatches=[...canonical.matchAll(/(?:^|\n)[^\n]*\bBuilt (P196\.[A-Za-z0-9_.]+)(?=\n|$)/g)].map(x=>x[1]);
  ck("five observed complete build labels match selected modules",buildMatches.length===5&&eq([...buildMatches].sort(),[...modules].sort()),buildMatches);
  const acceptedModules=Object.keys(E.ledger.retained_keys);
  ck("no observed old build or building label",canonical.split("\n").filter(x=>/\bBuilt |\bBuilding /.test(x)).every(x=>acceptedModules.every(m=>!x.includes(m))));
  ck("SAME-object FIRST scope starts at zero unchanged",canonical.includes("[kernel replay] 5 module(s); 0 unchanged since lean4checker last accepted them; 5 to re-check"));
  ck("five serial singleton replay chunks completed",canonical.includes("[kernel replay] 5 chunk(s) of up to 1 modules, 1 at a time")&&canonical.includes("[kernel replay] 5/5 re-checked")&&/\[kernel replay\] 5 module\(s\) re-checked by lean4checker/.test(canonical));
  ck("five source endpoints and canonical completion",canonical.includes("[axioms] 5 endpoints checked")&&canonical.includes("ALL CHECKS PASSED (changed files only, against "+C.base+")"));
  ck("canonical failure markers absent",!/\[build\] FAILED|error:|Process completed with exit code [1-9]|panic:|sorryAx/.test(canonical));
  const regexEscape=x=>x.replace(/[\\^$.*+?()[\]{}|]/g,"\\$&");
  const axiomSet=["propext","Classical.choice","Quot.sound"].sort();
  for(let i=0;i<5;i++){
    const expected=E.imported_audits[i],row=auditRows[i].value,ep=expected.endpoints[0];
    const sourceBody=input.runtime_files["sources/"+E.targets[i].module.split(".").pop()+".lean.txt"],auditBody=input.runtime_files["audits/Audit"+i+".lean.txt"];
    ck("full public header remains literal: "+ep,sourceBody.includes(M.audit_public_types[ep]+" := by"));
    ck("full imported header remains literal: "+ep,auditBody.includes(expected.full_example_headers[0]+" := by"));
    ck("actual imported module and complete statement: "+ep,row.module===expected.module&&eq(row.endpoints,expected.endpoints)&&eq(row.explicit_arguments,expected.explicit_arguments));
    ck("actual imported source bytes and pin: "+ep,row.source_git_blob===expected.git_blob&&eq(row.source,{bytes:utf8(auditBody).length,computed_git_blob:gitBlob(auditBody),sha256:sha256Text(auditBody)}));
    ck("actual imported command: "+ep,eq(row.command,["lake","env","lean","/home/runner/work/_temp/"+runtime+"-full-imported-audits/Audit"+i+".lean"]));
    ck("actual imported success within per-file limit: "+ep,row.returncode===0&&row.timeout===false&&typeof row.elapsed_seconds==="number"&&row.elapsed_seconds>=0&&row.elapsed_seconds<=60&&validRecord(row.log));
    const q=row.cleanup;
    ck("actual imported owned process fully cleaned: "+ep,q.parent_reaped===true&&q.group_absent===true&&q.output_pipe_complete===true&&Number.isSafeInteger(q.pid)&&q.pid>0&&q.pgid===q.pid&&!q.unexpected_residual_group);
    const ax=[...canonical.matchAll(new RegExp("'"+regexEscape(ep)+"' depends on axioms: \\[([^\\]]*)\\]","g"))];
    const observed=ax.length===1?ax[0][1].split(",").map(x=>x.trim()).filter(Boolean):[];
    ck("literal source axiom print: "+ep,ax.length===1&&eq([...observed].sort(),axiomSet));
    ck("same axiom set in final compact: "+ep,eq([...(A.observed_axioms[ep]||[])].sort(),axiomSet)&&eq([...observed].sort(),[...(A.observed_axioms[ep]||[])].sort()));
    ck("actual key is complete and module-specific: "+ep,/^[0-9a-f]{64}$/.test(A.accepted_module_keys[expected.module]||""));
  }
  ck("complete imported summary",eq(auditSummary.value,{examples:5,explicit_arguments:[13,9,10,17,10],files:5,protected_products:63,status:"ALL_FIVE_FULL_IMPORTED_EXAMPLES_PASSED"}));
  ck("actual compact acceptance status and source context",A.schema==="COMPACT_NATIVE5_ACCEPTANCE_V1"&&A.status==="FIVE_FIRST_AND_FIVE_FULL_STATEMENTS_ACCEPTED"&&A.source_commit===C.source&&A.base_commit===C.base);
  ck("actual acceptance target order",eq(A.target_modules,modules)&&eq(A.endpoints,endpoints));
  ck("actual complete five argument map",eq(A.full_arguments,arityMap)&&Object.values(A.full_arguments).reduce((a,b)=>a+b,0)===59);
  ck("exact five current module keys only",eq(Object.keys(A.accepted_module_keys).sort(),[...modules].sort())&&new Set(Object.values(A.accepted_module_keys)).size===5);
  ck("exact five current axiom entries only",eq(Object.keys(A.observed_axioms).sort(),[...endpoints].sort()));
  ck("same one acquired parent archive at final check",eq(A.archive,download.value.archive)&&A.current_parent_acquisitions===1&&A.old_original_provider_acquisitions===0);
  ck("genuine current257 baseline identity unchanged",eq(A.genuine_original257_ledger,E.ledger.baseline));
  ck("only five actual FIRST keys added by source-bound checker",A.genuine_current257_ledger_plus_five_actual_first_keys===true&&A.synthetic_keys===0);
  ck("actual native2 keys preserved at final check",eq(A.retained_native2_keys,retainedNative2));
  ck("Foundation remains absent from ledger",A.foundation_key_present===false&&E.ledger.foundation_key_in_raw_ledger===false);
  ck("retained28 and imported-final63 preservation reported",A.retained28_unchanged===true&&A.final63_unchanged===true);
  ck("accepted old proof compilations and replays zero",A.old_compilations===0&&A.old_replays===0);
  const receiptKeys=["acceptance","intake","after","canonical_report","full_imported_audits","current_ledger","genuine_original257_ledger"];
  for(const k of receiptKeys)ck("complete actual raw identity pointer: "+k,validRecord(A[k]),A[k]);
  ck("current ledger observed11217 and distinct from baseline",A.current_ledger.bytes===11217&&A.current_ledger.computed_git_blob==="be5210a179040ecfaf90095d291ab8bba233b685"&&A.current_ledger.sha256==="f85e4ffc81d6fa16f15f68d79fb5e425eb7efb6dfc135ca26fbff776157357c0"&&A.current_ledger.computed_git_blob!==A.genuine_original257_ledger.computed_git_blob);
  ck("complete collector success without acceptance credit",K.acceptance_claimed===false&&K.original263_complete_zip_retained===true&&K.copied_files===531&&eq(K.missing,[])&&eq(K.custody_errors,[])&&eq(K.unverified_diagnostic_files,{}));
  ck("collector measured single request",K.current_parent_acquisition_count_known===true&&K.current_parent_acquisitions===1);
  ck("actual current binding identity pointer",validRecord(K.binding)&&K.binding.bytes===160417&&K.binding.computed_git_blob==="ce08ed0676191a9ded5baaf32201210c7e2598fa"&&K.binding.sha256==="78dd50fb74e7b9db078956d2e7c45301e1f76284f48e8b95809a16e34bba8170");
  ck("uploaded532 files equals531 bound payloads plusbinding",cleanText.includes("With the provided path, there will be 532 files uploaded")&&K.copied_files+1===532);
  ck("uploaded artifact digest joins provider",cleanText.includes("SHA256 digest of uploaded artifact zip is "+C.artifact_sha256));
  ck("uploaded artifact identity and size join provider",cleanText.includes("Final size is "+C.artifact_bytes+" bytes. Artifact ID is "+C.artifact));
  const core=input.runtime_files["restore_inputs.py"];
  const phaseStrings=['measured_compiler(root, "before-acquisition")','measured_compiler(root, "before-installation")','measured_compiler(root, "after-native")'];
  ck("three strict compiler phases remain in exact executed CORE",phaseStrings.every(s=>core.includes(s))&&core.includes('stdout=subprocess.PIPE, stderr=subprocess.PIPE')&&core.includes('timeout=30, check=False')&&core.includes('text == COMPILER_VERSION'));
  ck("final checker validates three raw compiler records",core.includes('for phase in ("before-acquisition", "before-installation", "after-native")')&&core.includes('"compiler_observations": compiler_captures')&&core.includes('stdout_raw.decode("utf-8", errors="strict").strip() == COMPILER_VERSION'));
  ck("final source requires exact parent-plus-five dictionary",core.includes('ledger == {**parent["ledger"], **keys}')&&core.includes('FOUNDATION not in parent["ledger"] and FOUNDATION not in ledger'));
  ck("final source preserves actual SAME-object key recomputation",core.includes('keys = {m: module_key(root, m) for m in APPLICATION_MODULES}')&&core.includes('replay["accepted_module_keys"] == keys'));
  ck("full raw product byte/stat comparison remains enforced",core.includes('old_after == intake["installed_dependency_fingerprints"] and len(old_after) == 28')&&core.includes('before == after == canonical["final_fingerprints"] and len(after) == 63'));
  ck("full imported raw log and source identities remain enforced",core.includes('row["source"] == record(source)')&&core.includes('row["log"] == record(log)')&&core.includes('receipt["ledger_before"] == receipt["ledger_after"] == record(canonical["ledger_raw"])'));
  ck("original263 validation precedes live old authority",core.includes('authority = a.authenticate_current_inputs(root, remaining)')&&input.runtime_files["original257_authority.py"].includes("def authenticate_current_inputs"));
  ck("raw compact-only qualification matches exact collector",!/\bbase64\b|\braw[_-]export\b|\bchunk[_-]export\b/.test(input.runtime_files["collect_evidence.py"])&&E.raw_evidence_boundary.current_collector_has_lossless_current_receipt_chunk_export===false);
  const boundary=input.observation_boundary;
  ck("no new reviewer original acquisition",boundary.root_saved_original_log_requests===1&&boundary.reviewer_original_log_requests===0&&boundary.reviewer_provider_requests===0&&boundary.reviewer_archive_acquisitions===0);
  ck("raw receipt and object limits remain explicit",boundary.current_full_receipt_raw_bodies_independently_supplied===false&&boundary.compiler_stream_raw_bodies_independently_supplied===false&&boundary.current_product_bytes_independently_supplied===false&&boundary.current_ledger_raw_body_independently_supplied===false);
  const receiptPointers=Object.fromEntries(receiptKeys.map(k=>[k,{...A[k],raw_body_independently_read:false}]));
  receiptPointers.artifact_binding={...K.binding,raw_body_independently_read:false};
  receiptPointers.before_acquisition_compiler_observation={...compiler.value.observation,raw_body_independently_read:false};
  return {
    schema:"p196-original267-independent-evidence-result-v1",
    status:fail.length?"FAIL":"PASS_SCOPED_ORIGINAL_NATIVE5_ACCEPTANCE",
    check_count:checks.length,failed:fail,checks,
    original:C,
    observed_scope:{fresh_builds:5,first_same_object_replays:5,full_source_endpoints:5,full_imported_examples:5,explicit_arguments:59,retained_modules:4,retained_products:28,final_products:63,old_compilations:0,old_kernel_replays:0,synthetic_keys:0},
    actual_current_keys:A.accepted_module_keys,
    actual_axioms:A.observed_axioms,
    target_source_pins:Object.fromEntries(E.targets.map(x=>[x.module,x.git_blob])),
    complete_public_types:M.audit_public_types,
    imported_audit_source_pins:Object.fromEntries(E.imported_audits.map(x=>[x.module,x.git_blob])),
    raw_artifact_only_pointers:receiptPointers,
    observed_parent_archive:A.archive,
    current_artifact:{id:C.artifact,bytes:C.artifact_bytes,sha256:C.artifact_sha256,acquired_by_reviewer:false},
    emitted_records:records.map(x=>({line:x.line,time:x.time,record_git_blob:gitBlob(x.raw+"\n"),value:x.value})),
    qualifications:[
      "Original saved whole log and provider/job/artifact observations were read; no original endpoint was called.",
      "The full raw current canonical/acceptance/intake/after/imported records, compiler streams, ledger and product bytes remain artifact-only. Their emitted byte identities are preserved, not reconstructed.",
      "Ledger/object/stat and all three compiler-phase conclusions are source-bound observations of the exact successfully executed checker. They are not a second independent read of artifact-only byte bodies.",
      "Lake's Replayed Clock line is cached build-output replay, distinct from lean4checker's five fresh module kernel replays. No accepted old Built/Building line appears; the exact successful checker also enforces zero old compilations.",
      "Acceptance covers only the five complete conditional statements with59 explicit arguments. It establishes no global P196 resolution, occurrence of a local control, or acceptance of later frontier results."
    ],
    operations:{provider_requests:0,original_log_requests:0,archive_acquisitions:0,python:0,lean:0,ref_changes:0}
  };
}
