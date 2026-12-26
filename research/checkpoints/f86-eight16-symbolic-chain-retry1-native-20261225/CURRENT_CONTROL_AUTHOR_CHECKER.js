
function utf8(s) {
 const out=[];
 for (const ch of s) {
  const c=ch.codePointAt(0);
  if(c<128)out.push(c);
  else if(c<2048)out.push(192|(c>>6),128|(c&63));
  else if(c<65536)out.push(224|(c>>12),128|((c>>6)&63),128|(c&63));
  else out.push(240|(c>>18),128|((c>>12)&63),128|((c>>6)&63),128|(c&63));
 }
 return out;
}
function padded(bytes) {
 const a=bytes.slice(),bits=bytes.length*8;
 a.push(128);while(a.length%64!==56)a.push(0);
 const hi=Math.floor(bits/4294967296),lo=bits>>>0;
 for(const x of [hi,lo])for(let sh=24;sh>=0;sh-=8)a.push((x>>>sh)&255);
 return a;
}
function sha256bytes(bytes) {
 const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
 const h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],a=padded(bytes),w=new Int32Array(64);
 const rr=(v,n)=>(v>>>n)|(v<<(32-n));
 for(let o=0;o<a.length;o+=64){
  for(let i=0;i<16;i++)w[i]=(a[o+i*4]<<24)|(a[o+i*4+1]<<16)|(a[o+i*4+2]<<8)|a[o+i*4+3];
  for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(rr(x,7)^rr(x,18)^(x>>>3))+w[i-7]+(rr(y,17)^rr(y,19)^(y>>>10)))|0;}
  let [A,B,C,D,E,F,G,H]=h;
  for(let i=0;i<64;i++){const t1=(H+(rr(E,6)^rr(E,11)^rr(E,25))+((E&F)^(~E&G))+K[i]+w[i])|0,t2=((rr(A,2)^rr(A,13)^rr(A,22))+((A&B)^(A&C)^(B&C)))|0;H=G;G=F;F=E;E=(D+t1)|0;D=C;C=B;B=A;A=(t1+t2)|0;}
  [A,B,C,D,E,F,G,H].forEach((v,i)=>h[i]=(h[i]+v)|0);
 }
 return h.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");
}
function sha1bytes(bytes){
 const a=padded(bytes),h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0],w=new Int32Array(80);
 const rl=(v,n)=>(v<<n)|(v>>>(32-n));
 for(let o=0;o<a.length;o+=64){
  for(let i=0;i<16;i++)w[i]=(a[o+i*4]<<24)|(a[o+i*4+1]<<16)|(a[o+i*4+2]<<8)|a[o+i*4+3];
  for(let i=16;i<80;i++)w[i]=rl(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);
  let[A,B,C,D,E]=h;
  for(let i=0;i<80;i++){let f,k;if(i<20){f=(B&C)|(~B&D);k=0x5a827999;}else if(i<40){f=B^C^D;k=0x6ed9eba1;}else if(i<60){f=(B&C)|(B&D)|(C&D);k=0x8f1bbcdc;}else{f=B^C^D;k=0xca62c1d6;}const t=(rl(A,5)+f+E+k+w[i])|0;E=D;D=C;C=rl(B,30);B=A;A=t;}
  [A,B,C,D,E].forEach((v,i)=>h[i]=(h[i]+v)|0);
 }
 return h.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");
}
function fingerprint(s){const b=utf8(s);return{bytes:b.length,sha256:sha256bytes(b),git_blob_sha1:sha1bytes(utf8("blob "+b.length+"\0").concat(b)),mode:"100644"};}

function verifyMemoryRetryPreparation(input) {
  const {work,baseline,repairFiles,sourceReview,pins,patches,workflowDelta}=input;
  const checks=[];
  const ck=(label,ok)=>{checks.push({label,passed:ok===true});if(ok!==true)throw Error(label);};
  const canonical=x=>x&&typeof x==="object"?(Array.isArray(x)?x.map(canonical):Object.fromEntries(Object.keys(x).sort().map(k=>[k,canonical(x[k])]))):x;
  const eq=(a,b)=>JSON.stringify(canonical(a))===JSON.stringify(canonical(b));
  const b=work.bodies,e=work.entries;
  const read=p=>{ck("current whole text "+p,typeof b[p]==="string"&&b[p].length>0);return b[p];};
  const parse=p=>JSON.parse(read(p));
  ck("all1464 actual baseline rows",work.baseline_rows.length===1464&&new Set(work.baseline_rows.map(r=>r.path)).size===1464);
  ck("exact actual baseline82232179 bytes",work.baseline_rows.reduce((n,r)=>n+r.bytes,0)===82232179);
  for(const r of work.baseline_rows) {
    const same=e[r.path]&&eq(e[r.path],r);
    const preserved=e["prior/retry0_actual/"+r.path];
    ck("whole actual original retained "+r.path,same||!!preserved&&eq({...preserved,path:r.path},r));
  }
  ck("current source scope43/3/3/9",eq(pins.new_scope,{accepted_inputs:43,new_modules:3,new_endpoints:3,native_stages:9}));
  ck("current inactive",pins.enabled===false&&pins.activation_blockers.length===2);
  ck("fixed resources",eq(pins.limits,{memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200,cpus:1,stack_bytes:67108864}));
  ck("same genuine fence1",pins.native_task_fence===1);
  ck("fresh branch and workflow",pins.proposed_branch===work.branch&&pins.proposed_workflow===work.workflow&&work.branch==="research/f86-eight16-symbolic-chain-retry1-native-20261225");
  ck("original43 provider manifest unchanged",e["accepted_imports.json"].sha256===work.baseline_pins.files["accepted_imports.json"]);
  ck("original helpers and runtime unchanged",["runtime_helpers.py","restore_imports.py","consumer_runtime_hydrate.py","runtime_manifest.json"].every(p=>e[p].sha256===work.baseline_pins.files[p]));
  ck("original source/object cache units unchanged",Object.keys(work.baseline_pins.files).filter(p=>/^(transport|object_cache)/.test(p)).every(p=>e[p].sha256===work.baseline_pins.files[p]));
  const code=read("run_gate.py");
  let inverse=code;
  for(const p of patches.slice().reverse()) {
    ck("unique reverse group "+p.label,inverse.split(p.after).length===2);
    inverse=inverse.replace(p.after,p.before);
  }
  ck("complete controller inverse",inverse===baseline["run_gate.py"]);
  ck("unchanged native execution suffix",code.split("def bind_restored(")[1]===baseline["run_gate.py"].split("def bind_restored(")[1]);
  ck("all11 current reversible groups",patches.length===11);
  ck("guard is declared and invoked exactly once",code.split("def validate_current_memory_repair(").length===2&&code.split("    validate_current_memory_repair(packet, pins, files, targets, endpoints)\n").length===2);
  ck("current repair checked before chain consumers",code.indexOf("    validate_current_memory_repair(packet, pins, files, targets, endpoints)\n")<code.indexOf('    chain_bindings = read_json(packet / "CHAIN_SOURCE_BINDINGS.json")'));
  const wf=read("WORKFLOW.yml");
  ck("exact seven route replacements",workflowDelta.occurrences===7&&baseline["WORKFLOW.yml"].split(workflowDelta.from).length-1===7);
  const projection=workflowDelta.projection_change;
  const routeOnly=baseline["WORKFLOW.yml"].replaceAll(workflowDelta.from,workflowDelta.to);
  ck("unique exact current projection identity change",routeOnly.split(projection.before).length===2&&wf.split(projection.after).length===2&&projection.occurrences===1);
  ck("workflow complete route/projection forward and inverse",routeOnly.replace(projection.before,projection.after)===wf&&wf.replace(projection.after,projection.before).replaceAll(workflowDelta.to,workflowDelta.from)===baseline["WORKFLOW.yml"]);
  ck("same source and audit consumer bytes",pins.targets.slice(1).every((t,i)=>eq(t,work.baseline_pins.targets[i+1])));
  const currentSource=read(pins.targets[0].source_file),original=read("repair_source/prior/OriginalFailedSource.lean.txt");
  ck("current41909 source",fingerprint(currentSource).bytes===41909&&fingerprint(currentSource).sha256==="32988c637715427f4678246664e9926d2f79e071182f40d17c7a0486efe6316c");
  ck("original40779 source",fingerprint(original).bytes===40779&&fingerprint(original).sha256==="7e958092e5a53bf91066f0d70b22ebb2bc071ce8d5d9254b4549da758147889f");
  const delta=parse("repair_source/SOURCE_DELTA.json");
  const names=[...currentSource.matchAll(/^#check ([A-Za-z0-9_]+)$/gm)].map(m=>m[1]);
  ck("all43 declaration-only diagnostics",names.length===43&&eq(names,delta.diagnostic_only_checks));
  let stripped=currentSource.replace(/^#check [A-Za-z0-9_]+\n\n/gm,"");
  ck("one current local range change",stripped.split(delta.range_context_change.after).length===2);
  stripped=stripped.replace(delta.range_context_change.after,delta.range_context_change.before);
  ck("one exact decidable leaf change",stripped.split(delta.proof_change.after).length===2);
  stripped=stripped.replace(delta.proof_change.after,delta.proof_change.before);
  ck("combined proof inverse to exact failed original",stripped===original);
  ck("all61 source packet bodies complete",repairFiles.length===61&&repairFiles.reduce((n,r)=>n+r.bytes,0)===1482357);
  for(const r of repairFiles) {
    const p="repair_source/"+r.path;
    ck("current repair body "+r.path,typeof b[p]==="string"&&eq(fingerprint(b[p]),{bytes:r.bytes,sha256:r.sha256,git_blob_sha1:r.git_blob_sha1,mode:r.mode})&&e[p].sha256===r.sha256);
  }
  const authority=parse("CURRENT_REPAIR_SOURCE_AUTHORITY.json");
  ck("exact current genuine source authority",eq(authority,pins.current_repair_source_authority));
  ck("genuine c186 review complete bytes",fingerprint(read(authority.review_file)).bytes===20089&&fingerprint(b[authority.review_file]).sha256==="1e8be21d943455702cd28afb8ecad4d2a91c190a7a38a8181bed6bcc488c4b42");
  ck("genuine current source review schema",sourceReview.schema===1&&sourceReview.status==="PASS_UNCOMPILED"&&sourceReview.candidate.commit===authority.candidate_commit&&sourceReview.candidate.commit==="ab721a7cc984336f20aeae8df1e19a50792a5a15");
  ck("source current17/14/five",sourceReview.original_binders===17&&sourceReview.original_premises===14&&sourceReview.conclusion_implications===5&&eq(sourceReview.exact_source_scope,{new_modules:1,endpoints:1}));
  const endpoint=JSON.parse(baseline["ENDPOINTS.json"]).endpoints[0];
  const marker="theorem "+pins.targets[0].endpoints[0].split(".").pop();
  const type=currentSource.split(marker)[1].split(" := by")[0],oldType=original.split(marker)[1].split(" := by")[0];
  ck("current complete public type equals original and endpoint",type===oldType&&type===endpoint.literal_type&&type===sourceReview.complete_source_type&&type.startsWith("\n"));
  const audit=read("repair_source/draft/FullTypeAudit.lean.txt");
  ck("audit source identity unchanged",fingerprint(audit).bytes===3341&&fingerprint(audit).sha256===pins.targets[0].audit_sha256&&e[pins.targets[0].audit_file].sha256===pins.targets[0].audit_sha256);
  const auditType=audit.split("\nexample")[1].split(" :=")[0];
  ck("complete literal audit exact",auditType===endpoint.audit_literal_type&&auditType===sourceReview.complete_literal_audit_type&&auditType.startsWith("\n"));
  ck("original proof reviews retained with actual original hashes",Object.entries(work.baseline_pins.source_authorities).every(([m,r])=>e[r.file].sha256===r.sha256)&&eq(pins.source_authorities,work.baseline_pins.source_authorities));
  const newClosure=parse("EXACT_SOURCE_CLOSURE.json");delete newClosure.current_first_source_repair;
  ck("entire43/3 graph and historical source qualifications unchanged",eq(newClosure,JSON.parse(baseline["EXACT_SOURCE_CLOSURE.json"])));
  const failure=parse("prior/retry0_failure/ACTUAL_FAILURE.json");
  ck("actual first native failed without accepted component",failure.original_run===51926026278&&failure.original_job===160544092268&&failure.new_objects===0&&failure.completed_new_targets===0&&failure.unstarted_modules.length===2);
  ck("no source hotspot or resource success invented",failure.failure_declaration_not_identified_by_original_log===true&&sourceReview.mathematical_review.some(r=>r.id==="memory_uncertainty"&&r.status==="UNMEASURED"));
  ck("new source target0 pins exact",pins.targets[0].source_bytes===41909&&pins.targets[0].source_sha256===fingerprint(currentSource).sha256);
  ck("same original claim bytes preserved",e["ACTUAL_NATIVE_CLAIM.json"].sha256===work.baseline_pins.files["ACTUAL_NATIVE_CLAIM.json"]);
  return{schema:1,status:"PASS_CURRENT_RETRY1_AUTHOR_SOURCE_DATA_ONLY",checks,count:checks.length,failed:[],scope:"Current source/controller/workflow and original1464 preservation. Final generated maps, this receipt's own hash and remote publication are checked separately.",controller_invocations:0,helper_invocations:0,Lean:0,native_checker:0,model_evaluations:0,original_provider_actions:0,ref_actions:0};
}
