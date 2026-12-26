
function utf8(s){const a=[];for(const c of s){const n=c.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>6),128|(n&63));else if(n<65536)a.push(224|(n>>12),128|((n>>6)&63),128|(n&63));else a.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return a;}
function b64decode(s){const tab="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",a=[];let n=0,b=0;for(const c of s){const v=tab.indexOf(c);if(v<0)continue;n=(n<<6)|v;b+=6;if(b>=8){b-=8;a.push((n>>b)&255);}}return a;}
function padded(a){const z=a.slice(),n=z.length;z.push(128);while(z.length%64!==56)z.push(0);const h=Math.floor(n/536870912),l=(n*8)>>>0;for(let i=3;i>=0;i--)z.push((h>>>(i*8))&255);for(let i=3;i>=0;i--)z.push((l>>>(i*8))&255);return z;}
const hex32=n=>(n>>>0).toString(16).padStart(8,"0"),rotr=(n,k)=>(n>>>k)|(n<<(32-k));
function sha256(a){const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];let H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];const z=padded(a);for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+4*i]<<24)|(z[o+4*i+1]<<16)|(z[o+4*i+2]<<8)|z[o+4*i+3];for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(rotr(x,7)^rotr(x,18)^(x>>>3))+w[i-7]+(rotr(y,17)^rotr(y,19)^(y>>>10)))|0;}let [a,b,c,d,e,f,g,h]=H;for(let i=0;i<64;i++){const t1=(h+(rotr(e,6)^rotr(e,11)^rotr(e,25))+((e&f)^(~e&g))+K[i]+w[i])|0,t2=((rotr(a,2)^rotr(a,13)^rotr(a,22))+((a&b)^(a&c)^(b&c)))|0;h=g;g=f;f=e;e=(d+t1)|0;d=c;c=b;b=a;a=(t1+t2)|0;}H=H.map((v,i)=>(v+[a,b,c,d,e,f,g,h][i])|0);}return H.map(hex32).join("");}
function sha1(a){let H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];const z=padded(a),rol=(x,n)=>(x<<n)|(x>>>(32-n));for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+i*4]<<24)|(z[o+i*4+1]<<16)|(z[o+i*4+2]<<8)|z[o+i*4+3];for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[a,b,c,d,e]=H;for(let i=0;i<80;i++){const f=i<20?((b&c)|(~b&d)):i<40?(b^c^d):i<60?((b&c)|(b&d)|(c&d)):(b^c^d),k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6,t=(rol(a,5)+f+e+k+w[i])|0;e=d;d=c;c=rol(b,30);b=a;a=t;}H=H.map((x,i)=>(x+[a,b,c,d,e][i])|0);}return H.map(hex32).join("");}
function gitBlob(a){return sha1([...utf8("blob "+a.length+"\0"),...a]);}
function raw(result){const r=result.structuredContent||result;return r.encoding==="base64"?b64decode(r.content):utf8(r.content);}
function pin(result){const a=raw(result);return{bytes:a.length,sha256:sha256(a)};}
function canon(x){if(Array.isArray(x))return"["+x.map(canon).join(",")+"]";if(x&&typeof x==="object")return"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}";return JSON.stringify(x);}
function eq(a,b,l){if(canon(a)!==canon(b))throw Error("Mismatch: "+l);}
function check(v,l){if(!v)throw Error("Check failed: "+l);}

function verifyFrozen18R2Original(load,store){
 const checks=[];
 function ok(v,label){if(!v)throw Error(label);checks.push(label);}
 function same(a,b,label){ok(canon(a)===canon(b),label);}
 function payload(rel){const r=load("Frozen18R2OriginalRaw:"+rel);ok(!!r,"raw present: "+rel);return r.structuredContent||r;}
 function bytes(rel){return raw(payload(rel));}
 function txt(rel){const r=payload(rel);ok(r.encoding!=="base64","text encoding: "+rel);return r.content;}
 function obj(rel){return JSON.parse(txt(rel));}
 function sha(rel){return sha256(bytes(rel));}
 function bodyPin(rel){const p=payload(rel),a=raw(p);return{bytes:a.length,sha256:sha256(a),git_blob:p.sha||gitBlob(a)};}
 function simple(p){return{bytes:p.bytes,sha256:p.sha256};}
 const cfg=load("Frozen18R2OriginalConfig"),specRaw=load("Frozen18R2OriginalInput"),spec=JSON.parse(specRaw.structuredContent.content),review=JSON.parse(load("Frozen18R2FinalReviewBody"));
 const pub=obj("publication-manifest.json"),root=obj("result.json"),control=obj("prepared-control.json"),runtime=obj("runtime-receipt.json");
 same(pin(specRaw),simple(review.input),"complete frozen input matches final independent review");
 same(review.candidate,cfg.candidate,"reviewed original candidate");
 same(spec.scope,review.scope,"frozen18 scope exact");
 same(control.dependencies,review.expected_original_dependencies,"all35 original dependency values");
 ok(Object.keys(control.dependencies).length===35,"old35 exact");
 for(const[n,p]of Object.entries(control.dependencies))same(p,review.expected_original_dependencies[n],"original old identity: "+n);
 for(const k of ["toolchain","checker_commit","runtime"])same(control[k],spec[k],"complete original "+k);
 same([control.dependency_compilations,control.dependency_replays],[0,0],"zero old native work");
 same(pub.validation_errors,[],"publisher validation errors empty");
 same(pub.source_commit,cfg.candidate,"publication source candidate");
 same(String(pub.workflow_run),String(cfg.run),"publication original run");
 same(pub.status,"FAILED","whole batch failure preserved");
 same(root.status,"FAILED","root partial-outcome status");
 same(root.source_commit,cfg.candidate,"root candidate");
 same(String(root.workflow_run),String(cfg.run),"root original run");
 same(control.modules.length,18,"all18 original target rows retained");
 same(spec.modules.length,18,"all18 frozen module rows");
 same(spec.modules.map(x=>x.endpoints.length),review.scope.per_module_endpoint_counts,"full26 per-module audit counts");
 same(spec.modules.reduce((n,x)=>n+x.endpoints.length,0),26,"full26 endpoint total");
 const names=spec.modules.map(x=>x.module);
 same(control.modules.map(x=>x.module),names,"entire original topological order");
 for(let i=0;i<18;i++){
  const s=spec.modules[i],r=control.modules[i],t=review.full_type_bindings[i];
  same(r.module,s.module,"row"+i+" module");
  for(const k of ["imports","endpoints","type_examples","audit_header","audit_path"])same(r[k],s[k],"row"+i+" "+k);
  same(r.audit_layout||"batched",s.audit_layout||"batched","row"+i+" layout");
  same(r.original_source_commit,s.source.original_commit,"row"+i+" source owner");
  same([r.source_bytes,r.source_sha256],[s.source.bytes,s.source.sha256],"row"+i+" source identity");
  same([r.audit_bytes,r.audit_sha256],[s.audit.bytes,s.audit.sha256],"row"+i+" audit identity");
  same([r.source_bytes,r.source_sha256],[t.source.bytes,t.source.sha256],"row"+i+" reviewed source");
  same([r.audit_bytes,r.audit_sha256],[t.audit.bytes,t.audit.sha256],"row"+i+" reviewed audit");
 }
 const critical=review.immutable_binding.critical_raw_readbacks;
 for(const name of ["prepare","driver","publisher","helper","guard","input","manifest"]){
  const p=critical.find(x=>x.name===name),rel="frozen-input/"+p.path.split("/").pop();
  same(pub.files[rel],simple(p),"published frozen "+name);
 }
 for(const[name,file]of [["driver",cfg.driver],["helper","successor_gate.py"],["guard","lean_source.py"]])same(control.files[file],simple(critical.find(x=>x.name===name)),"actual "+name+" pin");
 const carrier=JSON.parse(load("Frozen18R2OriginalCarrierIdentity").structuredContent.content);
 same(carrier.sha,cfg.carrier,"genuine evidence carrier");
 same(carrier.parents.map(x=>x.sha),[cfg.candidate],"carrier direct original publication child");
 const run=JSON.parse(load("Frozen18R2OriginalRunIdentity").structuredContent.content);
 same([run.id,run.head_sha,run.head_branch,run.event,run.run_attempt],[cfg.run,cfg.candidate,spec.branch,"push",1],"genuine first candidate push identity");
 same([run.status,run.conclusion],["completed","failure"],"actual workflow failure retained");
 const fileRows=[{rel:"publication-manifest.json",encoding:"utf-8"},{rel:"result.json",encoding:"utf-8"},{rel:"prepared-control.json",encoding:"utf-8"},{rel:"runtime-receipt.json",encoding:"utf-8"},...load("Frozen18R2OriginalFetchPlan")],rawPins={};
 for(const row of fileRows){const p=bodyPin(row.rel);rawPins[row.rel]=p;if(row.rel!=="publication-manifest.json")same(simple(p),pub.files[row.rel],"complete published body: "+row.rel);same(p.git_blob,gitBlob(bytes(row.rel)),"actual Git blob: "+row.rel);}
 same(fileRows.length,23,"full16 plus full11 union has23 files");
 same(runtime.status,"EXACT_ACCEPTED_RUNTIME_HYDRATED_NO_NATIVE_LAUNCH","accepted runtime hydration");
 same(runtime.native_processes_launched,0,"runtime native zero");
 for(const k of ["manifest_sha256","export_receipt_sha256"])same(runtime[k],spec.runtime[k],"runtime "+k);
 same(root.accepted_modules.length,1,"accepted-prefix length1");
 same(pub.accepted_modules.length,1,"published accepted-prefix length1");
 same(root.native_processes,4,"three completed stages and one failed compile");
 same(root.failed_module,names[1],"first unaccepted module index1");
 const acceptedImports=[],verified=[];

 for(let i=0;i<1;i++){
  const row=control.modules[i],name=row.module,folder="modules/"+String(i).padStart(2,"0")+"-"+name.split(".").pop();
  const src="actual-files/"+name.replaceAll(".","/")+".lean",ole=src.slice(0,-5)+".olean";
  const r=obj(folder+"/result.json"),entry=pub.accepted_modules[i],rootEntry=root.accepted_modules[i];
  same(r.status,"STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_TYPE_AXIOM_AUDIT_PASS","accepted exact status");
  same(r.module,name,"accepted module");
  same(r.source_commit,cfg.candidate,"accepted candidate");
  same(String(r.workflow_run),String(cfg.run),"accepted run");
  same(r.original_source_commit,row.original_source_commit,"accepted source owner");
  same(r.control_sha256,sha("prepared-control.json"),"accepted control hash");
  same(r.driver_sha256,control.files[cfg.driver].sha256,"accepted driver hash");
  same(obj(folder+"/evidence/control.json"),row,"accepted complete module control");
  same(simple(rawPins[src]),{bytes:row.source_bytes,sha256:row.source_sha256},"accepted complete source");
  same(r.source_sha256,row.source_sha256,"accepted source SHA");
  same(simple(rawPins[ole]),{bytes:r.object_bytes,sha256:r.object_sha256},"accepted complete emitted object");
  same(r.object_bytes,1947504,"original object size");
  same(r.endpoints,row.endpoints,"all3 endpoint names");
  same(r.explicit_type_examples,row.type_examples,"all3 complete public types");
  same(r.full_type_examples,3,"all3 full examples");
  same(r.native_processes,3,"accepted target exactly3 stages");
  same([r.dependency_compilations,r.dependency_replays],[0,0],"accepted old-native zero");
  const auditText=(row.audit_layout==="interleaved")
   ?row.audit_header+row.type_examples.map((e,k)=>e+"\n#print axioms "+row.endpoints[k]+"\n").join("\n")
   :row.audit_header+row.type_examples.join("\n")+"\n"+row.endpoints.map(e=>"#print axioms "+e+"\n").join("");
  same(txt(folder+"/ImportedAudit.lean"),auditText,"literal complete full3 audit");
  same(sha(folder+"/ImportedAudit.lean"),row.audit_sha256,"audit control SHA");
  same(r.audit_sha256,row.audit_sha256,"accepted audit SHA");
  const reuse=obj(folder+"/evidence/dependency-reuse.json");
  same(reuse.original_dependencies,control.dependencies,"accepted full35 original context");
  same(reuse.accepted_prior_targets,[],"original index0 empty prefix");
  same([reuse.dependency_compilations,reuse.dependency_replays],[0,0],"accepted reuse native zero");
  same(r.records.length,3,"three complete original receipts");
  for(const[k,stage]of ["compile","replay","audit"].entries()){
   const rr=obj(folder+"/evidence/"+stage+".json"),cwd=rr.cwd,source=cwd+"/"+name.replaceAll(".","/")+".lean",object=source.slice(0,-5)+".olean",audit=cwd.slice(0,-5)+"/"+folder+"/ImportedAudit.lean";
   const compiler="/workspace/scratch/ffba608bf883/native_runtime/runtime/toolchain/bin/lean",checker="/workspace/scratch/ffba608bf883/native_runtime/runtime/checker/.lake/build/bin/lean4checker";
   const cmd=stage==="compile"?[compiler,"-DwarningAsError=true","-j1","-o",object,source]:stage==="replay"?[checker,"-v",name]:[compiler,"-DwarningAsError=true","-j1",audit];
   same(rr,r.records[k],"verbatim "+stage+" receipt");
   same([rr.stage,rr.status,rr.exit_code],[stage,"PASS",0],stage+" outcome");
   same(rr.command,cmd,stage+" exact command");
   same(rr.cwd,rr.LEAN_PATH,stage+" LEAN_PATH");
   same(rr.LEAN_NUM_THREADS,"1",stage+" one thread");
   same(rr.limits,{memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200},stage+" caps");
   same(rr.source_sha256,r.source_sha256,stage+" source");
   same(rr.object_sha256,r.object_sha256,stage+" same object");
   same(rr.object_bytes,r.object_bytes,stage+" object bytes");
   same(rr.audit_source_sha256,r.audit_sha256,stage+" audit");
   same(rr.dependency_reuse_sha256,sha(folder+"/evidence/dependency-reuse.json"),stage+" original context record");
   same(rr.log_sha256,sha(folder+"/evidence/"+stage+".log"),stage+" complete log");
   if(stage!=="compile")same(rr.input_object_sha256,r.object_sha256,stage+" same input object");
   ok(rr.seconds>0&&rr.seconds<1200,stage+" elapsed under cap");
  }
  const parsed={};for(const match of txt(folder+"/evidence/audit.log").matchAll(/'([^']+)' depends on axioms:\s*\[([^\]]*)\]/g))parsed[match[1]]=match[2].split(",").map(x=>x.trim()).filter(Boolean);
  same(parsed,r.axioms,"raw audit axiom parser");
  same(Object.keys(parsed).sort(),row.endpoints.slice().sort(),"all3 audited declarations");
  for(const[name,axioms]of Object.entries(parsed)){ok(axioms.every(x=>spec.allowed_axioms.includes(x)),"standard axioms: "+name);ok(!axioms.includes("sorryAx"),"no sorryAx: "+name);}
  const rp=folder+"/result.json";
  same(entry,{module:name,source_sha256:r.source_sha256,object_sha256:r.object_sha256,result_sha256:sha(rp),result_path:rp,endpoints:row.endpoints,explicit_type_examples:row.type_examples},"publication exact accepted entry");
  same(rootEntry,{...r,result_path:rp,result_sha256:sha(rp)},"root exact completed original result");
  function desc(rel){return{commit:cfg.carrier,path:cfg.root+"/"+rel,encoding:"raw",...simple(rawPins[rel])};}
  const moduleFiles={};for(const suffix of ["result.json","ImportedAudit.lean","evidence/control.json","evidence/dependency-reuse.json","evidence/compile.json","evidence/compile.log","evidence/replay.json","evidence/replay.log","evidence/audit.json","evidence/audit.log"])moduleFiles[suffix]=desc(folder+"/"+suffix);
  acceptedImports.push({status:"READY_ORIGINAL_BATCH_ACCEPTANCE",required_restoration_mode:"ORIGINAL_BATCH_CONTEXT_WITH_ACCEPTED_PREFIX",module:name,folder,driver_filename:cfg.driver,expected_control_schema:control.schema,expected_original_source_commit:cfg.candidate,expected_original_workflow_run:String(cfg.run),expected_source_sha256:row.source_sha256,expected_audit_sha256:row.audit_sha256,expected_audit_header:row.audit_header,expected_endpoints:row.endpoints,expected_type_examples:row.type_examples,expected_imports:row.imports,expected_original_dependency_count:35,expected_dependencies:Object.keys(control.dependencies),original_dependencies:control.dependencies,expected_prior_targets:[],prior_target_module_indices:[],original_source_commit:row.original_source_commit,original_module_order:names,original_batch_index:i,original_batch_status:"FAILED",original_expected_module_count:18,accepted_original_prefix_count:1,expected_original_publication_status:"FAILED",carrier_commit:cfg.carrier,publication_root:cfg.root,source_commit:cfg.candidate,workflow_run:String(cfg.run),files:{"publication-manifest.json":desc("publication-manifest.json"),"control.json":desc("prepared-control.json"),"runtime-receipt.json":desc("runtime-receipt.json")},module_files:moduleFiles,source:desc(src),object:desc(ole),original_root_result:desc("result.json")});
  verified.push({index:i,module:name,source:simple(rawPins[src]),object:simple(rawPins[ole]),audit:simple(rawPins[folder+"/ImportedAudit.lean"]),result:simple(rawPins[rp]),full_type_examples:3,stage_seconds:r.records.map(x=>({stage:x.stage,seconds:x.seconds})),axioms:r.axioms});
 }

 const failed=control.modules[1],folder="modules/01-"+failed.module.split(".").pop(),fr=obj(folder+"/result.json"),cr=obj(folder+"/evidence/compile.json"),reuse=obj(folder+"/evidence/dependency-reuse.json");
 same(fr.status,"FAILED","failed target not accepted");
 same(fr.module,failed.module,"failed target identity");
 same(fr.source_commit,cfg.candidate,"failed candidate");
 same(String(fr.workflow_run),String(cfg.run),"failed run");
 same(fr.completed_records,[],"failed compile has no completed-stage result");
 same(fr.native_processes_total,4,"failure process accounting");
 same(obj(folder+"/evidence/control.json"),failed,"failed complete module control");
 same(sha("actual-files/"+failed.module.replaceAll(".","/")+".lean"),failed.source_sha256,"failed complete source");
 same(sha(folder+"/ImportedAudit.lean"),failed.audit_sha256,"failed complete frozen audit");
 same(reuse.original_dependencies,control.dependencies,"failure full35 context");
 const prior=root.accepted_modules.map(x=>({module:x.module,source_sha256:x.source_sha256,object_sha256:x.object_sha256,result_sha256:x.result_sha256}));
 same(reuse.accepted_prior_targets,prior,"failure exact accepted prefix");
 same([reuse.dependency_compilations,reuse.dependency_replays],[0,0],"failure old-native zero");
 same([cr.stage,cr.status,cr.exit_code],["compile","FAIL",1],"failed compile exit1");
 same(cr.command,["/workspace/scratch/ffba608bf883/native_runtime/runtime/toolchain/bin/lean","-DwarningAsError=true","-j1","-o",cr.cwd+"/"+failed.module.replaceAll(".","/")+".olean",cr.cwd+"/"+failed.module.replaceAll(".","/")+".lean"],"failed strict command");
 same(cr.cwd,cr.LEAN_PATH,"failure LEAN_PATH");
 same(cr.LEAN_NUM_THREADS,"1","failure one thread");
 same(cr.limits,{memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200},"failure caps");
 same(cr.source_sha256,failed.source_sha256,"failed receipt source");
 same(cr.audit_source_sha256,failed.audit_sha256,"failed receipt audit");
 same(cr.dependency_reuse_sha256,sha(folder+"/evidence/dependency-reuse.json"),"failed context record");
 same(cr.log_sha256,sha(folder+"/evidence/compile.log"),"failed raw diagnostic log");
 ok(cr.seconds>0&&cr.seconds<1200,"failed elapsed below cap");
 ok(!pub.files["actual-files/"+failed.module.replaceAll(".","/")+".olean"],"failed object absent");
 for(const stage of ["replay","audit"])for(const ext of ["json","log"])ok(!pub.files[folder+"/evidence/"+stage+"."+ext],"unrun failed "+stage+" "+ext+" absent");
 const diagnostics=[...txt(folder+"/evidence/compile.log").matchAll(/\.lean:(\d+):(\d+): error: ([^\n]+)/g)].map(m=>({line:+m[1],column:+m[2],message:m[3]}));
 same(diagnostics.map(x=>[x.line,x.column]),[[71,35],[133,6],[137,6],[160,39]],"four exact diagnostic locations");
 same(pub.accepted_endpoints,control.modules[0].endpoints,"only completed full3 endpoints published");
 for(let i=2;i<18;i++){const prefix="modules/"+String(i).padStart(2,"0")+"-"+names[i].split(".").pop()+"/";ok(!Object.keys(pub.files).some(x=>x.startsWith(prefix)),"unrun later target: "+names[i]);}
 const failedRawPaths=fileRows.filter(x=>!x.kind||x.kind==="failed").map(x=>x.rel),acceptedRawPaths=fileRows.filter(x=>!x.kind||x.kind==="accepted").map(x=>x.rel);
 same(failedRawPaths.length,11,"full11 genuine failure");same(acceptedRawPaths.length,16,"full16 accepted custody");
 const ledger={schema:"p196-r91-original-ordered-batch-intake-ledger-v1",status:"PASS_COMPLETE_ACCEPTED_PREFIX_AND_GENUINE_FAILURE_CUSTODY",original_candidate:cfg.candidate,actual_acceptance:{carrier:cfg.carrier,root:cfg.root,workflow_run:cfg.run,job:cfg.job},scope:spec.scope,actual_workflow_outcome:"failure",actual_gate_status:"FAILED",verified_accepted_module_count:1,verified_accepted_endpoint_count:3,verified_accepted_modules:verified,accepted_imports:acceptedImports,failed_target:{index:1,module:failed.module,status:"FAIL",stage:"compile",exit_code:1,seconds:cr.seconds,diagnostics,full11_raw_paths:failedRawPaths,compile_log:rawPins[folder+"/evidence/compile.log"],source:rawPins["actual-files/"+failed.module.replaceAll(".","/")+".lean"],audit:rawPins[folder+"/ImportedAudit.lean"],accepted_module_credit:0,object_published:false,later_stages_executed:false},unrun_modules:names.slice(2),original_native_processes:4,old_native_processes:0,independent_intake:{verdict:"PASS",check_count:checks.length,checks,raw_file_count:23,accepted_full16_raw_paths:acceptedRawPaths,raw_pins:rawPins,all_complete_remote_readbacks:true},controller_review:{commit:"08e925343bedeeb271aee200f3c5e50d7fff902c",path:"research/checkpoints/serotine91-independent-controller-reviews-20261224/q16-reviewed-closure-r2-37932761.json",bytes:1274771,sha256:"09980d8b6a24d2a3e67d993e0c1d5c97b7986ebdc713ea9e0a4a1f34e2549419",check_count:9287},frozen_input_and_manifest:{input:review.input,manifest:review.manifest,original_dependency_count:35,original_dependencies:control.dependencies},restoration_contract:"Each accepted-prefix descriptor preserves all18 original target rows, complete original35 dependency map, original partial-failure publication and exact prior target hashes. Completed index0 must not be compiled or replayed again.",reviewer_native_executions:0,reviewer_ref_mutations:0,p196_status:"UNRESOLVED"};
 const rawBundle={schema:"p196-r91-complete-original-batch-raw-custody-v1",candidate:cfg.candidate,carrier:cfg.carrier,workflow_run:cfg.run,report_root:cfg.root,accepted_full16:acceptedRawPaths,failed_full11:failedRawPaths,files:{}};
 for(const rel of fileRows.map(x=>x.rel)){const p=payload(rel);rawBundle.files[rel]={encoding:p.encoding==="base64"?"base64":"utf-8",content:p.content,...rawPins[rel]};}
 store("Frozen18R2OriginalLedger",ledger);store("Frozen18R2OriginalLedgerBody",JSON.stringify(ledger,null,2)+"\n");store("Frozen18R2OriginalRawBundle",rawBundle);store("Frozen18R2OriginalRawBundleBody",JSON.stringify(rawBundle,null,2)+"\n");
 const failureBundle={...rawBundle,accepted_full16:undefined,files:Object.fromEntries(failedRawPaths.map(x=>[x,rawBundle.files[x]]))};
 store("Frozen18R2OriginalFailureBundleBody",JSON.stringify(failureBundle,null,2)+"\n");
 return{check_count:checks.length,accepted:verified,failed:ledger.failed_target,raw_file_count:23,unrun_count:16};
}
