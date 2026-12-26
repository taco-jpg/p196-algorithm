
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


function verifyUniversalOriginal(load,store){
 const checks=[],cfg=load("UniversalOriginalConfig"),spec=load("UniversalSpec"),packet=load("UniversalReadyPacket"),payloadMap=load("UniversalFinalPayload"),review=load("UniversalIndependentFinalReview");
 function ok(v,label){if(!v)throw Error(label);checks.push(label);}
 function same(a,b,label){ok(canon(a)===canon(b),label);}
 function simple(p){return{bytes:p.bytes,sha256:p.sha256};}
 function tp(s){const a=utf8(s);return{bytes:a.length,sha256:sha256(a)};}
 function data(rel){const r=load("UniversalOriginalRaw:"+rel);if(!r)throw Error("Missing raw: "+rel);return r.structuredContent||r;}
 function txt(rel){const r=data(rel);if(r.encoding==="base64")throw Error("Unexpected base64 text: "+rel);return r.content;}
 function obj(rel){return JSON.parse(txt(rel));}
 const paths=load("UniversalOriginalAllPaths"),rawPins={};
 const pub=obj("publication-manifest.json"),root=obj("result.json"),control=obj("prepared-control.json"),runtime=obj("runtime-receipt.json"),row=control.modules[0],target=spec.modules[0],r=obj(cfg.m+"/result.json");
 const reviewRaw=load("UniversalIndependentFinalReviewRaw"),reviewPin=load("UniversalIndependentFinalReviewPin");
 same(pin(reviewRaw),simple(reviewPin),"complete independent final controller review bytes");
 same(gitBlob(raw(reviewRaw)),reviewPin.git_blob,"independent final controller review Git object");
 same(reviewPin,{bytes:219563,sha256:"8a7da8923b53d191c441efa20a223bb1c9f189ec950132540cfdfc0e8658e55f",git_blob:"7d42a86c11163f0983240abd6cfcffa492900937"},"frozen independent review locator");
 same(review.candidate,cfg.candidate,"original candidate independently reviewed");
 same(review.reviewer,"support_witness_lean","independent controller reviewer");
 same(review.controller_author,"verification_route","controller authorship preserved");
 same(review.activation_owner,"root","activation ownership preserved");
 same(review.check_count,2785,"complete independent controller and immutable-binding checks");
 same(tp(payloadMap["input.json"]),simple(review.input),"frozen complete input review binding");
 same(tp(payloadMap["payload_manifest.json"]),simple(review.manifest),"frozen complete manifest review binding");
 same(spec,JSON.parse(payloadMap["input.json"]),"current parsed input is exact frozen input");
 same(packet.scope,spec.scope,"author packet scope exact input");
 same([spec.modules.length,spec.scope.new_endpoint_count,spec.scope.new_native_processes,spec.scope.old_module_count,spec.scope.old_native_processes,spec.scope.semantic_old_module_count,spec.scope.project_import_closure_count,spec.scope.staged_project_module_count],[1,1,3,6,0,4,5,7],"scope one target/full1/new3/old6/native0/semantic5/staged7");
 same(spec.modules.map(x=>x.endpoints.length),[1],"one complete explicit public type");
 same(control.dependencies,spec.expected_all_dependencies,"complete six-module original dependency map");
 same(Object.keys(control.dependencies).length,6,"all six old identities retained");
 same(control.semantic_dependency_modules,spec.semantic_dependency_modules,"semantic old-module classification");
 same(control.restoration_only_modules,spec.restoration_only_modules,"restoration-only classification");
 same(spec.semantic_dependency_modules.length,4,"four semantic old modules");
 same(spec.restoration_only_modules,["P196.Direct196Nongrowth.Q1127161716MirroredNineTailStep","P196.Direct196Nongrowth.Q1127161716MirroredExitCenter"],"two exact restoration-only modules");
 same([...spec.semantic_dependency_modules,...spec.restoration_only_modules].sort(),Object.keys(control.dependencies).sort(),"semantic and restoration partition covers original context");
 ok(!spec.semantic_dependency_modules.some(x=>spec.restoration_only_modules.includes(x)),"semantic and restoration lists are disjoint");
 same(control.modules.length,1,"one prepared target");
 for(const k of ["toolchain","checker_commit","runtime"])same(control[k],spec[k],"actual accepted "+k+" unchanged");
 same([control.dependency_compilations,control.dependency_replays],[0,0],"prepared old-native zero");
 same([root.dependency_compilations,root.dependency_replays],[0,0],"root old-native zero");
 same([r.dependency_compilations,r.dependency_replays],[0,0],"target old-native zero");
 same(control.schema,"p196-r91-after-four-universal-second-center-core-control-v1","exact current control schema");
 same(row.module,cfg.module,"current module name");
 for(const k of ["imports","endpoints","type_examples","audit_header","audit_path","audit_layout"])same(row[k],target[k],"complete prepared target "+k);
 same([row.original_source_commit,row.source_bytes,row.source_sha256],[target.source.original_commit,target.source.bytes,target.source.sha256],"prepared source owner and complete identity");
 same([row.audit_bytes,row.audit_sha256],[target.audit.bytes,target.audit.sha256],"prepared full audit identity");
 same(simple(review.source),{bytes:row.source_bytes,sha256:row.source_sha256},"independent source binding");
 same(simple(review.audit),{bytes:row.audit_bytes,sha256:row.audit_sha256},"independent full audit binding");
 same(obj(cfg.m+"/evidence/control.json"),row,"complete original target-control copy");
 const frozenPaths=Object.keys(pub.files).filter(x=>x.startsWith("frozen-input/"));
 same(frozenPaths.map(x=>x.slice(13)).sort(),Object.keys(payloadMap).sort(),"entire published frozen payload path inventory");
 for(const [rel,body]of Object.entries(payloadMap))same(pub.files["frozen-input/"+rel],tp(body),"actual frozen payload bytes: "+rel);
 for(const file of [cfg.driver,"successor_gate.py","lean_source.py","consumer_runtime_hydrate.py",target.audit_path])same(control.files[file],tp(payloadMap[file]),"actual executed/staged control file: "+file);
 same(control.files["successor_gate.py"],{bytes:29007,sha256:"a886eb2ec4935460c3bef58971f466972548f29e098674d35d2570b0a880b7c6"},"whole accepted execution helper unchanged");
 same(control.files["lean_source.py"],{bytes:2359,sha256:"95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764"},"accepted source guard unchanged");
 const originalDescriptors=[
  ...spec.nine_tail_acceptances.map(d=>({d,prefix:"provenance/q16-batch-nine_tail-acceptance/"})),
  ...spec.mirrored_acceptances.map(d=>({d,prefix:"provenance/q16-batch-mirrored-acceptance/"})),
  ...spec.center_batch_acceptances.map(d=>({d,prefix:"provenance/universal-original-center-batch-acceptance/"})),
  ...spec.phase5_core_acceptances.map(d=>({d,prefix:"provenance/q16-batch-phase5_core-acceptance/"}))
 ];
 same(originalDescriptors.length,5,"all five non-Foundation genuine descriptors retained");
 for(const {d,prefix}of originalDescriptors){
  const name=d.module.split(".").pop(),pre=prefix+name+"/",id=control.dependencies[d.module],sourcePath=d.module.replaceAll(".","/");
  same([id.source_sha256,id.object_sha256,id.acceptance_result_sha256,id.acceptance_publication_sha256,id.acceptance_source_commit,id.acceptance_workflow_run,id.acceptance_audit_sha256],
       [d.source.sha256,d.object.sha256,d.module_files["result.json"].sha256,d.files["publication-manifest.json"].sha256,d.expected_original_source_commit,d.expected_original_workflow_run,d.expected_audit_sha256],"exact accepted dependency identity: "+d.module);
  for(const [rel,p]of Object.entries(d.files))same(control.files[pre+rel],simple(p),"copied original shared receipt: "+name+"/"+rel);
  for(const [rel,p]of Object.entries(d.module_files))same(control.files[pre+d.folder+"/"+rel],simple(p),"copied original target evidence: "+name+"/"+rel);
  for(const [ext,p]of [["lean",d.source],["olean",d.object]]){
   same(control.files[pre+"material/"+sourcePath+"."+ext],simple(p),"copied original material: "+name+"."+ext);
   same(control.files["work/"+sourcePath+"."+ext],simple(p),"same staged accepted material: "+name+"."+ext);
  }
  if(d.original_root_result)same(control.files[pre+"root-result.json"],simple(d.original_root_result),"original batch root-result retained: "+name);
  same([id.dependency_compilations,id.dependency_replays],[0,0],"no old native in dependency identity: "+name);
 }
 for(const [name,id]of Object.entries(control.dependencies)){
  same(control.files["work/"+name.replaceAll(".","/")+".lean"].sha256,id.source_sha256,"staged old source exact: "+name);
  same(control.files["work/"+name.replaceAll(".","/")+".olean"].sha256,id.object_sha256,"staged old object exact: "+name);
 }
 const centers=spec.center_batch_acceptances,centerLedger=load("UniversalOrdinaryOriginalLedgerParsed");
 same(centers,centerLedger.accepted_imports,"two center original acceptance descriptors verbatim");
 same(spec.phase5_core_acceptances,[load("PhaseFiveCoreActualAcceptedImport")],"Phase5 original acceptance descriptor verbatim");
 same(centers.map(x=>x.original_batch_index),[0,1],"original center target indices preserved");
 for(const d of centers){
  same(d.required_restoration_mode,"ORIGINAL_BATCH_CONTEXT_WITH_ACCEPTED_PREFIX","center context-with-prefix restoration contract");
  same(d.expected_original_dependency_count,3,"original center context3 retained");
  same(d.original_dependencies,spec.expected_center_original_dependencies,"original center dependency values retained");
  same(d.original_module_order,centers.map(x=>x.module),"original two-center target order retained");
 }
 same(centers[0].expected_prior_targets,[],"center index0 has empty prefix");
 same(centers[1].expected_prior_targets,[{module:centers[0].module,source_sha256:centers[0].source.sha256,object_sha256:centers[0].object.sha256,result_sha256:centers[0].module_files["result.json"].sha256}],"OrdinaryExit original index1 exact accepted prefix");
 same(spec.phase5_core_acceptances[0].expected_original_dependency_count,1,"Phase5 original Foundation context1 retained");
 same(pub.validation_errors,[],"publication validation errors empty");
 same([pub.status,pub.gate_status,root.status],["ONE_MODULE_ONE_ENDPOINT_PASS","ONE_MODULE_ONE_ENDPOINT_PASS","ONE_MODULE_ONE_ENDPOINT_PASS"],"successful original whole gate status");
 same(pub.source_commit,cfg.candidate,"publication source candidate");
 same(root.source_commit,cfg.candidate,"root source candidate");
 same([String(pub.workflow_run),String(root.workflow_run),pub.workflow_attempt,pub.branch],[String(cfg.run),String(cfg.run),1,spec.branch],"publication and root first run identity");
 same([root.accepted_modules.length,pub.accepted_modules.length,root.native_processes],[1,1,3],"one completed original module and exactly three native stages");
 same(pub.accepted_endpoints,target.endpoints,"published complete endpoint set");
 same(root.endpoints,target.endpoints,"root complete endpoint set");
 same(pub.module_statuses,[{module:cfg.module,status:"STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_TYPE_AXIOM_AUDIT_PASS"}],"actual target outcome inventory");
 const carrier=JSON.parse(load("UniversalOriginalActual:carrier_commit").structuredContent.content),run=JSON.parse(load("UniversalOriginalActual:run").structuredContent.content);
 same(carrier.sha,cfg.carrier,"actual evidence carrier SHA");
 same(carrier.parents.map(x=>x.sha),[cfg.candidate],"genuine original evidence is candidate's direct child");
 same([run.id,run.head_sha,run.head_branch,run.event,run.run_attempt,run.run_number],[cfg.run,cfg.candidate,spec.branch,"push",1,1],"genuine first candidate push identity");
 same([run.status,run.conclusion],["completed","success"],"actual workflow completed success");
 same(run.path,packet.workflow_path,"actual workflow path");
 const jobs=load("UniversalOriginalJobsObservation").structuredContent.jobs,job=jobs.find(x=>x.id===cfg.job);
 ok(!!job,"actual original job present");
 same([job.run_id,job.status,job.conclusion],[cfg.run,"completed","success"],"actual job identity and outcome");
 ok(job.steps.length>=7&&job.steps.every(x=>x.status==="completed"&&x.conclusion==="success"),"all actual job steps completed successfully");
 const jobLog=load("UniversalOriginalActual:job_logs").structuredContent.content;
 const publicationEvents=jobLog.split("\n").filter(x=>x.includes('"commit": "'+cfg.carrier+'"')).map(x=>JSON.parse(x.slice(x.indexOf("{"))));
 same(publicationEvents.length,1,"one job-log publication of current carrier");
 same(publicationEvents[0],{status:"ONE_MODULE_ONE_ENDPOINT_PASS",commit:cfg.carrier,path:cfg.root,accepted_modules:1,accepted_endpoint_count:1,main_changed:false},"job-log original carrier publication");
 same(paths.length,16,"full16 raw original file inventory");
 for(const rel of paths){
  const p=data(rel),a=raw(p),computed={bytes:a.length,sha256:sha256(a),git_blob:gitBlob(a)};
  same(computed.git_blob,p.sha,"exact original Git blob: "+rel);
  if(rel!=="publication-manifest.json")same(simple(computed),pub.files[rel],"published full raw bytes: "+rel);
  rawPins[rel]=computed;
 }
 same(runtime.status,"EXACT_ACCEPTED_RUNTIME_HYDRATED_NO_NATIVE_LAUNCH","exact accepted runtime hydration status");
 for(const k of ["native_processes_launched","runtime_builds","p196_compilations","p196_replays","proof_acceptance_credit"])same(runtime[k],0,"runtime "+k+" remains zero");
 same(runtime.artifact_id,spec.runtime_artifact.id,"runtime original artifact identity");
 same(runtime.artifact_sha256,spec.runtime_artifact.sha256,"runtime original artifact digest");
 for(const k of ["manifest_sha256","export_receipt_sha256"])same(runtime[k],spec.runtime[k],"runtime accepted "+k);
 same(r.status,"STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_TYPE_AXIOM_AUDIT_PASS","original target all-stage status");
 same([r.module,r.source_commit,String(r.workflow_run),r.original_source_commit],[cfg.module,cfg.candidate,String(cfg.run),target.source.original_commit],"original target exact provenance");
 same(r.control_sha256,rawPins["prepared-control.json"].sha256,"target complete control digest");
 same(r.driver_sha256,control.files[cfg.driver].sha256,"target exact driver digest");
 same(simple(rawPins[cfg.f+".lean"]),simple(review.source),"complete native source matches independently reviewed source");
 same(txt(cfg.f+".lean"),payloadMap[target.source.path],"native source is byte-identical frozen source");
 same(txt(cfg.f+".lean"),load("UniversalOwner:source").structuredContent.content,"native source is byte-identical immutable owner source");
 same(r.source_sha256,row.source_sha256,"target source receipt identity");
 same(simple(rawPins[cfg.f+".olean"]),{bytes:r.object_bytes,sha256:r.object_sha256},"complete emitted object custody");
 same(r.object_bytes,2107456,"complete original emitted object length");
 same(r.endpoints,row.endpoints,"complete full1 endpoint names");
 same(r.explicit_type_examples,row.type_examples,"complete expanded public type preserved");
 same(r.full_type_examples,1,"exactly one full explicit type example");
 same(r.native_processes,3,"target exactly three native stages");
 const auditText=row.audit_header+row.type_examples.join("\n")+"\n"+row.endpoints.map(e=>"#print axioms "+e+"\n").join("");
 same(txt(cfg.m+"/ImportedAudit.lean"),auditText,"literal complete full1 audit regeneration");
 same(txt(cfg.m+"/ImportedAudit.lean"),payloadMap[target.audit_path],"original imported audit equals frozen full audit");
 same(txt(cfg.m+"/ImportedAudit.lean"),load("UniversalOwner:audit").structuredContent.content,"original imported audit equals immutable owner full audit");
 same(simple(rawPins[cfg.m+"/ImportedAudit.lean"]),simple(review.audit),"complete audit review digest");
 same(r.audit_sha256,row.audit_sha256,"target audit digest");
 const reuse=obj(cfg.m+"/evidence/dependency-reuse.json");
 same(reuse.original_dependencies,control.dependencies,"native receipts preserve original six-module context");
 same(reuse.accepted_prior_targets,[],"current singleton original prefix empty");
 same([reuse.dependency_compilations,reuse.dependency_replays],[0,0],"reuse receipt old-native zero");
 same(r.records.length,3,"complete three original stage receipts");
 for(const[k,stage]of ["compile","replay","audit"].entries()){
  const rr=obj(cfg.m+"/evidence/"+stage+".json"),source=rr.cwd+"/"+cfg.module.replaceAll(".","/")+".lean",object=source.slice(0,-5)+".olean",audit=rr.cwd.slice(0,-5)+"/"+cfg.m+"/ImportedAudit.lean";
  const compiler="/workspace/scratch/ffba608bf883/native_runtime/runtime/toolchain/bin/lean",checker="/workspace/scratch/ffba608bf883/native_runtime/runtime/checker/.lake/build/bin/lean4checker";
  const command=stage==="compile"?[compiler,"-DwarningAsError=true","-j1","-o",object,source]:stage==="replay"?[checker,"-v",cfg.module]:[compiler,"-DwarningAsError=true","-j1",audit];
  same(rr,r.records[k],"verbatim original "+stage+" receipt");
  same([rr.stage,rr.status,rr.exit_code],[stage,"PASS",0],stage+" success");
  same(rr.command,command,stage+" strict accepted command");
  same(rr.cwd,rr.LEAN_PATH,stage+" exact LEAN_PATH");
  same(rr.LEAN_NUM_THREADS,"1",stage+" one thread");
  same(rr.limits,{memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200},stage+" unchanged caps");
  same(rr.source_sha256,r.source_sha256,stage+" exact source");
  same(rr.object_sha256,r.object_sha256,stage+" same emitted object hash");
  same(rr.object_bytes,r.object_bytes,stage+" same emitted object size");
  same(rr.audit_source_sha256,r.audit_sha256,stage+" full audit source");
  same(rr.dependency_reuse_sha256,rawPins[cfg.m+"/evidence/dependency-reuse.json"].sha256,stage+" exact old context receipt");
  same(rr.log_sha256,rawPins[cfg.m+"/evidence/"+stage+".log"].sha256,stage+" complete actual log hash");
  if(stage!=="compile")same(rr.input_object_sha256,r.object_sha256,stage+" same original input object");
  ok(rr.seconds>0&&rr.seconds<1200,stage+" elapsed below unchanged cap");
 }
 same(txt(cfg.m+"/evidence/replay.log"),"replaying "+cfg.module+"\n","exact checker replay log");
 const parsed={};for(const m of txt(cfg.m+"/evidence/audit.log").matchAll(/'([^']+)' depends on axioms:\s*\[([^\]]*)\]/g))parsed[m[1]]=m[2].split(",").map(x=>x.trim()).filter(Boolean);
 same(parsed,r.axioms,"full raw audit-log axiom parser");
 same(Object.keys(parsed),row.endpoints,"all full1 declarations audited");
 for(const [name,axioms]of Object.entries(parsed)){ok(axioms.every(x=>spec.allowed_axioms.includes(x)),"standard allowed axioms: "+name);ok(!axioms.includes("sorryAx"),"no sorryAx: "+name);}
 const rp=cfg.m+"/result.json";
 same(pub.accepted_modules[0],{module:cfg.module,source_sha256:r.source_sha256,object_sha256:r.object_sha256,result_sha256:rawPins[rp].sha256,result_path:rp,endpoints:row.endpoints,explicit_type_examples:row.type_examples},"publication exact accepted module entry");
 same(root.accepted_modules[0],{...r,result_path:rp,result_sha256:rawPins[rp].sha256},"root exact original target result");
 function desc(rel){return{commit:cfg.carrier,path:cfg.root+"/"+rel,encoding:"raw",...simple(rawPins[rel])};}
 const moduleFiles={};for(const suffix of ["result.json","ImportedAudit.lean","evidence/control.json","evidence/dependency-reuse.json","evidence/compile.json","evidence/compile.log","evidence/replay.json","evidence/replay.log","evidence/audit.json","evidence/audit.log"])moduleFiles[suffix]=desc(cfg.m+"/"+suffix);
 const descriptor={status:"READY_ORIGINAL_ACCEPTANCE",module:cfg.module,folder:cfg.m,driver_filename:cfg.driver,expected_control_schema:control.schema,expected_original_source_commit:cfg.candidate,expected_original_workflow_run:String(cfg.run),expected_source_sha256:row.source_sha256,expected_audit_sha256:row.audit_sha256,expected_audit_header:row.audit_header,expected_endpoints:row.endpoints,expected_type_examples:row.type_examples,expected_imports:row.imports,expected_original_dependency_count:6,expected_dependencies:Object.keys(control.dependencies),original_dependencies:control.dependencies,original_source_commit:row.original_source_commit,original_module_order:[cfg.module],carrier_commit:cfg.carrier,publication_root:cfg.root,source_commit:cfg.candidate,workflow_run:String(cfg.run),files:{"publication-manifest.json":desc("publication-manifest.json"),"control.json":desc("prepared-control.json"),"runtime-receipt.json":desc("runtime-receipt.json")},module_files:moduleFiles,source:desc(cfg.f+".lean"),object:desc(cfg.f+".olean"),original_root_result:desc("result.json"),semantic_dependency_modules:spec.semantic_dependency_modules,restoration_only_modules:spec.restoration_only_modules,expected_original_semantic_dependency_count:4,expected_original_staged_dependency_count:6};
 const artifactMatch=jobLog.match(/SHA256 digest of uploaded artifact zip is ([0-9a-f]{64})/),artifactId=jobLog.match(/Artifact ID (\d+)/),artifactBytes=jobLog.match(/Final size is (\d+) bytes/);
 const ledger={schema:"p196-r91-original-native-intake-ledger-v1",status:"PASS_COMPLETE_ORIGINAL_FULL16_CUSTODY",original_candidate:cfg.candidate,original_source_owner:target.source.original_commit,actual_acceptance:{carrier:cfg.carrier,root:cfg.root,workflow_run:cfg.run,job:cfg.job,workflow_attempt:1,status:root.status,gate_status:pub.gate_status},scope:spec.scope,independent_intake:{verdict:"PASS",check_count:checks.length,checks,raw_file_count:16,raw_pins:rawPins,all_complete_remote_readbacks:true,stage_seconds:r.records.map(x=>({stage:x.stage,seconds:x.seconds})),axioms:r.axioms},accepted_import:descriptor,original_object_git_blob:rawPins[cfg.f+".olean"].git_blob,controller_review:{git_blob:reviewPin.git_blob,bytes:reviewPin.bytes,sha256:reviewPin.sha256,check_count:review.check_count,reviewer:"support_witness_lean",controller_author:"verification_route",activation_owner:"root"},source_review:target.source_review.review_artifact,frozen_input_and_manifest:{input:review.input,manifest:review.manifest,scope:spec.scope,original_dependencies:control.dependencies},restoration_contract:"Restore this original singleton with all six original dependency identities. Four are semantic old imports; MirroredNineTailStep and MirroredExitCenter are retained solely for original center-batch context/prefix custody. The semantic closure of five includes the new target and does not permit reducing the original staged old context of six. Copy accepted objects only; do not recompile or replay old modules.",roles:{source_author:"direct196_frontier",controller_author_and_original_intake_owner:"verification_route",independent_source_and_controller_reviewer:"support_witness_lean",exclusive_activation_and_root13_acceptance:"root"},artifact_reported_by_original_job:{id:artifactId?Number(artifactId[1]):null,zip_bytes:artifactBytes?Number(artifactBytes[1]):null,zip_sha256:artifactMatch?artifactMatch[1]:null,artifact_zip_downloaded_by_intake:false},reviewer_native_executions:0,reviewer_ref_mutations:0,p196_status:"UNRESOLVED"};
 const rawBundle={schema:"p196-r91-complete-original-full16-raw-custody-v1",candidate:cfg.candidate,carrier:cfg.carrier,workflow_run:cfg.run,report_root:cfg.root,files:{}};
 for(const rel of paths){const p=data(rel);rawBundle.files[rel]={encoding:p.encoding==="base64"?"base64":"utf-8",content:p.content,...rawPins[rel]};}
 const origin={schema:"p196-r91-original-workflow-provenance-v1",candidate:cfg.candidate,carrier:cfg.carrier,run:cfg.run,job:cfg.job,raw_run:load("UniversalOriginalActual:run").structuredContent.content,raw_carrier_commit:load("UniversalOriginalActual:carrier_commit").structuredContent.content,jobs:load("UniversalOriginalJobsObservation").structuredContent,jobs_log:jobLog,artifact_reported_by_original_job:ledger.artifact_reported_by_original_job};
 store("UniversalOriginalLedger",ledger);store("UniversalOriginalLedgerBody",JSON.stringify(ledger,null,2)+"\n");store("UniversalOriginalAcceptedImport",descriptor);store("UniversalOriginalRawPins",rawPins);store("UniversalOriginalRawBundleBody",JSON.stringify(rawBundle,null,2)+"\n");store("UniversalOriginalOriginBody",JSON.stringify(origin,null,2)+"\n");
 return{check_count:checks.length,status:ledger.status,module:cfg.module,run:cfg.run,carrier:cfg.carrier,object:rawPins[cfg.f+".olean"],full_types:1,stages:ledger.independent_intake.stage_seconds,old_modules:6,semantic_old:4,restoration_only:2,old_native:0,artifact:ledger.artifact_reported_by_original_job};
}
