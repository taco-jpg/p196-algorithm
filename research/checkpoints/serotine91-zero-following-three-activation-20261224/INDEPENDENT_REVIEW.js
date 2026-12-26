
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


function reviewZeroFollowingController(input) {
 const P=t=>{const b=utf8(t);return{bytes:b.length,sha256:sha256(b),git_blob:gitBlob(b)};};
 const same=(a,b)=>canon(a)===canon(b),id=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob});
 const checks=[],ck=(name,ok,evidence)=>{if(!ok)throw Error(name);checks.push({name,status:"PASS",...(evidence===undefined?{}:{evidence})});};
 const p=JSON.parse(input.proposalRaw),base=JSON.parse(input.baselineRaw),f=p.files,B=n=>f[n].content,J=n=>JSON.parse(B(n)),baseBody=n=>base.files[n].content;
 const spec=J("input.json"),bound=spec.accepted_repeat_zero,control=J("PREPARED_CONTROL_REPRODUCED.json"),derive=J("CONTROLLER_DERIVATION.json"),authority=J("history/BASELINE_AUTHORITY.json");
 ck("exact immutable proposal",same(P(input.proposalRaw),{bytes:1639674,sha256:"78e2107a28c9a74f1a0c8a6f9217aaaad34039036a921d20345d98a14ea94635",git_blob:"2bdcd83cd7aa285e58e06a6ecc18b28c1bb15c21"}),P(input.proposalRaw));
 ck("exact accepted baseline",same(P(input.baselineRaw),{bytes:2662995,sha256:"06a80e4eada61923acf9a3460252070c342fe7776047f47cf99e41a35103babf",git_blob:"36ab2d65d1f5eda45e2e468e807c2b36adf03d9e"}),P(input.baselineRaw));
 ck("68 payload and 52 baseline files",Object.keys(f).length===68&&Object.keys(base.files).length===52);
 for(const [path,item]of Object.entries(f))ck("current raw "+path,same(P(item.content),id(item)),P(item.content));
 for(const [path,item]of Object.entries(base.files))ck("baseline raw "+path,same(P(item.content),id(item)));
 ck("whole baseline pin map",same(J("history/BASELINE_FILE_PINS.json"),Object.fromEntries(Object.entries(base.files).map(([k,v])=>[k,id(v)]))));
 ck("genuine baseline authority",authority.candidate==="81154427969a0acc8748fa99bc3351c10ca050a4"&&same(authority.packet,P(input.baselineRaw)));


 const expectedScope={new_module_count:3,new_endpoint_count:4,new_native_processes:9,old_module_count:2,old_native_processes:0,project_import_closure_count:5};
 ck("new3/full4/stages9/old2native0/closure5",same(p.scope,expectedScope)&&same(spec.scope,expectedScope),expectedScope);
 ck("inactive and unexecuted",p.candidate===null&&!p.branch_created&&!p.workflow_installed&&!p.activated&&p.native_executions===0&&p.old_native_executions===0&&p.provider_proof_archives_acquired===0&&p.provider_log_acquisitions===0);
 ck("dedicated branch and paths",p.repository==="taco-jpg/p196-algorithm"&&p.branch==="research/serotine91-zero-following-three-verify-20261224"&&p.directory==="research/checkpoints/serotine91-zero-following-three-verification-20261224"&&p.workflow_path===".github/workflows/serotine91-zero-following-three.yml");
 ck("primary genuine custody carrier",p.proposed_primary_parent==="b58f695bf45521ae0d488f3d48eeaf3f8440b993"&&same(p.proposed_additional_commit_parents,[]));
 const rename={"prepare_cohort.py":"prepare_zero_following.py","q5_nine_cohort_gate.py":"zero_following_three_gate.py","workflow.template.yml":"workflow.template.yml","export_console_evidence.py":"export_console_evidence.py","save_job_outcomes.py":"save_job_outcomes.py","cohort_binding.py":"repeat_zero_binding.py"};
 const positions=(s,w)=>{let a=[],i=0;while((i=s.indexOf(w,i))>=0){a.push(i);i+=w.length;}return a;},recipeCounts={};
 for(const [oldName,newName]of Object.entries(rename)){
  const recipes=oldName==="cohort_binding.py"?derive.original_adapter_recipes:derive.control_recipes[oldName];recipeCounts[newName]=recipes.length;
  ck("retained control "+oldName,B("history/baseline-controls/"+oldName)===baseBody(oldName));
  let current=baseBody(oldName);
  for(const [i,r]of recipes.entries()){const a=positions(current,r.before);ck("forward "+newName+" "+i,same(a,r.match_offsets_before)&&a.length===r.occurrences);current=current.split(r.before).join(r.after);ck("result spans "+newName+" "+i,same(a.map((at,j)=>at+j*(r.after.length-r.before.length)),r.match_offsets_after)&&r.match_offsets_after.every(at=>current.slice(at,at+r.after.length)===r.after));}
  ck("whole forward "+newName,current===B(newName),P(current));
  for(const [i,r]of [...recipes].reverse().entries()){ck("inverse "+newName+" "+i,r.match_offsets_after.every(at=>current.slice(at,at+r.after.length)===r.after));for(const at of [...r.match_offsets_after].reverse())current=current.slice(0,at)+r.before+current.slice(at+r.after.length);}
  ck("whole inverse "+newName,current===baseBody(oldName));
 }
 ck("recipe vector",same(recipeCounts,{"prepare_zero_following.py":21,"zero_following_three_gate.py":20,"workflow.template.yml":9,"export_console_evidence.py":6,"save_job_outcomes.py":1,"repeat_zero_binding.py":33}),recipeCounts);


 const native=B("successor_gate.py"),runtime=B("consumer_runtime_hydrate.py"),policy=B("lean_source.py"),prepare=B("prepare_zero_following.py"),driver=B("zero_following_three_gate.py"),adapter=B("repeat_zero_binding.py"),exporter=B("export_console_evidence.py");
 for(const n of ["successor_gate.py","consumer_runtime_hydrate.py","lean_source.py","FOUNDATION_ORIGIN.json"])ck("whole inherited "+n,B(n)===baseBody(n),P(B(n)));
 ck("native helper exact",P(native).bytes===29007&&P(native).sha256==="a886eb2ec4935460c3bef58971f466972548f29e098674d35d2570b0a880b7c6");
 ck("runtime and policy exact",P(runtime).sha256==="801f30263b990f5135886bec4e8a0e36933c9aebaa37c5d94504869050495867"&&P(policy).sha256==="95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764");
 const FOUNDATION="P196.Foundations.LychrelDigitSums",REPEAT="P196.Direct196Nongrowth.ElevenFiveFourFiveRepeatZero";
 const names=["ElevenFiveFourFiveRepeatZeroCenterGap","ElevenFiveFourFiveRepeatZeroIncoming","ElevenFiveFourZeroPreviousQColumnFilter"],modules=names.map(n=>"P196.Direct196Nongrowth."+n);
 const counts=[1,2,1],packetBlobs=["18a994c8e8afd61b9762fb259c81df9f3df56d0f","a3d785682db57fa2aa6fd33311d7f2e4b5e90de2","766d9b7bbbed4254ea7523bc344395d032c3a2b0"],reviewBlobs=["c0c4eb87052ffc809e3e6ff887677f6dee7a7462","845dd9e8616efeecf3ba0b68aec35cc82e45fa26","eb15cba6db1dad9babc0250268c32d5c738ad98e"];
 ck("fixed target order",same(spec.modules.map(r=>r.module),modules)&&same(spec.modules.map(r=>r.endpoints.length),counts));
 const expectations=JSON.parse(prepare.match(/^REVIEW_EXPECTATIONS = (.+)$/m)[1]);
 for(let i=0;i<3;i++){
  const short=names[i],row=spec.modules[i],prefix="targets/"+short+"/",sp=JSON.parse(B(prefix+"SOURCE_PACKET.json")),rp=JSON.parse(B(prefix+"support_source_review.json")),meta=J(prefix+"ENDPOINTS.json"),original=J(prefix+"ORIGINAL_ENDPOINTS.json"),src=B("sources/"+short+".lean.txt"),audit=B("audits/"+short+".lean.txt");
  const body=x=>typeof x==="string"?x:x.content;
  ck("source authority "+short,P(B(prefix+"SOURCE_PACKET.json")).git_blob===packetBlobs[i]&&P(B(prefix+"support_source_review.json")).git_blob===reviewBlobs[i]);
  ck("source and audit literal packet bytes "+short,body(sp.files[short+".lean.txt"])===src&&body(sp.files["ImportedAudit.lean.txt"])===audit);
  ck("review source/audit identity "+short,same(rp.source,P(src))&&same(rp.audit,P(audit)));
  ck("preparer exact current review status/count "+short,same(expectations[i],[rp.status,rp.check_count]));
  ck("original metadata preserved "+short,body(sp.files["ENDPOINTS.json"])===B(prefix+"ORIGINAL_ENDPOINTS.json"));
  ck("whole intended types preserved "+short,same(meta.type_examples,original.type_examples||original.full_examples)&&same(meta.endpoints,original.endpoints));
  ck("current metadata row binding "+short,["module","endpoints","audit_header","type_examples","audit_layout"].every(k=>same(row[k],meta[k])));
  ck("audit header from literal audit "+short,meta.audit_header===audit.slice(0,audit.indexOf("example\n"))&&meta.audit_layout==="batched");
  ck("native audit renderer "+short,audit===meta.audit_header+meta.type_examples.join("\n")+"\n"+meta.endpoints.map(n=>"#print axioms "+n+"\n").join(""));
  ck("canonical audit renderer "+short,audit===meta.audit_header+meta.type_examples.map(x=>x.trimEnd()).join("\n\n")+"\n\n"+meta.endpoints.map(n=>"#print axioms "+n+"\n").join(""));
  ck("source row and audit row exact "+short,row.source_bytes===P(src).bytes&&row.source_sha256===P(src).sha256&&row.audit_bytes===P(audit).bytes&&row.audit_sha256===P(audit).sha256);
  ck("literal imports "+short,same([...src.matchAll(/^import ([^\n]+)/gm)].map(x=>x[1]),i===1?[REPEAT]:[FOUNDATION])&&same(row.imports,i===1?[REPEAT]:[FOUNDATION]));
  ck("source origin no invented commit "+short,row.original_source_commit===null&&row.source_origin.packet_blob===packetBlobs[i]&&row.source_origin.review_blob===reviewBlobs[i]&&same(row.source_origin,spec.source_origins[row.module]));
 }
 ck("exact two old modules",same(Object.keys(spec.dependencies),[FOUNDATION,REPEAT])&&same(spec.dependencies[REPEAT],bound.identity));
 ck("exact full4 distinct endpoints",new Set(spec.modules.flatMap(r=>r.endpoints)).size===4);


 const approval=JSON.parse(input.rootAcceptanceRaw),approved=Object.values(approval.accepted),chosen=approved.find(x=>x.module===REPEAT),original=J("original-repeat-zero/root_result.json"),result=J("original-repeat-zero/module_result.json"),oldControl=J("original-repeat-zero/prepared_control.json"),oldRow=J("original-repeat-zero/module_control.json"),expectedRow=J("repeat-zero/EXPECTED_ROW.json"),dep=J("original-repeat-zero/dependency_reuse.json"),origin=J("FOUNDATION_ORIGIN.json");
 ck("independent immutable Root acceptance raw",B("original-repeat-zero/root_acceptance.json")===input.rootAcceptanceRaw&&P(input.rootAcceptanceRaw).git_blob==="59517667f8a62c16aa9486ac7023b0c05c0d1ca0");
 ck("genuine five-module original context",bound.source_candidate==="4745e0a6c18319c934634f1482749f4b6c4d6b89"&&bound.carrier===p.proposed_primary_parent&&bound.workflow_run==="51901177548"&&bound.original_job===160464767267&&bound.original_attempt===1);
 ck("verbatim accepted original selected entry",same(bound.original_accepted_import,chosen)&&chosen.original_index===3&&chosen.native_reruns===0&&chosen.proof_reruns===0);
 ck("whole original five ordered modules and full8",same(original.accepted_modules.map(x=>x.module),bound.original_batch_modules)&&same(oldControl.modules.map(x=>x.module),bound.original_batch_modules)&&same(bound.original_endpoint_counts,[1,1,2,2,2])&&original.endpoints.length===8&&original.native_processes===15);
 ck("original driver and prepared control identity",result.driver_sha256==="4e94a5203b01edbeab698e7280cb6be75c7ad77452f0a68f54378099704c61cd"&&result.control_sha256===P(B("original-repeat-zero/prepared_control.json")).sha256&&same(oldControl.modules[3],expectedRow)&&same(oldRow,expectedRow));
 const roles={source:"source.lean.txt",audit:"audit.lean.txt",module_result:"module_result.json",root_result:"root_result.json",module_control:"module_control.json",prepared_control:"prepared_control.json",dependency_reuse:"dependency_reuse.json",compile:"compile.json",compile_log:"compile_log.log",replay:"replay.json",replay_log:"replay_log.log",audit_record:"audit_record.json",audit_log:"audit_log.log",runtime_receipt:"runtime_receipt.json",root_acceptance:"root_acceptance.json"};
 ck("all16 roles including original object descriptor",Object.keys(bound.files).length===16&&Object.keys(roles).length===15);
 for(const [role,name]of Object.entries(roles))ck("original raw role "+role,same(P(B("original-repeat-zero/"+name)),id(bound.files[role])));
 ck("original object exactly bound to Root approval",same(id(bound.files.object),chosen.object)&&bound.object_bytes===1785360&&bound.files.object.git_blob==="1eff3a0a9043baada9c1e19a1241883bbe884cf3");
 ck("original full2 audited types and imports",same(expectedRow.type_examples,chosen.full_types)&&same(expectedRow.endpoints,chosen.endpoints)&&same(expectedRow.imports,[FOUNDATION])&&B("original-repeat-zero/audit.lean.txt")===expectedRow.audit_header+expectedRow.type_examples.join("\n")+"\n"+expectedRow.endpoints.map(x=>"#print axioms "+x+"\n").join(""));
 ck("original accepted prefix retained exactly",same(bound.original_accepted_prefix,chosen.prior_accepted_original_targets)&&same(dep.accepted_prior_targets,bound.original_accepted_prefix)&&bound.original_accepted_prefix.length===3);
 ck("old dependencies and toolchain unchanged",same(dep.original_dependencies,oldControl.dependencies)&&same(oldControl.dependencies[FOUNDATION],spec.dependencies[FOUNDATION])&&same(oldControl.runtime,spec.runtime)&&oldControl.toolchain===spec.toolchain&&oldControl.checker_commit===spec.checker_commit);
 for(let i=0;i<5;i++){
  const r=original.accepted_modules[i],a=approved.find(x=>x.module===r.module),row=oldControl.modules[i];
  ck("original accepted row "+i,a.original_index===i&&a.source.sha256===r.source_sha256&&a.object.sha256===r.object_sha256&&a.result.sha256===r.result_sha256&&same(a.records,r.records)&&same(a.full_types,row.type_examples)&&same(a.endpoints,row.endpoints)&&row.endpoints.length===bound.original_endpoint_counts[i]);
  ck("original three successful stages "+i,r.records.length===3&&same(r.records.map(x=>x.stage),["compile","replay","audit"])&&r.records.every(x=>x.status==="PASS"&&x.exit_code===0&&x.object_sha256===r.object_sha256&&x.source_sha256===r.source_sha256&&same(x.limits,{memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200})&&x.LEAN_NUM_THREADS==="1")&&r.native_processes===3&&r.dependency_compilations===0&&r.dependency_replays===0);
 }
 for(const [i,role]of ["compile","replay","audit_record"].entries())ck("selected actual stage record "+role,same(J("original-repeat-zero/"+roles[role]),chosen.records[i]));
 ck("selected same object for replay and audit",chosen.records.slice(1).every(x=>x.input_object_sha256===chosen.object.sha256));
 ck("only Foundation and RepeatZero copied",same(bound.restoration_scope.restored_modules,[FOUNDATION,REPEAT])&&bound.restoration_scope.original_prefix_objects_restored===false&&same(bound.restoration_scope.semantic_source_imports,[FOUNDATION])&&bound.native_reruns===0);
 ck("Foundation accepted descriptor retained",same(origin.accepted_identity,spec.dependencies[FOUNDATION])&&origin.carrier==="17b2cf7b36f12dc5536cda75ca7510ac842755c3");
 const oldHydration=J("original-repeat-zero/runtime_receipt.json");
 ck("exact accepted runtime hydration no old native",oldHydration.artifact_id===17786433755&&oldHydration.workflow_run===51633588102&&oldHydration.manifest_sha256===spec.runtime.manifest_sha256&&oldHydration.export_receipt_sha256===spec.runtime.export_receipt_sha256&&oldHydration.native_processes_launched===0&&oldHydration.runtime_builds===0&&oldHydration.p196_compilations===0&&oldHydration.p196_replays===0);


 const prepared=J("PREPARATION_FILE_MAP.json"),shortPin=t=>{const q=P(t);return{bytes:q.bytes,sha256:q.sha256};},dump=x=>JSON.stringify(x,null,2)+"\n";
 const selectedReceipt={status:"EXACT_ORIGINAL_REPEAT_ZERO_FULL2_BATCH_CONTEXT_VALIDATED_COPY_ONLY",module:REPEAT,identity:bound.identity,source_candidate:bound.source_candidate,workflow_run:bound.workflow_run,original_batch_index:bound.original_batch_index,original_batch_modules:bound.original_batch_modules,original_endpoint_counts:bound.original_endpoint_counts,original_accepted_prefix:bound.original_accepted_prefix,restored_modules:[FOUNDATION,REPEAT],original_files:Object.fromEntries(Object.entries(bound.files).map(([role,x])=>[role,id(x)])),native_processes:0,dependency_compilations:0,dependency_replays:0};
 const foundationReceipt={status:"EXACT_ORIGINAL_FOUNDATION_GIT_BLOBS_COPIED_NO_NATIVE",carrier:origin.carrier,files:[".lean",".olean",".trace"].map(suffix=>({suffix,...id(origin.material[suffix])})),native_processes:0,dependency_compilations:0,dependency_replays:0,provider_proof_archives_downloaded:0};
 ck("independent selected copy receipt",dump(selectedReceipt)===prepared.selected_receipt.raw&&same(P(dump(selectedReceipt)),prepared.selected_receipt.pin));
 ck("independent Foundation copy receipt",dump(foundationReceipt)===prepared.foundation_receipt.raw&&same(P(dump(foundationReceipt)),prepared.foundation_receipt.pin));
 const staged={},put=(path,t)=>{ck("unique staged path "+path,!(path in staged));staged[path]=shortPin(t);},putDescriptor=(path,d)=>{ck("unique exact descriptor path "+path,!(path in staged));staged[path]={bytes:d.bytes,sha256:d.sha256};};
 for(const name of ["zero_following_three_gate.py","successor_gate.py","consumer_runtime_hydrate.py","lean_source.py","repeat_zero_binding.py"])put(name,B(name));
 for(const row of spec.modules){const short=row.module.split(".").pop();put("work/"+row.module.replaceAll(".","/")+".lean",B("sources/"+short+".lean.txt"));put(row.audit_path,B(row.audit_path));for(const n of ["SOURCE_PACKET.json","ENDPOINTS.json","support_source_review.json"])put("provenance/targets/"+short+"/"+n,B("targets/"+short+"/"+n));}
 for(const suffix of [".lean",".olean",".trace"])putDescriptor("work/"+FOUNDATION.replaceAll(".","/")+suffix,origin.material[suffix]);
 for(const [role,suffix]of [["source",".lean"],["object",".olean"]])putDescriptor("work/"+REPEAT.replaceAll(".","/")+suffix,bound.files[role]);
 for(const [role,n]of Object.entries(roles))if(role!=="source")put("provenance/repeat-zero/"+role,B("original-repeat-zero/"+n));
 for(const name of ["input.json","FOUNDATION_ORIGIN.json","repeat-zero/EXPECTED_ROW.json"])put("provenance/"+name,B(name));
 put("provenance/REPEAT_ZERO_COPY_RECEIPT.json",dump(selectedReceipt));put("provenance/FOUNDATION_COPY_RECEIPT.json",dump(foundationReceipt));
 const sortedStaged=Object.fromEntries(Object.keys(staged).sort().map(k=>[k,staged[k]]));
 ck("complete independently rebuilt 44 prepared members",Object.keys(staged).length===44&&same(sortedStaged,prepared.files)&&same(sortedStaged,control.files));
 const rebuilt={schema:"p196-r91-zero-following-three-control-v1",status:spec.status,modules:spec.modules,dependencies:spec.dependencies,accepted_repeat_zero:bound,toolchain:spec.toolchain,checker_commit:spec.checker_commit,runtime:spec.runtime,source_origins:spec.source_origins,dependency_compilations:0,dependency_replays:0,files:sortedStaged};
 ck("byte-exact independently serialized prepared control",dump(rebuilt)===B("PREPARED_CONTROL_REPRODUCED.json")&&same(P(dump(rebuilt)),p.expected_prepared_control),P(dump(rebuilt)));
 const manifest=J("payload_manifest.json"),manifestFiles=Object.fromEntries(Object.entries(f).filter(([path])=>path!=="payload_manifest.json").map(([path,v])=>[path,{bytes:v.bytes,sha256:v.sha256}]));
 ck("complete exact 67 manifest members plus self",Object.keys(manifest.files).length===67&&same(manifest.files,manifestFiles)&&same(manifest.scope,expectedScope)&&same(P(B("payload_manifest.json")),p.manifest));
 const rendered=B("workflow.template.yml").replaceAll("__PAYLOAD_MANIFEST_SHA256__",p.manifest.sha256).replaceAll("__PREPARED_CONTROL_SHA256__",p.expected_prepared_control.sha256);
 ck("exact installed workflow candidate bytes",rendered===p.workflow.content&&same(P(rendered),id(p.workflow))&&!rendered.includes("__PAYLOAD_")&&!rendered.includes("__PREPARED_"),P(rendered));


 const nodes={};for(const path of Object.keys(f)){let a=path.split("/"),n=nodes;for(const d of a.slice(0,-1))n=n[d]||(n[d]={});n[a.at(-1)]={blob:f[path].git_blob};}
 const trees={};function treeOf(node,path){const entries=Object.keys(node).map(name=>node[name].blob?{name,type:"blob",sha:node[name].blob}:{name,type:"tree",sha:treeOf(node[name],path?path+"/"+name:name)}).sort((a,b)=>{const x=a.name+(a.type==="tree"?"/":""),y=b.name+(b.type==="tree"?"/":"");return x<y?-1:x>y?1:0;});let bytes=[];for(const e of entries)bytes.push(...utf8((e.type==="tree"?"40000":"100644")+" "+e.name+"\0"),...e.sha.match(/../g).map(x=>parseInt(x,16)));const hash=sha1([...utf8("tree "+bytes.length+"\0"),...bytes]);trees[path]={sha:hash,entries};return hash;}
 const rootTree=treeOf(nodes,"");
 ck("independent complete Git payload tree",rootTree===p.computed_payload_tree&&rootTree==="8c1aaf2573f87508b27d5d68262435d3b5946d74"&&same(trees,p.computed_trees),{root:rootTree,trees:Object.keys(trees).length,files:Object.keys(f).length});
 const funcs=s=>{const a=[...s.matchAll(/^(?:def|class) ([A-Za-z_][A-Za-z_0-9]*)[^\n]*\n|^if __name__[^\n]*/gm)],o={};for(let i=0;i<a.length;i++)if(a[i][0].startsWith("def "))o[a[i][1]]=s.slice(a[i].index,i+1<a.length?a[i+1].index:s.length).trimEnd();return o;},unchanged=[];
 for(const [oldName,newName]of [["prepare_cohort.py","prepare_zero_following.py"],["q5_nine_cohort_gate.py","zero_following_three_gate.py"],["export_console_evidence.py","export_console_evidence.py"],["cohort_binding.py","repeat_zero_binding.py"]]){const oldFuncs=funcs(baseBody(oldName)),newFuncs=funcs(B(newName));for(const [n,rawFunc]of Object.entries(oldFuncs))if(rawFunc===newFuncs[n]){unchanged.push(newName+":"+n);ck("unchanged inherited function "+newName+":"+n,true,P(rawFunc));}}
 ck("nineteen unchanged inherited functions",unchanged.length===19,unchanged);
 const stageSpan=s=>s.slice(s.indexOf('            records.append(h.run_stage("compile",'),s.indexOf('            result = {'));
 ck("whole native stage block unchanged",stageSpan(driver)===stageSpan(baseBody("q5_nine_cohort_gate.py"))&&stageSpan(driver).length===975,P(stageSpan(driver)));
 const neededPrepare=["set(manifest['files'])|{'payload_manifest.json'}","engine.NATIVE_PROCESSES==0","adapter.validate_repeat_zero(spec,originals,expected_repeat_zero,engine.parse_axioms)","pin(raw)['sha256']==args.expected_control","not output.exists()","NoRedirect()","base64.b64decode","validate=True","0<=descriptor['bytes']<=32*1024*1024","GITHUB_REF_NAME","spec['dependencies'][REPEAT_ZERO]==binding['identity']"];
 for(const x of neededPrepare)ck("preparer guard "+x,prepare.includes(x));
 ck("exact original adapter data-only imports",same([...adapter.matchAll(/^import ([^\n]+)/gm)].map(x=>x[1]),["hashlib","json","math"])&&!/\b(subprocess|os\.system|Popen|urlopen|requests\.)\b/.test(adapter));
 ck("adapter binds all original approval rows and prefix",adapter.includes("for index,(entry,row,item) in enumerate(zip(entries,control['modules'],root['accepted_modules'])):")&&adapter.includes("entry['prior_accepted_original_targets']==expected_prefix")&&adapter.includes("entry[key]==pin(raw)")&&adapter.includes("entry==bound['original_accepted_import']"));
 const neededDriver=['actual != set(control["files"]) | {"control.json"}','len(closure) == 5','set(MODULES) | {FOUNDATION, REPEAT_ZERO}','h.NATIVE_PROCESSES == 9','result["native_processes"] == 3','h.NATIVE_PROCESSES == 0','if args.prepare_only:','not obj.exists()','h.check_snapshots(snapshots)','h.validate_runtime(args, control)','LEAN_NUM_THREADS="1"','os.sched_setaffinity','"accepted_modules": accepted'];
 for(const x of neededDriver)ck("execution guard "+x,driver.includes(x));
 ck("preflight returns before hosted native runtime",driver.indexOf("if args.prepare_only:")<driver.indexOf("h.validate_runtime(args, control)")&&driver.slice(driver.indexOf("if args.prepare_only:"),driver.indexOf("h.validate_runtime(args, control)")).includes("return 0"));
 ck("compile loop only exact new rows",driver.includes("for index, row in enumerate(rows):")&&JSON.parse(driver.match(/^MODULES = (.+)$/m)[1]).join("|")===modules.join("|")&&same(JSON.parse(driver.match(/^COUNTS = (.+)$/m)[1]),counts));
 ck("workflow explicit bash pipefail semantics",rendered.includes("defaults:\n  run:\n    shell: bash\n")&&rendered.includes("permissions:\n  contents: read\n  actions: read\n")&&!rendered.includes("contents: write"));
 ck("workflow isolated trigger and no concurrent cancellation",rendered.includes("branches: ["+p.branch+"]")&&rendered.includes("cancel-in-progress: false")&&!rendered.includes("workflow_dispatch:"));
 ck("workflow pinned actions and no persistent credentials",rendered.includes("actions/checkout@11bd71901bbe5b1630ceea73d27597364c9af683")&&rendered.includes("actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02")&&rendered.includes("persist-credentials: false"));
 ck("workflow mandatory exact prepare preflight then native",rendered.indexOf("id: prepare")<rendered.indexOf("id: runtime")&&rendered.indexOf("id: runtime")<rendered.indexOf("id: native")&&rendered.includes("--prepare-only")&&positions(rendered,p.expected_prepared_control.sha256).length===3);
 ck("runtime only accepted artifact hydration",rendered.includes("/actions/artifacts/17786433755/zip")&&rendered.includes("consumer_runtime_hydrate.py")&&!rendered.includes("lake build")&&!rendered.includes("pip install"));
 ck("failure outcome and partial evidence always preserved",positions(rendered,"if: always()").length===3&&rendered.includes("save_job_outcomes.py")&&rendered.includes("export_console_evidence.py")&&driver.includes('"completed_records": records'));
 ck("no controller or adapter writes a Git ref",![prepare,driver,adapter,exporter,B("save_job_outcomes.py")].some(s=>/git push|git\/refs|create_ref|update_ref|refs\/heads\/main/.test(s)));


 const findings=[
  {topic:"Scope",result:"Exactly three new modules, four full endpoint audits, nine new native stages, two copied old modules and reachable project closure five."},
  {topic:"Source authority",result:"Each immutable source packet, independent source review, source body, full audit and normalized metadata is bound literally. Source-review verdicts do not assert native acceptance."},
  {topic:"Accepted baseline",result:"The complete 52-file baseline pin map and six original raw controls remain preserved. All six forward recipes reverse to those exact original bytes."},
  {topic:"Executable delta",result:"Recipe counts are 21/20/9/6/1/33 for preparer/driver/workflow/exporter/recorder/adapter. Nineteen inherited function spans and the 975-byte native-stage block remain byte-identical."},
  {topic:"Native engine",result:"The entire existing 29007-byte stage helper, runtime hydrator and source policy are unchanged. No resource, heartbeat, checker, axiom or source-policy relaxation is introduced."},
  {topic:"Genuine original context",result:"RepeatZero is original index three of the accepted five-module run. Original order, counts 1/1/2/2/2, fifteen stage records, all five Root decisions and the three-element accepted prefix are retained."},
  {topic:"Copy-only restoration",result:"Only Foundation and RepeatZero source/object material is staged. The three original prefix object identities are validated without staging or rerunning them; RepeatZero imports only Foundation."},
  {topic:"Original object authority",result:"The RepeatZero object pin is the exact Root-approved 1785360-byte original. This reviewer did not reacquire or execute its body. Hosted preparation must fetch and validate every complete raw blob before new proof execution."},
  {topic:"Root decision",result:"The exact independently fetched 59517667 acceptance bytes match the embedded authority. The adapter validates that decision and issues no replacement acceptance."},
  {topic:"Full intended types",result:"Original descriptive metadata is retained. Current normalization preserves every type example and endpoint; native and canonical audit renderers yield identical literal audit files."},
  {topic:"Prepared control",result:"Independent reconstruction yields exactly 44 staged members and byte-identical 46926-byte prepared control b3c0a6e0. Both original copy receipts are independently serialized."},
  {topic:"Payload membership",result:"Manifest has exactly 67 entries plus itself, totaling 68 payload files. Any publication, review or Root metadata must be installed outside that directory."},
  {topic:"Tree and workflow",result:"All leaves and eleven Git trees reconstruct 8c1aaf25. Rendered workflow is exactly 5023 bytes/f8dd7ea6, with the frozen manifest and prepared-control hashes."},
  {topic:"Failure propagation",result:"Explicit bash shell retains pipefail semantics for tee pipelines. Failed preparation or preflight blocks later native steps; always-run outcome recording, exporter and artifact upload preserve partial evidence."},
  {topic:"Permissions and isolation",result:"The workflow has read-only contents/actions permissions, a dedicated push branch, fixed path scope, pinned actions, disabled persisted credentials and no concurrency cancellation."},
  {topic:"Hosted preflight",result:"Exact payload membership, fresh output, safe paths, bounded no-redirect Git reads, source/review pins and policy checks precede runtime proof execution. Generated Python has not been executed by this review."},
  {topic:"New-proof execution",result:"Driver traverses only the fixed three new rows. It requires absent new objects, compiles with strict warnings, replays the same object, performs the complete imported audit, and preserves snapshots and runtime identities."},
  {topic:"Evidence acquisition",result:"This review used immutable source/custody blobs. No original provider archive or provider job log was acquired; no old proof was compiled or replayed."},
  {topic:"Activation boundary",result:"Proposal remains inactive with no candidate or ref mutation. Actual candidate publication/readback and Root fresh activation guards remain separate."},
  {topic:"Method limits",result:"Independent JavaScript byte, structure, context, serialization and Git-tree checks plus source-level controller inspection passed. No Python AST run, Lean run, checker run, performance result or new mathematical acceptance is claimed."}
 ];
 return {schema:"p196-support-independent-controller-review-v1",status:"PASS_INDEPENDENT_CONTROLLER_PROPOSAL_NATIVE_PENDING",reviewer:"support_witness_lean",check_count:checks.length,finding_count:findings.length,proposal:P(input.proposalRaw),baseline:P(input.baselineRaw),root_acceptance:P(input.rootAcceptanceRaw),repository:p.repository,directory:p.directory,branch:p.branch,workflow_path:p.workflow_path,primary_parent:p.proposed_primary_parent,additional_parents:p.proposed_additional_commit_parents,scope:expectedScope,prepared_control:P(dump(rebuilt)),manifest:p.manifest,workflow:P(rendered),payload_tree:rootTree,payload_file_count:68,git_tree_count:Object.keys(trees).length,source_authorities:spec.modules.map(row=>({module:row.module,endpoints:row.endpoints,source:{bytes:row.source_bytes,sha256:row.source_sha256},audit:{bytes:row.audit_bytes,sha256:row.audit_sha256},origin:row.source_origin})),original_repeat_zero:{module:REPEAT,source_candidate:bound.source_candidate,carrier:bound.carrier,run:bound.workflow_run,index:3,original_modules:bound.original_batch_modules,original_endpoint_counts:bound.original_endpoint_counts,prefix:bound.original_accepted_prefix,object:id(bound.files.object)},inherited_functions:unchanged,recipe_counts:recipeCounts,checks,findings,corrections_requested:[],hosted_python_prepare_and_preflight_required:true,native_executions:0,old_native_executions:0,provider_original_acquisitions:0,ref_mutations:0,acceptance_credit:0,limitations:["Proposal-only review; inactive candidate binding remains separate.","Original accepted object body is descriptor-bound here and must be fully verified by the hosted preparer.","All code execution in this review was pure data-only JavaScript; no generated Python/native execution."]};
}
return reviewZeroFollowingController(input);
