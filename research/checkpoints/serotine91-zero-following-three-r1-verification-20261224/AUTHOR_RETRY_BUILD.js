
function utf8(s){const a=[];for(const c of s){const n=c.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>6),128|(n&63));else if(n<65536)a.push(224|(n>>12),128|((n>>6)&63),128|(n&63));else a.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return a;}
function b64decode(s){const tab="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",a=[];let n=0,b=0;for(const c of s){const v=tab.indexOf(c);if(v<0)continue;n=(n<<6)|v;b+=6;if(b>=8){b-=8;a.push((n>>b)&255);}}return a;}
function padded(a){const z=a.slice(),n=z.length;z.push(128);while(z.length%64!==56)z.push(0);const h=Math.floor(n/536870912),l=(n*8)>>>0;for(let i=3;i>=0;i--)z.push((h>>>(i*8))&255);for(let i=3;i>=0;i--)z.push((l>>>(i*8))&255);return z;}
const hex32=n=>(n>>>0).toString(16).padStart(8,"0"),rotr=(n,k)=>(n>>>k)|(n<<(32-k));
function sha256(a){const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];let H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];const z=padded(a);for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+4*i]<<24)|(z[o+4*i+1]<<16)|(z[o+4*i+2]<<8)|z[o+4*i+3];for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(rotr(x,7)^rotr(x,18)^(x>>>3))+w[i-7]+(rotr(y,17)^rotr(y,19)^(y>>>10)))|0;}let [a,b,c,d,e,f,g,h]=H;for(let i=0;i<64;i++){const t1=(h+(rotr(e,6)^rotr(e,11)^rotr(e,25))+((e&f)^(~e&g))+K[i]+w[i])|0,t2=((rotr(a,2)^rotr(a,13)^rotr(a,22))+((a&b)^(a&c)^(b&c)))|0;h=g;g=f;f=e;e=(d+t1)|0;d=c;c=b;b=a;a=(t1+t2)|0;}H=H.map((v,i)=>(v+[a,b,c,d,e,f,g,h][i])|0);}return H.map(hex32).join("");}
function sha1(a){let H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];const z=padded(a),rol=(x,n)=>(x<<n)|(x>>>(32-n));for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+i*4]<<24)|(z[o+i*4+1]<<16)|(z[o+i*4+2]<<8)|z[o+i*4+3];for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[a,b,c,d,e]=H;for(let i=0;i<80;i++){const f=i<20?((b&c)|(~b&d)):i<40?(b^c^d):i<60?((b&c)|(b&d)|(c&d)):(b^c^d),k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6,t=(rol(a,5)+f+e+k+w[i])|0;e=d;d=c;c=rol(b,30);b=a;a=t;}H=H.map((x,i)=>(x+[a,b,c,d,e][i])|0);}return H.map(hex32).join("");}
function gitBlob(a){return sha1([...utf8("blob "+a.length+"\0"),...a]);}


function reproduceZeroFollowingPreparation(payload,spec,options) {
 function P(raw){const b=utf8(raw);return {bytes:b.length,sha256:sha256(b),git_blob:gitBlob(b)};}
 const B=x=>typeof x==="string"?x:x.content;
 const clone=x=>JSON.parse(JSON.stringify(x));const staged={};
 const stage=(path,rawOrPin)=>{
  if(staged[path])throw Error("Duplicate staged path "+path);
  const p=typeof rawOrPin==="string"?P(rawOrPin):rawOrPin;
  staged[path]={bytes:p.bytes,sha256:p.sha256};
 };
 const save=v=>JSON.stringify(v,null,2)+"\n";
 const binding=spec[options.bindingKey],module=binding.module;
 for(const name of [options.driver,"successor_gate.py","consumer_runtime_hydrate.py","lean_source.py",options.adapter])stage(name,B(payload[name]));
 for(const row of spec.modules){
  const short=row.module.split(".").pop();
  stage("work/"+row.module.replaceAll(".","/")+".lean",B(payload["sources/"+short+".lean.txt"]));
  stage(row.audit_path,B(payload[row.audit_path]));
  for(const name of ["SOURCE_PACKET.json","ENDPOINTS.json","support_source_review.json"]){
   const relative="targets/"+short+"/"+name;stage("provenance/"+relative,B(payload[relative]));
  }
 }
 const origin=JSON.parse(B(payload["FOUNDATION_ORIGIN.json"])),copied=[];
 for(const suffix of [".lean",".olean",".trace"]){
  const d=origin.material[suffix];stage("work/P196/Foundations/LychrelDigitSums"+suffix,d);
  copied.push({suffix,bytes:d.bytes,sha256:d.sha256,git_blob:d.git_blob});
 }
 for(const [role,suffix]of [["source",".lean"],["object",".olean"]])stage("work/"+module.replaceAll(".","/")+suffix,binding.files[role]);
 for(const [role,d]of Object.entries(binding.files))if(!["source","object"].includes(role))stage("provenance/"+options.oldFolder+"/"+role,d);
 for(const name of ["input.json","FOUNDATION_ORIGIN.json",options.oldFolder+"/EXPECTED_ROW.json"])stage("provenance/"+name,B(payload[name]));
 let receipt;
 const originalPins=Object.fromEntries(Object.entries(binding.files).map(([k,d])=>[k,{bytes:d.bytes,sha256:d.sha256,git_blob:d.git_blob}]));
 if(options.kind==="baseline"){
  receipt={status:"EXACT_ORIGINAL_INLET_R1_FULL2_VALIDATED_COPY_ONLY",module,
   identity:binding.identity,source_candidate:binding.source_candidate,workflow_run:String(binding.workflow_run),
   original_files:originalPins,native_processes:0,dependency_compilations:0,dependency_replays:0};
 } else {
  receipt={status:"EXACT_ORIGINAL_REPEAT_ZERO_FULL2_BATCH_CONTEXT_VALIDATED_COPY_ONLY",module,
   identity:binding.identity,source_candidate:binding.source_candidate,workflow_run:String(binding.workflow_run),
   original_batch_index:3,original_batch_modules:binding.original_batch_modules,
   original_endpoint_counts:binding.original_endpoint_counts,original_accepted_prefix:binding.original_accepted_prefix,
   restored_modules:["P196.Foundations.LychrelDigitSums",module],original_files:originalPins,
   native_processes:0,dependency_compilations:0,dependency_replays:0};
 }
 const receiptRaw=save(receipt);stage("provenance/"+options.receiptName,receiptRaw);
 const foundationReceipt={status:"EXACT_ORIGINAL_FOUNDATION_GIT_BLOBS_COPIED_NO_NATIVE",carrier:origin.carrier,files:copied,
  native_processes:0,dependency_compilations:0,dependency_replays:0,provider_proof_archives_downloaded:0};
 const foundationReceiptRaw=save(foundationReceipt);stage("provenance/FOUNDATION_COPY_RECEIPT.json",foundationReceiptRaw);
 const fileMap=Object.fromEntries(Object.keys(staged).sort().map(k=>[k,staged[k]]));
 const control={schema:options.controlSchema,status:spec.status,modules:spec.modules,dependencies:spec.dependencies,
  [options.bindingKey]:binding,toolchain:spec.toolchain,checker_commit:spec.checker_commit,runtime:spec.runtime,
  source_origins:spec.source_origins,dependency_compilations:0,dependency_replays:0,files:fileMap};
 const raw=save(control);return {control,raw,pin:P(raw),files:fileMap,
  selectedReceipt:{raw:receiptRaw,pin:P(receiptRaw),value:receipt},
  foundationReceipt:{raw:foundationReceiptRaw,pin:P(foundationReceiptRaw),value:foundationReceipt}};
}


function computePayloadTree(files) {
 const dirs={"":{}},nodes={};
 for(const [path,file]of Object.entries(files)){
  if(!path||path.startsWith("/")||path.includes("\\")||path.split("/").some(x=>!x||x==="."||x===".."))throw Error("Unsafe tree path");
  const parts=path.split("/");let parent="";
  for(let i=0;i<parts.length-1;i++){
   const child=parent?parent+"/"+parts[i]:parts[i];
   dirs[parent][parts[i]]={type:"tree",path:child};dirs[child]??={};parent=child;
  }
  const name=parts.at(-1);if(dirs[parent][name])throw Error("Duplicate tree entry");
  dirs[parent][name]={type:"blob",sha:file.git_blob};
 }
 function build(path){
  const records=Object.entries(dirs[path]).map(([name,x])=>({name,type:x.type,sha:x.type==="tree"?build(x.path):x.sha}));
  records.sort((a,b)=>{const x=a.name+(a.type==="tree"?"/":""),y=b.name+(b.type==="tree"?"/":"");return x<y?-1:x>y?1:0;});
  let content=[];
  for(const x of records){
   if(!/^[0-9a-f]{40}$/.test(x.sha))throw Error("Invalid Git identity");
   content.push(...utf8((x.type==="tree"?"40000":"100644")+" "+x.name+"\0"));
   for(let i=0;i<40;i+=2)content.push(parseInt(x.sha.slice(i,i+2),16));
  }
  const sha=sha1([...utf8("tree "+content.length+"\0"),...content]);nodes[path]={sha,entries:records};return sha;
 }
 return {root:build(""),nodes};
}


function buildCenterGapRetry(input,programText) {
 const J=x=>JSON.stringify(x,null,2)+"\n";
 const clone=x=>JSON.parse(JSON.stringify(x));
 const B=x=>typeof x==="string"?x:x.content;
 const P=raw=>{const b=utf8(raw);return {bytes:b.length,sha256:sha256(b),git_blob:gitBlob(b)};};
 const checks=[];
 function C(ok,name){if(!ok)throw Error(name);checks.push(name);}
 function E(a,b,name){C(JSON.stringify(a)===JSON.stringify(b),name);}
 function matchPin(raw,expected,name){const p=P(raw);for(const k of ["bytes","sha256","git_blob"])C(p[k]===expected[k],name+" "+k);return p;}
 const expected={
  baseline:{bytes:1639674,sha256:"78e2107a28c9a74f1a0c8a6f9217aaaad34039036a921d20345d98a14ea94635",git_blob:"2bdcd83cd7aa285e58e06a6ecc18b28c1bb15c21"},
  source:{bytes:865648,sha256:"9eb3ca6598d6f8a9ba03b4febd6a52a2f4fef84f8ab6c68f5ff5c4f2036ddd4c",git_blob:"3c184c25634bb72ec99212d826f3f1ae503c842d"},
  review:{bytes:19720,sha256:"5c85fc440257b0ec7fe4f093ff69589bfab4cb9ef4be4b8fe67f2c53bcf0326d",git_blob:"a7b7501d71bd84ddf63c1c363491465ebd3f2fca"},
  failure:{bytes:765539,sha256:"37defc08bb81debfa603673aba6afe51031fa2fd001a7a2eb6c0e4a3b5554925",git_blob:"ed59617a5bea714b62ccbc1ef2e9b7626f5c498b"},
  originalControllerReview:{bytes:96659,sha256:"b5addf37e4a82028e3515344ee2d6fa6cbb403ba7af2b8bcf7a313a3f3a76c0f",git_blob:"025be1f5ed624996b5dd97f381c5bb7c82e4acb7"}
 };
 for(const key of Object.keys(expected))matchPin(input[key+"Raw"],expected[key],"Exact immutable "+key);
 const base=JSON.parse(input.baselineRaw), sourcePacket=JSON.parse(input.sourceRaw),
 review=JSON.parse(input.reviewRaw), failure=JSON.parse(input.failureRaw),
 originalControllerReview=JSON.parse(input.originalControllerReviewRaw);
 const old=Object.fromEntries(Object.entries(base.files).map(([k,v])=>[k,B(v)]));
 const files={...old},recipes=[],history={};
 C(Object.keys(old).length===68,"Complete original 68-file packet");
 for(const [name,raw]of Object.entries(old))matchPin(raw,base.files[name],"Original body "+name);
 function preserve(name){
  if(!(name in old))return;
  const dest="history/original-controller/"+name;
  if(dest in files)C(files[dest]===old[name],"Archive collision "+name);
  files[dest]=old[name];history[name]=dest;
 }
 function put(name,raw){
  C(typeof raw==="string","Text body "+name);
  if(name in old && raw!==old[name])preserve(name);
  files[name]=raw;
 }
 function replace(name,from,to,count){
  C(from!==to && from.length>0,"Nonempty exact change "+name);
  C(files[name].split(from).length-1===count,"Replacement count "+name+" "+recipes.length);
  files[name]=files[name].split(from).join(to);
  preserve(name);recipes.push({path:name,before:from,after:to,count});
 }
 const facts=clone(JSON.parse(old["BUILD_FACTS.json"]));
 facts.branch="research/serotine91-zero-following-three-r1-verify-20261224";
 facts.directory="research/checkpoints/serotine91-zero-following-three-r1-verification-20261224";
 facts.workflow_path=".github/workflows/serotine91-zero-following-three-r1.yml";
 facts.temp_prefix="r91-zero-following-three-r1";
 facts.controller_revision="R1";facts.changed_source_revision="CenterGap R2";
 facts.proposed_primary_parent="316a226c674e1b2a6190fe49c76912ece12d969c";
 facts.original_failure={...expected.failure,candidate:facts.proposed_primary_parent,run:51911898703,job:160498879486,accepted_prefix:[],new_native_executions:1,old_native_executions:0};
 facts.source_review_status="CURRENT_CENTER_R2_DELTA_AND_ORIGINAL_FULL1_REVIEWS_BOUND";
 const spec=clone(JSON.parse(old["input.json"])),originalSpec=clone(spec);
 const first=spec.modules[0], short=first.module.split(".").pop(),prefix="targets/"+short+"/";
 const newSource=B(sourcePacket.files[short+".lean.txt"]),audit=B(sourcePacket.files["ImportedAudit.lean.txt"]);
 const originalSource=old["sources/"+short+".lean.txt"],oldReview=JSON.parse(old[prefix+"support_source_review.json"]);
 C(originalSource.split("(hb : b≤1)").length-1===1,"Exactly one original private hb binder");
 C(newSource===originalSource.replace("(hb : b≤1)","(_hb : b≤1)"),"Exact one-byte private alpha repair");
 C(utf8(newSource).length===utf8(originalSource).length+1,"Source grows one byte");
 C(audit===old[first.audit_path],"Full1 audit remains exact");
 C(B(sourcePacket.files["ENDPOINTS.json"])===old[prefix+"ENDPOINTS.json"],"Operational endpoint metadata exact");
 C(B(sourcePacket.files["history/CenterR1Packet.json"])===old[prefix+"SOURCE_PACKET.json"],"Original source packet retained in repair");
 C(B(sourcePacket.files["history/OriginalThreeModuleFailure.json"])===input.failureRaw,"Full original failure retained in repair");
 for(const [name,value]of Object.entries(sourcePacket.files))if(typeof value!=="string")matchPin(B(value),value,"Repair packet member "+name);
 matchPin(newSource,review.source,"Current independent reviewed source");
 matchPin(audit,review.audit,"Current independent reviewed audit");
 E([review.status,review.check_count,review.mathematical_finding_count],
 ["PASS_EXACT_ONE_BYTE_PRIVATE_ALPHA_REPAIR_FULL1_UNCHANGED_NATIVE_PENDING",37,8],"Actual independent delta scope");
 C(review.public_statement_unchanged===true && review.public_proof_unchanged===true &&
 review.full_audit_unchanged===true && review.correction_requested===false,"Delta public API and audit flags");
 C(review.full_imported_audit===audit,"Independent full literal audit");
 E(review.prior_source,oldReview.source,"Delta original source binding");
 matchPin(old[prefix+"support_source_review.json"],review.prior_independent_review,"Original full1 source review retained");
 E([oldReview.status,oldReview.check_count,oldReview.mathematical_finding_count],
 ["PASS_SOURCE_API_MATH_NATIVE_PENDING",64,13],"Original independent full1 scope");
 C(oldReview.full_imported_example===first.type_examples[0],"Original expanded example retained");
 C(review.repair.original_failure===expected.failure.git_blob,"Current repair binds genuine failure");
 C(review.execution.host_calls===0 && review.execution.native_runs===0,"Source review is static only");


 const original=failure.original;
 C(Object.keys(original).length===31 && Object.keys(failure.absent).length===31,"Full original 31 present and 31 absent inventory");
 for(const [path,record]of Object.entries(original))matchPin(B(record),record,"Preserved original "+path);
 E(failure.accepted_prefix,[],"Original empty accepted prefix");
 C(failure.binding.candidate===facts.proposed_primary_parent && failure.binding.run===51911898703 &&
 failure.binding.job===160498879486 && failure.binding.attempt===1,"Original candidate run and job");
 C(failure.binding.compile.status==="FAIL" && failure.binding.compile.exit_code===1 &&
 failure.binding.compile.source_sha256===P(originalSource).sha256 &&
 failure.binding.compile.audit_source_sha256===P(audit).sha256,"Original failed compile exact source audit");
 C(failure.binding.compile.seconds===1.5213496869999972,"Original exact compile duration");
 C(failure.binding.raw_diagnostic.includes(":18:23: error: unused variable "+String.fromCharCode(96)+"hb"+String.fromCharCode(96)),"Observed original unused binder diagnostic");
 C(failure.binding.new_native_executions===1 && failure.binding.old_native_executions===0,"Original one new stage zero old native");
 C(failure.original_log_acquisitions===1 && failure.original_archive_acquisitions===0,"Original acquisition counters preserved");
 const opts={driver:"zero_following_three_gate.py",adapter:"repeat_zero_binding.py",
 bindingKey:"accepted_repeat_zero",oldFolder:"repeat-zero",receiptName:"REPEAT_ZERO_COPY_RECEIPT.json",
 controlSchema:"p196-r91-zero-following-three-control-v1",kind:"repeat-zero"};
 const baselinePrepared=reproduceZeroFollowingPreparation(old,originalSpec,opts);
 E(baselinePrepared.pin,base.expected_prepared_control,"Reproduce complete original prepared control");
 C(baselinePrepared.raw===B(original["r91-zero-following-three-prepare/packet/control.json"]),"Actual original prepared control byte equality");
 C(old["input.json"]===B(original["r91-zero-following-three-prepare/packet/provenance/input.json"]),"Actual original input byte equality");
 C(baselinePrepared.selectedReceipt.raw===B(original["r91-zero-following-three-prepare/packet/provenance/REPEAT_ZERO_COPY_RECEIPT.json"]),"Actual original RepeatZero copy receipt");
 C(baselinePrepared.foundationReceipt.raw===B(original["r91-zero-following-three-prepare/packet/provenance/FOUNDATION_COPY_RECEIPT.json"]),"Actual original Foundation copy receipt");
 put("sources/"+short+".lean.txt",newSource);
 put(prefix+"SOURCE_PACKET.json",input.sourceRaw);
 put(prefix+"support_source_review.json",input.reviewRaw);
 put("history/original-three-module-failure/COMPLETE_CUSTODY.json",input.failureRaw);
 put("history/original-controller/INDEPENDENT_REVIEW.json",input.originalControllerReviewRaw);
 first.source_sha256=P(newSource).sha256;first.source_bytes=P(newSource).bytes;
 const origin=clone(first.source_origin);
 Object.assign(origin,{kind:"EXACT_REVIEWED_ONE_BYTE_PRIVATE_BINDER_REPAIR",
 packet_blob:expected.source.git_blob,packet_bytes:expected.source.bytes,packet_sha256:expected.source.sha256,
 review_blob:expected.review.git_blob,review_bytes:expected.review.bytes,review_sha256:expected.review.sha256,
 source_blob:P(newSource).git_blob,prior_source_packet_blob:base.source_authorities[0].packet.git_blob,
 original_full_review_blob:base.source_authorities[0].review.git_blob});
 first.source_origin=origin;spec.source_origins[first.module]=clone(origin);
 spec.expected_branch=facts.branch;
 put("input.json",J(spec));
 for(const k of Object.keys(originalSpec))if(!["modules","source_origins","expected_branch"].includes(k))E(spec[k],originalSpec[k],"Unchanged input section "+k);
 for(let i=1;i<3;i++)E(spec.modules[i],originalSpec.modules[i],"Unchanged later row "+i);
 for(const k of Object.keys(first))if(!["source_sha256","source_bytes","source_origin"].includes(k))E(first[k],originalSpec.modules[0][k],"Unchanged first-row field "+k);
 const firstAuthority=clone(base.source_authorities[0]);
 Object.assign(firstAuthority,{status:review.status,check_count:review.check_count,mathematical_finding_count:review.mathematical_finding_count,
 packet:expected.source,review:expected.review,original_full_review:base.source_authorities[0].review});
 const authorities=[firstAuthority,...clone(base.source_authorities.slice(1))];


 const prepare="prepare_zero_following.py",driver="zero_following_three_gate.py",template="workflow.template.yml";
 replace(prepare,base.directory,facts.directory,1);
 replace(prepare,base.branch,facts.branch,1);
 replace(prepare,base.source_authorities[0].packet.git_blob,expected.source.git_blob,1);
 replace(prepare,base.source_authorities[0].review.git_blob,expected.review.git_blob,1);
 replace(prepare,'["PASS_SOURCE_API_MATH_NATIVE_PENDING",64]',
  '["PASS_EXACT_ONE_BYTE_PRIVATE_ALPHA_REPAIR_FULL1_UNCHANGED_NATIVE_PENDING",37]',1);
 const guardMarker="            for key in ('module','endpoints','audit_header','type_examples','audit_layout'): require(row[key]==metadata[key],'Complete intended type metadata differs')";
 const reviewGuard=[
 "            if index==0:",
 "                old_review_raw=payload['history/original-controller/'+prefix+'support_source_review.json']",
 "                require(pin(old_review_raw)['git_blob']=='c0c4eb87052ffc809e3e6ff887677f6dee7a7462','Original independent full1 review differs')",
 "                old_review=json.loads(old_review_raw)",
 "                require([old_review['status'],old_review['check_count'],old_review['mathematical_finding_count']]==['PASS_SOURCE_API_MATH_NATIVE_PENDING',64,13],'Original full1 review scope differs')",
 "                require(review['prior_independent_review']==pin(old_review_raw) and review['prior_source']==old_review['source'],'Repair original source/review binding differs')",
 "                require(all(old_review['audit'][k]==pin(audit)[k] for k in ('bytes','sha256','git_blob')),'Original full1 audit identity differs')",
 "                require(review['mathematical_finding_count']==8 and review['public_statement_unchanged'] is True and review['public_proof_unchanged'] is True and review['full_audit_unchanged'] is True and review['correction_requested'] is False,'Exact private alpha repair verdict differs')",
 "                require(review['full_imported_audit']==audit.decode() and old_review['full_imported_example']==row['type_examples'][0],'Complete original and current full1 type differs')",
 "                require(review['repair']['original_failure']=='ed59617a5bea714b62ccbc1ef2e9b7626f5c498b','Repair failure custody differs')",
 guardMarker].join("\n");
 replace(prepare,guardMarker,reviewGuard,1);
 replace(driver,base.branch,facts.branch,1);
 replace(driver,base.source_authorities[0].packet.git_blob,expected.source.git_blob,1);
 replace(driver,base.source_authorities[0].review.git_blob,expected.review.git_blob,1);
 replace(template,"name: Serotine91 Zero Following Three Reviewed Modules",
 "name: Serotine91 Zero Following Three R1 Reviewed Modules",1);
 replace(template,base.directory,facts.directory,5);
 replace(template,base.branch,facts.branch,1);
 replace(template,base.workflow_path,facts.workflow_path,1);
 replace(template,"r91-zero-following-three",facts.temp_prefix,25);
 replace(template,"group: serotine91-zero-following-three","group: serotine91-zero-following-three-r1",1);
 replace(template,"name: serotine91-zero-following-three-",
 "name: serotine91-zero-following-three-r1-",1);
 replace("export_console_evidence.py","P196_R91_ZERO_FOLLOWING_THREE_BYTES_V1",
 "P196_R91_ZERO_FOLLOWING_THREE_R1_BYTES_V1",1);
 replace("export_console_evidence.py","r91-zero-following-three",facts.temp_prefix,62);
 replace("save_job_outcomes.py","p196-zero-following-three-original-job-outcomes-v1",
 "p196-zero-following-three-r1-original-job-outcomes-v1",1);
 for(const name of [...new Set(recipes.map(x=>x.path))]){
  let reverse=files[name];
  for(const r of recipes.filter(x=>x.path===name).reverse()){
   C(reverse.split(r.after).length-1===r.count,"Inverse count "+name);
   reverse=reverse.split(r.after).join(r.before);
  }
  C(reverse===old[name],"Exact reverse reconstruction "+name);
 }
 function functions(raw){
  const matches=[...raw.matchAll(/^def ([A-Za-z_]\w*)\(/gm)],out={};
  for(let i=0;i<matches.length;i++){
   let end=i+1<matches.length?matches[i+1].index:raw.length;
   const guards=raw.slice(matches[i].index,end).search(/^if __name__ ==|^if __name__==/m);
   if(guards>=0)end=matches[i].index+guards;
   out[matches[i][1]]=raw.slice(matches[i].index,end);
  }return out;
 }
 const preservedFunctions=[];
 for(const name of [prepare,driver,"export_console_evidence.py"]){
  const a=functions(old[name]),b=functions(files[name]);
  E(Object.keys(a),Object.keys(b),"Same function set "+name);
  for(const fn of Object.keys(a)){
   if(name===prepare && fn==="main")continue;
   C(a[fn]===b[fn],"Identical inherited function "+name+" "+fn);
   preservedFunctions.push({path:name,function:fn,...P(a[fn])});
  }
 }
 for(const name of ["repeat_zero_binding.py","successor_gate.py","consumer_runtime_hydrate.py","lean_source.py","FOUNDATION_ORIGIN.json","repeat-zero/EXPECTED_ROW.json"])
 C(files[name]===old[name],"Whole protected file unchanged "+name);
 C(files[driver].slice(files[driver].indexOf("def main():"))===old[driver].slice(old[driver].indexOf("def main():")),"Whole native driver main unchanged");
 for(const text of ["-DwarningAsError=true","-j1",'LEAN_NUM_THREADS="1"',"h.NATIVE_PROCESSES == 9","h.require(result[\"native_processes\"] == 3"])
 C(files[driver].includes(text),"Retained native command policy "+text);
 C(files[template].includes("defaults:\n  run:\n    shell: bash\n") &&
 files[template].includes("permissions:\n  contents: read\n  actions: read\n") &&
 files[template].includes("timeout-minutes: 210"),"Unchanged explicit Bash read-only permissions job budget");
 C(files[template].includes("actions/artifacts/17786433755/zip") &&
 files[template].includes('sudo chown "$USER" /workspace/scratch/ffba608bf883'),"Exact original runtime and narrow directory setup");
 C(!files[template].includes("contents: write") && !files[template].includes("workflow_dispatch"),"No publisher or dispatch activation added");


 const metadataKeys=["module","endpoints","audit_header","type_examples","audit_layout"];
 for(let index=0;index<3;index++){
  const row=spec.modules[index],s=row.module.split(".").pop(),t="targets/"+s+"/";
  const src=files["sources/"+s+".lean.txt"],aud=files[row.audit_path],meta=JSON.parse(files[t+"ENDPOINTS.json"]);
  const sourceOrigin=JSON.parse(files[t+"SOURCE_PACKET.json"]),independent=JSON.parse(files[t+"support_source_review.json"]);
  C(src===B(sourceOrigin.files[s+".lean.txt"]),"Current source packet body "+index);
  C(aud===B(sourceOrigin.files["ImportedAudit.lean.txt"]),"Current full audit packet body "+index);
  matchPin(src,independent.source,"Independent source identity "+index);
  matchPin(aud,independent.audit,"Independent audit identity "+index);
  for(const k of metadataKeys)E(row[k],meta[k],"Complete intended metadata "+index+" "+k);
  C(row.endpoints.length===[1,2,1][index] && row.type_examples.length===[1,2,1][index],"Literal endpoint count "+index);
  C(aud===row.audit_header+row.type_examples.join("\n")+"\n"+row.endpoints.map(n=>"#print axioms "+n+"\n").join(""),"Exact batched full audit "+index);
  const actualImports=[...src.matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(m=>m[1]);
  E(actualImports,row.imports,"Literal source imports "+index);
  C(!/\b(sorry|admit|axiom)\b/.test(src.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"")),"No unchecked new declaration "+index);
  C(src.includes("set_option autoImplicit false") && src.includes("set_option maxHeartbeats 4000000"),"Fixed source options "+index);
  C(!row.type_examples.some(x=>/PENDING|placeholder|\bsorry\b|\badmit\b/.test(x)),"Complete expanded types "+index);
  C(aud===old[row.audit_path],"Every full audit unchanged "+index);
  if(index>0){
   for(const path of ["sources/"+s+".lean.txt",row.audit_path,t+"SOURCE_PACKET.json",t+"ENDPOINTS.json",t+"ORIGINAL_ENDPOINTS.json",t+"support_source_review.json"])
    C(files[path]===old[path],"Later target body unchanged "+path);
  }
 }
 E(spec.scope,{new_module_count:3,new_endpoint_count:4,new_native_processes:9,old_module_count:2,old_native_processes:0,project_import_closure_count:5},"Exact retry scope");
 const closure=new Set(Object.keys(spec.dependencies));for(const row of spec.modules){
  C(row.imports.every(x=>closure.has(x)),"Topological import availability "+row.module);closure.add(row.module);
 }C(closure.size===5,"Exact project import closure five");
 C(!J(spec).includes("PENDING") && spec.modules.every(r=>r.source_origin.packet_blob && r.source_origin.review_blob),"All executable authorities concrete");
 const prepared=reproduceZeroFollowingPreparation(files,spec,opts);
 E(prepared.selectedReceipt,baselinePrepared.selectedReceipt,"Old original RepeatZero restoration receipt unchanged");
 E(prepared.foundationReceipt,baselinePrepared.foundationReceipt,"Old original Foundation restoration receipt unchanged");
 for(const [path,pin]of Object.entries(baselinePrepared.files)){
  if(path.startsWith("work/P196/Foundations/") ||
     path.startsWith("work/"+facts.repeat_zero.replaceAll(".","/")+".") ||
     path.startsWith("provenance/repeat-zero/") ||
     ["successor_gate.py","consumer_runtime_hydrate.py","lean_source.py","repeat_zero_binding.py","provenance/FOUNDATION_ORIGIN.json","provenance/FOUNDATION_COPY_RECEIPT.json","provenance/REPEAT_ZERO_COPY_RECEIPT.json"].includes(path))
   E(prepared.files[path],pin,"Unchanged prepared old/runtime member "+path);
 }
 put("PREPARED_CONTROL_REPRODUCED.json",prepared.raw);
 put("PREPARATION_FILE_MAP.json",J(prepared.files));
 const inventory=clone(JSON.parse(old["SOURCE_INVENTORY.json"]));
 inventory.schema="p196-zero-following-three-r1-source-inventory-v1";
 inventory.included[0].source=P(newSource);
 inventory.included[0].status="REVIEWED_CENTER_R2_PRIVATE_BINDER_REPAIR_NATIVE_NOT_EXECUTED";
 inventory.included[0].repair=clone(sourcePacket.repair);
 inventory.reviews=authorities;
 inventory.original_failure=facts.original_failure;
 inventory.current_targets_run=false;
 put("SOURCE_INVENTORY.json",J(inventory));
 put("BUILD_FACTS.json",J(facts));
 put("RETRY_PROVENANCE.json",J({
  schema:"p196-zero-following-three-r1-provenance-v1",
  original_controller:expected.baseline,original_independent_controller_review:expected.originalControllerReview,
  original_failure:expected.failure,original_candidate:facts.proposed_primary_parent,
  source_repair:expected.source,independent_delta_review:expected.review,
  original_full_source_review:base.source_authorities[0].review,
  source_delta:{from:P(originalSource),to:P(newSource),old:"(hb : b≤1)",new:"(_hb : b≤1)",count:1},
  public_statement_and_proof_unchanged:true,all_four_full_endpoint_audits_unchanged:true,
  later_two_targets_unchanged:true,old_dependency_descriptors_unchanged:true,
  native_engine_runtime_and_caps_unchanged:true,
  original_failure_scope:{compile_exit:1,new_native_stages:1,accepted_prefix:[],later_targets_started:false,
   diagnostic:failure.binding.raw_diagnostic,original_log_acquisitions:1,original_archive_acquisitions:0},
  current_execution:{host:0,python:0,lean:0,checker:0,old_native:0,provider:0,refs:0},
  publication_metadata_rule:"Root review, publication, binding and custody metadata not enumerated in this manifest must remain outside the strict payload directory."
 }));
 put("CONTROLLER_DERIVATION.json",J({
  schema:"p196-zero-following-three-r1-controller-delta-v1",
  baseline:expected.baseline,control_recipes:recipes,preserved_functions:preservedFunctions,
  unchanged_whole_files:["repeat_zero_binding.py","successor_gate.py","consumer_runtime_hydrate.py","lean_source.py","FOUNDATION_ORIGIN.json","repeat-zero/EXPECTED_ROW.json"],
  source_delta:{kind:"EXACT_ONE_BYTE_PRIVATE_BINDER_REPAIR",from:P(originalSource),to:P(newSource)},
  full_audits_changed:false,old_receipt_binding_changed:false,scope_changed:false,
  method:"Exact reversible text substitutions and pure JavaScript preparation/hash/tree reconstruction; no Python or native execution.",
  original_failure_preserved:expected.failure
 }));
 put("README.md",
 "# Zero Following Three — Controller R1\n\n"+
 "This inactive proposal changes only the first target to the independently reviewed CenterGap R2 source. Its sole proof-source edit is the private binder hb to _hb. The public theorem, public proof and all four endpoint audits remain exact. The two later targets remain byte-identical and were not started by the failed original run.\n\n"+
 "The original candidate 316a226c674e1b2a6190fe49c76912ece12d969c failed its first compile at source line 18:23 with an unused-variable diagnostic. Its complete 31 present files, 31 absent statuses, original control, actual runtime receipts and one native-stage record are preserved in history/original-three-module-failure/COMPLETE_CUSTODY.json. It has no accepted new prefix. No original provider archive was acquired.\n\n"+
 "The current fixed scope is three new modules, four full endpoint audits and nine new native stages. Exactly Foundation and accepted RepeatZero are copied from their original Git objects. The existing RepeatZero restoration binds its original five-module context and three accepted predecessors without rebuilding or restoring those predecessors. All old receipt validation, source/object identities, whole native helper, runtime, warning policy, thread and resource limits remain unchanged.\n\n"+
 "The preparer binds the current independent 37+8 source delta and the retained original 64+13 full1 review, as well as both unchanged later reviews. The driver native body is byte-identical. The dedicated R1 branch, workflow paths and console prefix distinguish this new attempt from all original records.\n\n"+
 "All 68 original payload bodies remain unchanged in place or under history/original-controller, with BASELINE_CUSTODY_MAP.json giving exact locations. Original author checks and AUTHOR_AND_RECONSTRUCTION.js are historical; AUTHOR_RETRY_CHECKS.json and AUTHOR_RETRY_BUILD.js describe this current proposal. Current preparation is reproduced using pure JavaScript data transformations and matched against the actual original prepared bytes before retargeting. No generated Python controller, Lean or checker ran during this construction.\n\n"+
 "Root retains candidate publication, fresh branch guards, activation, original collection and acceptance. Store independent controller review and publication metadata OUTSIDE this strict payload directory. Adding unlisted files inside the directory intentionally fails preparation. The workflow keeps complete partial outcomes and bounded console export; it does not publish acceptance.\n");


 E([originalControllerReview.status,originalControllerReview.check_count,originalControllerReview.finding_count],
 ["PASS_INDEPENDENT_CONTROLLER_PROPOSAL_NATIVE_PENDING",615,20],"Exact original independent controller verdict");
 E(originalControllerReview.proposal,expected.baseline,"Original independent review binds baseline proposal");
 C(originalControllerReview.payload_tree===base.computed_payload_tree,"Original reviewed tree unchanged");
 C(computePayloadTree(base.files).root===base.computed_payload_tree,"Recomputed original Git payload tree");
 preserve("payload_manifest.json");
 const custodyMap={schema:"p196-zero-following-three-r1-baseline-custody-v1",baseline:expected.baseline,files:{}};
 for(const [name,raw]of Object.entries(old)){
  const dest=history[name]||name;
  C(files[dest]===raw,"All original bodies retained "+name);
  custodyMap.files[name]={current_path:dest,...P(raw)};
 }
 C(Object.keys(custodyMap.files).length===68,"Complete original custody map");
 put("BASELINE_CUSTODY_MAP.json",J(custodyMap));
 put("AUTHOR_RETRY_BUILD.js",programText);
 const report={
  schema:"p196-zero-following-three-r1-author-checks-v1",
  status:"PASS_DATA_ONLY_CONTROLLER_CONSTRUCTION_INDEPENDENT_REVIEW_REQUIRED",
  author:"/root/verification_route",baseline:expected.baseline,source_packet:expected.source,
  source_review:expected.review,original_full_source_review:base.source_authorities[0].review,
  original_failure:expected.failure,baseline_controller_review:expected.originalControllerReview,
  source:P(newSource),audit:P(audit),scope:spec.scope,
  prepared_control:prepared.pin,recipe_counts:Object.fromEntries([...new Set(recipes.map(x=>x.path))].map(k=>[k,recipes.filter(x=>x.path===k).length])),
  preserved_function_count:preservedFunctions.length,preserved_functions:preservedFunctions,
  check_count:checks.length,checks:checks.slice(),program:P(programText),
  execution:{javascript_text_hash_tree_checks:true,data_only_preparation_model:true,
   generated_python_executed:false,python_ast_executed:false,host_calls:0,
   new_native_processes:0,old_native_processes:0,provider_original_acquisitions:0,
   branch_changes:0,ref_changes:0},
  limitations:[
   "These are author data-only checks, not an independent controller verdict or a native outcome.",
   "The first original source failed on an unused private binder; the new one-byte source has no native result yet.",
   "The existing old object bytes were not acquired again. The unchanged hosted copy-only validator will hash the original exact objects.",
   "The actual original prepared control and both copy receipts were matched byte-for-byte before retargeting.",
   "Root owns candidate publication, fresh activation guards, original collection and canonical acceptance."
  ]
 };
 files["AUTHOR_RETRY_CHECKS.json"]=J(report);
 const manifest={schema:"p196-zero-following-three-payload-v1",scope:clone(spec.scope),files:{}};
 for(const name of Object.keys(files).sort())if(name!=="payload_manifest.json"){
  const p=P(files[name]);manifest.files[name]={bytes:p.bytes,sha256:p.sha256};
 }
 files["payload_manifest.json"]=J(manifest);
 const manifestPin=P(files["payload_manifest.json"]);
 const workflow=files[template].replaceAll("__PAYLOAD_MANIFEST_SHA256__",manifestPin.sha256)
 .replaceAll("__PREPARED_CONTROL_SHA256__",prepared.pin.sha256);
 const snapshotChecks=[];
 const S=(ok,name)=>{if(!ok)throw Error(name);snapshotChecks.push(name);};
 S(files[template].split("__PAYLOAD_MANIFEST_SHA256__").length-1===1,"One exact manifest substitution");
 S(files[template].split("__PREPARED_CONTROL_SHA256__").length-1===3,"Three exact control substitutions");
 S(!workflow.includes("__PAYLOAD_")&&!workflow.includes("__PREPARED_"),"All executable workflow placeholders resolved");
 S(workflow.includes(facts.branch)&&workflow.includes(facts.directory)&&workflow.includes(facts.workflow_path),"Current isolated workflow locations");
 S(manifest.files["AUTHOR_RETRY_BUILD.js"].sha256===P(programText).sha256,"Author program exact manifest binding");
 S(JSON.stringify(Object.keys(manifest.files).sort())===JSON.stringify(Object.keys(files).filter(k=>k!=="payload_manifest.json").sort()),"Complete exact manifest membership");
 for(const [name,d]of Object.entries(manifest.files)){
  const p=P(files[name]);S(d.bytes===p.bytes&&d.sha256===p.sha256,"Final manifest member "+name);
 }
 for(const [name,d]of Object.entries(custodyMap.files)){
  const p=P(files[d.current_path]);S(["bytes","sha256","git_blob"].every(k=>p[k]===d[k]),"Final original custody "+name);
 }
 S(!Object.keys(files).some(x=>x==="INDEPENDENT_CONTROLLER_REVIEW.json"||x==="ROOT_BINDING.json"||x==="PUBLICATION.json"),"Future Root metadata remains outside strict payload");
 const records=Object.fromEntries(Object.keys(files).sort().map(name=>[name,{content:files[name],...P(files[name])}]));
 const tree=computePayloadTree(records);
 const changed=Object.keys(old).filter(k=>files[k]!==old[k]);
 const added=Object.keys(files).filter(k=>!(k in old));
 const proposal={
  schema:"p196-zero-following-three-r1-controller-proposal-v1",
  status:"READY_FOR_INDEPENDENT_CONTROLLER_REVIEW_NO_CANDIDATE",
  repository:base.repository,directory:facts.directory,branch:facts.branch,
  workflow_path:facts.workflow_path,driver:facts.driver,scope:clone(spec.scope),
  files:records,expected_prepared_control:prepared.pin,
  candidate:null,proposed_primary_parent:facts.proposed_primary_parent,proposed_additional_commit_parents:[],
  branch_created:false,workflow_installed:false,activated:false,
  source_authorities:authorities,source_inventory:inventory,
  original_repeat_zero:clone(base.original_repeat_zero),
  original_failure:{...expected.failure,candidate:facts.proposed_primary_parent,run:51911898703,job:160498879486,attempt:1,accepted_prefix:[]},
  controller_author:"/root/verification_route",
  independent_controller_review_required:true,independent_controller_review:null,
  activation_and_original_custody_owner:"/root",
  native_executions:0,old_native_executions:0,provider_proof_archives_acquired:0,provider_log_acquisitions:0,
  manifest:manifestPin,workflow:{path:facts.workflow_path,content:workflow,...P(workflow)},
  computed_payload_tree:tree.root,computed_trees:tree.nodes,payload_file_count:Object.keys(records).length,
  author_checks:report,final_snapshot_checks:{status:"PASS",check_count:snapshotChecks.length,checks:snapshotChecks},
  author_program:P(programText),
  baseline:{...expected.baseline,original_candidate:facts.proposed_primary_parent,review:expected.originalControllerReview},
  baseline_custody_map:{"path":"BASELINE_CUSTODY_MAP.json",...P(files["BASELINE_CUSTODY_MAP.json"])},
  payload_delta:{changed_paths:changed,added_paths:added,removed_paths:[],original_body_count:68},
  actual_original_prepared_control_bound:true,actual_original_copy_receipts_bound:true,
  actual_original_object_body_read_by_author:false,actual_original_object_bound_to_root_approval:true,
  limitations:report.limitations
 };
 const raw=J(proposal);
 return {raw,pin:P(raw),packet:proposal,report,prepared,changed,added};
}
