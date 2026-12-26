
function utf8(s){const a=[];for(const c of s){const n=c.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>6),128|(n&63));else if(n<65536)a.push(224|(n>>12),128|((n>>6)&63),128|(n&63));else a.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return a;}
function b64decode(s){const tab="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",a=[];let n=0,b=0;for(const c of s){const v=tab.indexOf(c);if(v<0)continue;n=(n<<6)|v;b+=6;if(b>=8){b-=8;a.push((n>>b)&255);}}return a;}
function padded(a){const z=a.slice(),n=z.length;z.push(128);while(z.length%64!==56)z.push(0);const h=Math.floor(n/536870912),l=(n*8)>>>0;for(let i=3;i>=0;i--)z.push((h>>>(i*8))&255);for(let i=3;i>=0;i--)z.push((l>>>(i*8))&255);return z;}
const hex32=n=>(n>>>0).toString(16).padStart(8,"0"),rotr=(n,k)=>(n>>>k)|(n<<(32-k));
function sha256(a){const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];let H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];const z=padded(a);for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+4*i]<<24)|(z[o+4*i+1]<<16)|(z[o+4*i+2]<<8)|z[o+4*i+3];for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(rotr(x,7)^rotr(x,18)^(x>>>3))+w[i-7]+(rotr(y,17)^rotr(y,19)^(y>>>10)))|0;}let [a,b,c,d,e,f,g,h]=H;for(let i=0;i<64;i++){const t1=(h+(rotr(e,6)^rotr(e,11)^rotr(e,25))+((e&f)^(~e&g))+K[i]+w[i])|0,t2=((rotr(a,2)^rotr(a,13)^rotr(a,22))+((a&b)^(a&c)^(b&c)))|0;h=g;g=f;f=e;e=(d+t1)|0;d=c;c=b;b=a;a=(t1+t2)|0;}H=H.map((v,i)=>(v+[a,b,c,d,e,f,g,h][i])|0);}return H.map(hex32).join("");}
function sha1(a){let H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];const z=padded(a),rol=(x,n)=>(x<<n)|(x>>>(32-n));for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+i*4]<<24)|(z[o+i*4+1]<<16)|(z[o+i*4+2]<<8)|z[o+i*4+3];for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[a,b,c,d,e]=H;for(let i=0;i<80;i++){const f=i<20?((b&c)|(~b&d)):i<40?(b^c^d):i<60?((b&c)|(b&d)|(c&d)):(b^c^d),k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6,t=(rol(a,5)+f+e+k+w[i])|0;e=d;d=c;c=rol(b,30);b=a;a=t;}H=H.map((x,i)=>(x+[a,b,c,d,e][i])|0);}return H.map(hex32).join("");}
function gitBlob(a){return sha1([...utf8("blob "+a.length+"\0"),...a]);}


function buildFourSmallControls(baseline,facts,row) {
 const B=x=>typeof x==="string"?x:x.content,changes=[];
 function L(raw,prefix){const xs=raw.split("\n").filter(x=>x.startsWith(prefix));if(xs.length!==1)throw Error("Constant line "+prefix);return xs[0];}
 function R(path,raw,from,to,count=1){
  if(from===to||raw.split(from).length-1!==count)throw Error("Exact replacement "+path+" "+from.slice(0,95));
  changes.push({path,from,to,count});return raw.split(from).join(to);
 }
 let prepare=B(baseline.files["prepare_rows.py"]);
 const rp=(a,b,n=1)=>prepare=R(facts.preparer,prepare,a,b,n);
 rp("Copy exact accepted Foundation and stage two new reviewed sources, without proof execution.","Copy exact accepted Foundation and stage one new independently reviewed full3 source without proof execution.");
 rp(baseline.directory,facts.directory);rp(baseline.branch,facts.branch);
 rp(L(prepare,"MODULES="),"MODULES="+JSON.stringify([row.module]));
 rp(L(prepare,"AUTHORITIES="),"AUTHORITIES={"+JSON.stringify(row.module)+": ("+JSON.stringify(row.source_origin.packet_blob)+", "+JSON.stringify(row.source_origin.review_blob)+")}");
 rp(L(prepare,"AUDIT_PRINT_NAMES="),"AUDIT_PRINT_NAMES="+JSON.stringify([row.audit_print_names]));
 rp("p196-q5-nine-rows-payload-v1","p196-mirrored-four-small-payload-v1");
 rp("p196-r91-q5-nine-rows-input-v1","p196-r91-mirrored-four-small-input-v1");
 rp("source_name=short+('.r3.lean.txt' if index == 0 else '.lean.txt')","source_name=short+'.lean.txt'");
 const a=prepare.indexOf("            if index == 0:\n"),b=prepare.indexOf("            for key in ('module','endpoints'",a);
 if(a<0||b<0)throw Error("Review block boundaries absent");
 const old=prepare.slice(a,b);
 const current="            require(review['status']=='PASS_INDEPENDENT_SOURCE_API_FULL3_NATIVE_PENDING' and review['checks_passed']==206 and review['mathematical_findings']==22 and len(review['checks'])==206 and all(item['passed'] for item in review['checks']),'Exact independent full3 source review differs')\n"+
 "            require(review['source_corrections_requested']==[] and review['native_executions']==0 and review['old_native_executions']==0 and review['endpoints']==row['endpoints'] and review['complete_public_types']==row['type_examples'],'Complete independently reviewed full3 types required')\n";
 rp(old,current);
 rp("('module','endpoints','audit_print_names','audit_header','type_examples','audit_layout')","('module','endpoints','audit_header','type_examples','audit_layout')");
 rp("len(row['endpoints'])==len(row['type_examples'])==1 and row['audit_layout']=='batched','Each target requires full1 audit'","len(row['endpoints'])==len(row['type_examples'])==3 and row['audit_layout']=='batched','The new target requires the complete full3 audit'");
 rp("            printed=row['audit_print_names'][0]; endpoint=row['endpoints'][0]\n            require(printed==endpoint or (endpoint=='P196.Direct196Nongrowth.'+printed and '\\nopen P196.Direct196Nongrowth\\n' in row['audit_header']),'Exact namespace-resolved endpoint differs')",
 "            require(row['audit_print_names']==row['endpoints'],'Exact fully qualified full3 audit print names required')");
 rp("q5_nine_rows_gate.py",facts.driver);
 rp("p196-r91-q5-nine-rows-control-v1","p196-r91-mirrored-four-small-control-v1");
 rp("EXACT_TWO_TARGET_Q5_NINE_ROWS_PREPARED_NO_NATIVE","EXACT_ONE_TARGET_MIRRORED_FOUR_SMALL_FULL3_PREPARED_NO_NATIVE");
 let driver=B(baseline.files["q5_nine_rows_gate.py"]);
 const rd=(a,b,n=1)=>driver=R(facts.driver,driver,a,b,n);
 rd("Verify two new Q5 nine-row modules with exact accepted Foundation and no old proof execution.","Verify one new mirrored four-small full3 module with exact accepted Foundation and zero old native.");
 rd(L(driver,"MODULES = "),"MODULES = "+JSON.stringify([row.module]));
 rd("COUNTS = [1, 1]","COUNTS = [3]");
 rd(L(driver,"AUDIT_PRINT_NAMES = "),"AUDIT_PRINT_NAMES = "+JSON.stringify([row.audit_print_names]));
 rd(baseline.branch,facts.branch);
 rd(L(driver,"SOURCE_AUTHORITIES = "),"SOURCE_AUTHORITIES = "+JSON.stringify({[row.module]:{packet_blob:row.source_origin.packet_blob,review_blob:row.source_origin.review_blob}}));
 rd(L(driver,"GROUPS = "),'GROUPS = ["five_four_mirrored_four_small_following3"]');
 rd(L(driver,"SCOPES = "),'SCOPES = ["One new generic mirrored four-small full3 source; exact accepted Foundation copied with zero old native. Physical precursor and helper bodies are retained inside the reviewed source, without an additional module import."]');
 rd("q5_nine_rows_gate.py",facts.driver);
 rd("Exactly the two new Q5 nine-row modules required","Exactly the one new mirrored four-small module required");
 rd('["batched"] * 2','["batched"] * 1');
 rd("p196-r91-q5-nine-rows-control-v1","p196-r91-mirrored-four-small-control-v1");
 rd("Both immutable source authorities required","The exact immutable source authority is required");
 rd("Exact immutable source packet and independent full1 review required","Exact immutable source packet and independent full3 review required");
 rd('len(endpoints) == len(set(endpoints)) == 2, "Exactly two distinct endpoints required"','len(endpoints) == len(set(endpoints)) == 3, "Exactly three distinct endpoints required"');
 rd('and len(closure) == 3, "Exact two-new/one-old reachable closure differs"','and len(closure) == 2, "Exact one-new/one-old reachable closure differs"');
 rd('h.NATIVE_PROCESSES == 6, "Exactly six new native proof stages required"','h.NATIVE_PROCESSES == 3, "Exactly three new native proof stages required"');
 rd("TWO_MODULES_TWO_ENDPOINTS_PASS","ONE_MODULE_THREE_ENDPOINTS_PASS",2);
 rd("Two new source-reviewed Q5 nine-row modules in fixed order, two complete endpoint audits and six new proof stages. Only exact accepted Foundation is copied with zero old native. The physical target is blocked unless the scalar target passes; complete original partial outcomes remain preserved.",
 "One new independently source-reviewed mirrored four-small module, three complete endpoint audits and three new proof stages. Only exact accepted Foundation is copied with zero old native. Complete original partial outcomes remain preserved.");
 rd('"native_processes": 6','"native_processes": 3');
 let workflow=B(baseline.files["workflow.template.yml"]);
 const rw=(a,b,n=1)=>workflow=R("workflow.template.yml",workflow,a,b,n);
 rw("Serotine91 Q5 Nine Row Scalar R3 and Physical","Serotine91 Mirrored Four Small Following Full3");
 rw(baseline.branch,facts.branch);rw(baseline.directory,facts.directory,5);
 rw(".github/workflows/serotine91-q5-nine-rows-r3.yml",facts.workflow_path);
 rw("serotine91-q5-nine-rows-r3","serotine91-mirrored-four-small-following",2);
 rw("r91-q5-nine-rows-r3",facts.temp_prefix,25);
 rw("prepare_rows.py",facts.preparer);
 rw("q5_nine_rows_gate.py",facts.driver,2);
 rw("Copy only pinned Foundation Git blobs and prepare two new full1 targets","Copy pinned Foundation Git blobs and prepare one new full3 target");
 const nativeName=workflow.split("\n").filter(x=>x.includes("- name:")&&x.includes("Compile"));
 if(nativeName.length!==1)throw Error("Workflow native title");
 rw(nativeName[0],"      - name: Compile the new module replay its same object and audit all three full endpoints");
 let exporter=B(baseline.files["export_console_evidence.py"]);
 const re=(a,b,n=1)=>exporter=R("export_console_evidence.py",exporter,a,b,n);
 const match=exporter.match(/ALLOWLIST = \([\s\S]*?\n\)/);if(!match)throw Error("Exporter allowlist absent");
 const entries=[...match[0].matchAll(/\("([^"]+)", (\d+)\),/g)].map(x=>[x[1],Number(x[2])]);
 const allowlist=entries.filter(x=>!x[0].includes("ElevenFiveFourFiveNextPhysical")).map(([path,limit])=>[path.replaceAll("r91-q5-nine-rows-r3",facts.temp_prefix).replaceAll("ElevenFiveFourFiveNextScalar",row.module.split(".").pop()),limit]);
 if(allowlist.length!==31)throw Error("New exact31-member console allowlist differs");
 re(match[0],"ALLOWLIST = (\n"+allowlist.map(([p,n])=>"    ("+JSON.stringify(p)+", "+n+"),").join("\n")+"\n)");
 re("Read only the literal two-new-module evidence allowlist and emit bounded exact bytes.","Read only the literal one-new-module full3 evidence allowlist and emit bounded exact bytes.");
 re("P196_R91_Q5_NINE_ROWS_R3_BYTES_V1","P196_R91_MIRRORED_FOUR_SMALL_BYTES_V1");
 let outcome=B(baseline.files["save_job_outcomes.py"]);
 const oldSchema=outcome.match(/p196-[A-Za-z0-9-]+-original-job-outcomes-v1/);if(!oldSchema)throw Error("Outcome schema absent");
 outcome=R("save_job_outcomes.py",outcome,oldSchema[0],"p196-mirrored-four-small-original-job-outcomes-v1");
 return {prepare,driver,workflow_template:workflow,exporter,outcome,allowlist,changes};
}


function reproduceFoundationPreparation(payload,spec,driver,controlSchema) {
 const B=x=>typeof x==="string"?x:x.content,P=raw=>{const b=utf8(raw);return {bytes:b.length,sha256:sha256(b),git_blob:gitBlob(b)};},save=x=>JSON.stringify(x,null,2)+"\n";
 const files={};
 const stage=(path,body)=>{if(Object.hasOwn(files,path))throw Error("Repeated staging path "+path);const p=typeof body==="string"?P(body):body;files[path]={bytes:p.bytes,sha256:p.sha256};};
 for(const name of [driver,"successor_gate.py","consumer_runtime_hydrate.py","lean_source.py"])stage(name,B(payload[name]));
 for(const row of spec.modules){
  const short=row.module.split(".").pop();
  stage("work/"+row.module.replaceAll(".","/")+".lean",B(payload["sources/"+short+".lean.txt"]));
  stage(row.audit_path,B(payload[row.audit_path]));
  for(const name of ["SOURCE_PACKET.json","ENDPOINTS.json","support_source_review.json"]){
   const path="targets/"+short+"/"+name;stage("provenance/"+path,B(payload[path]));
  }
 }
 const origin=JSON.parse(B(payload["FOUNDATION_ORIGIN.json"])),copied=[];
 for(const suffix of [".lean",".olean",".trace"]){
  const p=origin.material[suffix];stage("work/P196/Foundations/LychrelDigitSums"+suffix,p);
  copied.push({suffix,bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob});
 }
 for(const name of ["input.json","FOUNDATION_ORIGIN.json"])stage("provenance/"+name,B(payload[name]));
 const receipt={status:"EXACT_ORIGINAL_FOUNDATION_GIT_BLOBS_COPIED_NO_NATIVE",carrier:origin.carrier,files:copied,
  native_processes:0,dependency_compilations:0,dependency_replays:0,provider_proof_archives_downloaded:0};
 const receiptRaw=save(receipt);stage("provenance/FOUNDATION_COPY_RECEIPT.json",receiptRaw);
 const sorted=Object.fromEntries(Object.keys(files).sort().map(k=>[k,files[k]]));
 const control={schema:controlSchema,status:spec.status,modules:spec.modules,dependencies:spec.dependencies,toolchain:spec.toolchain,
  checker_commit:spec.checker_commit,runtime:spec.runtime,source_origins:spec.source_origins,dependency_compilations:0,dependency_replays:0,files:sorted};
 const raw=save(control);return {control,raw,pin:P(raw),files:sorted,foundationReceipt:{value:receipt,raw:receiptRaw,pin:P(receiptRaw)}};
}


function checkFourSmallController(ctx){
 const checks=[],B=x=>typeof x==="string"?x:x.content;
 function C(name,ok){checks.push({name,passed:!!ok});if(!ok)throw Error(name);}
 const P=raw=>{const b=utf8(raw);return {bytes:b.length,sha256:sha256(b),git_blob:gitBlob(b)};},eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const {baseline,files:f,facts,row,spec}=ctx,controls=buildFourSmallControls(baseline,facts,row);
 const current={"prepare_four_small.py":controls.prepare,"mirrored_four_small_gate.py":controls.driver,"workflow.template.yml":controls.workflow_template,"export_console_evidence.py":controls.exporter,"save_job_outcomes.py":controls.outcome};
 const prior={"prepare_four_small.py":"prepare_rows.py","mirrored_four_small_gate.py":"q5_nine_rows_gate.py","workflow.template.yml":"workflow.template.yml","export_console_evidence.py":"export_console_evidence.py","save_job_outcomes.py":"save_job_outcomes.py"};
 for(const [path,raw]of Object.entries(current)){
  C("Exact reproducible control "+path,raw===f[path]);
  let forward=B(baseline.files[prior[path]]);const steps=[];
  for(const [n,x]of controls.changes.filter(x=>x.path===path).entries()){
   const positions=[];let pos=0;
   while((pos=forward.indexOf(x.from,pos))!==-1){positions.push(pos);pos+=x.from.length;}
   C("Forward exact substitution "+path+"/"+n,positions.length===x.count);
   const before=forward;forward=forward.split(x.from).join(x.to);
   steps.push({before,after:forward,...x,positions:positions.map((p,i)=>p+i*(x.to.length-x.from.length))});
  }
  C("Complete forward body "+path,forward===raw);
  let inverse=raw;
  for(const [n,x]of [...steps].reverse().entries()){
   C("Inverse stage boundary "+path+"/"+n,inverse===x.after);
   for(const pos of [...x.positions].reverse()){
    C("Inverse recorded replacement "+path+"/"+n+"/"+pos,inverse.slice(pos,pos+x.to.length)===x.to);
    inverse=inverse.slice(0,pos)+x.from+inverse.slice(pos+x.to.length);
   }
   C("Inverse prior body "+path+"/"+n,inverse===x.before);
  }
  C("Original accepted controller reconstructed "+path,inverse===B(baseline.files[prior[path]]));
 }
 const spans=raw=>{const ms=[...raw.matchAll(/^def ([A-Za-z_]\w*)\(/gm)],out={};for(let i=0;i<ms.length;i++){const start=ms[i].index,end=ms[i+1]?.index??raw.indexOf("\nif __name__",start);out[ms[i][1]]=raw.slice(start,end<0?raw.length:end).trimEnd();}return out;};
 const preserved=[];
 for(const name of ["prepare_four_small.py","mirrored_four_small_gate.py"]){
  const a=spans(B(baseline.files[prior[name]])),b=spans(f[name]);
  for(const [fn,raw]of Object.entries(a))if(fn!=="main"){C("Unchanged helper "+name+"/"+fn,b[fn]===raw);preserved.push({file:name,function:fn,sha256:P(raw).sha256});}
 }
 for(const name of ["successor_gate.py","consumer_runtime_hydrate.py","lean_source.py","FOUNDATION_ORIGIN.json"])
  C("Byte-exact runtime/policy/old identity "+name,f[name]===B(baseline.files[name]));
 C("Whole accepted native engine pin",P(f["successor_gate.py"]).sha256==="a886eb2ec4935460c3bef58971f466972548f29e098674d35d2570b0a880b7c6");
 C("Whole accepted runtime hydrator pin",P(f["consumer_runtime_hydrate.py"]).sha256==="801f30263b990f5135886bec4e8a0e36933c9aebaa37c5d94504869050495867");
 const short=row.module.split(".").pop(),source=f["sources/"+short+".lean.txt"],audit=f[row.audit_path],packetRaw=f["targets/"+short+"/SOURCE_PACKET.json"],reviewRaw=f["targets/"+short+"/support_source_review.json"],packet=JSON.parse(packetRaw),review=JSON.parse(reviewRaw),metadata=JSON.parse(f["targets/"+short+"/ENDPOINTS.json"]);
 C("Exact new source packet",P(packetRaw).git_blob==="d38f38c1c0998b6d016da49a8a56fef85d5e2f76"&&P(packetRaw).sha256==="14d705c89908e6e53cf411353a0aa7a7acaba6a731613d9df2572a43c0191b00");
 C("Exact independent Root source review",P(reviewRaw).git_blob==="4b4399da32e84ac16b9fe3d6f30a6e940da9e23d"&&P(reviewRaw).sha256==="e224d01020ea139329a3e7aec99f8ddf08a1d16aae6aa5755a20d78c8aae4873");
 C("Exact complete source and audit bodies",B(packet.files[short+".lean.txt"])===source&&B(packet.files["ImportedAudit.lean.txt"])===audit);
 for(const [name,file]of Object.entries(packet.files)){
  const raw=B(file),pin=P(raw);C("Source packet raw body "+name,typeof raw==="string"&&(typeof file==="string"||Object.entries(pin).every(([k,v])=>file[k]===v)));
 }
 C("Independent full3 status",review.status==="PASS_INDEPENDENT_SOURCE_API_FULL3_NATIVE_PENDING"&&review.checks_passed===206&&review.mathematical_findings===22&&review.checks.length===206&&review.checks.every(x=>x.passed===true)&&review.source_corrections_requested.length===0&&review.native_executions===0&&review.old_native_executions===0);
 C("Complete expanded intended types Root reviewed",eq(review.complete_public_types,row.type_examples)&&eq(review.endpoints,row.endpoints));
 for(const [kind,raw]of [["source",source],["audit",audit]]){
  const pin=P(raw);for(const k of ["bytes","sha256","git_blob"])C("Exact Root "+kind+" "+k,review[kind][k]===pin[k]);
  C("Current "+kind+" row pin",row[kind+"_bytes"]===pin.bytes&&row[kind+"_sha256"]===pin.sha256);
 }
 for(const k of ["module","imports","endpoints","audit_layout","audit_header","type_examples"])C("Exact source metadata "+k,eq(metadata[k],row[k]));
 C("Complete full3 audit cardinality",row.endpoints.length===3&&new Set(row.endpoints).size===3&&row.type_examples.length===3&&row.audit_print_names.length===3);
 C("All three print names are fully qualified exact endpoints",eq(row.audit_print_names,row.endpoints)&&eq([...audit.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),row.endpoints));
 C("Literal full3 batched audit",row.audit_layout==="batched"&&audit===row.audit_header+row.type_examples.join("\n")+"\n"+row.audit_print_names.map(x=>"#print axioms "+x+"\n").join(""));
 C("All three complete imported examples",row.type_examples.every(t=>/^example(?:\s|$)/.test(t))&&[...audit.matchAll(/^example(?:\s|$)/gm)].length===3);
 C("Literal direct Foundation-only source import",eq([...source.matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1]),["P196.Foundations.LychrelDigitSums"]));
 C("No invented source-owner commit",row.original_source_commit===null&&row.source_origin.source_owner_commit===null);
 C("Exact source/review authority origin",row.source_origin.packet_blob===P(packetRaw).git_blob&&row.source_origin.review_blob===P(reviewRaw).git_blob&&row.source_origin.source_blob===P(source).git_blob&&row.source_origin.audit_blob===P(audit).git_blob);
 C("Exactly one new module",eq(spec.modules,[row]));
 C("Foundation-only old context",eq(spec.dependencies,JSON.parse(B(baseline.files["input.json"])).dependencies)&&Object.keys(spec.dependencies).length===1);
 C("Exact scope one/full3/three old1/0/closure2",eq(spec.scope,{new_module_count:1,new_endpoint_count:3,new_native_processes:3,old_module_count:1,old_native_processes:0,project_import_closure_count:2}));
 C("Current ready state has no pending marker",spec.status==="READY_WITH_EXACT_ACCEPTED_FOUNDATION"&&!JSON.stringify(spec).includes("PENDING"));
 const origin=JSON.parse(f["FOUNDATION_ORIGIN.json"]);
 C("Original Foundation identity",eq(origin.accepted_identity,spec.dependencies["P196.Foundations.LychrelDigitSums"]));
 C("Exact approved source/old object/trace custody",origin.carrier==="17b2cf7b36f12dc5536cda75ca7510ac842755c3"&&origin.material[".lean"].sha256===origin.accepted_identity.source_sha256&&origin.material[".olean"].sha256===origin.accepted_identity.object_sha256&&origin.material[".trace"].sha256===origin.accepted_identity.trace_sha256);
 C("Accepted original scope receipt exists",ctx.baselineApproval.status==="PASS_ROOT_ORIGINAL_SIX_STAGES_FULL2_SOURCE_TYPES_OBJECTS_AND_RUNTIME"&&ctx.baselineApproval.old_native_processes===0);
 const baseSpec=JSON.parse(B(baseline.files["input.json"])),basePrepared=reproduceFoundationPreparation(baseline.files,baseSpec,"q5_nine_rows_gate.py","p196-r91-q5-nine-rows-control-v1");
 C("Model reproduces accepted R3 prepared control pin",eq(basePrepared.pin,baseline.expected_prepared_control));
 const original=ctx.baselineApproval.text_inventory.find(x=>x.path.endsWith("-prepare/packet/control.json"));
 C("Model pin matches actual original R3 Root custody",original.sha256===basePrepared.pin.sha256&&original.git_blob===basePrepared.pin.git_blob&&original.bytes===basePrepared.pin.bytes);
 const prepared=reproduceFoundationPreparation(f,spec,facts.driver,"p196-r91-mirrored-four-small-control-v1");
 C("Exact new prepared control model",prepared.raw===ctx.prepared.raw);
 const staged=Object.keys(prepared.files),work=staged.filter(p=>p.startsWith("work/"));
 C("Prepared files contain2 sources/1 old object/1 Foundation trace",work.filter(p=>p.endsWith(".lean")).length===2&&work.filter(p=>p.endsWith(".olean")).length===1&&work.filter(p=>p.endsWith(".trace")).length===1);
 C("No new target object staged",!work.includes("work/"+row.module.replaceAll(".","/")+".olean"));
 C("No copied Inlet or unrelated old target source",!work.some(p=>p.includes("InletCore")||p.includes("FiveNextScalar")||p.includes("FiveNextPhysical")));
 C("Source import closure exactly Foundation and current module",row.imports.length===1&&Object.keys(spec.dependencies)[0]===row.imports[0]);
 C("Copy-only Foundation receipt counters0",prepared.foundationReceipt.value.native_processes===0&&prepared.foundationReceipt.value.dependency_compilations===0&&prepared.foundationReceipt.value.dependency_replays===0&&prepared.foundationReceipt.value.provider_proof_archives_downloaded===0);
 const native=raw=>{const a=raw.indexOf('            records.append(h.run_stage("compile",'),b=raw.indexOf("            axioms = h.parse_axioms(",a);if(a<0||b<0)throw Error("Native block absent");return raw.slice(a,b);};
 C("Entire accepted compile/replay/audit block exact",native(f[facts.driver])===native(B(baseline.files["q5_nine_rows_gate.py"])));
 C("Three new stages and no old stages",f[facts.driver].includes('h.NATIVE_PROCESSES == 3, "Exactly three new native proof stages required"')&&f[facts.driver].includes('"native_processes": 3')&&f[facts.driver].includes('"dependency_compilations": 0, "dependency_replays": 0'));
 C("Same-object guard retained",f[facts.driver].includes('h.require(digest(obj) == object_hash, "Target object changed between proof stages")'));
 C("Strict full payload/packet membership retained",f[facts.preparer].includes("set(manifest['files'])|{'payload_manifest.json'}")&&f[facts.driver].includes('set(control["files"]) | {"control.json"}'));
 C("All3 complete types required by preparer",f[facts.preparer].includes("len(row['endpoints'])==len(row['type_examples'])==3")&&f[facts.preparer].includes("review['complete_public_types']==row['type_examples']"));
 C("All3 audits retained by driver",f[facts.driver].includes("COUNTS = [3]")&&f[facts.driver].includes('len(endpoints) == len(set(endpoints)) == 3'));
 C("Fresh new branch guards",f[facts.preparer].includes(facts.branch)&&f[facts.driver].includes(facts.branch)&&f["workflow.template.yml"].includes(facts.branch));
 const w=f["workflow.template.yml"];
 C("Explicit inherited bash shell",w.includes("defaults:\n  run:\n    shell: bash"));
 C("Read-only scoped workflow",w.includes("permissions:\n  contents: read\n  actions: read")&&!w.includes("contents: write"));
 C("Same accepted runtime artifact",w.includes("actions/artifacts/17786433755/zip"));
 C("Same narrow runtime setup",w.includes('sudo mkdir -p /workspace/scratch/ffba608bf883\n          sudo chown "$USER" /workspace/scratch/ffba608bf883'));
 C("No automatic acceptance publishing or retry trigger",!w.includes("workflow_dispatch")&&!w.includes("schedule:")&&!w.includes("publish_acceptance"));
 C("Original partial evidence always preserved",w.includes("if: always()")&&w.includes("save_job_outcomes.py")&&w.includes("export_console_evidence.py")&&w.includes("actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02"));
 C("Exactly31 console evidence paths",controls.allowlist.length===31&&new Set(controls.allowlist.map(x=>x[0])).size===31);
 C("Console allowlist excludes old Foundation bodies",controls.allowlist.every(x=>!x[0].includes("LychrelDigitSums")));
 C("Exactly one new object in console allowlist",controls.allowlist.filter(x=>x[0].endsWith(".olean")).length===1&&controls.allowlist.some(x=>x[0].endsWith(short+".olean")));
 C("Exporter bounds unchanged",f["export_console_evidence.py"].includes("MAX_TOTAL_RAW_BYTES = 24 * 1024 * 1024")&&f["export_console_evidence.py"].includes("MAX_CONSOLE_BYTES = 36 * 1024 * 1024"));
 return {schema:"p196-four-small-full3-controller-author-checks-v1",status:"PASS_INACTIVE_SOURCE_AUTHORITY_RUNTIME_AND_PREPARATION_CHECKS",
  check_count:checks.length,checks,preserved_functions:preserved,
  recipe_counts:Object.fromEntries([...new Set(controls.changes.map(x=>x.path))].map(k=>[k,controls.changes.filter(x=>x.path===k).length])),
  source:P(source),audit:P(audit),source_review:P(reviewRaw),prepared_control:prepared.pin,
  original_baseline_control:basePrepared.pin,scope:spec.scope,
  execution:{engine:"pure JavaScript V8",python_executed:false,ast_executed:false,native_executed:false,old_native_executed:false,provider_acquisitions:0,ref_mutations:0},
  limitations:["The author has not executed Python or any new Lean/checker stage.","The independent Root report concerns source/API/full3; a separate independent controller review remains required.","Root owns candidate creation, branch activation, original custody and acceptance."]};
}
