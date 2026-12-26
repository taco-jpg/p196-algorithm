
function utf8(s){const a=[];for(const c of s){const n=c.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>6),128|(n&63));else if(n<65536)a.push(224|(n>>12),128|((n>>6)&63),128|(n&63));else a.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return a;}
function b64decode(s){const tab="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",a=[];let n=0,b=0;for(const c of s){const v=tab.indexOf(c);if(v<0)continue;n=(n<<6)|v;b+=6;if(b>=8){b-=8;a.push((n>>b)&255);}}return a;}
function padded(a){const z=a.slice(),n=z.length;z.push(128);while(z.length%64!==56)z.push(0);const h=Math.floor(n/536870912),l=(n*8)>>>0;for(let i=3;i>=0;i--)z.push((h>>>(i*8))&255);for(let i=3;i>=0;i--)z.push((l>>>(i*8))&255);return z;}
const hex32=n=>(n>>>0).toString(16).padStart(8,"0"),rotr=(n,k)=>(n>>>k)|(n<<(32-k));
function sha256(a){const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];let H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];const z=padded(a);for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+4*i]<<24)|(z[o+4*i+1]<<16)|(z[o+4*i+2]<<8)|z[o+4*i+3];for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(rotr(x,7)^rotr(x,18)^(x>>>3))+w[i-7]+(rotr(y,17)^rotr(y,19)^(y>>>10)))|0;}let [a,b,c,d,e,f,g,h]=H;for(let i=0;i<64;i++){const t1=(h+(rotr(e,6)^rotr(e,11)^rotr(e,25))+((e&f)^(~e&g))+K[i]+w[i])|0,t2=((rotr(a,2)^rotr(a,13)^rotr(a,22))+((a&b)^(a&c)^(b&c)))|0;h=g;g=f;f=e;e=(d+t1)|0;d=c;c=b;b=a;a=(t1+t2)|0;}H=H.map((v,i)=>(v+[a,b,c,d,e,f,g,h][i])|0);}return H.map(hex32).join("");}
function sha1(a){let H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];const z=padded(a),rol=(x,n)=>(x<<n)|(x>>>(32-n));for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+i*4]<<24)|(z[o+i*4+1]<<16)|(z[o+i*4+2]<<8)|z[o+i*4+3];for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[a,b,c,d,e]=H;for(let i=0;i<80;i++){const f=i<20?((b&c)|(~b&d)):i<40?(b^c^d):i<60?((b&c)|(b&d)|(c&d)):(b^c^d),k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6,t=(rol(a,5)+f+e+k+w[i])|0;e=d;d=c;c=rol(b,30);b=a;a=t;}H=H.map((x,i)=>(x+[a,b,c,d,e][i])|0);}return H.map(hex32).join("");}
function gitBlob(a){return sha1([...utf8("blob "+a.length+"\0"),...a]);}


function buildOffsetPairControls(baseline,facts,targets){
 const B=x=>typeof x==="string"?x:x.content,changes=[];
 function line(raw,prefix){const a=raw.split("\n").filter(x=>x.startsWith(prefix));if(a.length!==1)throw Error("Constant line "+prefix);return a[0];}
 function replace(path,raw,from,to,count=1){
  if(from===to||raw.split(from).length-1!==count)throw Error("Replacement count "+path+" "+from.slice(0,90));
  changes.push({path,from,to,count});return raw.split(from).join(to);
 }
 const MODULES=targets.map(x=>x.row.module),AUTHORITIES=Object.fromEntries(targets.map(x=>[x.row.module,[x.origin.packet_blob,x.origin.review_blob]]));
 const INCOMING="P196.Direct196Nongrowth.ElevenFiveFourFiveRepeatZeroIncoming";
 let prepare=B(baseline.files["prepare_zero_following.py"]);
 const rp=(a,b,n=1)=>{prepare=replace(facts.preparer,prepare,a,b,n);};
 rp("Copy exact accepted objects and stage three new reviewed sources, without proof execution.","Copy exact accepted Foundation, RepeatZero and Incoming objects, then stage two new full1 sources without proof execution.");
 rp(baseline.directory,facts.directory);rp(baseline.branch,facts.branch);
 rp(line(prepare,"MODULES="),"MODULES="+JSON.stringify(MODULES));
 rp(line(prepare,"AUTHORITIES="),"AUTHORITIES="+JSON.stringify(AUTHORITIES));
 rp(line(prepare,"REVIEW_EXPECTATIONS = "),"REVIEW_EXPECTATIONS="+JSON.stringify(targets.map(x=>["PASS_INDEPENDENT_SOURCE_API_MATH_FULL1_NATIVE_PENDING",x.review_check_count])));
 rp(line(prepare,"REPEAT_ZERO="),line(prepare,"REPEAT_ZERO=")+"\nINCOMING="+JSON.stringify(INCOMING));
 rp("p196-zero-following-three-payload-v1","p196-offset-seven-wrap-two-payload-v1");
 rp("p196-r91-zero-following-three-input-v1","p196-r91-offset-seven-wrap-two-input-v1");
 rp("zero_following_three_gate.py",facts.driver);
 const oldBinding="        adapter=load('r91_cohort_original_binding',directory/'repeat_zero_binding.py')\n        binding=adapter.require_ready(spec)\n        require(set(spec['dependencies'])=={FOUNDATION,REPEAT_ZERO} and spec['dependencies'][REPEAT_ZERO]==binding['identity'],'Exact two original dependencies required')";
 const newBinding="        incoming_adapter=load('r91_pair_original_incoming_binding',directory/'incoming_binding.py')\n        incoming_binding=incoming_adapter.require_ready(spec)\n        repeat_spec=incoming_adapter.repeat_zero_view(spec)\n        adapter=load('r91_cohort_original_binding',directory/'repeat_zero_binding.py')\n        binding=adapter.require_ready(repeat_spec)\n        require(set(spec['dependencies'])=={FOUNDATION,REPEAT_ZERO,INCOMING} and spec['dependencies'][REPEAT_ZERO]==binding['identity'] and spec['dependencies'][INCOMING]==incoming_binding['identity'],'Exact three accepted dependencies required')";
 rp(oldBinding,newBinding);
 rp("len(row['endpoints'])==len(row['type_examples'])==[1,2,1][index]","len(row['endpoints'])==len(row['type_examples'])==1");
 rp("Exact target full1/full2/full1 audits required","Both targets require the complete full1 audit");
 rp("repeat_zero_receipt=adapter.validate_repeat_zero(spec,originals,expected_repeat_zero,engine.parse_axioms)","repeat_zero_receipt=adapter.validate_repeat_zero(repeat_spec,originals,expected_repeat_zero,engine.parse_axioms)\n        expected_incoming=json.loads(payload['incoming/EXPECTED_ROW.json'])\n        incoming_originals={role:fetch(descriptor) for role,descriptor in incoming_binding['files'].items()}\n        incoming_receipt=incoming_adapter.validate_incoming(spec,incoming_originals,expected_incoming,engine.parse_axioms)");
 rp("'lean_source.py','repeat_zero_binding.py')","'lean_source.py','repeat_zero_binding.py','incoming_binding.py')");
 rp("        for role,raw in originals.items():","        for role,suffix in [('source','.lean'),('object','.olean')]: install(packet/('work/'+INCOMING.replace('.','/')+suffix),incoming_originals[role])\n        for role,raw in incoming_originals.items():\n            if role not in ('source','object'): install(packet/'provenance/incoming'/role,raw)\n        for role,raw in originals.items():");
 rp("'repeat-zero/EXPECTED_ROW.json'):","'repeat-zero/EXPECTED_ROW.json','incoming/EXPECTED_ROW.json'):");
 rp("        save(packet/'provenance/REPEAT_ZERO_COPY_RECEIPT.json',repeat_zero_receipt)","        save(packet/'provenance/REPEAT_ZERO_COPY_RECEIPT.json',repeat_zero_receipt)\n        save(packet/'provenance/INCOMING_COPY_RECEIPT.json',incoming_receipt)");
 rp("p196-r91-zero-following-three-control-v1","p196-r91-offset-seven-wrap-two-control-v1");
 rp("accepted_repeat_zero=binding,toolchain=","accepted_repeat_zero=binding,accepted_incoming=incoming_binding,toolchain=");
 rp("EXACT_THREE_TARGET_COHORT_PREPARED_NO_NATIVE","EXACT_TWO_TARGET_OFFSET_PAIR_PREPARED_NO_NATIVE");
 let driver=B(baseline.files["zero_following_three_gate.py"]);
 const rd=(a,b,n=1)=>{driver=replace(facts.driver,driver,a,b,n);};
 rd("Verify three new reviewed modules with exact accepted Foundation and RepeatZero; no old native.","Verify two new full1 offset-seven and E17/A9 modules with three exact accepted imports; no old native.");
 rd(line(driver,"MODULES = "),"MODULES = "+JSON.stringify(MODULES));rd("COUNTS = [1, 2, 1]","COUNTS = [1, 1]");
 rd(baseline.branch,facts.branch);
 rd('REPEAT_ZERO = "P196.Direct196Nongrowth.ElevenFiveFourFiveRepeatZero"\n','REPEAT_ZERO = "P196.Direct196Nongrowth.ElevenFiveFourFiveRepeatZero"\nINCOMING = '+JSON.stringify(INCOMING)+"\n");
 rd(line(driver,"SOURCE_AUTHORITIES = "),"SOURCE_AUTHORITIES = "+JSON.stringify(Object.fromEntries(targets.map(x=>[x.row.module,{packet_blob:x.origin.packet_blob,review_blob:x.origin.review_blob}]))));
 rd(line(driver,"GROUPS = "),'GROUPS = ["five_four_ten_seven_incoming1","five_four_seventeen_nine_incoming1"]');
 rd(line(driver,"SCOPES = "),'SCOPES = ["New actual offset-seven full1; exact accepted Foundation, RepeatZero and Incoming copied with zero old native.","New actual E17/A9 continuation full1; original Incoming batch context and accepted prefix validated with zero old native."]');
 rd("zero_following_three_gate.py",facts.driver);
 rd("Exactly the three frozen new cohort modules required","Exactly the two frozen new generic modules required");
 rd('["batched"] * 3','["batched"] * 2');
 rd("p196-r91-zero-following-three-control-v1","p196-r91-offset-seven-wrap-two-control-v1");
 rd('{FOUNDATION, REPEAT_ZERO}\n              and len(control["dependencies"]) == 2,\n              "Only exact accepted Foundation and RepeatZero may be staged"','{FOUNDATION, REPEAT_ZERO, INCOMING}\n              and len(control["dependencies"]) == 3,\n              "Only exact accepted Foundation, RepeatZero and Incoming may be staged"');
 rd("All three exact source authorities required","Both exact new source authorities required");
 rd('    adapter = load("r91_cohort_copy_only_binding", packet / "repeat_zero_binding.py")\n    bound = adapter.require_ready(control)','    incoming_adapter = load("r91_pair_copy_only_incoming_binding", packet / "incoming_binding.py")\n    incoming_bound = incoming_adapter.require_ready(control)\n    repeat_spec = incoming_adapter.repeat_zero_view(control)\n    adapter = load("r91_cohort_copy_only_binding", packet / "repeat_zero_binding.py")\n    bound = adapter.require_ready(repeat_spec)');
 rd("Original accepted Inlet identity differs","Original accepted RepeatZero identity differs");
 rd("adapter.validate_repeat_zero(control, material, expected_repeat_zero, h.parse_axioms)","adapter.validate_repeat_zero(repeat_spec, material, expected_repeat_zero, h.parse_axioms)\n    h.require(control['dependencies'][INCOMING] == incoming_bound['identity'], 'Original accepted Incoming identity differs')\n    incoming_material = {}\n    for role in incoming_adapter.REQUIRED:\n        if role in {'source', 'object'}:\n            suffix = '.lean' if role == 'source' else '.olean'\n            path = packet / 'work' / (INCOMING.replace('.', '/') + suffix)\n        else:\n            path = packet / 'provenance/incoming' / role\n        incoming_material[role] = path.read_bytes()\n    expected_incoming = json.loads((packet / 'provenance/incoming/EXPECTED_ROW.json').read_text())\n    incoming_adapter.validate_incoming(control, incoming_material, expected_incoming, h.parse_axioms)");
 rd('len(endpoints) == len(set(endpoints)) == 4, "Exactly four distinct endpoints required"','len(endpoints) == len(set(endpoints)) == 2, "Exactly two distinct endpoints required"');
 rd('set(MODULES) | {FOUNDATION, REPEAT_ZERO}\n              and len(closure) == 5, "Exact three-new/two-old reachable closure differs"','set(MODULES) | {FOUNDATION, REPEAT_ZERO, INCOMING}\n              and len(closure) == 5, "Exact two-new/three-old reachable closure differs"');
 rd('h.NATIVE_PROCESSES == 9, "Exactly nine new native proof stages required"','h.NATIVE_PROCESSES == 6, "Exactly six new native proof stages required"');
 rd("THREE_MODULES_FOUR_ENDPOINTS_PASS","TWO_MODULES_TWO_ENDPOINTS_PASS",2);
 rd("Three new reviewed targets in fixed order, four complete endpoint audits and nine new stages. Exact original Foundation and accepted RepeatZero are copied with zero old native. Each later target is blocked if an earlier target fails; complete original partial outcomes remain preserved.","Two new reviewed targets in fixed order, two complete endpoint audits and six new stages. Exact original Foundation, RepeatZero and Incoming are copied with zero old native. Incoming retains its genuine original batch context and accepted prefix; every original partial outcome is preserved.");
 rd('"native_processes": 9','"native_processes": 6');
 return {prepare,driver,changes};
}


function buildOffsetPairSupportFiles(baseline,facts,targets){
 const B=x=>typeof x==="string"?x:x.content,changes=[];
 function R(path,raw,a,b,count=1){if(a===b||raw.split(a).length-1!==count)throw Error("Exact support replacement "+path+" "+a.slice(0,60));changes.push({path,from:a,to:b,count});return raw.split(a).join(b);}
 let workflow=B(baseline.files["workflow.template.yml"]);
 for(const [a,b]of [
 ["Serotine91 Zero Following Three Reviewed Modules","Serotine91 Offset Seven And E17 Wrap Two Reviewed Modules"],
 ["research/serotine91-zero-following-three-verify-20261224",facts.branch],
 [baseline.directory,facts.directory],
 [".github/workflows/serotine91-zero-following-three.yml",facts.workflow_path],
 ["serotine91-zero-following-three","serotine91-offset-seven-wrap-two"],
 ["r91-zero-following-three",facts.temp_prefix],
 ["prepare_zero_following.py",facts.preparer],
 ["zero_following_three_gate.py",facts.driver],
 ["Validate exact Foundation and RepeatZero receipts then prepare three new targets with four full endpoints","Validate exact Foundation RepeatZero and Incoming receipts then prepare two new full1 targets"],
 ["Compile three new targets replay each same object and audit each complete endpoint","Compile two new targets replay each same object and audit both complete endpoints"]
 ])workflow=R("workflow.template.yml",workflow,a,b,workflow.split(a).length-1);
 let exporter=B(baseline.files["export_console_evidence.py"]);
 const match=exporter.match(/ALLOWLIST = \(\n([\s\S]*?)\n\)/);if(!match)throw Error("Literal exporter allowlist missing");
 const oldRows=[...match[1].matchAll(/^    \("([^"]+)", (\d+)\),$/gm)].map(m=>[m[1],Number(m[2])]);
 if(oldRows.length!==62)throw Error("Original literal 62-member exporter scope differs");
 const oldTargets=JSON.parse(B(baseline.files["input.json"])).modules.map(x=>x.module.split(".").pop());
 const general=oldRows.filter(([path])=>!oldTargets.some(t=>path.includes(t)));
 const targetRows=[];
 for(let index=0;index<targets.length;index++){
  const short=targets[index].row.module.split(".").pop();
  for(const [path,limit]of oldRows.filter(([path])=>path.includes(oldTargets[0]))){
   let name=path.split(oldTargets[0]).join(short).replace("/modules/00-","/modules/"+String(index).padStart(2,"0")+"-");
   targetRows.push([name,limit]);
  }
 }
 const rows=[...general.slice(0,6),["r91-zero-following-three-prepare/packet/provenance/INCOMING_COPY_RECEIPT.json",131072],...general.slice(6,12),...targetRows,...general.slice(12)].map(([p,n])=>[p.split("r91-zero-following-three").join(facts.temp_prefix),n]);
 if(rows.length!==48||new Set(rows.map(x=>x[0])).size!==48)throw Error("Exact 48-member new evidence scope required");
 const newList="ALLOWLIST = (\n"+rows.map(([p,n])=>"    ("+JSON.stringify(p)+", "+n+"),").join("\n")+"\n)";
 exporter=R("export_console_evidence.py",exporter,match[0],newList);
 exporter=R("export_console_evidence.py",exporter,"Read only the literal three-new-module evidence allowlist and emit bounded exact bytes.","Read only the literal two-new-module evidence allowlist and emit bounded exact bytes.");
 exporter=R("export_console_evidence.py",exporter,"P196_R91_ZERO_FOLLOWING_THREE_BYTES_V1","P196_R91_OFFSET_SEVEN_WRAP_TWO_BYTES_V1");
 let outcome=B(baseline.files["save_job_outcomes.py"]);
 outcome=R("save_job_outcomes.py",outcome,"p196-zero-following-three-original-job-outcomes-v1","p196-offset-seven-wrap-two-original-job-outcomes-v1");
 return {workflow_template:workflow,exporter,outcome,allowlist:rows,changes};
}


function reproduceOffsetPairPreparation(payload,spec) {
 const P=raw=>{const b=utf8(raw);return {bytes:b.length,sha256:sha256(b),git_blob:gitBlob(b)};};
 const B=x=>typeof x==="string"?x:x.content,save=v=>JSON.stringify(v,null,2)+"\n";
 const staged={},receipts={};const stage=(path,rawOrPin)=>{
  if(Object.hasOwn(staged,path))throw Error("Duplicate prepared path "+path);
  const pin=typeof rawOrPin==="string"?P(rawOrPin):rawOrPin;staged[path]={bytes:pin.bytes,sha256:pin.sha256};
 };
 const F="P196.Foundations.LychrelDigitSums",R="P196.Direct196Nongrowth.ElevenFiveFourFiveRepeatZero",I="P196.Direct196Nongrowth.ElevenFiveFourFiveRepeatZeroIncoming";
 for(const name of ["offset_seven_wrap_two_gate.py","successor_gate.py","consumer_runtime_hydrate.py","lean_source.py","repeat_zero_binding.py","incoming_binding.py"])stage(name,B(payload[name]));
 for(const row of spec.modules){
  const short=row.module.split(".").pop();
  stage("work/"+row.module.replaceAll(".","/")+".lean",B(payload["sources/"+short+".lean.txt"]));
  stage(row.audit_path,B(payload[row.audit_path]));
  for(const name of ["SOURCE_PACKET.json","ENDPOINTS.json","support_source_review.json"]){
   const rel="targets/"+short+"/"+name;stage("provenance/"+rel,B(payload[rel]));
  }
 }
 const origin=JSON.parse(B(payload["FOUNDATION_ORIGIN.json"])),copied=[];
 for(const suffix of [".lean",".olean",".trace"]){
  const d=origin.material[suffix];stage("work/"+F.replaceAll(".","/")+suffix,d);
  copied.push({suffix,bytes:d.bytes,sha256:d.sha256,git_blob:d.git_blob});
 }
 for(const [key,folder]of [["accepted_repeat_zero","repeat-zero"],["accepted_incoming","incoming"]]){
  const bound=spec[key];
  for(const [role,suffix]of [["source",".lean"],["object",".olean"]])stage("work/"+bound.module.replaceAll(".","/")+suffix,bound.files[role]);
  for(const [role,d]of Object.entries(bound.files))if(!["source","object"].includes(role))stage("provenance/"+folder+"/"+role,d);
 }
 for(const name of ["input.json","FOUNDATION_ORIGIN.json","repeat-zero/EXPECTED_ROW.json","incoming/EXPECTED_ROW.json"])stage("provenance/"+name,B(payload[name]));
 const pins=b=>Object.fromEntries(Object.entries(b.files).map(([k,d])=>[k,{bytes:d.bytes,sha256:d.sha256,git_blob:d.git_blob}]));
 const r=spec.accepted_repeat_zero;
 const repeat={status:"EXACT_ORIGINAL_REPEAT_ZERO_FULL2_BATCH_CONTEXT_VALIDATED_COPY_ONLY",module:R,
  identity:r.identity,source_candidate:r.source_candidate,workflow_run:String(r.workflow_run),original_batch_index:3,
  original_batch_modules:r.original_batch_modules,original_endpoint_counts:r.original_endpoint_counts,original_accepted_prefix:r.original_accepted_prefix,
  restored_modules:[F,R],original_files:pins(r),native_processes:0,dependency_compilations:0,dependency_replays:0};
 const i=spec.accepted_incoming;
 const incoming={status:"EXACT_ORIGINAL_INCOMING_FULL2_BATCH_PREFIX_VALIDATED_COPY_ONLY",module:I,
  identity:i.identity,source_candidate:i.source_candidate,workflow_run:String(i.workflow_run),original_batch_index:1,
  original_batch_modules:i.original_batch_modules,original_endpoint_counts:i.original_endpoint_counts,
  original_dependencies:i.original_dependencies,original_accepted_prefix:i.original_accepted_prefix,restored_modules:[F,R,I],
  prefix_objects_restored:false,original_files:pins(i),native_processes:0,dependency_compilations:0,dependency_replays:0};
 const foundation={status:"EXACT_ORIGINAL_FOUNDATION_GIT_BLOBS_COPIED_NO_NATIVE",carrier:origin.carrier,files:copied,
  native_processes:0,dependency_compilations:0,dependency_replays:0,provider_proof_archives_downloaded:0};
 for(const [name,value]of [["REPEAT_ZERO_COPY_RECEIPT.json",repeat],["INCOMING_COPY_RECEIPT.json",incoming],["FOUNDATION_COPY_RECEIPT.json",foundation]]){
  const raw=save(value);stage("provenance/"+name,raw);receipts[name]={value,raw,pin:P(raw)};
 }
 const files=Object.fromEntries(Object.keys(staged).sort().map(k=>[k,staged[k]]));
 const control={schema:"p196-r91-offset-seven-wrap-two-control-v1",status:spec.status,modules:spec.modules,
  dependencies:spec.dependencies,accepted_repeat_zero:r,accepted_incoming:i,toolchain:spec.toolchain,checker_commit:spec.checker_commit,
  runtime:spec.runtime,source_origins:spec.source_origins,dependency_compilations:0,dependency_replays:0,files};
 const raw=save(control);return {control,raw,pin:P(raw),files,receipts};
}


function validateOriginalIncomingText(spec, material, descriptors, expectedRow, approvalPin) {
 const checks=[];const check=(name,ok,detail)=>{checks.push({name,passed:!!ok,...(detail===undefined?{}:{detail})});if(!ok)throw Error(name);};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const sortedEq=(a,b)=>eq([...a].sort(),[...b].sort());
 const P=raw=>{const b=utf8(raw);return {bytes:b.length,sha256:sha256(b),git_blob:gitBlob(b)};};
 const pick=d=>({bytes:d.bytes,sha256:d.sha256,git_blob:d.git_blob});
 const j=n=>JSON.parse(material[n]);const approval=j("root_acceptance"),control=j("prepared_control"),root=j("root_result"),reuse=j("dependency_reuse");
 const F="P196.Foundations.LychrelDigitSums",R="P196.Direct196Nongrowth.ElevenFiveFourFiveRepeatZero",I="P196.Direct196Nongrowth.ElevenFiveFourFiveRepeatZeroIncoming";
 const B=spec.accepted_incoming,selected=approval.modules[1],candidate="4dae1f189b95a90eada5f9ec0b7fde9a31fca584",run="51917488653";
 const names=["P196.Direct196Nongrowth.ElevenFiveFourFiveRepeatZeroCenterGap",I,"P196.Direct196Nongrowth.ElevenFiveFourZeroPreviousQColumnFilter"],counts=[1,2,1];
 check("All thirty original text bodies and one separately pinned binary descriptor",Object.keys(material).length===30&&Object.keys(descriptors).length===31&&!Object.hasOwn(material,"object"));
 for(const [role,raw]of Object.entries(material)){
  const d=descriptors[role];check(role+" raw byte/SHA256/Git identity",eq(P(raw),pick(d)));
  check(role+" immutable original carrier path",d.commit===B.carrier&&d.path.startsWith("reports/research/Direct196Nongrowth/ZeroFollowingThreeR1/51917488653_1/")&&!d.path.includes(".."));
 }
 check("Exact Root approval pin",eq(P(material.root_acceptance),approvalPin));
 check("Actual Root status and scope",approval.schema==="p196-root-corrected-three-r1-original-acceptance-v1"&&approval.status==="PASS_ROOT_ORIGINAL_NINE_STAGES_FULL4_SOURCE_TYPES_OBJECTS_AND_RUNTIME"&&approval.new_native_processes===9&&approval.old_native_processes===0);
 check("Root176 and decoder924 actual checks",approval.root_check_count===176&&approval.checks.length===176&&approval.checks.every(c=>c.passed===true)&&approval.decoder_checks===924);
 check("Original candidate/run/job/attempt",approval.candidate===candidate&&String(approval.run)===run&&approval.job===160516686019&&approval.attempt===1);
 check("Root accepted delta and original acquisition custody",approval.owned_groups_after-approval.owned_groups_before===3&&approval.original_log_acquisitions===1&&approval.original_archive_acquisitions===0);
 check("Original independent controller",approval.controller==="6d542bfa9d222725fd1b067e7be208839810b94a"&&approval.controller_review==="4bd00fafb0d40c26b6e3671d4883fc457908ee57");
 check("New readiness real original Incoming",spec.status==="READY_WITH_GENUINE_REPEAT_ZERO_AND_INCOMING_FULL2"&&B.status==="ROOT_ACCEPTED_ORIGINAL_INCOMING_FULL2"&&B.module===I&&B.native_reruns===0);
 check("Exact immutable binding descriptors",eq(B.files,descriptors));
 check("Selected original Incoming semantic imports",eq(B.original_imports,[R])&&eq(expectedRow.imports,[R]));
 check("Original batch context 3/full4/9 at index1",B.original_batch_index===1&&eq(B.original_batch_modules,names)&&eq(B.original_endpoint_counts,counts)&&B.original_batch_native_processes===9);
 check("Control schema and three ordered targets",control.schema==="p196-r91-zero-following-three-control-v1"&&eq(control.modules.map(r=>r.module),names)&&eq(control.modules.map(r=>r.endpoints.length),counts));
 check("Selected complete expected row",eq(control.modules[1],expectedRow)&&eq(j("module_control"),expectedRow));
 check("Actual prepare/run control semantic values (raw encodings distinct)",eq(control,j("run_control"))&&P(material.prepared_control).sha256!==P(material.run_control).sha256);
 check("Original complete input rows",eq(j("original_input").modules,control.modules)&&eq(j("original_input").dependencies,control.dependencies));
 check("Exact original old2 context",eq(control.dependencies,B.original_dependencies)&&eq(control.dependencies,{[F]:spec.dependencies[F],[R]:spec.dependencies[R]}));
 check("Exact unchanged accepted RepeatZero descriptor",eq(control.accepted_repeat_zero,spec.accepted_repeat_zero)&&eq(j("original_input").accepted_repeat_zero,spec.accepted_repeat_zero));
 check("Original old native zero",control.dependency_compilations===0&&control.dependency_replays===0);
 check("Original runtime and toolchain",eq(control.runtime,spec.runtime)&&control.toolchain===spec.toolchain&&control.checker_commit===spec.checker_commit);
 check("Original actual accepted driver",control.files.zero_following_three_gate_py===undefined&&control.files["zero_following_three_gate.py"].sha256==="23ab4c0c9e160d29cba16877eaa579ab1afd45f957980b20622ee8d7bad20b49");
 check("Selected Root approval preserved verbatim",eq(B.original_accepted_import,selected));
 check("Object exact Root-approved identity without local raw acquisition",eq(pick(descriptors.object),selected.object)&&B.object_bytes===2093992&&B.identity.object_sha256==="9f522fbafcfa3ea445bba997222497adc872d30c41eeb35401131b29afbcb22c");
 const inventory=Object.fromEntries(approval.text_inventory.map(d=>[d.path,d]));
 check("Unique original text inventory",Object.keys(inventory).length===approval.text_inventory.length);
 for(const [role,d]of Object.entries(descriptors))if(!["object","root_acceptance"].includes(role))check(role+" Root inventory pin",eq(pick(inventory[d.original_path]),pick(d)));
 const audit=r=>r.audit_header+r.type_examples.join("\n")+"\n"+r.endpoints.map(e=>"#print axioms "+e+"\n").join("");
 check("Selected full2 literal audit",material.audit===audit(expectedRow)&&expectedRow.type_examples.length===2);
 check("Original complete full4 root result",root.status==="THREE_MODULES_FOUR_ENDPOINTS_PASS"&&root.native_processes===9&&root.dependency_compilations===0&&root.dependency_replays===0&&root.accepted_modules.length===3&&eq(root.endpoints,control.modules.flatMap(r=>r.endpoints)));
 check("Original root candidate/run",root.source_commit===candidate&&String(root.workflow_run)===run);
 const work=j("compile").cwd,compiler="/workspace/scratch/ffba608bf883/native_runtime/runtime/toolchain/bin/lean",checker="/workspace/scratch/ffba608bf883/native_runtime/runtime/checker/.lake/build/bin/lean4checker";
 const lim={memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200};
 check("Exact original work suffix",work.startsWith("/")&&work.endsWith("/r91-zero-following-three-r1-run/work"));
 const parseAxioms=(log,endpoints)=>{
  const pattern=/'([^']+)' depends on axioms:\s*\[([^\]]*)\]/g;
  const matches=[...log.matchAll(pattern)],out={};
  check("Exact original axiom record set "+endpoints[0],matches.length===endpoints.length&&new Set(matches.map(x=>x[1])).size===endpoints.length&&sortedEq(matches.map(x=>x[1]),endpoints));
  check("No extra original axiom output "+endpoints[0],log.replace(pattern,"").trim()==="");
  for(const match of matches){
   out[match[1]]=match[2].split(",").map(x=>x.trim()).filter(Boolean);
   check("Only standard original logical axioms "+match[1],out[match[1]].every(a=>["propext","Classical.choice","Quot.sound"].includes(a)));
  }return out;
 };
 for(let i=0;i<3;i++){
  const e=approval.modules[i],r=control.modules[i],item=root.accepted_modules[i],short=r.module.split(".").pop(),relative="modules/"+String(i).padStart(2,"0")+"-"+short;
  check("Original module"+i+" identity/order",e.module===r.module&&item.module===r.module);
  for(const [label,left,right]of [["full types",e.full_types,r.type_examples],["result full types",item.explicit_type_examples,r.type_examples],["endpoints",e.endpoints,r.endpoints],["result endpoints",item.endpoints,r.endpoints],["axioms",item.axioms,e.axioms]])check("Original module"+i+" "+label,eq(left,right));
  check("Original module"+i+" full source/audit pins",e.source.bytes===r.source_bytes&&e.source.sha256===r.source_sha256&&item.source_sha256===r.source_sha256&&e.audit.bytes===r.audit_bytes&&e.audit.sha256===r.audit_sha256&&item.audit_sha256===r.audit_sha256);
  check("Original module"+i+" exact result/object",item.status==="STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_TYPE_AXIOM_AUDIT_PASS"&&item.object_sha256===e.object.sha256&&item.object_bytes===e.object.bytes&&item.result_sha256===e.result.sha256);
  check("Original module"+i+" unchanged control/driver",item.control_sha256===P(material.prepared_control).sha256&&item.driver_sha256===control.files["zero_following_three_gate.py"].sha256);
  check("Original module"+i+" scope/candidate/run",item.full_type_examples===counts[i]&&item.native_processes===3&&item.dependency_compilations===0&&item.dependency_replays===0&&item.source_commit===candidate&&String(item.workflow_run)===run);
  check("Original module"+i+" source/review authority",e.original_source_packet===item.original_source_packet_blob&&e.original_source_packet===r.source_origin.packet_blob&&e.independent_source_review===item.independent_source_review_blob&&e.independent_source_review===r.source_origin.review_blob);
  check("Original module"+i+" exact report paths",item.result_path===relative+"/result.json"&&e.result_path==="r91-zero-following-three-r1-run/"+relative+"/result.json"&&e.audit_path==="r91-zero-following-three-r1-run/"+relative+"/ImportedAudit.lean");
  const src=work+"/"+r.module.replaceAll(".","/")+".lean",obj=src.replace(/\.lean$/,".olean"),ap=work.slice(0,-5)+"/"+relative+"/ImportedAudit.lean";
  check("Original module"+i+" exact source/object paths",e.source_path==="r91-zero-following-three-r1-run/work/"+r.module.replaceAll(".","/")+".lean"&&e.object_path===e.source_path.replace(/\.lean$/,".olean"));
  const cmds=[[compiler,"-DwarningAsError=true","-j1","-o",obj,src],[checker,"-v",r.module],[compiler,"-DwarningAsError=true","-j1",ap]];
  check("Original module"+i+" exactly three records",item.records.length===3);
  for(let j=0;j<3;j++){
   const rec=item.records[j],stage=["compile","replay","audit"][j],sum=approval.records[3*i+j],log=inventory["r91-zero-following-three-r1-run/"+relative+"/evidence/"+stage+".log"];
   check("Original "+i+"/"+stage+" PASS",rec.stage===stage&&rec.status==="PASS"&&rec.exit_code===0);
   check("Original "+i+"/"+stage+" command",eq(rec.command,cmds[j]));
   check("Original "+i+"/"+stage+" cwd/thread/caps",rec.cwd===work&&rec.LEAN_PATH===work&&rec.LEAN_NUM_THREADS==="1"&&eq(rec.limits,lim));
   check("Original "+i+"/"+stage+" source/audit/object",rec.source_sha256===r.source_sha256&&rec.audit_source_sha256===r.audit_sha256&&rec.object_sha256===e.object.sha256&&rec.object_bytes===e.object.bytes);
   check("Original "+i+"/"+stage+" log",rec.log_sha256===log.sha256);
   check("Original "+i+"/"+stage+" object stage policy",j===0?!Object.hasOwn(rec,"input_object_sha256"):rec.input_object_sha256===rec.object_sha256);
   check("Original "+i+"/"+stage+" finite duration",Number.isFinite(rec.seconds)&&rec.seconds>=0);
   check("Original "+i+"/"+stage+" Root summary",sum.module===r.module&&sum.stage===stage&&sum.seconds===rec.seconds&&eq(sum.command,rec.command)&&sum.source_sha256===rec.source_sha256&&eq(sum.object,e.object)&&eq(sum.log,pick(log)));
  }
 }
 const prefix=approval.modules.slice(0,1).map(e=>({module:e.module,source_sha256:e.source.sha256,object_sha256:e.object.sha256,result_sha256:e.result.sha256}));
 check("Exact original accepted CenterGap prefix",eq(B.original_accepted_prefix,prefix)&&eq(reuse.accepted_prior_targets,prefix));
 for(const [i,p]of [[0,"prefix_"],[1,""]]){
  const row=control.modules[i],entry=approval.modules[i],result=j(p?"prefix_result":"module_result"),accepted=root.accepted_modules[i];
  for(const [k,v]of Object.entries(result))check("Raw original module"+i+" result "+k,eq(accepted[k],v));
  const rawResult=material[p?"prefix_result":"module_result"];
  check("Raw original module"+i+" result pin",eq(P(rawResult),entry.result)&&accepted.result_sha256===P(rawResult).sha256);
  check("Raw original module"+i+" source/audit",eq(P(material[p+"source"]),entry.source)&&eq(P(material[p+"audit"]),entry.audit)&&material[p+"audit"]===audit(row));
  check("Raw original module"+i+" control",eq(j(p+"module_control"),row));
  const reuse=j(p+"dependency_reuse"),prior=approval.modules.slice(0,i).map(e=>({module:e.module,source_sha256:e.source.sha256,object_sha256:e.object.sha256,result_sha256:e.result.sha256}));
  check("Raw original module"+i+" full reuse context",eq(reuse.original_dependencies,control.dependencies)&&eq(reuse.accepted_prior_targets,prior)&&reuse.dependency_compilations===0&&reuse.dependency_replays===0);
  const records=["compile","replay","audit_record"].map(k=>j(p+k));
  check("Raw original module"+i+" records",eq(records,result.records));
  for(let n=0;n<3;n++)check("Raw original module"+i+" stage"+n+" log/context",records[n].log_sha256===P(material[p+["compile_log","replay_log","audit_log"][n]]).sha256&&records[n].dependency_reuse_sha256===P(material[p+"dependency_reuse"]).sha256);
  check("Raw original module"+i+" full axiom audit",eq(parseAxioms(material[p+"audit_log"],row.endpoints),entry.axioms));
 }
 const rt=j("runtime_receipt");
 check("Exact original runtime",rt.status==="EXACT_ACCEPTED_RUNTIME_HYDRATED_NO_NATIVE_LAUNCH"&&rt.artifact_id===17786433755&&rt.destination==="/workspace/scratch/ffba608bf883/native_runtime"&&rt.manifest_sha256===spec.runtime.manifest_sha256&&rt.export_receipt_sha256===spec.runtime.export_receipt_sha256);
 check("Runtime original native/build counters0",["native_processes_launched","runtime_builds","p196_compilations","p196_replays","proof_acceptance_credit"].every(k=>rt[k]===0));
 const fc=j("foundation_copy"),rc=j("repeat_zero_copy");
 check("Original Foundation copy-only receipt",fc.status==="EXACT_ORIGINAL_FOUNDATION_GIT_BLOBS_COPIED_NO_NATIVE"&&["native_processes","dependency_compilations","dependency_replays","provider_proof_archives_downloaded"].every(k=>fc[k]===0));
 check("Original RepeatZero copy-only receipt",rc.status==="EXACT_ORIGINAL_REPEAT_ZERO_FULL2_BATCH_CONTEXT_VALIDATED_COPY_ONLY"&&rc.module===R&&eq(rc.identity,spec.dependencies[R])&&eq(rc.original_accepted_prefix,spec.accepted_repeat_zero.original_accepted_prefix)&&["native_processes","dependency_compilations","dependency_replays"].every(k=>rc[k]===0));
 check("Original explicit absent traces preserved",eq(approval.absent,names.map(n=>({path:"r91-zero-following-three-r1-run/work/"+n.replaceAll(".","/")+".trace",status:"ABSENT"}))));
 check("Current restoration excludes original CenterGap prefix object",eq(B.restoration_scope.restored_modules,[F,R,I])&&B.restoration_scope.original_prefix_objects_restored===false&&!Object.hasOwn(spec.dependencies,names[0]));
 return {schema:"p196-original-incoming-copy-only-text-binding-checks-v1",status:"PASS_EXACT_ORIGINAL_TEXT_CONTEXT_AND_ROOT_APPROVED_OBJECT_PIN",check_count:checks.length,checks,
  source:P(material.source),audit:P(material.audit),original_object:pick(descriptors.object),root_acceptance:approvalPin,
  object_bytes_reacquired_for_this_check:0,object_hash_recomputed_for_this_check:false,
  original_binary_validation:"The hosted preparer and preflight independently hash the exact copied binary against the Root-approved byte/SHA256/Git triple.",
  native_processes:0,provider_acquisitions:0,acceptance_changes:0};
}


function checkOffsetPairAuthor(ctx) {
 const checks=[],B=x=>typeof x==="string"?x:x.content;
 function C(name,ok){checks.push({name,passed:!!ok});if(!ok)throw Error(name);}
 const P=raw=>{const b=utf8(raw);return {bytes:b.length,sha256:sha256(b),git_blob:gitBlob(b)};};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),clone=x=>JSON.parse(JSON.stringify(x));
 const f=ctx.files,spec=ctx.spec,base=ctx.baseline,targets=ctx.targets;
 const control=buildOffsetPairControls(base,ctx.facts,targets),support=buildOffsetPairSupportFiles(base,ctx.facts,targets);
 for(const [path,raw]of [["prepare_offset_pair.py",control.prepare],["offset_seven_wrap_two_gate.py",control.driver],["workflow.template.yml",support.workflow_template],["export_console_evidence.py",support.exporter],["save_job_outcomes.py",support.outcome]])C("Reproducible exact text "+path,f[path]===raw);
 const oldNames={"prepare_offset_pair.py":"prepare_zero_following.py","offset_seven_wrap_two_gate.py":"zero_following_three_gate.py"};
 for(const path of ["prepare_offset_pair.py","offset_seven_wrap_two_gate.py","workflow.template.yml","export_console_evidence.py","save_job_outcomes.py"]){
  const recipe=[...control.changes,...support.changes].filter(x=>x.path===path),history=[];
  let forward=B(base.files[oldNames[path]||path]);
  for(const [n,x]of recipe.entries()){
   const positions=[];let at=0;
   while((at=forward.indexOf(x.from,at))!==-1){positions.push(at);at+=x.from.length;}
   C("Forward replacement count "+path+" "+n,positions.length===x.count);
   const before=forward,after=forward.split(x.from).join(x.to);
   history.push({before,after,from:x.from,to:x.to,positions:positions.map((v,i)=>v+i*(x.to.length-x.from.length))});forward=after;
  }
  C("Forward whole control reproduction "+path,forward===f[path]);
  let raw=f[path];
  for(const [n,x]of [...history].reverse().entries()){
   C("Inverse exact stage boundary "+path+" "+n,raw===x.after);
   for(const pos of [...x.positions].reverse()){
    C("Inverse exact substring position "+path+" "+n+"/"+pos,raw.slice(pos,pos+x.to.length)===x.to);
    raw=raw.slice(0,pos)+x.from+raw.slice(pos+x.to.length);
   }
   C("Inverse complete prior stage "+path+" "+n,raw===x.before);
  }
  C("Whole inherited body reconstructed "+path,raw===B(base.files[oldNames[path]||path]));
 }
 for(const name of ["successor_gate.py","consumer_runtime_hydrate.py","lean_source.py","repeat_zero_binding.py","FOUNDATION_ORIGIN.json"])
  C("Byte-exact existing accepted helper "+name,f[name]===B(base.files[name]));
 const spans=raw=>{const matches=[...raw.matchAll(/^def ([A-Za-z_]\w*)\(/gm)],o={};for(let i=0;i<matches.length;i++){const start=matches[i].index,end=matches[i+1]?.index??raw.indexOf("\nif __name__==",start);o[matches[i][1]]=raw.slice(start,end<0?raw.length:end).trimEnd();}return o;};
 const preserved=[];
 for(const [newPath,oldPath]of Object.entries(oldNames)){
  const old=spans(B(base.files[oldPath])),now=spans(f[newPath]);
  for(const [name,raw]of Object.entries(old))if(name!=="main"){C("Unchanged inherited function "+newPath+"/"+name,now[name]===raw);preserved.push({file:newPath,name,sha256:P(raw).sha256});}
 }
 C("31 exact Incoming original roles",eq(Object.keys(spec.accepted_incoming.files),ctx.requiredRoles)&&ctx.requiredRoles.length===31);
 C("Actual Incoming ready adapter",!f["incoming_binding.py"].includes("AUTHORITY = None")&&!f["incoming_binding.py"].includes("DRAFT")&&f["incoming_binding.py"].includes("def validate_incoming("));
 C("Incoming validator has no process/network/native/ref mutation",!/\b(?:subprocess|urllib|requests|os\.system|Popen|exec_command|run_stage)\b/.test(f["incoming_binding.py"]));
 for(const name of ["APPROVAL_PIN","CONTROL_PIN","ROOT_PIN","SOURCE_PIN","OBJECT_PIN","AUDIT_PIN"])C("Pinned original authority "+name,f["incoming_binding.py"].includes(name+" = "));
 C("Incoming readiness before any old fetch",control.prepare.indexOf("incoming_adapter.require_ready(spec)")<control.prepare.indexOf("originals={role:fetch("));
 C("Incoming validation before any target work",control.driver.indexOf("incoming_adapter.validate_incoming(")<control.driver.indexOf('work = output / "work"'));
 C("Exact all-old adapter still validates original RepeatZero",control.prepare.includes("adapter.validate_repeat_zero(repeat_spec,originals,expected_repeat_zero,engine.parse_axioms)")&&control.driver.includes("adapter.validate_repeat_zero(repeat_spec, material, expected_repeat_zero, h.parse_axioms)"));
 C("New explicit input scope",eq(spec.scope,{new_module_count:2,new_endpoint_count:2,new_native_processes:6,old_module_count:3,old_native_processes:0,project_import_closure_count:5}));
 C("New input contains real accepted Incoming and no pending marker",spec.status==="READY_WITH_GENUINE_REPEAT_ZERO_AND_INCOMING_FULL2"&&!JSON.stringify(spec).includes("PENDING")&&spec.accepted_incoming.original_accepted_import.object.git_blob==="bb98768f61e780f184d91aee4ee35113ebfc369e");
 const moduleNames=targets.map(t=>t.row.module);
 C("Exact two new module order",eq(spec.modules.map(x=>x.module),moduleNames));
 const sources={};let endpoints=[];
 for(let i=0;i<2;i++){
  const row=spec.modules[i],short=row.module.split(".").pop(),source=f["sources/"+short+".lean.txt"],audit=f[row.audit_path],origin=row.source_origin;
  const packetRaw=f["targets/"+short+"/SOURCE_PACKET.json"],reviewRaw=f["targets/"+short+"/support_source_review.json"];
  const packet=JSON.parse(packetRaw),review=JSON.parse(reviewRaw),meta=JSON.parse(f["targets/"+short+"/ENDPOINTS.json"]);
  C("New source authority "+row.module,P(packetRaw).git_blob===origin.packet_blob&&P(reviewRaw).git_blob===origin.review_blob);
  C("Complete original reviewed source packet "+row.module,B(packet.files[short+".lean.txt"])===source&&B(packet.files["ImportedAudit.lean.txt"])===audit);
  for(const [kind,raw]of [["source",source],["audit",audit]]){
   C("Current "+kind+" pin "+row.module,P(raw).bytes===row[kind+"_bytes"]&&P(raw).sha256===row[kind+"_sha256"]);
   for(const k of ["bytes","sha256","git_blob"])C("Independent "+kind+" "+k+" "+row.module,review[kind][k]===P(raw)[k]);
  }
  C("Exact actual source review verdict "+row.module,review.status==="PASS_INDEPENDENT_SOURCE_API_MATH_FULL1_NATIVE_PENDING"&&review.check_count===targets[i].review_check_count);
  for(const k of ["module","endpoints","audit_header","type_examples","audit_layout"])C("Exact full metadata "+k+" "+row.module,eq(row[k],meta[k]));
  C("Single full endpoint "+row.module,row.endpoints.length===1&&row.type_examples.length===1&&row.audit_layout==="batched"&&/^example(?:\s|$)/.test(row.type_examples[0]));
  C("Full expanded batched audit "+row.module,audit===row.audit_header+row.type_examples.join("\n")+"\n"+row.endpoints.map(x=>"#print axioms "+x+"\n").join(""));
  C("Exact literal imports "+row.module,eq([...source.matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(m=>m[1]),row.imports));
  C("No new object provided "+row.module,!Object.keys(f).some(p=>p.endsWith(short+".olean")));
  C("No invented source-owner commit "+row.module,row.original_source_commit===null&&row.source_origin.source_owner_commit===null);
  sources[row.module]=source;endpoints.push(...row.endpoints);
 }
 C("Two distinct full endpoints",endpoints.length===2&&new Set(endpoints).size===2);
 const F="P196.Foundations.LychrelDigitSums",R="P196.Direct196Nongrowth.ElevenFiveFourFiveRepeatZero",I="P196.Direct196Nongrowth.ElevenFiveFourFiveRepeatZeroIncoming";
 sources[F]=ctx.foundationRaw;sources[R]=f["original-repeat-zero/source.lean.txt"];sources[I]=ctx.incomingMaterial.source;
 C("Exact Foundation source API pin",P(sources[F]).sha256===spec.dependencies[F].source_sha256);
 C("Exact RepeatZero source API pin",P(sources[R]).sha256===spec.dependencies[R].source_sha256);
 C("Exact Incoming source API pin",P(sources[I]).sha256===spec.dependencies[I].source_sha256);
 const todo=[...moduleNames],closure=new Set();
 while(todo.length){const n=todo.pop();if(closure.has(n))continue;C("Literal closure supplier "+n,typeof sources[n]==="string");closure.add(n);todo.push(...[...sources[n].matchAll(/^import\s+(P196\.[A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1]));}
 C("Exact2-new/3-old semantic closure",eq([...closure].sort(),Object.keys(sources).sort())&&closure.size===5);
 C("CenterGap prefix excluded from semantic imports",!closure.has("P196.Direct196Nongrowth.ElevenFiveFourFiveRepeatZeroCenterGap")&&spec.accepted_incoming.restoration_scope.original_prefix_objects_restored===false);
 const prepared=reproduceOffsetPairPreparation(f,spec);
 C("Exact deterministic prepared control",prepared.raw===ctx.prepared.raw);
 C("Both original copied receipts reproduce actually accepted original raw bytes",prepared.receipts["REPEAT_ZERO_COPY_RECEIPT.json"].raw===ctx.incomingMaterial.repeat_zero_copy&&prepared.receipts["FOUNDATION_COPY_RECEIPT.json"].raw===ctx.incomingMaterial.foundation_copy);
 C("No unresolved marker in prepared control",!prepared.raw.includes("PENDING"));
 const work=Object.keys(prepared.files).filter(p=>p.startsWith("work/"));
 C("Exactly5 prepared sources",work.filter(p=>p.endsWith(".lean")).length===5);
 C("Exactly3 copied old objects",work.filter(p=>p.endsWith(".olean")).length===3);
 C("Only accepted Foundation trace",work.filter(p=>p.endsWith(".trace")).length===1&&work.includes("work/P196/Foundations/LychrelDigitSums.trace"));
 C("No original CenterGap prefix object staged",!work.some(p=>p.includes("RepeatZeroCenterGap")));
 C("Incoming copy receipt binds every original role",Object.keys(prepared.receipts["INCOMING_COPY_RECEIPT.json"].value.original_files).length===31);
 C("Copy receipts remain native0",Object.values(prepared.receipts).every(r=>r.value.native_processes===0&&r.value.dependency_compilations===0&&r.value.dependency_replays===0));
 C("All exact original raw Incoming texts preserved",Object.entries(ctx.incomingMaterial).every(([role,raw])=>Object.values(f).includes(raw)));
 const workflow=f["workflow.template.yml"];
 C("Explicit bash shell",workflow.includes("defaults:\n  run:\n    shell: bash"));
 C("Read-only workflow permissions",workflow.includes("permissions:\n  contents: read\n  actions: read")&&!workflow.includes("contents: write"));
 C("Exact branch and scope paths",workflow.includes(ctx.facts.branch)&&workflow.includes(ctx.facts.directory)&&workflow.includes(ctx.facts.workflow_path));
 C("No workflow dispatch or scheduled original retry",!workflow.includes("workflow_dispatch")&&!workflow.includes("schedule:"));
 C("Fixed accepted runtime artifact and narrow existing setup",workflow.includes("actions/artifacts/17786433755/zip")&&workflow.includes('sudo mkdir -p /workspace/scratch/ffba608bf883\n          sudo chown "$USER" /workspace/scratch/ffba608bf883'));
 C("Workflow preserves every failure and actual outcome",workflow.includes("if: always()")&&workflow.includes("save_job_outcomes.py")&&workflow.includes("actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02"));
 C("Exporter only read-only bounded original output",support.allowlist.length===48&&support.allowlist.every(r=>!r[0].includes("LychrelDigitSums")&&!r[0].includes("RepeatZero.lean")&&!r[0].includes("RepeatZero.olean")&&!r[0].includes("RepeatZeroIncoming.lean")&&!r[0].includes("RepeatZeroIncoming.olean")));
 C("Exact bounded evidence exporter limits",f["export_console_evidence.py"].includes("MAX_TOTAL_RAW_BYTES = 24 * 1024 * 1024")&&f["export_console_evidence.py"].includes("MAX_CONSOLE_BYTES = 36 * 1024 * 1024"));
 C("Only six current new native stages",control.driver.includes('h.NATIVE_PROCESSES == 6')&&control.driver.includes('"native_processes": 6')&&control.driver.includes('"dependency_compilations": 0, "dependency_replays": 0'));
 const nativeBlock=raw=>{const start=raw.indexOf('            records.append(h.run_stage("compile",'),end=raw.indexOf("            axioms = h.parse_axioms(",start);if(start<0||end<0)throw Error("Native block absent");return raw.slice(start,end);};
 C("Entire accepted native call sequence is byte-exact",nativeBlock(control.driver)===nativeBlock(B(base.files["zero_following_three_gate.py"])));
 C("Same object and snapshots guards retained",control.driver.includes('h.require(digest(obj) == object_hash, "Target object changed between proof stages")')&&control.driver.includes("h.check_snapshots(snapshots)")&&control.driver.includes("h.validate_runtime(args, control)"));
 C("Strict whole-payload membership remains required",control.prepare.includes("set(manifest['files'])|{'payload_manifest.json'}")&&control.driver.includes('set(control["files"]) | {"control.json"}'));
 const original=validateOriginalIncomingText(spec,ctx.incomingMaterial,ctx.incomingDescriptors,JSON.parse(f["incoming/EXPECTED_ROW.json"]),ctx.incomingApprovalPin);
 C("Executed complete original text validator308",original.check_count===308&&original.checks.every(c=>c.passed));
 const negative=[];
 for(const [name,mutate]of [
  ["Wrong original prefix object",x=>{x.spec.accepted_incoming.original_accepted_prefix[0].object_sha256="0".repeat(64);}],
  ["Wrong accepted Incoming object",x=>{x.spec.accepted_incoming.object_bytes++;}],
  ["Changed original full2 metadata",x=>{x.expected.type_examples[0]+=" ";}],
  ["Wrong original audit bytes",x=>{x.material.audit+="\n";}],
  ["Wrong Root original approval",x=>{x.material.root_acceptance+=" ";}]
 ]){
  const x={spec:clone(spec),material:{...ctx.incomingMaterial},descriptors:clone(ctx.incomingDescriptors),expected:JSON.parse(f["incoming/EXPECTED_ROW.json"])};
  mutate(x);let rejected=false;try{validateOriginalIncomingText(x.spec,x.material,x.descriptors,x.expected,ctx.incomingApprovalPin);}catch(_){rejected=true;}
  C("Negative original binding rejected: "+name,rejected);negative.push(name);
 }
 return {schema:"p196-offset-seven-wrap-two-author-checks-v1",status:"PASS_COMPLETE_INACTIVE_CONTROLLER_DATA_AND_TEXT_CHECKS",
  check_count:checks.length+original.check_count,controller_check_count:checks.length,original_text_check_count:original.check_count,
  checks,original_text_checks:original.checks,preserved_functions:preserved,
  recipes:{prepare:control.changes.filter(x=>x.path==="prepare_offset_pair.py").length,driver:control.changes.filter(x=>x.path==="offset_seven_wrap_two_gate.py").length,support:support.changes.length},
  prepared_control:prepared.pin,semantic_closure:[...closure].sort(),negative_checks:negative,
  original_object_body_read_by_author:false,original_object_bound_to_root_approval:true,
  execution:{engine:"V8 pure JavaScript",python_executed:false,ast_executed:false,native_executed:false,provider_acquisitions:0,ref_mutations:0},
  limitations:["The Python controller and source have not been executed by the author.","Original object bytes are copied and hashed by the isolated hosted preparer; this author validation reads original text receipts and the genuine Root-approved object pin.","Root retains independent controller review, candidate binding, sole activation and original custody."]};
}
