// Pure JavaScript source/API review. Entry: reviewEightSixIncoming(JSON.parse(inputsText)).
// No host, native compiler, provider acquisition or repository-ref action.

function utf8(s){const a=[];for(const c of s){const n=c.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>6),128|(n&63));else if(n<65536)a.push(224|(n>>12),128|((n>>6)&63),128|(n&63));else a.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return a;}
function b64decode(s){const tab="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",a=[];let n=0,b=0;for(const c of s){const v=tab.indexOf(c);if(v<0)continue;n=(n<<6)|v;b+=6;if(b>=8){b-=8;a.push((n>>b)&255);}}return a;}
function padded(a){const z=a.slice(),n=z.length;z.push(128);while(z.length%64!==56)z.push(0);const h=Math.floor(n/536870912),l=(n*8)>>>0;for(let i=3;i>=0;i--)z.push((h>>>(i*8))&255);for(let i=3;i>=0;i--)z.push((l>>>(i*8))&255);return z;}
const hex32=n=>(n>>>0).toString(16).padStart(8,"0"),rotr=(n,k)=>(n>>>k)|(n<<(32-k));
function sha256(a){const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];let H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];const z=padded(a);for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+4*i]<<24)|(z[o+4*i+1]<<16)|(z[o+4*i+2]<<8)|z[o+4*i+3];for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(rotr(x,7)^rotr(x,18)^(x>>>3))+w[i-7]+(rotr(y,17)^rotr(y,19)^(y>>>10)))|0;}let [a,b,c,d,e,f,g,h]=H;for(let i=0;i<64;i++){const t1=(h+(rotr(e,6)^rotr(e,11)^rotr(e,25))+((e&f)^(~e&g))+K[i]+w[i])|0,t2=((rotr(a,2)^rotr(a,13)^rotr(a,22))+((a&b)^(a&c)^(b&c)))|0;h=g;g=f;f=e;e=(d+t1)|0;d=c;c=b;b=a;a=(t1+t2)|0;}H=H.map((v,i)=>(v+[a,b,c,d,e,f,g,h][i])|0);}return H.map(hex32).join("");}
function sha1(a){let H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];const z=padded(a),rol=(x,n)=>(x<<n)|(x>>>(32-n));for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+i*4]<<24)|(z[o+i*4+1]<<16)|(z[o+i*4+2]<<8)|z[o+i*4+3];for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[a,b,c,d,e]=H;for(let i=0;i<80;i++){const f=i<20?((b&c)|(~b&d)):i<40?(b^c^d):i<60?((b&c)|(b&d)|(c&d)):(b^c^d),k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6,t=(rol(a,5)+f+e+k+w[i])|0;e=d;d=c;c=rol(b,30);b=a;a=t;}H=H.map((x,i)=>(x+[a,b,c,d,e][i])|0);}return H.map(hex32).join("");}
function gitBlob(a){return sha1([...utf8("blob "+a.length+"\0"),...a]);}


function buildA6Controller(I,F,reviewBlock) {
 const B=x=>typeof x==="string"?x:x.content,P=s=>{const b=utf8(s);return {bytes:b.length,sha256:sha256(b),git_blob:gitBlob(b)};},J=x=>JSON.stringify(x,null,2)+"\n";
 const base=JSON.parse(I.baseline_raw),old=Object.fromEntries(Object.entries(base.files).map(([k,v])=>[k,B(v)]));
 const packet=JSON.parse(I.source_packet_raw),review=JSON.parse(I.source_review_raw),mod=F.module,short=mod.split(".").pop(),prefix="targets/"+short+"/";
 const source=B(packet.files[short+".lean.txt"]),audit=B(packet.files["ImportedAudit.lean.txt"]),metadataRaw=B(packet.files["ENDPOINTS.json"]),metadata=JSON.parse(metadataRaw);
 if(P(I.baseline_raw).git_blob!==F.baseline_controller_blob||P(I.source_packet_raw).git_blob!==F.source_packet_blob||P(I.source_review_raw).git_blob!==F.source_review_blob)throw Error("Immutable authority differs");
 const recipes=[],edit=(file,text,before,after,count=1)=>{const n=text.split(before).length-1;if(!before||n!==count||n<1)throw Error(file+": literal count "+n+" != "+count);const positions=[];let at=0;while((at=text.indexOf(before,at))!==-1){positions.push(at);at+=before.length;}recipes.push({file,before,after,count:n,positions});return text.split(before).join(after);};
 const line=(text,prefix)=>text.split("\n").find(x=>x.startsWith(prefix));
 let prepare=old[base.preparer];
 prepare=edit("prepare",prepare,'"""Copy exact accepted Foundation, RepeatZero and Incoming objects, then stage repaired full1 and new full3 sources without proof execution."""','"""Copy exact accepted Foundation, RepeatZero and Incoming objects, then stage one new independently reviewed A6 full1 source without proof execution."""');
 prepare=edit("prepare",prepare,"DIRECTORY="+JSON.stringify(base.directory),"DIRECTORY="+JSON.stringify(F.directory));
 prepare=edit("prepare",prepare,"BRANCH="+JSON.stringify(base.branch),"BRANCH="+JSON.stringify(F.branch));
 prepare=edit("prepare",prepare,line(prepare,"MODULES="),"MODULES="+JSON.stringify([mod]));
 prepare=edit("prepare",prepare,"COUNTS=[1,3]","COUNTS=[1]");
 prepare=edit("prepare",prepare,'AUDIT_QUERY_ORDERS=["examples_then_queries","queries_then_examples"]','AUDIT_QUERY_ORDERS=["queries_then_examples"]');
 prepare=edit("prepare",prepare,line(prepare,"AUTHORITIES="),"AUTHORITIES="+JSON.stringify({[mod]:[F.source_packet_blob,F.source_review_blob]}));
 prepare=edit("prepare",prepare,"DELTA_CHECK_COUNTS=[108,130]\n","");
 prepare=edit("prepare",prepare,line(prepare,"FULL_REVIEW_EXPECTATIONS=")+"\n","");
 prepare=edit("prepare",prepare,"p196-seventeen-nine-following-two-payload-v1",F.manifest_schema);
 prepare=edit("prepare",prepare,"p196-r91-seventeen-nine-following-two-input-v1",F.input_schema);
 const start=prepare.indexOf("            raw_packet=payload[prefix+'SOURCE_PACKET.json']");
 const end=prepare.indexOf("            for key in ('module','endpoints','audit_header','type_examples','audit_layout'): require(row[key]==metadata[key]",start);
 if(start<0||end<start)throw Error("Original source validation block absent");
 prepare=edit("prepare",prepare,prepare.slice(start,end),reviewBlock);
 prepare=edit("prepare",prepare,"Exact full1 and full3 audits required","Exact one complete full1 audit required");
 prepare=edit("prepare",prepare,"'"+base.driver+"'","'"+F.driver+"'");
 prepare=edit("prepare",prepare,"('SOURCE_PACKET.json','ENDPOINTS.json','independent_source_delta_review.json','original_full_source_packet.json','original_full_source_review.json')","('SOURCE_PACKET.json','ENDPOINTS.json','support_source_review.json')");
 prepare=edit("prepare",prepare,"p196-r91-seventeen-nine-following-two-control-v1",F.control_schema);
 prepare=edit("prepare",prepare,"EXACT_TWO_TARGET_SEVENTEEN_FOLLOWING_PREPARED_NO_NATIVE","EXACT_ONE_TARGET_EIGHT_SIX_INCOMING_FULL1_PREPARED_NO_NATIVE");
 let driver=old[base.driver];
 driver=edit("driver",driver,'"""Verify repaired E17/A9 full1 and new E17/A9 following full3 with three exact accepted imports; no old native."""','"""Verify one new actual E8/A6 incoming full1 target with three exact accepted imports; no old native."""');
 driver=edit("driver",driver,line(driver,"MODULES = "),"MODULES = "+JSON.stringify([mod]));
 driver=edit("driver",driver,"COUNTS = [1, 3]","COUNTS = [1]");
 driver=edit("driver",driver,'AUDIT_QUERY_ORDERS = ["examples_then_queries", "queries_then_examples"]','AUDIT_QUERY_ORDERS = ["queries_then_examples"]');
 driver=edit("driver",driver,line(driver,"BRANCH = "),"BRANCH = "+JSON.stringify(F.branch));
 driver=edit("driver",driver,line(driver,"SOURCE_AUTHORITIES = "),"SOURCE_AUTHORITIES = "+JSON.stringify({[mod]:{packet_blob:F.source_packet_blob,review_blob:F.source_review_blob}}));
 driver=edit("driver",driver,line(driver,"GROUPS = "),'GROUPS = ["five_four_eight_six_incoming1"]');
 driver=edit("driver",driver,line(driver,"SCOPES = "),'SCOPES = ["One new actual E8/A6 incoming full1 source, all five correlated families retained; exact accepted Foundation, RepeatZero and Incoming copied with zero old native."]');
 driver=edit("driver",driver,base.driver,F.driver);
 driver=edit("driver",driver,"Exactly the two frozen new generic modules required","Exactly the one new actual E8/A6 incoming module required");
 driver=edit("driver",driver,'["batched"] * 2','["batched"] * 1');
 driver=edit("driver",driver,"p196-r91-seventeen-nine-following-two-control-v1",F.control_schema);
 driver=edit("driver",driver,"Both exact new source authorities required","The exact new source authority is required");
 driver=edit("driver",driver,'len(endpoints) == len(set(endpoints)) == 4, "Exactly four distinct endpoints required"','len(endpoints) == len(set(endpoints)) == 1, "Exactly one distinct endpoint required"');
 driver=edit("driver",driver,'len(closure) == 5, "Exact two-new/three-old reachable closure differs"','len(closure) == 4, "Exact one-new/three-old reachable closure differs"');
 driver=edit("driver",driver,'h.NATIVE_PROCESSES == 6, "Exactly six new native proof stages required"','h.NATIVE_PROCESSES == 3, "Exactly three new native proof stages required"');
 driver=edit("driver",driver,"TWO_MODULES_FOUR_ENDPOINTS_PASS","ONE_MODULE_ONE_ENDPOINT_PASS",2);
 driver=edit("driver",driver,'"native_processes": 6','"native_processes": 3');
 driver=edit("driver",driver,"Two new reviewed targets in fixed order, four complete endpoint audits and six new stages. Exact original Foundation, RepeatZero and Incoming are copied with zero old native. Successful offset-seven is excluded from new execution; the actual original failure and complete accepted import contexts remain preserved.","One new reviewed E8/A6 incoming target, one complete endpoint audit and three new stages. Exact original Foundation, RepeatZero and Incoming are copied with zero old native. Complete original import contexts and prior histories remain preserved; no accepted E17 or Following target is rerun.");

 let workflow=old["workflow.template.yml"];
 for(const [before,after]of [
  ["Serotine91 Seventeen Nine Following Two Reviewed Modules","Serotine91 Actual Eight Six Incoming Full1"],
  [base.directory,F.directory],[base.branch,F.branch],[base.workflow_path,F.workflow_path],
  ["r91-seventeen-nine-following-two",F.temp_prefix],
  ["serotine91-seventeen-nine-following-two","serotine91-eight-six-incoming"],
  [base.preparer,F.preparer],[base.driver,F.driver],
  ["Validate exact Foundation RepeatZero and Incoming receipts then prepare full1 and full3 targets","Validate exact Foundation RepeatZero and Incoming receipts then prepare one full1 target"],
  ["Compile two new targets replay each same object and audit four complete endpoints","Compile the new target replay its same object and audit the complete endpoint"]
 ])workflow=edit("workflow.template.yml",workflow,before,after,workflow.split(before).length-1);
 let exporter=old["export_console_evidence.py"];
 const second=exporter.split("\n").filter(x=>x.includes("ElevenFiveFourSeventeenNineFollowing")).join("\n")+"\n";
 exporter=edit("export_console_evidence.py",exporter,second,"");
 exporter=edit("export_console_evidence.py",exporter,"two-new-module","one-new-module");
 exporter=edit("export_console_evidence.py",exporter,"P196_R91_SEVENTEEN_NINE_FOLLOWING_TWO_BYTES_V1","P196_R91_EIGHT_SIX_INCOMING_BYTES_V1");
 exporter=edit("export_console_evidence.py",exporter,"r91-seventeen-nine-following-two",F.temp_prefix,exporter.split("r91-seventeen-nine-following-two").length-1);
 exporter=edit("export_console_evidence.py",exporter,"ElevenFiveFourSeventeenNineIncoming",short,exporter.split("ElevenFiveFourSeventeenNineIncoming").length-1);
 let outcomes=edit("save_job_outcomes.py",old["save_job_outcomes.py"],"p196-seventeen-nine-following-two-original-job-outcomes-v1","p196-eight-six-incoming-original-job-outcomes-v1");
 let model=old["reproduce_preparation.js"];
 model=edit("reproduce_preparation.js",model,"reproduceSeventeenPairPreparation","reproduceEightSixPreparation");
 model=edit("reproduce_preparation.js",model,base.driver,F.driver);
 model=edit("reproduce_preparation.js",model,'["SOURCE_PACKET.json","ENDPOINTS.json","independent_source_delta_review.json","original_full_source_packet.json","original_full_source_review.json"]','["SOURCE_PACKET.json","ENDPOINTS.json","support_source_review.json"]');
 model=edit("reproduce_preparation.js",model,"p196-r91-seventeen-nine-following-two-control-v1",F.control_schema);
 const origin={kind:"EXACT_IMMUTABLE_SOURCE_PACKET_WITH_FULL_INDEPENDENT_SOURCE_REVIEW",
  packet_blob:F.source_packet_blob,packet_bytes:P(I.source_packet_raw).bytes,packet_sha256:P(I.source_packet_raw).sha256,
  review_blob:F.source_review_blob,review_bytes:P(I.source_review_raw).bytes,review_sha256:P(I.source_review_raw).sha256,
  source_blob:P(source).git_blob,audit_blob:P(audit).git_blob,source_owner_commit:null,
  source_author:"/root",independent_source_reviewer:"/root/verification_route",independent_source_checks:168,mathematical_findings:21};
 const imports=source.split("\n").filter(x=>x.startsWith("import ")).flatMap(x=>x.slice(7).trim().split(/\s+/));
 const row={module:mod,source_sha256:P(source).sha256,source_bytes:P(source).bytes,original_source_commit:null,
  source_origin:origin,imports,endpoints:metadata.endpoints,audit_path:"audits/"+short+".lean.txt",
  type_examples:metadata.type_examples,audit_header:metadata.audit_header,audit_layout:metadata.audit_layout,
  audit_query_order:"queries_then_examples",audit_bytes:P(audit).bytes,audit_sha256:P(audit).sha256};
 const spec=JSON.parse(old["input.json"]);spec.schema=F.input_schema;spec.expected_branch=F.branch;spec.modules=[row];spec.source_origins={[mod]:origin};spec.scope=F.scope;
 const files={...old};
 const removed=Object.keys(files).filter(p=>p.startsWith("sources/")||p.startsWith("audits/")||p.startsWith("targets/")||
  [base.preparer,base.driver,"AUTHOR_CHECKS.js","AUTHOR_CHECKS.json","BASELINE_RETENTION.json","BUILD_FACTS.json",
   "CONTROLLER_DERIVATION.json","EXPECTED_PREPARED_CONTROL.json","README.md","REPRODUCTION.json",
   "SOURCE_REVIEW_VALIDATION_BLOCK.py.txt","build_controls.js","build_support_files.js","reproduce_author_checks.js","payload_manifest.json"].includes(p));
 for(const p of removed)delete files[p];
 files[F.preparer]=prepare;files[F.driver]=driver;files["workflow.template.yml"]=workflow;
 files["export_console_evidence.py"]=exporter;files["save_job_outcomes.py"]=outcomes;files["reproduce_preparation.js"]=model;
 files["input.json"]=J(spec);files["sources/"+short+".lean.txt"]=source;files[row.audit_path]=audit;
 files[prefix+"SOURCE_PACKET.json"]=I.source_packet_raw;files[prefix+"ENDPOINTS.json"]=metadataRaw;files[prefix+"support_source_review.json"]=I.source_review_raw;
 files["BUILD_FACTS.json"]=J(F);files["SOURCE_REVIEW_VALIDATION_BLOCK.py.txt"]=reviewBlock;
 files["CONTROLLER_DERIVATION.json"]=J({schema:"p196-eight-six-incoming-reversible-controller-derivation-v1",
  baseline:P(I.baseline_raw),source_packet:P(I.source_packet_raw),source_review:P(I.source_review_raw),recipes,
  source_scope:F.scope,old_receipt_adapters:"Both complete accepted adapters are byte-identical",
  controller_author:"/root/verification_route",independent_controller_reviewer:"/root/support_witness_lean",
  source_author:"/root",independent_source_reviewer:"/root/verification_route",native_execution:false,provider_original_acquisitions:0});
 files["history/F288_ACCEPTED_CONTROLLER_LOCATOR.json"]=J({proposal:P(I.baseline_raw),
  source_candidate:"1d3180ddb219baecf198a217701f0efdeb2b6d40",carrier:F.proposed_primary_parent,
  original_run:51924976775,original_job:160540791775,
  original_prepared_control:P(I.baseline_actual_control_raw),baseline_prepared_control:P(B(base.files["EXPECTED_PREPARED_CONTROL.json"])),
  accepted_source_targets_not_reexecuted:true,original_intake_repeated:false,
  prior_controller_review:{git_blob:"e57abb4f31d263573d6739df96cd91db58f8d410",reported_checks:1276,reported_findings:23},
  actual_original_control_readback_exact:I.baseline_actual_control_raw===B(base.files["EXPECTED_PREPARED_CONTROL.json"])});
 files["history/F288_ORIGINAL_PREPARED_CONTROL.json"]=I.baseline_actual_control_raw;
 files["history/F288_ROOT_ACCEPTANCE.json"]=I.baseline_acceptance_raw;
 const retained=[];
 for(const [p,raw]of Object.entries(old)){
  const dest=files[p]===raw?p:"history/f288/"+p;
  if(dest!==p){if(Object.hasOwn(files,dest)&&files[dest]!==raw)throw Error("History collision: "+dest);files[dest]=raw;}
  retained.push({original_path:p,preserved_path:dest,pin:P(raw),mode:dest===p?"UNCHANGED":"EXACT_HISTORY_COPY"});
 }
 files["BASELINE_RETENTION.json"]=J({baseline:P(I.baseline_raw),original_file_count:retained.length,files:retained,
  all_original_bodies_preserved:true,no_old_native:true,source_packet_unchanged:true,source_review_unchanged:true});
 files["README.md"]=[
 "# Actual E8/A6 incoming full1 — inactive controller proposal","",
 "One new module, one complete endpoint audit, and three native stages. The reachable old closure is exactly Foundation, RepeatZero, and Incoming; all three are copied from their existing accepted originals with zero old proof stages.",
 "The new source imports Incoming. Incoming's original index-one batch receipt retains its CenterGap accepted prefix as validation-only context; no CenterGap object is restored. The accepted E17/Following baseline supplies controller provenance only and is not executed or imported by the new target.",
 "The new source packet and full independent source review are pinned. All full public type text is retained, with the original query-first audit order. The current controls use the complete original import validators and unchanged native helper, runtime hydrator, policy, limits, and command block.",
 "The exact original baseline prepared control is bound to the accepted original run. All original payload bodies and failed-source histories survive unchanged or under history/f288.",
 "The build and checks are pure JavaScript data/text work. No Python, Lean, checker, provider acquisition, candidate creation, branch mutation, or native action occurred while preparing this proposal.",
 "Root alone owns final candidate binding, activation, and original outcome collection. Independent controller review must precede activation. Keep any review, Root binding, or publication metadata outside the strict payload directory.",""
 ].join("\n");
 return {files,source,audit,metadata,metadataRaw,spec,row,origin,recipes,retained,workflow,preparer:prepare,driver,exporter,model};
}

