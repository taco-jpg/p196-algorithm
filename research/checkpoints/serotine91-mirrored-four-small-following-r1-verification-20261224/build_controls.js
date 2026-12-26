// Pure JavaScript source/API review. Entry: reviewEightSixIncoming(JSON.parse(inputsText)).
// No host, native compiler, provider acquisition or repository-ref action.

function utf8(s){const a=[];for(const c of s){const n=c.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>6),128|(n&63));else if(n<65536)a.push(224|(n>>12),128|((n>>6)&63),128|(n&63));else a.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return a;}
function b64decode(s){const tab="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",a=[];let n=0,b=0;for(const c of s){const v=tab.indexOf(c);if(v<0)continue;n=(n<<6)|v;b+=6;if(b>=8){b-=8;a.push((n>>b)&255);}}return a;}
function padded(a){const z=a.slice(),n=z.length;z.push(128);while(z.length%64!==56)z.push(0);const h=Math.floor(n/536870912),l=(n*8)>>>0;for(let i=3;i>=0;i--)z.push((h>>>(i*8))&255);for(let i=3;i>=0;i--)z.push((l>>>(i*8))&255);return z;}
const hex32=n=>(n>>>0).toString(16).padStart(8,"0"),rotr=(n,k)=>(n>>>k)|(n<<(32-k));
function sha256(a){const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];let H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];const z=padded(a);for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+4*i]<<24)|(z[o+4*i+1]<<16)|(z[o+4*i+2]<<8)|z[o+4*i+3];for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(rotr(x,7)^rotr(x,18)^(x>>>3))+w[i-7]+(rotr(y,17)^rotr(y,19)^(y>>>10)))|0;}let [a,b,c,d,e,f,g,h]=H;for(let i=0;i<64;i++){const t1=(h+(rotr(e,6)^rotr(e,11)^rotr(e,25))+((e&f)^(~e&g))+K[i]+w[i])|0,t2=((rotr(a,2)^rotr(a,13)^rotr(a,22))+((a&b)^(a&c)^(b&c)))|0;h=g;g=f;f=e;e=(d+t1)|0;d=c;c=b;b=a;a=(t1+t2)|0;}H=H.map((v,i)=>(v+[a,b,c,d,e,f,g,h][i])|0);}return H.map(hex32).join("");}
function sha1(a){let H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];const z=padded(a),rol=(x,n)=>(x<<n)|(x>>>(32-n));for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+i*4]<<24)|(z[o+i*4+1]<<16)|(z[o+i*4+2]<<8)|z[o+i*4+3];for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[a,b,c,d,e]=H;for(let i=0;i<80;i++){const f=i<20?((b&c)|(~b&d)):i<40?(b^c^d):i<60?((b&c)|(b&d)|(c&d)):(b^c^d),k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6,t=(rol(a,5)+f+e+k+w[i])|0;e=d;d=c;c=rol(b,30);b=a;a=t;}H=H.map((x,i)=>(x+[a,b,c,d,e][i])|0);}return H.map(hex32).join("");}
function gitBlob(a){return sha1([...utf8("blob "+a.length+"\0"),...a]);}


const D38_R1_REVIEW_BLOCK = "            original_packet_raw=file_body(packet['files']['history/ORIGINAL_SOURCE_PACKET.json']).encode()\n            original_review_raw=payload[prefix+'original_full_source_review.json']\n            require((pin(original_packet_raw)['git_blob'],pin(original_review_raw)['git_blob'])==AUTHORITIES[row['module']][2:],'Exact original source/full3 review history differs')\n            require(original_review_raw==file_body(packet['files']['history/root_source_review.json']).encode(),'Original review copy differs from repaired source packet')\n            original_packet=json.loads(original_packet_raw); original_review=json.loads(original_review_raw)\n            original_source=file_body(original_packet['files'][source_name]).encode()\n            original_audit=file_body(original_packet['files']['ImportedAudit.lean.txt']).encode()\n            original_metadata=json.loads(file_body(original_packet['files']['ENDPOINTS.json']))\n            require(original_audit==audit,'The original full3 audit must remain byte-identical')\n            require(review['status']=='PASS_SOURCE_DELTA_NATIVE_PENDING' and review['reviewer']=='/root' and review['source_author']=='/root/direct196_frontier','Exact independent Root R1 delta review required')\n            require(review['check_count']==152 and len(review['checks'])==152 and all(item['pass'] is True for item in review['checks']) and review['mathematical_finding_count']==9 and len(review['mathematical_findings'])==9,'Complete independent R1 delta checks required')\n            require(review['requested_source_corrections']==[] and review['native_executions']==review['old_native_executions']==review['original_provider_acquisitions']==0,'Source-only independent review scope differs')\n            require(review['module']==row['module'] and review['endpoints']==row['endpoints'] and review['packet']==pin(raw_packet),'Current repaired source authority differs')\n            require(review['original_source']==pin(original_source) and review['original_independent_review']==pin(original_review_raw),'Independent delta original-source chain differs')\n            require(review['original_failure_custody']=='362b41db38326f9011aa86871f7c6d77d09f7e6e','Original failed carrier differs')\n            require(original_review['status']=='PASS_INDEPENDENT_SOURCE_API_FULL3_NATIVE_PENDING' and original_review['checks_passed']==206 and original_review['mathematical_findings']==22 and len(original_review['checks'])==206 and all(item['passed'] for item in original_review['checks']),'Original complete independent full3 source review differs')\n            require(original_review['source_corrections_requested']==[] and original_review['native_executions']==original_review['old_native_executions']==0 and original_review['endpoints']==row['endpoints'] and original_review['complete_public_types']==row['type_examples'],'Complete originally reviewed full3 types required')\n            require(original_review['source']==pin(original_source) and original_review['audit']==pin(original_audit),'Original independent reviewed bytes differ')\n            for key in ('module','endpoints','audit_header','type_examples','audit_layout'): require(original_metadata[key]==metadata[key],'Original complete intended types must remain unchanged')\n";
const D38_R1_FACTS = {
  "repository": "taco-jpg/p196-algorithm",
  "directory": "research/checkpoints/serotine91-mirrored-four-small-following-r1-verification-20261224",
  "branch": "research/serotine91-mirrored-four-small-following-r1-verify-20261224",
  "workflow_path": ".github/workflows/serotine91-mirrored-four-small-following-r1.yml",
  "driver": "mirrored_four_small_gate.py",
  "preparer": "prepare_four_small.py",
  "temp_prefix": "r91-mirrored-four-small-following-r1",
  "manifest_schema": "p196-mirrored-four-small-r1-payload-v1",
  "input_schema": "p196-r91-mirrored-four-small-r1-input-v1",
  "control_schema": "p196-r91-mirrored-four-small-r1-control-v1",
  "scope": {
    "new_module_count": 1,
    "new_endpoint_count": 3,
    "new_native_processes": 3,
    "old_module_count": 1,
    "old_native_processes": 0,
    "project_import_closure_count": 2
  },
  "source_packet_blob": "32e72832f2428b3faef9a7eb6c128faf2f9e5e34",
  "delta_review_blob": "b26a7efd00de3aaac34c852ade35bc49313d03a9",
  "original_source_packet_blob": "d38f38c1c0998b6d016da49a8a56fef85d5e2f76",
  "original_full_review_blob": "4b4399da32e84ac16b9fe3d6f30a6e940da9e23d",
  "baseline_controller_blob": "6eba886bd5fba832e3a9747f74e1133aca5adc94",
  "failed_candidate": "29e1213414a23004514ac7de3b34cdc15739622e",
  "original_failure_carrier": "362b41db38326f9011aa86871f7c6d77d09f7e6e",
  "proposed_primary_parent": "362b41db38326f9011aa86871f7c6d77d09f7e6e"
};
function buildD38R1Controls(I,F,reviewBlock) {
 const B=x=>typeof x==="string"?x:x.content;
 const P=s=>{const b=utf8(s);return {bytes:b.length,sha256:sha256(b),git_blob:gitBlob(b)};},J=x=>JSON.stringify(x,null,2)+"\n";
 const base=JSON.parse(I.baseline_proposal_raw),r1=JSON.parse(I.r1_source_packet_raw),review=JSON.parse(I.root_r1_delta_review_raw);
 const old=Object.fromEntries(Object.entries(base.files).map(([k,v])=>[k,B(v)]));
 const mod="P196.Direct196Nongrowth.ElevenFiveFourMirroredFourSmallFollowing",short=mod.split(".").pop(),prefix="targets/"+short+"/";
 const source=B(r1.files[short+".lean.txt"]),audit=B(r1.files["ImportedAudit.lean.txt"]),metadataRaw=B(r1.files["ENDPOINTS.json"]),metadata=JSON.parse(metadataRaw);
 const originalPacketRaw=B(r1.files["history/ORIGINAL_SOURCE_PACKET.json"]),originalReviewRaw=B(r1.files["history/root_source_review.json"]);
 for(const [raw,git] of [[I.baseline_proposal_raw,F.baseline_controller_blob],[I.r1_source_packet_raw,F.source_packet_blob],[I.root_r1_delta_review_raw,F.delta_review_blob],[originalPacketRaw,F.original_source_packet_blob],[originalReviewRaw,F.original_full_review_blob]])if(P(raw).git_blob!==git)throw Error("Exact source/controller authority differs");
 if(audit!==old["audits/"+short+".lean.txt"])throw Error("Original audit changed");
 const files={...old},recipes=[];
 const replace=(label,text,before,after,expected=1)=>{const n=text.split(before).length-1;if(!before||n!==expected)throw Error(label+" match count "+n+" != "+expected);recipes.push({label,before,after,count:n});return text.split(before).join(after);};
 let prepare=old[base.preparer];
 prepare=replace("prepare directory",prepare,"DIRECTORY='"+base.directory+"'","DIRECTORY='"+F.directory+"'");
 prepare=replace("prepare branch",prepare,"BRANCH='"+base.branch+"'","BRANCH='"+F.branch+"'");
 const originalAuthorityLine=prepare.split("\n").find(x=>x.startsWith("AUTHORITIES="));
 const newAuthorityLine="AUTHORITIES={"+JSON.stringify(mod)+": ("+[F.source_packet_blob,F.delta_review_blob,F.original_source_packet_blob,F.original_full_review_blob].map(JSON.stringify).join(", ")+")}";
 prepare=replace("prepare exact four source authority pins",prepare,originalAuthorityLine,newAuthorityLine);
 prepare=replace("prepare manifest schema",prepare,"'p196-mirrored-four-small-payload-v1'","'"+F.manifest_schema+"'");
 prepare=replace("prepare input schema",prepare,"'p196-r91-mirrored-four-small-input-v1'","'"+F.input_schema+"'");
 prepare=replace("prepare current source authority tuple",prepare,"==AUTHORITIES[row['module']],'Exact source/review authority differs'","==AUTHORITIES[row['module']][:2],'Exact source/review authority differs'");
 const start=prepare.indexOf("            require(review['status']=='PASS_INDEPENDENT_SOURCE_API_FULL3_NATIVE_PENDING'");
 const end=prepare.indexOf("            for key in ('module','endpoints','audit_header','type_examples','audit_layout'):",start);
 if(start<0||end<start)throw Error("Original exact review block absent");
 prepare=replace("prepare reviewed R1 delta and retained full3 history",prepare,prepare.slice(start,end),reviewBlock);
 prepare=replace("prepare original full source review staging",prepare,"('SOURCE_PACKET.json','ENDPOINTS.json','support_source_review.json')","('SOURCE_PACKET.json','ENDPOINTS.json','support_source_review.json','original_full_source_review.json')");
 prepare=replace("prepare current control schema",prepare,"schema='p196-r91-mirrored-four-small-control-v1'","schema='"+F.control_schema+"'");
 let driver=old[base.driver];
 driver=replace("driver branch",driver,'BRANCH = "'+base.branch+'"','BRANCH = "'+F.branch+'"');
 const driverAuthorityLine=driver.split("\n").find(x=>x.startsWith("SOURCE_AUTHORITIES = "));
 const newDriverAuthorities={[mod]:{packet_blob:F.source_packet_blob,review_blob:F.delta_review_blob,original_packet_blob:F.original_source_packet_blob,original_review_blob:F.original_full_review_blob}};
 driver=replace("driver exact current and original authorities",driver,driverAuthorityLine,"SOURCE_AUTHORITIES = "+JSON.stringify(newDriverAuthorities));
 driver=replace("driver current control schema",driver,'"p196-r91-mirrored-four-small-control-v1"','"'+F.control_schema+'"');
 let workflow=old["workflow.template.yml"];
 workflow=replace("workflow title",workflow,"name: Serotine91 Mirrored Four Small Following Full3","name: Serotine91 Mirrored Four Small Following R1 Full3");
 workflow=replace("workflow branch",workflow,base.branch,F.branch);
 workflow=replace("workflow payload directory",workflow,base.directory,F.directory,workflow.split(base.directory).length-1);
 workflow=replace("workflow path",workflow,base.workflow_path,F.workflow_path);
 workflow=replace("workflow concurrency",workflow,"group: serotine91-mirrored-four-small-following\n","group: serotine91-mirrored-four-small-following-r1\n");
 workflow=replace("workflow temp paths",workflow,"r91-mirrored-four-small-following",F.temp_prefix,workflow.split("r91-mirrored-four-small-following").length-1);
 workflow=replace("workflow artifact identity",workflow,"name: serotine91-mirrored-four-small-following-"+"$"+"{{","name: serotine91-mirrored-four-small-following-r1-"+"$"+"{{");
 let exporter=old["export_console_evidence.py"];
 exporter=replace("exporter exact R1 framing",exporter,'PREFIX = "P196_R91_MIRRORED_FOUR_SMALL_BYTES_V1"','PREFIX = "P196_R91_MIRRORED_FOUR_SMALL_R1_BYTES_V1"');
 exporter=replace("exporter exact current temp paths",exporter,"r91-mirrored-four-small-following",F.temp_prefix,exporter.split("r91-mirrored-four-small-following").length-1);
 let recorder=old["save_job_outcomes.py"];
 recorder=replace("recorder exact R1 schema",recorder,"p196-mirrored-four-small-original-job-outcomes-v1","p196-mirrored-four-small-r1-original-job-outcomes-v1");
 let reproduction=old["reproduce_preparation.js"];
 reproduction=replace("preparation model entry",reproduction,"function reproduceFoundationPreparation(","function reproduceR1FoundationPreparation(");
 reproduction=replace("preparation model original full3 review",reproduction,'["SOURCE_PACKET.json","ENDPOINTS.json","support_source_review.json"]','["SOURCE_PACKET.json","ENDPOINTS.json","support_source_review.json","original_full_source_review.json"]');
 const spec=JSON.parse(old["input.json"]);
 spec.schema=F.input_schema;spec.expected_branch=F.branch;
 const authority={kind:"EXACT_IMMUTABLE_R1_SOURCE_PACKET_WITH_INDEPENDENT_DELTA_AND_ORIGINAL_FULL3_REVIEW",
  packet_blob:F.source_packet_blob,packet_bytes:P(I.r1_source_packet_raw).bytes,packet_sha256:P(I.r1_source_packet_raw).sha256,
  review_blob:F.delta_review_blob,review_bytes:P(I.root_r1_delta_review_raw).bytes,review_sha256:P(I.root_r1_delta_review_raw).sha256,
  source_blob:P(source).git_blob,audit_blob:P(audit).git_blob,source_owner_commit:null,
  original_packet_blob:F.original_source_packet_blob,original_review_blob:F.original_full_review_blob,
  original_failure_carrier:F.original_failure_carrier};
 spec.source_origins={[mod]:authority};
 spec.modules[0].source_sha256=P(source).sha256;spec.modules[0].source_bytes=P(source).bytes;spec.modules[0].source_origin=authority;
 for(const key of ["module","imports","endpoints","audit_header","type_examples","audit_layout"])if(JSON.stringify(spec.modules[0][key])!==JSON.stringify(metadata[key]))throw Error("Unchanged endpoint/input field differs "+key);
 files["input.json"]=J(spec);
 files["sources/"+short+".lean.txt"]=source;files["audits/"+short+".lean.txt"]=audit;
 files[prefix+"SOURCE_PACKET.json"]=I.r1_source_packet_raw;
 files[prefix+"ENDPOINTS.json"]=metadataRaw;
 files[prefix+"support_source_review.json"]=I.root_r1_delta_review_raw;
 files[prefix+"original_full_source_review.json"]=originalReviewRaw;
 files[F.preparer]=prepare;files[F.driver]=driver;files["workflow.template.yml"]=workflow;
 files["export_console_evidence.py"]=exporter;files["save_job_outcomes.py"]=recorder;files["reproduce_preparation.js"]=reproduction;
 const retained={};
 for(const [path,raw] of Object.entries(old)){const destination="history/original-controller/"+path;if(Object.hasOwn(files,destination))throw Error("History collision");files[destination]=raw;retained[path]={destination,...P(raw)};}
 for(const [path,value] of Object.entries(I.failure_files)){const raw=B(value);if(JSON.stringify(P(raw))!==JSON.stringify({bytes:value.bytes,sha256:value.sha256,git_blob:value.git_blob}))throw Error("Failure member pin differs");files["history/original-failure/"+path]=raw;}
 const rootFailure=JSON.parse(B(I.failure_files["ROOT_FAILURE.json"]));
 if(rootFailure.candidate!==F.failed_candidate||rootFailure.accepted_increment!==0||rootFailure.run!==51922233976||rootFailure.job!==160531994817||rootFailure.compile.status!=="FAIL"||rootFailure.compile.exit_code!==1)throw Error("Original failure scope differs");
 if(B(I.failure_files["original/r91-mirrored-four-small-following-run/modules/00-"+short+"/evidence/compile.log"])!=="INTERNAL PANIC: out of memory\n")throw Error("Original exact panic differs");
 const derivative={schema:"p196-mirrored-four-small-r1-controller-derivation-v1",status:"EXACT_SOURCE_REVIEW_BINDING_AND_ISOLATED_BRANCH_DELTA",
  baseline_controller:P(I.baseline_proposal_raw),original_failed_candidate:F.failed_candidate,original_failure_carrier:F.original_failure_carrier,
  current_source_packet:P(I.r1_source_packet_raw),current_delta_review:P(I.root_r1_delta_review_raw),original_full_review:P(originalReviewRaw),
  recipes,retained_original_payload:retained,scope:F.scope,source_changes:"Exactly the independently reviewed R1 source; all three public types and full3 audit are unchanged.",
  executable_changes:"Recorded exact branch/path/schema/authority replacements; preparer validates current Root152+9 and original Root206+22, stages original full review. Native driver loop, helper, runtime, policy, limits and original Foundation identity are unchanged.",
  original_failure:{candidate:rootFailure.candidate,run:rootFailure.run,job:rootFailure.job,elapsed_seconds:rootFailure.compile.seconds,
    diagnostic:"INTERNAL PANIC: out of memory\\n",source_location:"NOT_REPORTED",accepted_increment:0,
    original_log_acquisitions:rootFailure.original_log.original_log_acquisitions,original_archive_acquisitions:rootFailure.original_log.original_archive_acquisitions,
    copied_original_files:Object.keys(I.failure_files).length,root_failure_pin:P(B(I.failure_files["ROOT_FAILURE.json"]))},
  present_work:{native_executions:0,old_native_executions:0,host_execution:false,provider_acquisitions:0,ref_mutations:0},
  limitations:["No performance improvement or new theorem acceptance claimed.","Root exclusively owns candidate creation, fresh activation guards and original receipt acquisition.","Original control native0 preparation snapshots remain separate from the actual failed compile count1."]
 };
 files["CONTROLLER_DERIVATION.json"]=J(derivative);
 files["BUILD_FACTS.json"]=J(F);
 files["README.md"]="# Mirrored Four Small Following R1 — inactive controller proposal\n\n"+
  "Scope: one new module, three complete endpoint audits, three new native stages. The only old project module is the exact accepted Foundation; its source/object/trace are copied without old compiler or checker calls.\n\n"+
  "Current source packet "+F.source_packet_blob+" and Root delta review "+F.delta_review_blob+" are pinned together with original full3 review "+F.original_full_review_blob+". The repaired source is 28,657 bytes; the complete original 7,137-byte audit remains unchanged.\n\n"+
  "The original failed run51922233976/job160531994817 at "+F.failed_candidate+" is preserved through all32 immutable custody files from commit "+F.original_failure_carrier+". It reported only INTERNAL PANIC: out of memory, without a declaration location, object, replay or imported audit. Accepted increment is zero. This authoring work acquires no provider original.\n\n"+
  "All30 original controller payload bodies remain verbatim under history/original-controller/. Root metadata and the forthcoming independent controller review must stay outside this exact payload directory.\n\n"+
  "The native run_stage helper, compiler/checker commands, 8GiB/1200s/thread1 limits, four-million-heartbeat source setting, warningAsError, runtime artifact17786433755, hydration checks, strict manifest/control membership and failure exporter remain preserved. Only the recorded revision identities and review validation change.\n\n"+
  "This is an inactive proposal. Root owns candidate creation, branch/ref activation and sole original custody. No source/native acceptance or performance result is claimed here.\n";
 delete files["payload_manifest.json"];delete files["AUTHOR_CHECKS.json"];delete files["AUTHOR_CHECKS.js"];delete files["build_controls.js"];
 return {files,spec,facts:F,recipes,retained,derivative,source,audit,metadata,current_delta_review:review,original_root_failure:rootFailure};
}

function buildController(inputs) { return buildD38R1Controls(inputs,D38_R1_FACTS,D38_R1_REVIEW_BLOCK); }
