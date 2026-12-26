// Pure JavaScript source/API review. Entry: reviewEightSixIncoming(JSON.parse(inputsText)).
// No host, native compiler, provider acquisition or repository-ref action.

function utf8(s){const a=[];for(const c of s){const n=c.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>6),128|(n&63));else if(n<65536)a.push(224|(n>>12),128|((n>>6)&63),128|(n&63));else a.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return a;}
function b64decode(s){const tab="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",a=[];let n=0,b=0;for(const c of s){const v=tab.indexOf(c);if(v<0)continue;n=(n<<6)|v;b+=6;if(b>=8){b-=8;a.push((n>>b)&255);}}return a;}
function padded(a){const z=a.slice(),n=z.length;z.push(128);while(z.length%64!==56)z.push(0);const h=Math.floor(n/536870912),l=(n*8)>>>0;for(let i=3;i>=0;i--)z.push((h>>>(i*8))&255);for(let i=3;i>=0;i--)z.push((l>>>(i*8))&255);return z;}
const hex32=n=>(n>>>0).toString(16).padStart(8,"0"),rotr=(n,k)=>(n>>>k)|(n<<(32-k));
function sha256(a){const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];let H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];const z=padded(a);for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+4*i]<<24)|(z[o+4*i+1]<<16)|(z[o+4*i+2]<<8)|z[o+4*i+3];for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(rotr(x,7)^rotr(x,18)^(x>>>3))+w[i-7]+(rotr(y,17)^rotr(y,19)^(y>>>10)))|0;}let [a,b,c,d,e,f,g,h]=H;for(let i=0;i<64;i++){const t1=(h+(rotr(e,6)^rotr(e,11)^rotr(e,25))+((e&f)^(~e&g))+K[i]+w[i])|0,t2=((rotr(a,2)^rotr(a,13)^rotr(a,22))+((a&b)^(a&c)^(b&c)))|0;h=g;g=f;f=e;e=(d+t1)|0;d=c;c=b;b=a;a=(t1+t2)|0;}H=H.map((v,i)=>(v+[a,b,c,d,e,f,g,h][i])|0);}return H.map(hex32).join("");}
function sha1(a){let H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];const z=padded(a),rol=(x,n)=>(x<<n)|(x>>>(32-n));for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+i*4]<<24)|(z[o+i*4+1]<<16)|(z[o+i*4+2]<<8)|z[o+i*4+3];for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[a,b,c,d,e]=H;for(let i=0;i<80;i++){const f=i<20?((b&c)|(~b&d)):i<40?(b^c^d):i<60?((b&c)|(b&d)|(c&d)):(b^c^d),k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6,t=(rol(a,5)+f+e+k+w[i])|0;e=d;d=c;c=rol(b,30);b=a;a=t;}H=H.map((x,i)=>(x+[a,b,c,d,e][i])|0);}return H.map(hex32).join("");}
function gitBlob(a){return sha1([...utf8("blob "+a.length+"\0"),...a]);}



function buildModesController(input) {
 const facts=input.facts,save=o=>JSON.stringify(o,null,2)+"\n",P=s=>{const b=utf8(s);return{bytes:b.length,sha256:sha256(b),git_blob:gitBlob(b)}};
 const check=(ok,msg)=>{if(!ok)throw new Error(msg);};
 const body=v=>typeof v==="string"?v:v.content;
 const map=fs=>Array.isArray(fs)?Object.fromEntries(fs.map(f=>[f.path,body(f)])):Object.fromEntries(Object.entries(fs).map(([p,v])=>[p,body(v)]));
 const basePacket=JSON.parse(input.baseline.raw),base=map(basePacket.files),files={...base},recipes=[];
 const prior=JSON.parse(base["BUILD_FACTS.json"]),oldSpec=JSON.parse(base["input.json"]),oldModule=oldSpec.modules[0].module,oldShort=oldModule.split(".").pop();
 const packet=JSON.parse(input.source_packet.raw),sf=map(packet.files),metadata=JSON.parse(sf["ENDPOINTS.json"]),review=JSON.parse(input.source_review.raw);
 const source=sf[facts.short+".lean.txt"],audit=sf["ImportedAudit.lean.txt"];
 check(P(input.baseline.raw).git_blob===facts.baseline_controller_blob,"Baseline raw identity");
 check(P(input.source_packet.raw).git_blob===facts.source_packet_blob&&P(input.source_review.raw).git_blob===facts.source_review_blob,"Source authorities");
 check(metadata.module===facts.module&&metadata.endpoints.length===1&&metadata.type_examples.length===1,"Full1 module metadata");
 check(source&&audit&&metadata.imports.length===1&&metadata.imports[0]==="P196.Foundations.LychrelDigitSums","Foundation-only source metadata");
 const history=p=>"history/d38-r1/"+p;
 function archive(p){check(typeof base[p]==="string","Missing baseline body "+p);const to=history(p);check(files[to]===undefined||files[to]===base[p],"History collision "+to);files[to]=base[p];return to;}
 function put(p,s){check(typeof s==="string","Non-text payload "+p);if(base[p]!==undefined&&base[p]!==s)archive(p);files[p]=s;}
 function retire(p){if(base[p]!==undefined){archive(p);delete files[p];}}
 function patch(file,label,s,before,after,count){check(before!==after&&before.length>0,"Empty recipe "+label);const seen=s.split(before).length-1;check(seen===count&&count>0,"Recipe cardinality "+label+": "+seen+" != "+count);const result=s.split(before).join(after);recipes.push({file,label,before,after,count});return result;}
 const originalReviewBlockStart=base[prior.preparer].indexOf("            original_packet_raw=");
 const originalReviewBlockEnd=base[prior.preparer].indexOf("            for key in ('module','endpoints','audit_header','type_examples','audit_layout'): require(row[key]==metadata[key]",originalReviewBlockStart);
 check(originalReviewBlockStart>=0&&originalReviewBlockEnd>originalReviewBlockStart,"Original review block bounds");
 const newReviewBlock=[
 "            require(review['status']=='PASS_SOURCE_API_NATIVE_PENDING' and review['reviewer']=='Root / Serotine129' and review['source_author']=='Direct196 frontier','Exact independent Root full1 source review required')",
 "            require(review['check_count']==187 and len(review['checks'])==187 and all(item['pass'] is True for item in review['checks']),'Complete independent source checks required')",
 "            require(review['semantic_check_count']==19 and len(review['semantic_findings'])==19,'Complete independent semantic findings required')",
 "            require(review['corrections']==[] and review['native_executions']==0 and review['proof_acceptance'] is False,'Source-only independent review scope differs')",
 "            require(review['module']==row['module'] and review['endpoints']==row['endpoints'] and review['packet']==pin(raw_packet),'Exact new source authority differs')",
 "            require(metadata==json.loads(file_body(packet['files']['ENDPOINTS.json'])),'Source packet full endpoint metadata differs')",""
 ].join("\n");
 let prep=base[prior.preparer],f=facts.preparer;
 const rp=(label,b,a,n=1)=>{prep=patch(f,label,prep,b,a,n);};
 rp("One source full1 documentation","one new independently reviewed full3 source","one new independently reviewed full1 source");
 rp("Isolated directory","DIRECTORY='"+prior.directory+"'","DIRECTORY='"+facts.directory+"'");
 rp("Isolated branch","BRANCH='"+prior.branch+"'","BRANCH='"+facts.branch+"'");
 rp("One exact new module",prep.match(/^MODULES=.*$/m)[0],"MODULES="+JSON.stringify([facts.module]));
 rp("Current full source and independent review authorities",prep.match(/^AUTHORITIES=.*$/m)[0],"AUTHORITIES={"+JSON.stringify(facts.module)+": ("+JSON.stringify(facts.source_packet_blob)+", "+JSON.stringify(facts.source_review_blob)+")}");
 rp("Current full1 audit names",prep.match(/^AUDIT_PRINT_NAMES=.*$/m)[0],"AUDIT_PRINT_NAMES="+JSON.stringify([metadata.endpoints]));
 rp("Current manifest schema","'"+prior.manifest_schema+"'","'"+facts.manifest_schema+"'");
 rp("Current input schema","'"+prior.input_schema+"'","'"+facts.input_schema+"'");
 rp("Current two-authority tuple","==AUTHORITIES[row['module']][:2],'Exact source/review authority differs'","==AUTHORITIES[row['module']],'Exact source/review authority differs'");
 rp("Exact Root full1 source review and metadata binding",base[prior.preparer].slice(originalReviewBlockStart,originalReviewBlockEnd),newReviewBlock);
 rp("Full1 cardinality guard","len(row['endpoints'])==len(row['type_examples'])==3 and row['audit_layout']=='batched','The new target requires the complete full3 audit'","len(row['endpoints'])==len(row['type_examples'])==1 and row['audit_layout']=='batched','The new target requires the complete full1 audit'");
 rp("Exact full1 print names","Exact fully qualified full3 audit print names required","Exact fully qualified full1 audit print names required");
 rp("New driver filename","'"+prior.driver+"'","'"+facts.driver+"'");
 rp("Current full-source provenance only","('SOURCE_PACKET.json','ENDPOINTS.json','support_source_review.json','original_full_source_review.json')","('SOURCE_PACKET.json','ENDPOINTS.json','support_source_review.json')");
 rp("Current control schema","'"+prior.control_schema+"'","'"+facts.control_schema+"'");
 rp("Current preparation status","EXACT_ONE_TARGET_MIRRORED_FOUR_SMALL_FULL3_PREPARED_NO_NATIVE","EXACT_ONE_TARGET_MIRRORED_INCOMING_MODES_FULL1_PREPARED_NO_NATIVE");
 retire(prior.preparer);put(facts.preparer,prep);

 let driver=base[prior.driver];f=facts.driver;
 const rd=(label,b,a,n=1)=>{driver=patch(f,label,driver,b,a,n);};
 rd("Current driver scope","one new mirrored four-small full3 module","one new mirrored incoming-modes full1 module");
 rd("Current module list",driver.match(/^MODULES =.*$/m)[0],"MODULES = "+JSON.stringify([facts.module]));
 rd("Current one full endpoint","COUNTS = [3]","COUNTS = [1]");
 rd("Current full audit names",driver.match(/^AUDIT_PRINT_NAMES =.*$/m)[0],"AUDIT_PRINT_NAMES = "+JSON.stringify([metadata.endpoints]));
 rd("Assigned new branch",driver.match(/^BRANCH =.*$/m)[0],"BRANCH = "+JSON.stringify(facts.branch));
 rd("Current source authority map",driver.match(/^SOURCE_AUTHORITIES =.*$/m)[0],"SOURCE_AUTHORITIES = "+JSON.stringify({[facts.module]:{packet_blob:facts.source_packet_blob,review_blob:facts.source_review_blob}}));
 rd("Current mathematical group",driver.match(/^GROUPS =.*$/m)[0],"GROUPS = "+JSON.stringify([facts.group]));
 rd("Current scope description",driver.match(/^SCOPES =.*$/m)[0],"SCOPES = "+JSON.stringify([facts.scope_description]));
 rd("Current driver self-pin",JSON.stringify(prior.driver),JSON.stringify(facts.driver));
 rd("Current target scope guard","Exactly the one new mirrored four-small module required","Exactly the one new mirrored incoming-modes module required");
 rd("Current control schema",JSON.stringify(prior.control_schema),JSON.stringify(facts.control_schema));
 rd("Current independent full1 authority guard","Exact immutable source packet and independent full3 review required","Exact immutable source packet and independent full1 review required");
 rd("One complete endpoint cardinality",'len(endpoints) == len(set(endpoints)) == 3, "Exactly three distinct endpoints required"','len(endpoints) == len(set(endpoints)) == 1, "Exactly one distinct endpoint required"');
 rd("Current aggregate full1 result","ONE_MODULE_THREE_ENDPOINTS_PASS","ONE_MODULE_ONE_ENDPOINT_PASS",2);
 rd("Current final result scope","One new independently source-reviewed mirrored four-small module, three complete endpoint audits and three new proof stages. Only exact accepted Foundation is copied with zero old native. Complete original partial outcomes remain preserved.","One new independently source-reviewed mirrored incoming-modes module, one complete endpoint audit and three new proof stages. Only exact accepted Foundation is copied with zero old native. Complete original partial outcomes remain preserved.");
 retire(prior.driver);put(facts.driver,driver);
 let workflow=base["workflow.template.yml"];f="workflow.template.yml";
 const rw=(label,b,a,n=1)=>{workflow=patch(f,label,workflow,b,a,n);};
 rw("Current workflow title","Serotine91 Mirrored Four Small Following R1 Full3","Serotine91 Mirrored Four Nine Incoming Modes Full1");
 const oldSlug="mirrored-four-small-following-r1",newSlug="mirrored-four-nine-incoming-modes";
 rw("Dedicated branch paths artifact and concurrency",oldSlug,newSlug,workflow.split(oldSlug).length-1);
 rw("Current preparation filename",prior.preparer,facts.preparer);
 rw("Current native driver filename",prior.driver,facts.driver,workflow.split(prior.driver).length-1);
 rw("One complete new audit label","prepare one new full3 target","prepare one new full1 target");
 rw("One complete endpoint audit step","audit all three full endpoints","audit the complete full endpoint");
 put(f,workflow);
 let exporter=base["export_console_evidence.py"];f="export_console_evidence.py";
 const re=(label,b,a,n=1)=>{exporter=patch(f,label,exporter,b,a,n);};
 re("Current exporter scope","one-new-module full3 evidence","one-new-module full1 evidence");
 re("Distinct original byte frame prefix","P196_R91_MIRRORED_FOUR_SMALL_R1_BYTES_V1","P196_R91_MIRRORED_INCOMING_MODES_BYTES_V1");
 re("Exact current evidence directory",prior.temp_prefix,facts.temp_prefix,exporter.split(prior.temp_prefix).length-1);
 re("Only current new source/object/audit paths",oldShort,facts.short,exporter.split(oldShort).length-1);
 put(f,exporter);
 let outcomes=base["save_job_outcomes.py"];f="save_job_outcomes.py";
 outcomes=patch(f,"Current outcome schema",outcomes,"p196-mirrored-four-small-r1-original-job-outcomes-v1","p196-mirrored-incoming-modes-original-job-outcomes-v1",1);put(f,outcomes);
 let model=base["reproduce_preparation.js"];f="reproduce_preparation.js";
 model=patch(f,"Current pure data model name",model,"reproduceR1FoundationPreparation","reproduceModesFoundationPreparation",1);
 model=patch(f,"Exact current three provenance files",model,'["SOURCE_PACKET.json","ENDPOINTS.json","support_source_review.json","original_full_source_review.json"]','["SOURCE_PACKET.json","ENDPOINTS.json","support_source_review.json"]',1);put(f,model);
 for(const path of Object.keys(base))if(path==="sources/"+oldShort+".lean.txt"||path==="audits/"+oldShort+".lean.txt"||path.startsWith("targets/"+oldShort+"/"))retire(path);
 for(const path of ["build_controls.js","AUTHOR_CHECKS.js","AUTHOR_CHECKS.json","reproduce_author_checks.js","REPRODUCTION.json","BASELINE_RETENTION.json","payload_manifest.json"])retire(path);
 put("sources/"+facts.short+".lean.txt",source);put("audits/"+facts.short+".lean.txt",audit);
 const target="targets/"+facts.short+"/";
 put(target+"SOURCE_PACKET.json",input.source_packet.raw);put(target+"ENDPOINTS.json",sf["ENDPOINTS.json"]);put(target+"support_source_review.json",input.source_review.raw);
 const sp=P(source),ap=P(audit);
 const origin={kind:"EXACT_IMMUTABLE_SOURCE_PACKET_WITH_INDEPENDENT_FULL1_REVIEW",packet_blob:input.source_packet.pin.git_blob,packet_bytes:input.source_packet.pin.bytes,packet_sha256:input.source_packet.pin.sha256,review_blob:input.source_review.pin.git_blob,review_bytes:input.source_review.pin.bytes,review_sha256:input.source_review.pin.sha256,source_blob:sp.git_blob,audit_blob:ap.git_blob,source_owner_commit:null};
 const row={module:facts.module,source_sha256:sp.sha256,source_bytes:sp.bytes,original_source_commit:null,source_origin:origin,imports:metadata.imports,endpoints:metadata.endpoints,audit_print_names:metadata.endpoints,audit_path:"audits/"+facts.short+".lean.txt",type_examples:metadata.type_examples,audit_header:metadata.audit_header,audit_layout:metadata.audit_layout,audit_bytes:ap.bytes,audit_sha256:ap.sha256};
 const spec={schema:facts.input_schema,status:oldSpec.status,expected_branch:facts.branch,modules:[row],dependencies:oldSpec.dependencies,source_origins:{[facts.module]:origin},toolchain:oldSpec.toolchain,checker_commit:oldSpec.checker_commit,runtime:oldSpec.runtime,scope:facts.scope};
 put("input.json",save(spec));put("BUILD_FACTS.json",save(facts));
 put("history/D38_R1_ROOT_ACCEPTANCE.json",input.baseline_root_approval.raw);
 put("history/D38_R1_CONTROLLER_REVIEW.json",input.baseline_controller_review.raw);
 put("history/D38_R1_ACTUAL_PREPARED_CONTROL.json",input.baseline_original_control.raw);
 put("history/D38_R1_FOUNDATION_COPY_RECEIPT.json",input.baseline_foundation_receipt.raw);
 put("history/D38_R1_CONTROLLER_IDENTITY.json",save({proposal:input.baseline.pin,root_approval:input.baseline_root_approval.pin,controller_review:input.baseline_controller_review.pin,actual_original_control:input.baseline_original_control.pin,current_role:"Accepted control model only; its theorem is not an import or target of this new route"}));
 const derivation={schema:"p196-mirrored-incoming-modes-controller-derivation-v1",status:"EXACT_RECORDED_FOUNDATION_ONLY_FULL1_RETARGET",baseline:input.baseline.pin,baseline_root_acceptance:input.baseline_root_approval.pin,baseline_independent_controller_review:input.baseline_controller_review.pin,source_packet:input.source_packet.pin,source_review:input.source_review.pin,recipes,protected:{native_helper:P(base["successor_gate.py"]),runtime_hydrator:P(base["consumer_runtime_hydrate.py"]),source_policy:P(base["lean_source.py"]),foundation_origin:P(base["FOUNDATION_ORIGIN.json"])},execution:{host:0,python_ast:0,generated_python:0,lean:0,checker:0,old_native:0,provider_acquisition:0,ref_mutations:0}};
 put("CONTROLLER_DERIVATION.json",save(derivation));
 put("README.md","# Mirrored Four Nine Incoming Modes — inactive full1 controller\n\nOne new module, one complete endpoint audit, three native stages. Only the exact accepted Foundation source/object/trace are copied, with zero old proof stages.\n\nThe current immutable source packet "+facts.source_packet_blob+" is bound to Root's independent full1 source review "+facts.source_review_blob+". Source, public types and audit remain byte-identical to those reviewed artifacts.\n\nThe control model is accepted d38 R1 proposal "+facts.baseline_controller_blob+". Its actual original prepared control matches the retained model byte-for-byte and is bound by Root approval "+facts.baseline_root_approval+". The d38 theorem is neither imported nor scheduled here. Every original baseline body, including original failure records, remains unchanged in current or historical payload paths.\n\nThe existing native engine, runtime artifact17786433755, hydration validation, 8GiB/1200s/thread1 limits, warningAsError, four-million-heartbeat source option, source policy and bounded failure exporter remain preserved. Current target identities, full1 counts and the exact current Root source-review schema are recorded as reversible changes.\n\nThis is an inactive proposal. Root owns final candidate binding, fresh branch guards, activation and sole original intake. Review and publication metadata must stay outside the strict payload directory. Source review is not native acceptance.\n");
 const retention=Object.entries(base).map(([path,raw])=>{const kept=files[path]===raw?path:history(path);check(files[kept]===raw,"Baseline body not preserved "+path);return{original_path:path,preserved_path:kept,...P(raw)};});
 put("BASELINE_RETENTION.json",save({schema:"p196-modes-baseline-retention-v1",baseline:input.baseline.pin,original_files:retention.length,entries:retention}));
 return{files,recipes,metadata,spec,source_pin:sp,audit_pin:ap,retention,derivation,workflow_template:workflow,preparation_model:model};
}
