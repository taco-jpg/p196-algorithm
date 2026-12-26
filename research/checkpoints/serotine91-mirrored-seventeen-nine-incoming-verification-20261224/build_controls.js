// Pure JavaScript source/API review. Entry: reviewEightSixIncoming(JSON.parse(inputsText)).
// No host, native compiler, provider acquisition or repository-ref action.

function utf8(s){const a=[];for(const c of s){const n=c.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>6),128|(n&63));else if(n<65536)a.push(224|(n>>12),128|((n>>6)&63),128|(n&63));else a.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return a;}
function b64decode(s){const tab="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",a=[];let n=0,b=0;for(const c of s){const v=tab.indexOf(c);if(v<0)continue;n=(n<<6)|v;b+=6;if(b>=8){b-=8;a.push((n>>b)&255);}}return a;}
function padded(a){const z=a.slice(),n=z.length;z.push(128);while(z.length%64!==56)z.push(0);const h=Math.floor(n/536870912),l=(n*8)>>>0;for(let i=3;i>=0;i--)z.push((h>>>(i*8))&255);for(let i=3;i>=0;i--)z.push((l>>>(i*8))&255);return z;}
const hex32=n=>(n>>>0).toString(16).padStart(8,"0"),rotr=(n,k)=>(n>>>k)|(n<<(32-k));
function sha256(a){const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];let H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];const z=padded(a);for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+4*i]<<24)|(z[o+4*i+1]<<16)|(z[o+4*i+2]<<8)|z[o+4*i+3];for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(rotr(x,7)^rotr(x,18)^(x>>>3))+w[i-7]+(rotr(y,17)^rotr(y,19)^(y>>>10)))|0;}let [a,b,c,d,e,f,g,h]=H;for(let i=0;i<64;i++){const t1=(h+(rotr(e,6)^rotr(e,11)^rotr(e,25))+((e&f)^(~e&g))+K[i]+w[i])|0,t2=((rotr(a,2)^rotr(a,13)^rotr(a,22))+((a&b)^(a&c)^(b&c)))|0;h=g;g=f;f=e;e=(d+t1)|0;d=c;c=b;b=a;a=(t1+t2)|0;}H=H.map((v,i)=>(v+[a,b,c,d,e,f,g,h][i])|0);}return H.map(hex32).join("");}
function sha1(a){let H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];const z=padded(a),rol=(x,n)=>(x<<n)|(x>>>(32-n));for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+i*4]<<24)|(z[o+i*4+1]<<16)|(z[o+i*4+2]<<8)|z[o+i*4+3];for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[a,b,c,d,e]=H;for(let i=0;i<80;i++){const f=i<20?((b&c)|(~b&d)):i<40?(b^c^d):i<60?((b&c)|(b&d)|(c&d)):(b^c^d),k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6,t=(rol(a,5)+f+e+k+w[i])|0;e=d;d=c;c=rol(b,30);b=a;a=t;}H=H.map((x,i)=>(x+[a,b,c,d,e][i])|0);}return H.map(hex32).join("");}
function gitBlob(a){return sha1([...utf8("blob "+a.length+"\0"),...a]);}



function buildMirroredSeventeenController(input) {
 const facts=input.facts,save=o=>JSON.stringify(o,null,2)+"\n",P=s=>{const b=utf8(s);return{bytes:b.length,sha256:sha256(b),git_blob:gitBlob(b)}};
 const require=(ok,msg)=>{if(!ok)throw Error(msg)},body=v=>typeof v==="string"?v:v.content;
 const map=fs=>Array.isArray(fs)?Object.fromEntries(fs.map(f=>[f.path,body(f)])):Object.fromEntries(Object.entries(fs).map(([p,v])=>[p,body(v)]));
 const basePacket=JSON.parse(input.baseline.raw),base=map(basePacket.files),files={...base},recipes=[];
 const prior=JSON.parse(base["BUILD_FACTS.json"]),oldSpec=JSON.parse(base["input.json"]);
 const packet=JSON.parse(input.source_packet.raw),sf=map(packet.files),review=JSON.parse(input.source_review.raw);
 const source=sf[facts.short+".lean.txt"],audit=sf["ImportedAudit.lean.txt"],endpoints=review.endpoints;
 require(P(input.baseline.raw).git_blob===facts.baseline_controller_blob,"Baseline identity");
 require(P(input.source_packet.raw).git_blob===facts.source_packet_blob&&P(input.source_review.raw).git_blob===facts.source_review_blob,"Current source authorities");
 require(packet.module===facts.module&&review.module===facts.module&&endpoints.length===1,"Current full1 module");
 const header=audit.slice(0,audit.indexOf("example\n")),examples=[review.full_expanded_example];
 require(header+examples.join("\n")+"\n"+endpoints.map(n=>"#print axioms "+n+"\n").join("")===audit&&review.full_audit===audit,"Exact unchanged expanded audit normalization");
 const metadata={schema:"p196-complete-literal-full1-source-review-derived-metadata-v1",module:facts.module,imports:["P196.Foundations.LychrelDigitSums"],endpoints,
  audit_header:header,type_examples:examples,audit_layout:"batched",audit_query_order:"examples_then_queries",source:P(source),audit:P(audit),
  metadata_origin:{kind:"EXACT_UNCHANGED_AUDIT_AND_INDEPENDENT_REVIEW",source_packet:input.source_packet.pin,independent_source_review:input.source_review.pin,full_example_field:"full_expanded_example",full_audit_field:"full_audit"}};
 const history=p=>"history/modes-original-controller/"+p;
 function archive(p){require(typeof base[p]==="string","Missing baseline "+p);const q=history(p);require(files[q]===undefined||files[q]===base[p],"History collision");files[q]=base[p];return q;}
 function put(p,s){require(typeof s==="string","Payload must be text");if(base[p]!==undefined&&base[p]!==s)archive(p);files[p]=s;}
 function retire(p){if(base[p]!==undefined){archive(p);delete files[p];}}
 function patch(file,label,s,before,after,count=1){require(before&&before!==after,"Invalid recipe "+label);require(s.split(before).length-1===count,"Recipe cardinality "+label);recipes.push({file,label,before,after,count});return s.split(before).join(after);}
 let prep=base[prior.preparer],f=facts.preparer;
 const rp=(label,b,a,n=1)=>{prep=patch(f,label,prep,b,a,n);};
 rp("New isolated directory","DIRECTORY='"+prior.directory+"'","DIRECTORY='"+facts.directory+"'");
 rp("New isolated branch","BRANCH='"+prior.branch+"'","BRANCH='"+facts.branch+"'");
 rp("Exact one new module",prep.match(/^MODULES=.*$/m)[0],"MODULES="+JSON.stringify([facts.module]));
 rp("Exact packet and actual independent source review",prep.match(/^AUTHORITIES=.*$/m)[0],"AUTHORITIES={"+JSON.stringify(facts.module)+": ("+JSON.stringify(facts.source_packet_blob)+", "+JSON.stringify(facts.source_review_blob)+")}");
 rp("Exact full endpoint print name",prep.match(/^AUDIT_PRINT_NAMES=.*$/m)[0],"AUDIT_PRINT_NAMES="+JSON.stringify([endpoints]));
 rp("New payload schema","'"+prior.manifest_schema+"'","'"+facts.manifest_schema+"'");
 rp("New input schema","'"+prior.input_schema+"'","'"+facts.input_schema+"'");
 const start=prep.indexOf("            require(review['status']=="),end=prep.indexOf("            for key in ('module','endpoints','audit_header','type_examples','audit_layout')",start);
 require(start>=0&&end>start,"Source review guard boundaries");
 const reviewBlock=[
 "            require(review['status']=='PASS_INDEPENDENT_SOURCE_API_REVIEW_CURRENT_R1_NATIVE_PENDING' and review['reviewer']=='/root/support_witness_lean' and review['source_author']=='/root','Exact independent full1 source review required')",
 "            require(review['check_count']==210 and len(review['checks'])==210 and review['all_checks_pass'] is True and all(item['pass'] is True for item in review['checks']),'Complete independent source checks required')",
 "            require(review['mathematical_finding_count']==17 and len(review['findings'])==17,'Complete independent mathematical findings required')",
 "            require(review['source_correction_requested'] is False and all(review['execution'][key]==0 for key in ('lean_invocations','checker_invocations','old_native_invocations','new_native_invocations','provider_original_acquisitions','ref_mutations')),'Source-only independent review scope differs')",
 "            require(review['module']==row['module'] and review['endpoints']==row['endpoints'] and review['packet']==pin(raw_packet),'Exact new source authority differs')",
 "            require(review['full_audit']==audit.decode() and metadata['type_examples']==[review['full_expanded_example']],'Exact literal full audit and independently reviewed expanded example differ')",
 "            require(metadata['schema']=='p196-complete-literal-full1-source-review-derived-metadata-v1' and metadata['imports']==['P196.Foundations.LychrelDigitSums'],'Exact derived full1 metadata scope differs')",
 "            require(metadata['source']==pin(source) and metadata['audit']==pin(audit),'Derived metadata byte identities differ')",
 "            require(metadata['metadata_origin']==dict(kind='EXACT_UNCHANGED_AUDIT_AND_INDEPENDENT_REVIEW',source_packet=pin(raw_packet),independent_source_review=pin(raw_review),full_example_field='full_expanded_example',full_audit_field='full_audit'),'Exact derived metadata authority differs')",""
 ].join("\n");
 rp("Actual Support 210+17 source-review schema and exact audit-derived metadata",prep.slice(start,end),reviewBlock);
 rp("Current native driver filename","'"+prior.driver+"'","'"+facts.driver+"'");
 rp("New prepared control schema","'"+prior.control_schema+"'","'"+facts.control_schema+"'");
 rp("Current preparation result status","EXACT_ONE_TARGET_MIRRORED_INCOMING_MODES_FULL1_PREPARED_NO_NATIVE","EXACT_ONE_TARGET_MIRRORED_SEVENTEEN_NINE_FULL1_PREPARED_NO_NATIVE");
 retire(prior.preparer);put(facts.preparer,prep);
 let driver=base[prior.driver];f=facts.driver;
 const rd=(label,b,a,n=1)=>{driver=patch(f,label,driver,b,a,n);};
 rd("Current scope text","mirrored incoming-modes","mirrored seventeen-nine incoming",driver.split("mirrored incoming-modes").length-1);
 rd("New module list",driver.match(/^MODULES =.*$/m)[0],"MODULES = "+JSON.stringify([facts.module]));
 rd("Full1 endpoint spellings",driver.match(/^AUDIT_PRINT_NAMES =.*$/m)[0],"AUDIT_PRINT_NAMES = "+JSON.stringify([endpoints]));
 rd("New owned branch",driver.match(/^BRANCH =.*$/m)[0],"BRANCH = "+JSON.stringify(facts.branch));
 rd("Exact current source/review map",driver.match(/^SOURCE_AUTHORITIES =.*$/m)[0],"SOURCE_AUTHORITIES = "+JSON.stringify({[facts.module]:{packet_blob:facts.source_packet_blob,review_blob:facts.source_review_blob}}));
 rd("Current group",driver.match(/^GROUPS =.*$/m)[0],"GROUPS = "+JSON.stringify([facts.group]));
 rd("Current complete mathematical scope",driver.match(/^SCOPES =.*$/m)[0],"SCOPES = "+JSON.stringify([facts.scope_description]));
 rd("Current driver self hash",JSON.stringify(prior.driver),JSON.stringify(facts.driver));
 rd("New control schema",JSON.stringify(prior.control_schema),JSON.stringify(facts.control_schema));
 retire(prior.driver);put(facts.driver,driver);
 let workflow=base["workflow.template.yml"];f="workflow.template.yml";
 workflow=patch(f,"New workflow title",workflow,"Serotine91 Mirrored Four Nine Incoming Modes Full1","Serotine91 Mirrored Seventeen Nine Incoming Full1");
 const oldSlug="mirrored-four-nine-incoming-modes",slug="mirrored-seventeen-nine-incoming";
 workflow=patch(f,"Dedicated branch paths artifact and concurrency",workflow,oldSlug,slug,workflow.split(oldSlug).length-1);
 workflow=patch(f,"Current preparer filename",workflow,prior.preparer,facts.preparer,workflow.split(prior.preparer).length-1);
 workflow=patch(f,"Current driver filename",workflow,prior.driver,facts.driver,workflow.split(prior.driver).length-1);put(f,workflow);
 let exporter=base["export_console_evidence.py"];f="export_console_evidence.py";
 exporter=patch(f,"Distinct original byte-frame prefix",exporter,"P196_R91_MIRRORED_INCOMING_MODES_BYTES_V1","P196_R91_MIRRORED_SEVENTEEN_NINE_BYTES_V1");
 exporter=patch(f,"Exact current evidence directory",exporter,prior.temp_prefix,facts.temp_prefix,exporter.split(prior.temp_prefix).length-1);
 exporter=patch(f,"Only current target original paths",exporter,prior.short,facts.short,exporter.split(prior.short).length-1);put(f,exporter);
 let outcomes=base["save_job_outcomes.py"];f="save_job_outcomes.py";
 outcomes=patch(f,"Current outcome record schema",outcomes,"p196-mirrored-incoming-modes-original-job-outcomes-v1","p196-mirrored-seventeen-nine-original-job-outcomes-v1");put(f,outcomes);
 let model=base["reproduce_preparation.js"];f="reproduce_preparation.js";
 model=patch(f,"Current pure-data preparation entry",model,"reproduceModesFoundationPreparation","reproduceSeventeenFoundationPreparation");put(f,model);
 for(const path of Object.keys(base))if(path==="sources/"+prior.short+".lean.txt"||path==="audits/"+prior.short+".lean.txt"||path.startsWith("targets/"+prior.short+"/"))retire(path);
 for(const path of ["build_controls.js","AUTHOR_CHECKS.js","AUTHOR_CHECKS.json","reproduce_author_checks.js","REPRODUCTION.json","BASELINE_RETENTION.json","verify_final_freeze.js","payload_manifest.json"])retire(path);
 put("sources/"+facts.short+".lean.txt",source);put("audits/"+facts.short+".lean.txt",audit);
 const target="targets/"+facts.short+"/";put(target+"SOURCE_PACKET.json",input.source_packet.raw);put(target+"ENDPOINTS.json",save(metadata));put(target+"support_source_review.json",input.source_review.raw);
 const sp=P(source),ap=P(audit),origin={kind:"EXACT_IMMUTABLE_SOURCE_PACKET_WITH_INDEPENDENT_FULL1_REVIEW",packet_blob:input.source_packet.pin.git_blob,packet_bytes:input.source_packet.pin.bytes,packet_sha256:input.source_packet.pin.sha256,review_blob:input.source_review.pin.git_blob,review_bytes:input.source_review.pin.bytes,review_sha256:input.source_review.pin.sha256,source_blob:sp.git_blob,audit_blob:ap.git_blob,source_owner_commit:null};
 const row={module:facts.module,source_sha256:sp.sha256,source_bytes:sp.bytes,original_source_commit:null,source_origin:origin,imports:metadata.imports,endpoints:metadata.endpoints,audit_print_names:metadata.endpoints,audit_path:"audits/"+facts.short+".lean.txt",type_examples:metadata.type_examples,audit_header:metadata.audit_header,audit_layout:metadata.audit_layout,audit_bytes:ap.bytes,audit_sha256:ap.sha256};
 const spec={schema:facts.input_schema,status:oldSpec.status,expected_branch:facts.branch,modules:[row],dependencies:oldSpec.dependencies,source_origins:{[facts.module]:origin},toolchain:oldSpec.toolchain,checker_commit:oldSpec.checker_commit,runtime:oldSpec.runtime,scope:facts.scope};
 put("input.json",save(spec));put("BUILD_FACTS.json",save(facts));
 for(const [key,path] of [["baseline_controller_review","MODES_INDEPENDENT_CONTROLLER_REVIEW.json"],["baseline_actual_control","MODES_ACTUAL_PREPARED_CONTROL.json"],["baseline_actual_copy","MODES_ACTUAL_FOUNDATION_COPY_RECEIPT.json"],["baseline_failure_report","MODES_ORIGINAL_FAILURE.json"],["baseline_failure_manifest","MODES_ORIGINAL_CUSTODY_MANIFEST.json"],["baseline_compile_log","MODES_ORIGINAL_COMPILE.log"]])put("history/modes-original/"+path,input[key].raw);
 put("history/modes-original/COMPLETE_CUSTODY_LOCATOR.json",save(input.failure_locator));
 const derivation={schema:"p196-mirrored-seventeen-nine-controller-derivation-v1",status:"EXACT_RECORDED_FOUNDATION_ONLY_FULL1_RETARGET",
 baseline:input.baseline.pin,baseline_independent_controller_review:input.baseline_controller_review.pin,
 baseline_actual_control:input.baseline_actual_control.pin,baseline_actual_copy_receipt:input.baseline_actual_copy.pin,
 source_packet:input.source_packet.pin,source_review:input.source_review.pin,recipes,
 protected:{native_helper:P(base["successor_gate.py"]),runtime_hydrator:P(base["consumer_runtime_hydrate.py"]),source_policy:P(base["lean_source.py"]),foundation_origin:P(base["FOUNDATION_ORIGIN.json"])},
 execution:{host:0,python_ast:0,generated_python:0,lean:0,checker:0,old_native:0,provider_acquisition:0,ref_mutations:0}};
 put("CONTROLLER_DERIVATION.json",save(derivation));
 put("README.md","# Mirrored Seventeen Nine Incoming — inactive full1 controller\n\nOne new module, one complete endpoint audit and three new proof stages. Only exact accepted Foundation source/object/trace are copied, with zero old proof stages. The 33-argument public type, four incoming profiles, all seven conditional Q rows, source and literal expanded audit are unchanged.\n\nCurrent source packet "+facts.source_packet_blob+" and Support's independent 210+17 source review "+facts.source_review_blob+" are bound directly. ENDPOINTS.json is derived from the exact unchanged imported audit and the review's full expanded example; the preparer verifies both authorities.\n\nThis route derives from the independently reviewed Modes controller "+facts.baseline_controller_blob+". Its actual original prepared control and Foundation copy receipt match the model exactly. Its failed theorem is neither imported nor scheduled here. Every baseline payload body remains unchanged at its original or historical path. The separate complete 32-file failure carrier "+facts.proposed_primary_parent+" and exact observed diagnostics remain immutable; this new source has never run.\n\nThe native engine, runtime artifact17786433755, hydration validation, 8GiB/1200s/thread1 limits, warningAsError, source policy, four-million-heartbeat source option, full audit parsing and bounded failure exporter remain unchanged. Root owns final candidate binding, fresh branch guards, activation and sole original intake. External reviews and publication records must remain outside the strict payload directory.\n");
 const retention=Object.entries(base).map(([path,raw])=>{const kept=files[path]===raw?path:history(path);require(files[kept]===raw,"Baseline body missing "+path);return{original_path:path,preserved_path:kept,...P(raw)};});
 put("BASELINE_RETENTION.json",save({schema:"p196-seventeen-baseline-retention-v1",baseline:input.baseline.pin,original_files:retention.length,entries:retention}));
 return{files,recipes,metadata,spec,source_pin:sp,audit_pin:ap,retention,derivation,workflow_template:workflow,preparation_model:model};
}
