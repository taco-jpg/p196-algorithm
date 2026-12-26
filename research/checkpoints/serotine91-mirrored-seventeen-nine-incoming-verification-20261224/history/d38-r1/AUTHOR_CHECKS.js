// Pure JavaScript source/API review. Entry: reviewEightSixIncoming(JSON.parse(inputsText)).
// No host, native compiler, provider acquisition or repository-ref action.

function utf8(s){const a=[];for(const c of s){const n=c.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>6),128|(n&63));else if(n<65536)a.push(224|(n>>12),128|((n>>6)&63),128|(n&63));else a.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return a;}
function b64decode(s){const tab="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",a=[];let n=0,b=0;for(const c of s){const v=tab.indexOf(c);if(v<0)continue;n=(n<<6)|v;b+=6;if(b>=8){b-=8;a.push((n>>b)&255);}}return a;}
function padded(a){const z=a.slice(),n=z.length;z.push(128);while(z.length%64!==56)z.push(0);const h=Math.floor(n/536870912),l=(n*8)>>>0;for(let i=3;i>=0;i--)z.push((h>>>(i*8))&255);for(let i=3;i>=0;i--)z.push((l>>>(i*8))&255);return z;}
const hex32=n=>(n>>>0).toString(16).padStart(8,"0"),rotr=(n,k)=>(n>>>k)|(n<<(32-k));
function sha256(a){const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];let H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];const z=padded(a);for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+4*i]<<24)|(z[o+4*i+1]<<16)|(z[o+4*i+2]<<8)|z[o+4*i+3];for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(rotr(x,7)^rotr(x,18)^(x>>>3))+w[i-7]+(rotr(y,17)^rotr(y,19)^(y>>>10)))|0;}let [a,b,c,d,e,f,g,h]=H;for(let i=0;i<64;i++){const t1=(h+(rotr(e,6)^rotr(e,11)^rotr(e,25))+((e&f)^(~e&g))+K[i]+w[i])|0,t2=((rotr(a,2)^rotr(a,13)^rotr(a,22))+((a&b)^(a&c)^(b&c)))|0;h=g;g=f;f=e;e=(d+t1)|0;d=c;c=b;b=a;a=(t1+t2)|0;}H=H.map((v,i)=>(v+[a,b,c,d,e,f,g,h][i])|0);}return H.map(hex32).join("");}
function sha1(a){let H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];const z=padded(a),rol=(x,n)=>(x<<n)|(x>>>(32-n));for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+i*4]<<24)|(z[o+i*4+1]<<16)|(z[o+i*4+2]<<8)|z[o+i*4+3];for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[a,b,c,d,e]=H;for(let i=0;i<80;i++){const f=i<20?((b&c)|(~b&d)):i<40?(b^c^d):i<60?((b&c)|(b&d)|(c&d)):(b^c^d),k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6,t=(rol(a,5)+f+e+k+w[i])|0;e=d;d=c;c=rol(b,30);b=a;a=t;}H=H.map((x,i)=>(x+[a,b,c,d,e][i])|0);}return H.map(hex32).join("");}
function gitBlob(a){return sha1([...utf8("blob "+a.length+"\0"),...a]);}


function validateD38R1Controller(I,F,D,files,prepared) {
 const P=s=>{const b=utf8(s);return {bytes:b.length,sha256:sha256(b),git_blob:gitBlob(b)};},B=x=>typeof x==="string"?x:x.content,J=x=>JSON.stringify(x,null,2)+"\n";
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),checks=[],check=(name,ok,evidence)=>{if(!ok)throw Error(name);checks.push({name,passed:true,...(evidence===undefined?{}:{evidence})});};
 const base=JSON.parse(I.baseline_proposal_raw),old=Object.fromEntries(Object.entries(base.files).map(([k,v])=>[k,B(v)]));
 const r1=JSON.parse(I.r1_source_packet_raw),review=JSON.parse(I.root_r1_delta_review_raw),mod="P196.Direct196Nongrowth.ElevenFiveFourMirroredFourSmallFollowing",short=mod.split(".").pop(),prefix="targets/"+short+"/";
 const spec=JSON.parse(files["input.json"]),oldspec=JSON.parse(old["input.json"]),source=files["sources/"+short+".lean.txt"],audit=files["audits/"+short+".lean.txt"],metadata=JSON.parse(files[prefix+"ENDPOINTS.json"]);
 const origPacketRaw=B(r1.files["history/ORIGINAL_SOURCE_PACKET.json"]),origPacket=JSON.parse(origPacketRaw),origReviewRaw=files[prefix+"original_full_source_review.json"],origReview=JSON.parse(origReviewRaw),origSource=B(origPacket.files[short+".lean.txt"]);
 const decl=(s,n)=>{const start=s.indexOf("theorem "+n+"\n");if(start<0)throw Error("Missing public declaration "+n);const end=s.indexOf(" := by",start);if(end<0)throw Error("Missing proof delimiter "+n);return s.slice(start,end);};
 const functions=s=>{const lines=s.split("\n"),map={};let name=null,buf=[];const save=()=>{if(name)map[name]=buf.join("\n");};for(const l of lines){if(/^(?:def |class |if __name__)/.test(l)){save();name=/^(?:def|class) ([A-Za-z_]\w*)/.exec(l)?.[1]||null;buf=[];}if(name)buf.push(l);}save();return map;};
 check("Exact baseline proposal",eq(P(I.baseline_proposal_raw),{bytes:560955,sha256:"e1cb5bf2bcb72504f13adb3de5b43fed6cfa45701a02a9eef026e157ca8b8645",git_blob:F.baseline_controller_blob}));
 check("Exact repaired source packet",eq(P(I.r1_source_packet_raw),{bytes:576235,sha256:"e7816d16f27764b01964367ea906ad6ca7c880d118e68f42ddfbc6a65b260586",git_blob:F.source_packet_blob}));
 check("Exact current Root source delta",eq(P(I.root_r1_delta_review_raw),{bytes:16850,sha256:"5aadb1f72bc6fab7e52a21a668a3ea7f09a1de1db6f8828635439fb2cf50c841",git_blob:F.delta_review_blob}));
 check("Correct author/reviewer separation",review.source_author==="/root/direct196_frontier"&&review.reviewer==="/root");
 check("Independent current source152+9 passes",review.check_count===152&&review.checks.length===152&&review.checks.every(x=>x.pass===true)&&review.mathematical_finding_count===9&&review.mathematical_findings.length===9&&review.requested_source_corrections.length===0);
 check("Independent current source remains unexecuted",review.native_executions===0&&review.old_native_executions===0&&review.original_provider_acquisitions===0);
 check("Root review current source/audit/packet identities",eq(review.source,P(source))&&eq(review.audit,P(audit))&&eq(review.packet,P(I.r1_source_packet_raw)));
 check("Root review original source/full review identities",eq(review.original_source,P(origSource))&&eq(review.original_independent_review,P(origReviewRaw)));
 check("Root review exact original failure carrier",review.original_failure_custody===F.original_failure_carrier);
 check("Original full3 review206+22 remains explicit",origReview.checks_passed===206&&origReview.checks.length===206&&origReview.checks.every(x=>x.passed===true)&&origReview.mathematical_findings===22&&origReview.source_corrections_requested.length===0);
 check("Original full3 review is byte-identical to historical source packet",origReviewRaw===B(r1.files["history/root_source_review.json"]));
 check("Original source packet is byte-identical to baseline payload",origPacketRaw===old[prefix+"SOURCE_PACKET.json"]);
 for(const [path,f] of Object.entries(r1.files))for(const k of ["bytes","sha256","git_blob"])check("Source packet member "+path+" "+k,P(B(f))[k]===f[k]);
 check("Current module source exact R1",P(source).bytes===28657&&P(source).sha256==="0e4a660b80a1f16add7505e270e7c56422a03d8716d94d092f1291847c85f28e");
 check("Full3 audit byte-identical to failed original",audit===old["audits/"+short+".lean.txt"]&&audit===B(origPacket.files["ImportedAudit.lean.txt"])&&P(audit).bytes===7137);
 check("Only one exact literal Foundation source import",eq([...source.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.Foundations.LychrelDigitSums"]));
 check("No new source proof bypass",!/\b(sorry|admit|axiom|native_decide|implemented_by|unsafe)\b/.test(source));
 check("Source finite heartbeat setting unchanged",source.includes("set_option maxHeartbeats 4000000\n")&&source.includes("set_option Elab.async false\n")&&source.includes("set_option autoImplicit false\n"));
 const om=JSON.parse(old[prefix+"ENDPOINTS.json"]);
 for(const k of ["module","imports","endpoints","audit_header","type_examples","audit_layout"])check("Unchanged complete metadata "+k,eq(metadata[k],om[k]));
 for(const endpoint of metadata.endpoints){const n=endpoint.split(".").pop();check("Unchanged full public statement "+n,decl(source,n)===decl(origSource,n));}
 const row=spec.modules[0],oldrow=oldspec.modules[0];
 check("Exactly one current module and three endpoints",spec.modules.length===1&&row.module===mod&&row.endpoints.length===3&&row.type_examples.length===3);
 for(const key of Object.keys(oldrow).filter(k=>!["source_sha256","source_bytes","source_origin"].includes(k)))check("Unchanged target input "+key,eq(row[key],oldrow[key]));
 check("Current source row exact",row.source_bytes===P(source).bytes&&row.source_sha256===P(source).sha256);
 check("Exact input scope1 full3 new3 old1 native0 closure2",eq(spec.scope,{new_module_count:1,new_endpoint_count:3,new_native_processes:3,old_module_count:1,old_native_processes:0,project_import_closure_count:2}));
 for(const k of ["status","dependencies","toolchain","checker_commit","runtime","scope"])check("Unchanged input section "+k,eq(spec[k],oldspec[k]));
 check("Current exact isolated branch/input schema",spec.schema===F.input_schema&&spec.expected_branch===F.branch);
 check("Only the exact Foundation dependency",eq(Object.keys(spec.dependencies),["P196.Foundations.LychrelDigitSums"]));
 check("Original Foundation descriptor complete byte retention",files["FOUNDATION_ORIGIN.json"]===old["FOUNDATION_ORIGIN.json"]);
 check("Current and original authority entries exact",row.source_origin.packet_blob===F.source_packet_blob&&row.source_origin.review_blob===F.delta_review_blob&&row.source_origin.original_packet_blob===F.original_source_packet_blob&&row.source_origin.original_review_blob===F.original_full_review_blob&&row.source_origin.source_owner_commit===null&&row.original_source_commit===null);
 check("Source origin map matches sole row",eq(spec.source_origins,{[mod]:row.source_origin}));
 check("No pending authority in ready control",!JSON.stringify(spec).includes("PENDING"));
 check("Exact full3 source review endpoint/type identity",eq(review.endpoints,row.endpoints)&&eq(origReview.complete_public_types,row.type_examples)&&eq(origReview.endpoints,row.endpoints));
 const auditA=row.audit_header+row.type_examples.join("\n")+"\n"+row.audit_print_names.map(x=>"#print axioms "+x+"\n").join("");
 const auditB=metadata.audit_header+metadata.type_examples.join("\n")+"\n"+metadata.endpoints.map(x=>"#print axioms "+x+"\n").join("");
 check("Independent current row audit renderer",auditA===audit);
 check("Independent metadata audit renderer",auditB===audit);
 check("Full3 literal examples and axiom queries",(audit.match(/^example$/gm)||[]).length===3&&(audit.match(/^#print axioms /gm)||[]).length===3);
 check("Source packet, metadata and both reviews staged exactly",files[prefix+"SOURCE_PACKET.json"]===I.r1_source_packet_raw&&files[prefix+"support_source_review.json"]===I.root_r1_delta_review_raw&&files[prefix+"ENDPOINTS.json"]===B(r1.files["ENDPOINTS.json"]));
 check("All thirty baseline payloads retained",Object.keys(base.files).length===30&&Object.keys(D.retained).length===30);
 for(const [path,raw] of Object.entries(old)){
   const record=D.retained[path];
   check("Baseline retained "+path,files[record.destination]===raw);
   for(const k of ["bytes","sha256","git_blob"])check("Baseline retained identity "+path+" "+k,P(files[record.destination])[k]===base.files[path][k]);
 }
 const groupFiles={"prepare ":F.preparer,"driver ":F.driver,"workflow ":"workflow.template.yml","exporter ":"export_console_evidence.py","recorder ":"save_job_outcomes.py","preparation model ":"reproduce_preparation.js"};
 let recipeCount=0;const inversePins={};
 for(const [label,file] of Object.entries(groupFiles)){
   const list=D.recipes.filter(x=>x.label.startsWith(label));let value=old[file];
   for(const r of list){check("Unique forward literal recipe "+r.label,value.split(r.before).length-1===r.count);value=value.split(r.before).join(r.after);recipeCount++;}
   check("Exact forward reconstructed file "+file,value===files[file]);
   for(const r of [...list].reverse()){check("Unique inverse literal recipe "+r.label,value.split(r.after).length-1===r.count);value=value.split(r.after).join(r.before);}
   check("Exact inverse original file "+file,value===old[file]);inversePins[file]=P(value);
 }
 check("All24 executable and model recipes accounted",recipeCount===24&&recipeCount===D.recipes.length);
 const preFns=functions(files[F.preparer]),oldPreFns=functions(old[F.preparer]),drvFns=functions(files[F.driver]),oldDrvFns=functions(old[F.driver]);
 const fnPins=[];
 for(const [file,cur,prev] of [[F.preparer,preFns,oldPreFns],[F.driver,drvFns,oldDrvFns]]){
   check("No added top-level Python function "+file,eq(Object.keys(cur),Object.keys(prev)));
   for(const name of Object.keys(prev).filter(x=>x!=="main")){check("Unchanged function "+file+"."+name,cur[name]===prev[name]);fnPins.push({file,name,...P(cur[name])});}
 }
 for(const name of ["successor_gate.py","consumer_runtime_hydrate.py","lean_source.py"])check("Whole accepted helper "+name+" exact",files[name]===old[name]);
 const engineFns=functions(files["successor_gate.py"]),oldEngineFns=functions(old["successor_gate.py"]);
 for(const name of ["run_stage","limits","parse_axioms","validate_runtime","validate_source","check_snapshots"])check("Unchanged accepted engine function "+name,!!engineFns[name]&&engineFns[name]===oldEngineFns[name]);
 const nativeSpan=s=>s.slice(s.indexOf('            records.append(h.run_stage("compile",'),s.indexOf('            axioms = h.parse_axioms',s.indexOf('            records.append(h.run_stage("compile",')));
 const span=nativeSpan(files[F.driver]);
 check("Actual compile/replay/audit command span exact",span===nativeSpan(old[F.driver])&&span.length>600,{pin:P(span)});
 check("Actual native command span686 bytes",P(span).bytes===686&&P(span).sha256==="dec056f01ee384b23b9482d99a0e701c1c9c555867c828ece36b3295f09798e5");
 const immutableDriver=files[F.driver],prepare=files[F.preparer],exporter=files["export_console_evidence.py"],workflow=files["workflow.template.yml"];
 for(const marker of ['h.NATIVE_PROCESSES == 3','result["native_processes"] == 3','h.NATIVE_PROCESSES == 0','h.require(not obj.exists(), "New target object must be absent")','len(closure) == 2','set(control["dependencies"]) == {FOUNDATION}','h.require(digest(obj) == object_hash, "Target object changed between proof stages")'])check("Preserved native guard "+marker,immutableDriver.includes(marker));
 for(const marker of ["Payload membership differs","Packet member set mismatch","Symlink rejected","Exact prepared control differs"]){
   check("Preserved integrity guard "+marker,prepare.includes(marker)||immutableDriver.includes(marker));
 }
 check("R1 prepare validates exact Root delta schema",prepare.includes("review['status']=='PASS_SOURCE_DELTA_NATIVE_PENDING'")&&prepare.includes("review['check_count']==152")&&prepare.includes("all(item['pass'] is True for item in review['checks'])"));
 check("R1 prepare validates original full206 type review",prepare.includes("original_review['checks_passed']==206")&&prepare.includes("original_review['complete_public_types']==row['type_examples']"));
 check("R1 prepare enforces exact original metadata",prepare.includes("require(original_metadata[key]==metadata[key],'Original complete intended types must remain unchanged')"));
 check("Original full review included in prepared provenance",prepare.includes("('SOURCE_PACKET.json','ENDPOINTS.json','support_source_review.json','original_full_source_review.json')"));
 const allowed=s=>[...s.matchAll(/^    \("([^"]+)", (\d+)\),$/gm)].map(x=>({path:x[1],limit:Number(x[2])}));
 const aOld=allowed(old["export_console_evidence.py"]),aNew=allowed(exporter);
 check("Exactly31 unchanged evidence allowlist slots",aOld.length===31&&aNew.length===31);
 for(let i=0;i<aOld.length;i++)check("Exact revised allowlist path and bound "+i,aNew[i].path===aOld[i].path.replace("r91-mirrored-four-small-following",F.temp_prefix)&&aNew[i].limit===aOld[i].limit);
 check("Exporter excludes old Foundation bodies",aNew.every(x=>!x.path.includes("P196/Foundations/")));
 check("Exporter and recorder have no process/network/ref actions",![exporter,files["save_job_outcomes.py"]].some(x=>/subprocess|urllib|requests\.|os\.system|Popen|check_call|check_output|create_ref|update_ref/.test(x)));
 check("Read-only workflow permissions",workflow.includes("permissions:\n  contents: read\n  actions: read\n"));
 check("Explicit bash shell remains",workflow.includes("defaults:\n  run:\n    shell: bash\n"));
 check("Pinned unchanged Actions implementations",workflow.includes("actions/checkout@11bd71901bbe5b1630ceea73d27597364c9af683")&&workflow.includes("actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02"));
 check("Unchanged210-minute job bound",workflow.includes("timeout-minutes: 210\n"));
 check("Unchanged accepted runtime artifact17786433755",workflow.includes("/actions/artifacts/17786433755/zip"));
 check("Narrow runtime directory setup exact",workflow.includes('sudo mkdir -p /workspace/scratch/ffba608bf883\n          sudo chown "$USER" /workspace/scratch/ffba608bf883\n')&&!workflow.includes("chown -R"));
 check("No automatic acceptance publisher or ref write",!/\bgit push\b|gh api|contents: write|actions: write|publish_.*\.py/.test(workflow));
 check("All original outcomes preserved on failure",(workflow.match(/if: always\(\)/g)||[]).length===3&&workflow.includes("--prepare-only")&&workflow.includes('persist-credentials: false'));
 const oldModel=new Function(I.hash_utilities+"\n"+old["reproduce_preparation.js"]+";return reproduceFoundationPreparation;")();
 const currentModel=new Function(I.hash_utilities+"\n"+files["reproduce_preparation.js"]+";return reproduceR1FoundationPreparation;")();
 const oldPreparation=oldModel(old,oldspec,base.driver,"p196-r91-mirrored-four-small-control-v1");
 const reproduction=currentModel(files,spec,F.driver,F.control_schema);
 check("Baseline data-only model equals actual original frozen control",oldPreparation.raw===base.expected_prepared_control.content);
 check("Current independent preparation model exact",reproduction.raw===prepared.raw&&eq(reproduction.pin,prepared.pin)&&eq(reproduction.files,prepared.files));
 check("Current control schema/scope exact",prepared.control.schema===F.control_schema&&eq(prepared.control.modules,spec.modules)&&eq(prepared.control.dependencies,spec.dependencies));
 check("Sixteen exact prepared files",Object.keys(prepared.files).length===16&&Object.keys(oldPreparation.files).length===15);
 check("No new target compiled object staged",!Object.keys(prepared.files).some(x=>x.includes(short+".olean")||x.includes(short+".trace")));
 check("Only original Foundation binary and trace staged",eq(Object.keys(prepared.files).filter(x=>/\.(olean|trace)$/.test(x)),["work/P196/Foundations/LychrelDigitSums.olean","work/P196/Foundations/LychrelDigitSums.trace"]));
 check("Original full3 review appears in prepared control",eq(prepared.files["provenance/"+prefix+"original_full_source_review.json"],{bytes:P(origReviewRaw).bytes,sha256:P(origReviewRaw).sha256}));
 check("Original Foundation copy receipt exactly unchanged",prepared.foundationReceipt.raw===oldPreparation.foundationReceipt.raw);
 check("Only one copied old identity and zero old stages",prepared.control.dependency_compilations===0&&prepared.control.dependency_replays===0&&Object.keys(prepared.control.dependencies).length===1);
 const cf=I.failure_files,mf=JSON.parse(B(cf["MANIFEST.json"])),rf=JSON.parse(B(cf["ROOT_FAILURE.json"]));
 const sameJson=(a,b)=>{const canon=v=>Array.isArray(v)?v.map(canon):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,canon(v[k])])):v;return eq(canon(a),canon(b));};
 check("Complete32 original custody files retained",Object.keys(cf).length===32&&mf.files.length===31);
 check("Root original failed-candidate and run binding",rf.candidate===F.failed_candidate&&rf.run===51922233976&&rf.job===160531994817&&rf.attempt===1&&rf.accepted_increment===0);
 check("Original Root71 and decoder259 remain historical",rf.check_count===71&&rf.checks.length===71&&rf.decoder_checks===259);
 for(const [path,f] of Object.entries(cf)){
  const raw=B(f),p=P(raw);
  check("Exact original copied member "+path,files["history/original-failure/"+path]===raw);
  for(const k of ["bytes","sha256","git_blob"])check("Original copied pin "+path+" "+k,p[k]===f[k]);
 }
 for(const e of mf.files){
  const path=e.path.slice(I.failure_report_prefix.length+1);
  check("Root manifest original member "+path,Object.hasOwn(cf,path)&&["bytes","sha256","git_blob"].every(k=>cf[path][k]===e[k]));
 }
 const originalPrefix="original/r91-mirrored-four-small-following-";
 check("Actual original prepared-control bytes equal reviewed baseline",B(cf[originalPrefix+"prepare/packet/control.json"])===oldPreparation.raw);
 check("Original run control has identical JSON values",sameJson(JSON.parse(B(cf[originalPrefix+"run/control.json"])),oldPreparation.control));
 check("Original preflight control has identical JSON values",sameJson(JSON.parse(B(cf[originalPrefix+"preflight/control.json"])),oldPreparation.control));
 check("Original control serialization difference not rejected",P(B(cf[originalPrefix+"run/control.json"])).git_blob==="7b94cef6bd57c25c0ccadae37366a06d9dfb2bcc");
 const failureEvidence=originalPrefix+"run/modules/00-"+short+"/evidence/";
 const cr=JSON.parse(B(cf[failureEvidence+"compile.json"])),cl=B(cf[failureEvidence+"compile.log"]);
 check("Exact original panic with no declaration location",cl==="INTERNAL PANIC: out of memory\n"&&!/:\d+:\d+/.test(cl));
 check("Original failed compile remains exit1 at170.82801391499999s",cr.exit_code===1&&cr.status==="FAIL"&&cr.seconds===170.82801391499999&&cr.source_sha256===P(origSource).sha256&&cr.audit_source_sha256===P(audit).sha256);
 check("Original limits unchanged8GiB1200seconds",eq(cr.limits,{memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200})&&cr.LEAN_NUM_THREADS==="1");
 check("Original strict command retained",cr.command.includes("-DwarningAsError=true")&&cr.command.includes("-j1")&&cr.command.includes("-o"));
 const ag=JSON.parse(B(cf[originalPrefix+"run/result.json"]));
 check("Original aggregate remains failed with empty acceptance",ag.status==="FAILED"&&ag.accepted_modules.length===0&&ag.native_processes===1);
 const footer=JSON.parse(B(cf["ORIGINAL_INVENTORY.json"])),absent=footer.members.filter(x=>x.status==="ABSENT");
 check("Original absent object/replay/audit entries retained",absent.length===7&&absent.some(x=>x.path.endsWith(short+".olean"))&&absent.some(x=>x.path.endsWith("evidence/replay.json"))&&absent.some(x=>x.path.endsWith("evidence/audit.json")));
 check("No original acquisition duplicated by this proposal",rf.original_log.original_log_acquisitions===1&&rf.original_log.original_archive_acquisitions===0);
 check("Source packet failure records exactly match Root custody",B(r1.files["failure/compile.json"])===B(cf[failureEvidence+"compile.json"])&&B(r1.files["failure/compile.log"])===cl&&B(r1.files["failure/whole-original.log"])===B(cf["whole-original-job.log"]));
 const baselineReview=JSON.parse(files["history/original-controller-review.json"]);
 check("Prior controller independent900+18 review retained",baselineReview.checks_passed===900&&baselineReview.findings_count===18&&baselineReview.packet.git_blob===F.baseline_controller_blob&&baselineReview.correction_requests.length===0);
 check("Preparer does not acquire provider proof archives",! /actions\/artifacts|actions\/jobs|actions\/runs|archive_download_url/.test(prepare));
 check("Actual original failure and current source stay separated",P(source).sha256!==P(origSource).sha256&&P(audit).sha256===rf.audit.sha256);
 check("Historical PREPARED_ONLY is not actual acceptance",JSON.parse(B(cf[originalPrefix+"preflight/result.json"])).status==="PREPARED_ONLY"&&ag.status==="FAILED");
 const expectedCheckFiles=[...Object.keys(D.files),"build_controls.js","hash_utilities.js","history/original-controller-review.json","BASELINE_RETENTION.json","AUTHOR_CHECKS.js","REPRODUCTION.json","reproduce_author_checks.js"].sort();
 check("Exact finite author-validation payload membership",eq(Object.keys(files).sort(),expectedCheckFiles));
 const findings=[
  "This is a new isolated R1 one-module/full3 proposal. Its only old dependency is the exact accepted Foundation; no old source or object is rebuilt.",
  "The actual failed source/candidate/run, complete32-file original custody, exact panic and absent later stages remain verbatim. No OOM declaration location is inferred.",
  "The current Root152+9 source delta is bound to exact32e packet/source/audit and the original Root206+22 full3 review.",
  "All three original public statements and the entire7137-byte audit are preserved. This authoring task does not repeat the independent mathematical source review.",
  "The preparer now validates both current and original review schemas, original source linkage, unchanged full3 metadata and original failure carrier; no guard is bypassed.",
  "The new original_full_source_review.json is copied into prepared provenance. Its exact identity participates in the frozen control.",
  "All30 baseline controller payload bodies remain preserved under their explicit history mapping.",
  "Exactly24 reversible control/model recipes account for every branch/path/schema/authority/review delta.",
  "The compile/replay/audit span is the same686-byte hosted-driver span; historical1015-byte spans from other controllers are not mislabeled as this one.",
  "The entire successor helper, runtime hydrator, source policy, native command limits, thread count and warningAsError policy are unchanged.",
  "The old preparation model reproduces the actual original13788-byte control exactly. The current data-only model stages16 files and no new target object.",
  "The original run/preflight controls are compared by exact JSON values where the established writer used a different Unicode/key serialization; their original bytes are retained.",
  "The exporter retains the same31 allowlisted evidence slots and bounds, with only exact R1 paths/framing. It exports no old Foundation body or environment secret.",
  "Read-only contents/actions permissions, explicit Bash pipeline behavior, narrow runtime setup, pinned Actions revisions and210-minute job budget remain intact.",
  "Source authority uses actual immutable blobs without presenting blobs as commit parents. The suggested primary is the genuine original failure-custody commit.",
  "Root alone owns candidate/ref activation and the next original receipt acquisition. Current authoring has no host, Python/Lean/checker/native or provider action.",
  "No performance improvement, new accepted object or new theorem acceptance is asserted before the genuine R1 run."
 ];
 return {
  schema:"p196-mirrored-four-small-r1-controller-author-checks-v1",status:"PASS_AUTHOR_EXACT_DATA_ONLY_CONTROLLER_READY_FOR_INDEPENDENT_REVIEW",
  controller_author:"/root/verification_route",source_author:"/root/direct196_frontier",source_independent_reviewer:"/root",
  checks_passed:checks.length,checks,findings_count:findings.length,findings,scope:F.scope,
  current_source: P(source),full3_audit:P(audit),source_packet:P(I.r1_source_packet_raw),current_source_review:P(I.root_r1_delta_review_raw),original_full_source_review:P(origReviewRaw),
  baseline_controller:P(I.baseline_proposal_raw),original_failure:{carrier:F.original_failure_carrier,candidate:F.failed_candidate,run:rf.run,job:rf.job,files:Object.keys(cf).length,root_report:cf["ROOT_FAILURE.json"],original_log_acquisitions:1,original_archive_acquisitions:0,accepted_increment:0},
  recipes:D.recipes,exact_inverse_pins:inversePins,preserved_function_spans:fnPins,native_loop:P(span),
  expected_prepared_control:prepared.pin,staged_file_count:Object.keys(prepared.files).length,prepared_files:prepared.files,
  foundation_copy_receipt:prepared.foundationReceipt.pin,baseline_prepared_control:oldPreparation.pin,console_allowlist:aNew,
  payload_pins:Object.fromEntries(Object.entries(files).map(([k,v])=>[k,P(v)])),
  host_executed:false,python_ast_executed:false,generated_python_executed:false,native_executions:0,old_native_executions:0,provider_original_acquisitions:0,ref_mutations:0,
  correction_requests:[],limitations:["Actual Python/Lean execution is pending the separately reviewed Root-owned hosted route.","The source-only repair does not establish a performance improvement.","No current candidate, original acceptance or provider acquisition is created here."]
 };
}

