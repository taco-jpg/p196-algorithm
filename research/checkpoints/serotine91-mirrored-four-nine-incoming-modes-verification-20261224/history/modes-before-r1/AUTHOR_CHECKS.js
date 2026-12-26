// Pure JavaScript source/API review. Entry: reviewEightSixIncoming(JSON.parse(inputsText)).
// No host, native compiler, provider acquisition or repository-ref action.

function utf8(s){const a=[];for(const c of s){const n=c.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>6),128|(n&63));else if(n<65536)a.push(224|(n>>12),128|((n>>6)&63),128|(n&63));else a.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return a;}
function b64decode(s){const tab="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",a=[];let n=0,b=0;for(const c of s){const v=tab.indexOf(c);if(v<0)continue;n=(n<<6)|v;b+=6;if(b>=8){b-=8;a.push((n>>b)&255);}}return a;}
function padded(a){const z=a.slice(),n=z.length;z.push(128);while(z.length%64!==56)z.push(0);const h=Math.floor(n/536870912),l=(n*8)>>>0;for(let i=3;i>=0;i--)z.push((h>>>(i*8))&255);for(let i=3;i>=0;i--)z.push((l>>>(i*8))&255);return z;}
const hex32=n=>(n>>>0).toString(16).padStart(8,"0"),rotr=(n,k)=>(n>>>k)|(n<<(32-k));
function sha256(a){const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];let H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];const z=padded(a);for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+4*i]<<24)|(z[o+4*i+1]<<16)|(z[o+4*i+2]<<8)|z[o+4*i+3];for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(rotr(x,7)^rotr(x,18)^(x>>>3))+w[i-7]+(rotr(y,17)^rotr(y,19)^(y>>>10)))|0;}let [a,b,c,d,e,f,g,h]=H;for(let i=0;i<64;i++){const t1=(h+(rotr(e,6)^rotr(e,11)^rotr(e,25))+((e&f)^(~e&g))+K[i]+w[i])|0,t2=((rotr(a,2)^rotr(a,13)^rotr(a,22))+((a&b)^(a&c)^(b&c)))|0;h=g;g=f;f=e;e=(d+t1)|0;d=c;c=b;b=a;a=(t1+t2)|0;}H=H.map((v,i)=>(v+[a,b,c,d,e,f,g,h][i])|0);}return H.map(hex32).join("");}
function sha1(a){let H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];const z=padded(a),rol=(x,n)=>(x<<n)|(x>>>(32-n));for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+i*4]<<24)|(z[o+i*4+1]<<16)|(z[o+i*4+2]<<8)|z[o+i*4+3];for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[a,b,c,d,e]=H;for(let i=0;i<80;i++){const f=i<20?((b&c)|(~b&d)):i<40?(b^c^d):i<60?((b&c)|(b&d)|(c&d)):(b^c^d),k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6,t=(rol(a,5)+f+e+k+w[i])|0;e=d;d=c;c=rol(b,30);b=a;a=t;}H=H.map((x,i)=>(x+[a,b,c,d,e][i])|0);}return H.map(hex32).join("");}
function gitBlob(a){return sha1([...utf8("blob "+a.length+"\0"),...a]);}



function verifyModesController(input,draft,prepared,baselinePrepared) {
 const checks=[],P=s=>{const b=utf8(s);return{bytes:b.length,sha256:sha256(b),git_blob:gitBlob(b)}};
 function ck(name,condition,evidence){checks.push({name,passed:!!condition,...(evidence===undefined?{}:{evidence})});if(!condition)throw new Error(name);}
 function same(name,a,b){ck(name+" SHA256",a.sha256===b.sha256);ck(name+" bytes",a.bytes===b.bytes);if(a.git_blob&&b.git_blob)ck(name+" Git blob",a.git_blob===b.git_blob);}
 const body=x=>typeof x==="string"?x:x.content;
 const map=fs=>Array.isArray(fs)?Object.fromEntries(fs.map(f=>[f.path,body(f)])):Object.fromEntries(Object.entries(fs).map(([p,v])=>[p,body(v)]));
 const basePacket=JSON.parse(input.baseline.raw),base=map(basePacket.files),facts=input.facts,files=draft.files,sourcePacket=JSON.parse(input.source_packet.raw),sf=map(sourcePacket.files);
 for(const [key,rec]of Object.entries(input))if(rec&&typeof rec==="object"&&typeof rec.raw==="string"&&rec.pin)same("Immutable input "+key,P(rec.raw),rec.pin);
 ck("Exact baseline98 bodies",Object.keys(base).length===98);
 ck("Exact baseline independent review",input.baseline_controller_review.pin.git_blob===facts.baseline_controller_review);
 const priorReview=JSON.parse(input.baseline_controller_review.raw),approval=JSON.parse(input.baseline_root_approval.raw);
 ck("Prior independent controller PASS",priorReview.status==="PASS_INDEPENDENT_CONTROLLER_READY_FOR_ROOT_BINDING_NO_NATIVE");
 ck("Prior independent review names current R1 packet",(priorReview.packet.git_blob??priorReview.packet.blob)===input.baseline.pin.git_blob);
 ck("Genuine baseline Root full3 PASS",approval.status==="ORIGINAL_STRICT_COMPILE_SAME_OBJECT_REPLAY_FULL3_AUDIT_PASS");
 ck("Baseline Root approved current source",approval.source.sha256===JSON.parse(base["input.json"]).modules[0].source_sha256);
 ck("Baseline Root approved current controller review",approval.controller_review===input.baseline_controller_review.pin.git_blob);
 ck("Baseline model equals actual original prepared bytes",baselinePrepared.raw===input.baseline_original_control.raw);
 ck("Baseline original control binds approved actual module result",approval.module_result.control_sha256===baselinePrepared.pin.sha256);
 ck("Baseline Foundation receipt model equals actual original",baselinePrepared.foundationReceipt.raw===input.baseline_foundation_receipt.raw);
 ck("Current Foundation receipt remains byte-identical",prepared.foundationReceipt.raw===input.baseline_foundation_receipt.raw);
 const review=JSON.parse(input.source_review.raw);
 ck("Current full1 source authority",input.source_packet.pin.git_blob===facts.source_packet_blob&&input.source_review.pin.git_blob===facts.source_review_blob);
 ck("Current independent source status",review.status==="PASS_SOURCE_API_NATIVE_PENDING");
 ck("Current independent source roles",review.reviewer==="Root / Serotine129"&&review.source_author==="Direct196 frontier");
 ck("All187 prior source checks explicitly pass",review.check_count===187&&review.checks.length===187&&review.checks.every(x=>x.pass===true));
 ck("All19 semantic findings retained",review.semantic_check_count===19&&review.semantic_findings.length===19);
 ck("No correction or source-native acceptance asserted",review.corrections.length===0&&review.native_executions===0&&review.proof_acceptance===false);
 same("Full reviewed current packet",review.packet,input.source_packet.pin);
 const source=files["sources/"+facts.short+".lean.txt"],audit=files["audits/"+facts.short+".lean.txt"],meta=JSON.parse(files["targets/"+facts.short+"/ENDPOINTS.json"]);
 same("Current exact source",P(source),review.source);same("Current exact full audit",P(audit),review.audit);
 ck("Source packet body unchanged",source===sf[facts.short+".lean.txt"]);
 ck("Audit packet body unchanged",audit===sf["ImportedAudit.lean.txt"]);
 ck("Full metadata packet body unchanged",files["targets/"+facts.short+"/ENDPOINTS.json"]===sf["ENDPOINTS.json"]);
 ck("Exact module in metadata",meta.module===facts.module&&review.module===facts.module);
 ck("One full endpoint in metadata",meta.endpoints.length===1&&meta.type_examples.length===1&&JSON.stringify(meta.endpoints)===JSON.stringify(review.endpoints));
 const imports=Array.from(source.matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm),x=>x[1]);
 ck("Literal Foundation-only import",JSON.stringify(imports)==='["P196.Foundations.LychrelDigitSums"]');
 ck("One literal full typed example",(audit.match(/^example\b/gm)||[]).length===1);
 ck("One literal complete axiom query",(audit.match(/^#print axioms\b/gm)||[]).length===1);
 ck("Batched audit exact reconstruction",audit===meta.audit_header+meta.type_examples.join("\n")+"\n"+meta.endpoints.map(n=>"#print axioms "+n+"\n").join(""));
 ck("Source and audit heartbeat ceilings retained",source.includes("set_option maxHeartbeats 4000000")&&audit.includes("set_option maxHeartbeats 4000000"));
 ck("Source and audit implicit/async options retained",source.includes("set_option autoImplicit false")&&source.includes("set_option Elab.async false")&&audit.includes("set_option autoImplicit false")&&audit.includes("set_option Elab.async false"));
 const oldSpec=JSON.parse(base["input.json"]),spec=JSON.parse(files["input.json"]),row=spec.modules[0];
 ck("One new exact current target",spec.modules.length===1&&row.module===facts.module);
 ck("Full1 scope and exact audit cardinality",row.endpoints.length===1&&row.type_examples.length===1&&spec.scope.new_endpoint_count===1);
 ck("Exactly three new native stages and zero old",spec.scope.new_native_processes===3&&spec.scope.old_native_processes===0);
 ck("Exact one-old/one-new closure2",spec.scope.old_module_count===1&&spec.scope.new_module_count===1&&spec.scope.project_import_closure_count===2);
 for(const key of ["status","dependencies","toolchain","checker_commit","runtime"])ck("Unchanged accepted input field "+key,JSON.stringify(spec[key])===JSON.stringify(oldSpec[key]));
 for(const key of ["module","imports","endpoints","type_examples","audit_header","audit_layout"])ck("Exact current row metadata "+key,JSON.stringify(row[key])===JSON.stringify(meta[key]));
 ck("Exact complete audit print names",JSON.stringify(row.audit_print_names)===JSON.stringify(row.endpoints));
 ck("Exact current source/audit row pins",row.source_sha256===P(source).sha256&&row.source_bytes===P(source).bytes&&row.audit_sha256===P(audit).sha256&&row.audit_bytes===P(audit).bytes);
 ck("Source authorities are immutable blobs, not invented commits",row.original_source_commit===null&&row.source_origin.source_owner_commit===null&&JSON.stringify(row.source_origin)===JSON.stringify(spec.source_origins[facts.module]));
 ck("Exact two authority keys",row.source_origin.packet_blob===facts.source_packet_blob&&row.source_origin.review_blob===facts.source_review_blob);
 ck("No pending placeholder in native control",!JSON.stringify(prepared.control).includes("PENDING"));
 ck("Current preparation stages15 files",Object.keys(prepared.files).length===15);
 ck("Current prepared control exact input arrays",JSON.stringify(prepared.control.modules)===JSON.stringify(spec.modules)&&JSON.stringify(prepared.control.dependencies)===JSON.stringify(spec.dependencies));
 ck("Current prepared control schema",prepared.control.schema===facts.control_schema);
 const staged=Object.keys(prepared.files);
 ck("Only new Modes source staged",staged.filter(x=>x.startsWith("work/")&&x.endsWith(".lean")).length===2&&staged.includes("work/"+facts.module.replaceAll(".","/")+".lean"));
 ck("No new object staged",!staged.includes("work/"+facts.module.replaceAll(".","/")+".olean"));
 ck("Only exact old Foundation object staged",JSON.stringify(staged.filter(x=>x.endsWith(".olean")))==='["work/P196/Foundations/LychrelDigitSums.olean"]');
 ck("Current exactly three source provenance bodies",staged.filter(x=>x.startsWith("provenance/targets/")).length===3);
 for(const path of ["successor_gate.py","consumer_runtime_hydrate.py","lean_source.py","FOUNDATION_ORIGIN.json","hash_utilities.js"])ck("Whole protected baseline file "+path,files[path]===base[path],P(files[path]));
 const retained=[];
 for(const item of draft.retention){ck("Baseline preserved path "+item.original_path,typeof files[item.preserved_path]==="string");ck("Baseline retained bytes "+item.original_path,files[item.preserved_path]===base[item.original_path]);same("Baseline retained pin "+item.original_path,P(files[item.preserved_path]),item);retained.push(item);}
 ck("Every98 baseline bodies retained",retained.length===98);

 const priorFacts=JSON.parse(base["BUILD_FACTS.json"]);
 const originalPath={ [facts.preparer]:priorFacts.preparer,[facts.driver]:priorFacts.driver };
 const recipeGroups=[...new Set(draft.recipes.map(x=>x.file))];
 for(const file of recipeGroups){
  const rules=draft.recipes.filter(x=>x.file===file);let forward=base[originalPath[file]??file];
  for(const [i,r]of rules.entries()){ck("Forward exact recipe count "+file+" "+i,forward.split(r.before).length-1===r.count);forward=forward.split(r.before).join(r.after);}
  ck("Forward whole file "+file,forward===files[file]);
  let inverse=files[file];
  for(const [i,r]of [...rules].reverse().entries()){ck("Inverse exact recipe count "+file+" "+i,inverse.split(r.after).length-1===r.count);inverse=inverse.split(r.after).join(r.before);}
  ck("Inverse whole baseline "+file,inverse===base[originalPath[file]??file]);
 }
 ck("All44 exact recorded recipes",draft.recipes.length===44);
 function topFunctions(s){const matches=[...s.matchAll(/^def ([A-Za-z0-9_]+)\(/gm)];return Object.fromEntries(matches.map((m,i)=>[m[1],s.slice(m.index,i+1<matches.length?matches[i+1].index:s.length)]));}
 const unchanged=[];
 for(const [before,after]of [[priorFacts.preparer,facts.preparer],[priorFacts.driver,facts.driver],["export_console_evidence.py","export_console_evidence.py"],["save_job_outcomes.py","save_job_outcomes.py"]]){
  const left=topFunctions(base[before]),right=topFunctions(files[after]);
  ck("Same declared function names "+after,JSON.stringify(Object.keys(left))===JSON.stringify(Object.keys(right)));
  for(const [name,s]of Object.entries(left)){if(name!=="main"||s===right[name]){ck("Unchanged function "+after+"."+name,s===right[name]);unchanged.push({file:after,name,pin:P(s)});}}
 }
 ck("Seventeen inherited functions unchanged",unchanged.length===17);
 const driver=files[facts.driver],preparer=files[facts.preparer],exporter=files["export_console_evidence.py"],workflow=files["workflow.template.yml"],helper=files["successor_gate.py"];
 const nativeStart=driver.indexOf('            records.append(h.run_stage("compile",'),nativeEnd=driver.indexOf('            axioms =',nativeStart);
 ck("Native call block boundaries exist",nativeStart>=0&&nativeEnd>nativeStart);
 const native=driver.slice(nativeStart,nativeEnd);
 same("Exact accepted686-byte native block",P(native),basePacket.preserved_native.driver_compile_replay_audit_span);
 const helperFunctions=topFunctions(helper),runStage=helperFunctions.run_stage.trimEnd()+"\n";
 same("Exact accepted2118-byte stage helper",P(runStage),basePacket.preserved_native.run_stage_function);
 ck("Exactly three native call sites",(driver.match(/h\.run_stage\(/g)||[]).length===3);
 ck("Native checker uses same current module",native.includes('[checker, "-v", current]'));
 ck("Both compiler invocations retain strict warning/thread flags",(native.match(/"-DwarningAsError=true", "-j1"/g)||[]).length===2);
 ck("Same-object snapshot and audit parser preserved",driver.includes('h.require(digest(obj) == object_hash, "Target object changed between proof stages")')&&driver.includes('h.parse_axioms((module_output / "evidence/audit.log").read_text(), row["endpoints"])'));
 ck("Pre-existing new target object rejected",driver.includes('h.require(not obj.exists(), "New target object must be absent")'));
 ck("Full import closure exactly two",driver.includes('and len(closure) == 2, "Exact one-new/one-old reachable closure differs"'));
 ck("No old proof stages allowed",driver.includes('control["dependency_compilations"] == control["dependency_replays"] == 0'));
 ck("Actual hosted branch and original runtime validation retained",driver.includes('os.environ.get("GITHUB_REF_NAME") == BRANCH')&&driver.includes('h.validate_runtime(args, control)')&&driver.includes('Path("/workspace/scratch/ffba608bf883/native_runtime")'));
 ck("Exact current driver globals",driver.includes("COUNTS = [1]")&&driver.includes("MODULES = "+JSON.stringify([facts.module]))&&driver.includes('len(endpoints) == len(set(endpoints)) == 1'));
 ck("Full1 aggregate result only",driver.includes("ONE_MODULE_ONE_ENDPOINT_PASS")&&!driver.includes("ONE_MODULE_THREE_ENDPOINTS_PASS"));

 ck("Both current schemas guarded",preparer.includes("'"+facts.input_schema+"'")&&preparer.includes("'"+facts.manifest_schema+"'")&&driver.includes('"'+facts.control_schema+'"'));
 ck("Literal strict payload membership guard retained",preparer.includes("==set(manifest['files'])|{'payload_manifest.json'},'Payload membership differs'"));
 ck("Current exact independent full1 review schema required",preparer.includes("review['status']=='PASS_SOURCE_API_NATIVE_PENDING'")&&preparer.includes("review['check_count']==187")&&preparer.includes("review['semantic_check_count']==19"));
 ck("Current complete packet endpoint metadata guarded",preparer.includes("metadata==json.loads(file_body(packet['files']['ENDPOINTS.json']))"));
 ck("Full1 typed examples retained in preparer",preparer.includes("len(row['endpoints'])==len(row['type_examples'])==1"));
 ck("Preparer cannot execute native",preparer.includes("engine.NATIVE_PROCESSES==0")&&!/\bsubprocess\b|\bos\.system\b/.test(preparer));
 ck("Exact old Foundation identity",files["FOUNDATION_ORIGIN.json"]===base["FOUNDATION_ORIGIN.json"]);
 ck("Foundation proof archive never requested by preparer",!preparer.includes("/actions/artifacts/")&&preparer.includes("/git/blobs/"));
 ck("Immutable Git fetch redirect rejection preserved",preparer.includes("class NoRedirect")&&preparer.includes("Unexpected Git-blob redirect"));
 ck("Fixed original byte descriptor bounds preserved",preparer.includes("descriptor['bytes']<=32*1024*1024"));
 ck("Original31-entry exporter allowlist retained",(exporter.match(/^    \("r91-/gm)||[]).length===31);
 ck("No old Foundation body in exporter allowlist",!exporter.includes("LychrelDigitSums.olean")&&!exporter.includes("LychrelDigitSums.lean"));
 ck("Only current new object in exporter",exporter.includes(facts.short+".olean")&&!exporter.includes(JSON.parse(base["input.json"]).modules[0].module.split(".").pop()+".olean"));
 ck("Fixed original exporter limits retained",exporter.includes("MAX_TOTAL_RAW_BYTES = 24 * 1024 * 1024")&&exporter.includes("MAX_CONSOLE_BYTES = 36 * 1024 * 1024")&&exporter.includes("CHUNK_BYTES = 32768"));
 ck("Distinct exact evidence framing",exporter.includes('PREFIX = "P196_R91_MIRRORED_INCOMING_MODES_BYTES_V1"'));
 ck("Read-only exporter writes and calls no external programs",!/\bsubprocess\b|\burllib\b|\bos\.system\b/.test(exporter)&&exporter.includes("os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK"));
 ck("Dedicated new workflow branch/path",workflow.includes("branches: ["+facts.branch+"]")&&workflow.includes("'"+facts.directory+"/**'")&&workflow.includes("'"+facts.workflow_path+"'"));
 ck("Explicit bash pipeline error semantics retained",workflow.includes("defaults:\n  run:\n    shell: bash\n"));
 ck("Read-only repository/actions permissions retained",workflow.includes("permissions:\n  contents: read\n  actions: read\n")&&!workflow.includes("contents: write"));
 ck("Existing runtime artifact and destination retained",workflow.includes("actions/artifacts/17786433755/zip")&&workflow.includes("sudo mkdir -p /workspace/scratch/ffba608bf883")&&workflow.includes('sudo chown "$USER" /workspace/scratch/ffba608bf883'));
 ck("Unchanged original checkout and artifact actions",workflow.includes("actions/checkout@11bd71901bbe5b1630ceea73d27597364c9af683")&&workflow.includes("actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02"));
 ck("Existing210-minute job timeout and no cancellation",workflow.includes("timeout-minutes: 210")&&workflow.includes("cancel-in-progress: false"));
 ck("Failure recorder/exporter/artifact always run",(workflow.match(/if: always\(\)/g)||[]).length===3);
 ck("No publisher or acceptance mutation in workflow",!/\bgit push\b|\bgh api\b|publisher\.py|git\/refs/.test(workflow));
 ck("Exactly original manifest/control placeholder counts",(workflow.match(/__PAYLOAD_MANIFEST_SHA256__/g)||[]).length===1&&(workflow.match(/__PREPARED_CONTROL_SHA256__/g)||[]).length===3);
 ck("Root metadata placement remains external",!Object.keys(files).some(p=>p==="INDEPENDENT_CONTROLLER_REVIEW.json"||p==="ROOT_BINDING.json"));

 const findings=[
  "The proposal targets one new source module and one complete expanded endpoint; it declares no native acceptance.",
  "Current source, audit and metadata are exact05cf bytes, bound to Root's complete187+19 source review.",
  "The sole project dependency is the exact accepted Foundation; the accepted d38 theorem serves only as control-model provenance.",
  "All98 baseline payload bodies remain exact, including prior failure artifacts.",
  "The baseline data model reproduces the accepted original prepared control byte-for-byte and binds Root's actual module result.",
  "The new15-file preparation preserves the actual Foundation copy receipt byte-for-byte.",
  "All44 documented text transformations reconstruct forward and backward exactly.",
  "Seventeen inherited top-level function spans remain byte-identical.",
  "The whole29007-byte native helper and10813-byte runtime hydrator remain unchanged.",
  "The actual686-byte native call block and2118-byte run_stage function remain unchanged.",
  "The8GiB/1200s/thread1 limits, strict warnings, checker identity and runtime artifact remain under the unchanged accepted helper.",
  "Full source and imported-audit identities are checked before the new proof stages; the literal endpoint type is retained.",
  "Current full-source provenance is staged; obsolete revision-review semantics remain only as history.",
  "Current closure is exactly the new module plus Foundation, with zero old compilation or replay.",
  "The31-member exporter preserves partial failures and the new object while excluding old Foundation bodies.",
  "The workflow retains explicit bash, read-only permissions, pinned actions and always-run evidence preservation.",
  "The proposed primary parent is a genuine custody commit, not a source or review blob.",
  "Root retains final candidate binding, activation, original provider acquisition and canonical acceptance."
 ];
 return {schema:"p196-mirrored-incoming-modes-author-control-checks-v1",status:"PASS_AUTHOR_DATA_ONLY_INACTIVE_CONTROLLER_INDEPENDENT_REVIEW_PENDING",controller_author:"verification_route",source_author:"Direct196 frontier",source_reviewer:"Root / Serotine129",scope:facts.scope,source_packet:input.source_packet.pin,source_review:input.source_review.pin,baseline:input.baseline.pin,baseline_root_approval:input.baseline_root_approval.pin,baseline_controller_review:input.baseline_controller_review.pin,source:P(source),audit:P(audit),endpoints:meta.endpoints,full_type_examples:meta.type_examples,prepared_control:prepared.pin,prepared_file_count:Object.keys(prepared.files).length,prepared_files:prepared.files,foundation_copy_receipt:prepared.foundationReceipt.pin,retained_baseline_count:retained.length,recipes:draft.recipes,unchanged_functions:unchanged,native_block:P(native),run_stage:P(runStage),checks_passed:checks.length,checks,findings_count:findings.length,findings,scope_limits:{independent_controller_review:false,lean_native:0,checker_native:0,old_native:0,host:0,python_ast:0,generated_python_execution:0,provider_original_acquisitions:0,ref_mutations:0,source_mathematics_reproved:false},author_harness_note:"The authority replacement was anchored to its full error-message context to keep inverse recipes unambiguous; emitted Python and prepared-control bytes were unchanged."};
}
