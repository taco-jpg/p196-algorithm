// Pure JavaScript source/API review. Entry: reviewEightSixIncoming(JSON.parse(inputsText)).
// No host, native compiler, provider acquisition or repository-ref action.

function utf8(s){const a=[];for(const c of s){const n=c.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>6),128|(n&63));else if(n<65536)a.push(224|(n>>12),128|((n>>6)&63),128|(n&63));else a.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return a;}
function b64decode(s){const tab="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",a=[];let n=0,b=0;for(const c of s){const v=tab.indexOf(c);if(v<0)continue;n=(n<<6)|v;b+=6;if(b>=8){b-=8;a.push((n>>b)&255);}}return a;}
function padded(a){const z=a.slice(),n=z.length;z.push(128);while(z.length%64!==56)z.push(0);const h=Math.floor(n/536870912),l=(n*8)>>>0;for(let i=3;i>=0;i--)z.push((h>>>(i*8))&255);for(let i=3;i>=0;i--)z.push((l>>>(i*8))&255);return z;}
const hex32=n=>(n>>>0).toString(16).padStart(8,"0"),rotr=(n,k)=>(n>>>k)|(n<<(32-k));
function sha256(a){const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];let H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];const z=padded(a);for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+4*i]<<24)|(z[o+4*i+1]<<16)|(z[o+4*i+2]<<8)|z[o+4*i+3];for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(rotr(x,7)^rotr(x,18)^(x>>>3))+w[i-7]+(rotr(y,17)^rotr(y,19)^(y>>>10)))|0;}let [a,b,c,d,e,f,g,h]=H;for(let i=0;i<64;i++){const t1=(h+(rotr(e,6)^rotr(e,11)^rotr(e,25))+((e&f)^(~e&g))+K[i]+w[i])|0,t2=((rotr(a,2)^rotr(a,13)^rotr(a,22))+((a&b)^(a&c)^(b&c)))|0;h=g;g=f;f=e;e=(d+t1)|0;d=c;c=b;b=a;a=(t1+t2)|0;}H=H.map((v,i)=>(v+[a,b,c,d,e,f,g,h][i])|0);}return H.map(hex32).join("");}
function sha1(a){let H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];const z=padded(a),rol=(x,n)=>(x<<n)|(x>>>(32-n));for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+i*4]<<24)|(z[o+i*4+1]<<16)|(z[o+i*4+2]<<8)|z[o+i*4+3];for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[a,b,c,d,e]=H;for(let i=0;i<80;i++){const f=i<20?((b&c)|(~b&d)):i<40?(b^c^d):i<60?((b&c)|(b&d)|(c&d)):(b^c^d),k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6,t=(rol(a,5)+f+e+k+w[i])|0;e=d;d=c;c=rol(b,30);b=a;a=t;}H=H.map((x,i)=>(x+[a,b,c,d,e][i])|0);}return H.map(hex32).join("");}
function gitBlob(a){return sha1([...utf8("blob "+a.length+"\0"),...a]);}



function verifyMirroredSeventeenController(input,draft,prepared) {
 const checks=[],findings=[],P=s=>{const b=utf8(s);return{bytes:b.length,sha256:sha256(b),git_blob:gitBlob(b)}};
 const require=(name,ok,evidence)=>{checks.push({name,pass:ok===true,...(evidence===undefined?{}:{evidence})});if(ok!==true)throw Error(name);};
 const stable=v=>Array.isArray(v)?"["+v.map(stable).join(",")+"]":v&&typeof v==="object"?"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+stable(v[k])).join(",")+"}":JSON.stringify(v);
 const eq=(a,b)=>stable(a)===stable(b),body=v=>typeof v==="string"?v:v.content;
 const map=fs=>Array.isArray(fs)?Object.fromEntries(fs.map(f=>[f.path,body(f)])):Object.fromEntries(Object.entries(fs).map(([p,v])=>[p,body(v)]));
 const facts=input.facts,basePacket=JSON.parse(input.baseline.raw),base=map(basePacket.files),prior=JSON.parse(base["BUILD_FACTS.json"]);
 const files=draft.files,row=draft.spec.modules[0],metadata=draft.metadata;
 const packet=JSON.parse(input.source_packet.raw),review=JSON.parse(input.source_review.raw),source=files["sources/"+facts.short+".lean.txt"],audit=files["audits/"+facts.short+".lean.txt"];
 require("exact baseline immutable JSON",eq(P(input.baseline.raw),input.baseline.pin)&&input.baseline.pin.git_blob===facts.baseline_controller_blob);
 require("exact current source packet",eq(P(input.source_packet.raw),input.source_packet.pin)&&input.source_packet.pin.git_blob===facts.source_packet_blob);
 require("exact actual independent source review",eq(P(input.source_review.raw),input.source_review.pin)&&input.source_review.pin.git_blob===facts.source_review_blob);
 const baselineReview=JSON.parse(input.baseline_controller_review.raw);
 require("actual Modes independent controller review",eq(baselineReview.packet,input.baseline.pin)&&baselineReview.status==="PASS_INDEPENDENT_CONTROLLER_READY_FOR_ROOT_BINDING_NO_NATIVE"&&baselineReview.checks_passed===1173&&baselineReview.findings_count===22);
 require("all baseline independent checks passed",baselineReview.checks.every(c=>c.pass===true||c.passed===true||c.ok===true||typeof c==="string"));
 require("no baseline source acceptance inferred",baselineReview.native_executions===0&&baselineReview.ref_mutations===0);
 require("new target differs from failed Modes target",facts.module!==prior.module&&facts.branch!==prior.branch&&facts.directory!==prior.directory);
 require("scope unchanged one full1 three native Foundation-only",eq(facts.scope,{new_module_count:1,new_endpoint_count:1,new_native_processes:3,old_module_count:1,old_native_processes:0,project_import_closure_count:2}));
 require("one current module exact",draft.spec.modules.length===1&&row.module===facts.module&&row.endpoints.length===1&&row.type_examples.length===1);
 require("new source exact packet body",source===body(packet.files[facts.short+".lean.txt"])&&eq(P(source),packet.source)&&eq(P(source),review.source));
 require("full1 audit exact packet body",audit===body(packet.files["ImportedAudit.lean.txt"])&&eq(P(audit),packet.audit)&&eq(P(audit),review.audit));
 require("actual Support source reviewer and Root author",review.reviewer==="/root/support_witness_lean"&&review.source_author==="/root");
 require("actual source review current status",review.status==="PASS_INDEPENDENT_SOURCE_API_REVIEW_CURRENT_R1_NATIVE_PENDING"&&review.source_correction_requested===false);
 require("all 210 source/API checks",review.check_count===210&&review.checks.length===210&&review.all_checks_pass===true&&review.checks.every(c=>c.pass===true));
 require("all 17 source mathematical findings",review.mathematical_finding_count===17&&review.findings.length===17);
 require("source review no native or provider/ref work",["lean_invocations","checker_invocations","old_native_invocations","new_native_invocations","provider_original_acquisitions","ref_mutations"].every(k=>review.execution[k]===0));
 require("all 33 public arguments retained",review.public_arguments.length===33&&source.includes(review.full_endpoint_type));
 require("all reviewed public profile and Q-row fields retained",audit===review.full_audit&&row.type_examples[0]===review.full_expanded_example);
 require("complete literal audit renderer",row.audit_header+row.type_examples.join("\n")+"\n"+row.audit_print_names.map(n=>"#print axioms "+n+"\n").join("")===audit);
 require("no endpoint metadata inferred from header-only query",eq(row.endpoints,review.endpoints)&&row.audit_layout==="batched"&&row.type_examples[0].includes("example\n")&&row.type_examples[0].includes(":= by\n"));
 require("derived metadata exact pins and origin",eq(metadata.source,P(source))&&eq(metadata.audit,P(audit))&&metadata.metadata_origin.source_packet.git_blob===facts.source_packet_blob&&metadata.metadata_origin.independent_source_review.git_blob===facts.source_review_blob);
 require("metadata serializes unchanged into target",files["targets/"+facts.short+"/ENDPOINTS.json"]===JSON.stringify(metadata,null,2)+"\n");
 function stripLean(s){let out="",i=0,depth=0;while(i<s.length){if(depth){if(s.slice(i,i+2)==="/-"){depth++;i+=2}else if(s.slice(i,i+2)==="-/"){depth--;i+=2}else{if(s[i]==="\n")out+="\n";i++}}else if(s.slice(i,i+2)==="/-"){depth=1;i+=2}else if(s.slice(i,i+2)==="--"){const j=s.indexOf("\n",i);i=j<0?s.length:j}else if(s[i]==='"'){out+='""';i++;while(i<s.length){if(s[i]==="\\"){i+=2;continue}if(s[i++]==='"')break}}else out+=s[i++];}return out;}
 const src=stripLean(source),aud=stripLean(audit);
 const imports=s=>[...s.matchAll(/^[ \t]*(?:public[ \t]+)?import[ \t]+([^\n]+)/gm)].flatMap(m=>m[1].trim().split(/\s+/));
 require("literal sole source import Foundation",eq(imports(src),["P196.Foundations.LychrelDigitSums"])&&eq(row.imports,imports(src)));
 require("literal sole audit import new module",eq(imports(aud),[facts.module]));
 require("no proof placeholder or arbitrary axiom",!/\b(?:sorry|admit|native_decide)\b|^\s*(?:(?:private|protected)\s+)?axiom\s/m.test(src));
 require("no source execution hooks",!/\b(?:run_cmd|run_elab|run_meta|addDecl|addAndCompile|implemented_by|unsafe|modifyEnv|setEnv|initialize|builtin_initialize|elab_rules)\b|#eval|@\[\s*extern/.test(src));
 require("exact strict source options",["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"].every(s=>source.includes(s)&&audit.includes(s)));
 require("preventive tactic repair remains exact history",body(packet.files["SOURCE_REPAIR.json"]).includes("PRE_NATIVE_API_CORRECTION")&&!src.includes("by_contra "));
 const originalSpec=JSON.parse(base["input.json"]),origin=JSON.parse(base["FOUNDATION_ORIGIN.json"]);
 for(const key of ["dependencies","toolchain","checker_commit","runtime","status"])require("unchanged original input "+key,eq(draft.spec[key],originalSpec[key]));
 require("only Foundation current dependency",eq(Object.keys(draft.spec.dependencies),["P196.Foundations.LychrelDigitSums"]));
 require("exact Foundation accepted identity",eq(origin.accepted_identity,draft.spec.dependencies["P196.Foundations.LychrelDigitSums"]));
 require("original accepted Foundation carrier and material",origin.carrier==="17b2cf7b36f12dc5536cda75ca7510ac842755c3"&&[".lean",".olean",".trace"].every(ext=>origin.material[ext].commit===origin.carrier&&origin.material[ext].path.endsWith("P196/Foundations/LychrelDigitSums"+ext)));
 const fail=JSON.parse(input.baseline_failure_report.raw);
 require("actual failed control-model custody only",fail.status==="ORIGINAL_COMPILE_FAILED_NO_ACCEPTANCE"&&fail.source_candidate==="9d12472a5fce2c13ee4e9744da6363704b0b522b"&&fail.run===51934994232&&fail.job===160572408510);
 require("original compile diagnostic unchanged",fail.compile.exit_code===1&&fail.compile.status==="FAIL"&&P(input.baseline_compile_log.raw).sha256===fail.compile.log_sha256);
 require("original failure source never scheduled",fail.module!==facts.module&&fail.compile.source_sha256!==P(source).sha256);
 require("exact original 32-file custody commit",input.failure_locator.commit==="9f8b3aca7d6df4d891a21aeb94f729a81fb58117"&&input.failure_locator.files.length===32&&input.failure_locator.files.every(x=>x.status==="added"));
 require("original failure log acquisition remains closed",input.failure_locator.original_log_acquisitions===1&&input.failure_locator.original_archive_acquisitions===0&&input.failure_locator.author_provider_acquisitions===0);
 const baselineModel=new Function(input.hash_code+"\n"+base["reproduce_preparation.js"]+";return reproduceModesFoundationPreparation;")()(base,originalSpec,prior.driver,prior.control_schema);
 require("baseline exact actual prepared control",baselineModel.raw===input.baseline_actual_control.raw&&eq(P(input.baseline_actual_control.raw),input.baseline_actual_control.pin));
 require("baseline exact actual Foundation copy receipt",baselineModel.foundationReceipt.raw===input.baseline_actual_copy.raw);
 require("current Foundation copy receipt unchanged",prepared.foundationReceipt.raw===input.baseline_actual_copy.raw);
 require("all 126 baseline payload bodies retained",draft.retention.length===126);
 for(const item of draft.retention)require("baseline body retained "+item.original_path,files[item.preserved_path]===base[item.original_path]&&eq(P(files[item.preserved_path]),{bytes:item.bytes,sha256:item.sha256,git_blob:item.git_blob}));
 const rename={[facts.driver]:prior.driver,[facts.preparer]:prior.preparer};
 for(const file of [...new Set(draft.recipes.map(r=>r.file))]){
  const priorPath=rename[file]||file;let current=base[priorPath];
  for(const r of draft.recipes.filter(r=>r.file===file)){require("recipe cardinality "+file+" "+r.label,current.split(r.before).length-1===r.count);current=current.split(r.before).join(r.after);}
  require("complete forward reconstruction "+file,current===files[file]);
  for(const r of draft.recipes.filter(r=>r.file===file).slice().reverse()){require("recipe inverse cardinality "+file+" "+r.label,current.split(r.after).length-1===r.count);current=current.split(r.after).join(r.before);}
  require("complete inverse reconstruction "+file,current===base[priorPath]);
 }
 const protectedFiles=["successor_gate.py","consumer_runtime_hydrate.py","lean_source.py","FOUNDATION_ORIGIN.json"];
 for(const file of protectedFiles)require("whole protected accepted body "+file,files[file]===base[file]);
 function functions(s){const positions=[...s.matchAll(/^def ([A-Za-z_]\w*)\(/gm)],out={};for(let i=0;i<positions.length;i++){const end=i+1<positions.length?positions[i+1].index:s.indexOf("\nif __name__",positions[i].index);out[positions[i][1]]=s.slice(positions[i].index,end<0?s.length:end).trimEnd()+"\n"}return out;}
 const preserved=[];
 for(const [cur,old] of [[facts.preparer,prior.preparer],[facts.driver,prior.driver],["export_console_evidence.py","export_console_evidence.py"],["save_job_outcomes.py","save_job_outcomes.py"]]){
  const a=functions(files[cur]),b=functions(base[old]);
  for(const [name,raw] of Object.entries(b))if(name!=="main"){require("unchanged function "+cur+" "+name,a[name]===raw);preserved.push({file:cur,name,pin:P(raw)});}
 }
 const engineFunctions=functions(files["successor_gate.py"]);
 require("accepted run_stage exact 2118-byte function",P(engineFunctions.run_stage).bytes===2118&&P(engineFunctions.run_stage).sha256==="a2473362d6099c0639a54fb064897496d54adc9ef6213648df9156270751dcb2");
 const gate=files[facts.driver],prep=files[facts.preparer],nativeStart=gate.indexOf("            for stage, command in ("),nativeEnd=gate.indexOf("            audit_stdout =",nativeStart);
 const fallbackStart=gate.indexOf('            h.run_stage("compile"');
 const nativeMarker=baselineReview.native_stage_block;
 const baseDriver=base[prior.driver];
 require("all native helper bytes unchanged",P(files["successor_gate.py"]).sha256==="a886eb2ec4935460c3bef58971f466972548f29e098674d35d2570b0a880b7c6");
 require("fixed native limits and logical axiom policy",files["successor_gate.py"].includes("MEMORY = 8 * 1024**3")&&files["successor_gate.py"].includes("SECONDS = 1200")&&files["successor_gate.py"].includes("ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}"));
 for(const guard of ['"All frozen sources and imports are required"','"Packet member set mismatch"','"Old dependencies must not execute"','"Only the exact accepted Foundation may be staged"','"Exactly three new native proof stages required"'])require("preserved current driver guard "+guard,gate.includes(guard)&&baseDriver.includes(guard));
 require("strict prepared member and self-pin guards",gate.includes('set(control["files"]) | {"control.json"}')&&gate.includes('control["files"]["'+facts.driver+'"]["sha256"]'));
 require("strict payload membership guard unchanged",prep.includes("==set(manifest['files'])|{'payload_manifest.json'}"));
 require("read-only bounded pinned Git fetch unchanged",functions(prep).fetch===functions(base[prior.preparer]).fetch&&functions(prep).fetch.includes("32*1024*1024"));
 require("actual source-review schema enforced by preparer",prep.includes("review['check_count']==210")&&prep.includes("review['mathematical_finding_count']==17")&&prep.includes("review['source_correction_requested'] is False"));
 require("derived audit binds complete review body",prep.includes("review['full_audit']==audit.decode()")&&prep.includes("metadata['type_examples']==[review['full_expanded_example']]"));
 require("current control has no pending authority",!JSON.stringify(prepared.control).includes("PENDING")&&prepared.control.status==="READY_WITH_EXACT_ACCEPTED_FOUNDATION");
 require("current control schema and exact source-origin map",prepared.control.schema===facts.control_schema&&eq(prepared.control.modules,draft.spec.modules)&&eq(prepared.control.source_origins,draft.spec.source_origins));
 require("prepared whole file inventory exactly 15",Object.keys(prepared.files).length===15&&eq(prepared.control.files,prepared.files));
 require("only one prepared source and one old source",Object.keys(prepared.files).filter(p=>p.startsWith("work/")&&p.endsWith(".lean")).length===2);
 require("only old Foundation object before native",eq(Object.keys(prepared.files).filter(p=>p.endsWith(".olean")),["work/P196/Foundations/LychrelDigitSums.olean"]));
 require("current object absent before compile",!Object.keys(prepared.files).some(p=>p.endsWith(facts.short+".olean")));
 require("all old binaries staged only from exact pins",[".lean",".olean",".trace"].every(ext=>eq(prepared.files["work/P196/Foundations/LychrelDigitSums"+ext],{bytes:origin.material[ext].bytes,sha256:origin.material[ext].sha256})));
 const workflow=files["workflow.template.yml"];
 for(const item of ["contents: read","actions: read","shell: bash","timeout-minutes: 210","cancel-in-progress: false","persist-credentials: false","actions/checkout@11bd71901bbe5b1630ceea73d27597364c9af683","actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02","actions/artifacts/17786433755/zip","sudo mkdir -p /workspace/scratch/ffba608bf883",'sudo chown "$USER" /workspace/scratch/ffba608bf883'])require("unchanged workflow safeguard "+item,workflow.includes(item));
 require("separate exact owned branch and payload",workflow.includes("branches: ["+facts.branch+"]")&&workflow.includes(facts.directory+"/**")&&workflow.includes(facts.workflow_path));
 require("native workflow unchanged always failure custody",workflow.match(/if: always\(\)/g).length===3&&workflow.includes(facts.preparer)&&workflow.includes(facts.driver));
 const exporter=files["export_console_evidence.py"],allowlist=[...exporter.matchAll(/^\s*\("([^"]+)", (\d+)\),$/gm)].map(m=>({path:m[1],limit:Number(m[2])}));
 require("bounded exact literal original allowlist",allowlist.length===33&&allowlist.every(x=>x.path.startsWith(facts.temp_prefix)));
 require("new source/object evidence only",allowlist.filter(x=>x.path.endsWith(".olean")).length===1&&allowlist.some(x=>x.path.endsWith(facts.short+".olean"))&&!allowlist.some(x=>/LychrelDigitSums\.(?:lean|olean|trace)$/.test(x.path)));
 require("original exporter byte caps unchanged",["CHUNK_BYTES = 32768","MAX_TOTAL_RAW_BYTES = 24 * 1024 * 1024","MAX_CONSOLE_BYTES = 36 * 1024 * 1024","FOOTER_RESERVE_BYTES = 32768"].every(x=>exporter.includes(x)));
 require("no data-only execution claim exceeds actual work",Object.values(draft.derivation.execution).every(x=>x===0));
 findings.push(
  "The current source is a new Root-authored 33-argument Foundation-only theorem with an actual Support 210+17 independent full1 review; it has no native acceptance.",
  "Derived ENDPOINTS metadata comes from the exact literal imported audit and the review's full expanded example, with both raw authorities enforced before staging.",
  "All 126 previous controller payload bodies remain byte-identical at current or historical paths; current recipes reconstruct and reverse every executable change.",
  "The separate Modes failure is preserved through its real 32-file custody commit and exact diagnostics; the failed Modes theorem is neither imported nor scheduled.",
  "Actual original Modes preparation and Foundation copy bytes match the deterministic model; the current original Foundation source/object/trace descriptors are identical.",
  "Only the exact Foundation is old; one new source yields one complete audit and exactly three new native stages.",
  "The accepted native helper, runtime hydrator, source policy, time/memory/thread limits and axiom parser are byte-identical.",
  "Original partial failures, strict member sets, source/object snapshots and accepted-prefix stopping behavior remain intact.",
  "No old binary was fetched or rebuilt during authoring. New prepared object entries are exact original descriptors for later copy-only staging.",
  "Root alone publishes the candidate, performs fresh guards, activates the workflow and acquires original native receipts."
 );
 return{schema:"p196-mirrored-seventeen-controller-author-checks-v1",status:"PASS_STATIC_TEXT_HASH_AND_DATA_ONLY_PREPARATION_NO_NATIVE",author:"/root/verification_route",source_author:"/root",source_independent_reviewer:"/root/support_witness_lean",scope:facts.scope,
 source_packet:input.source_packet.pin,source_review:input.source_review.pin,source:P(source),audit:P(audit),metadata:P(files["targets/"+facts.short+"/ENDPOINTS.json"]),
 baseline:input.baseline.pin,baseline_controller_review:input.baseline_controller_review.pin,baseline_actual_control:input.baseline_actual_control.pin,baseline_actual_foundation_copy:input.baseline_actual_copy.pin,
 prepared_control:prepared.pin,prepared_files:prepared.files,prepared_copy_receipt:prepared.foundationReceipt.pin,
 recipe_count:draft.recipes.length,retained_baseline_files:draft.retention.length,preserved_functions:preserved,run_stage:P(engineFunctions.run_stage),
 check_count:checks.length,checks,findings_count:findings.length,findings,correction_requests:[],execution:{javascript_data_validation:true,python_ast:false,generated_controller:false,host:0,lean:0,checker:0,old_native:0,provider_original:0,ref_mutations:0},
 limitations:["Static validation is not native theorem acceptance.","Foundation object bytes are not read by the author; the unchanged hosted preparer validates their exact Git/SHA identities while copying.","Independent controller review, actual candidate binding and sole Root activation remain outstanding."]};
}
