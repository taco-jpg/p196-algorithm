// Pure JavaScript source/API review. Entry: reviewEightSixIncoming(JSON.parse(inputsText)).
// No host, native compiler, provider acquisition or repository-ref action.

function utf8(s){const a=[];for(const c of s){const n=c.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>6),128|(n&63));else if(n<65536)a.push(224|(n>>12),128|((n>>6)&63),128|(n&63));else a.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return a;}
function b64decode(s){const tab="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",a=[];let n=0,b=0;for(const c of s){const v=tab.indexOf(c);if(v<0)continue;n=(n<<6)|v;b+=6;if(b>=8){b-=8;a.push((n>>b)&255);}}return a;}
function padded(a){const z=a.slice(),n=z.length;z.push(128);while(z.length%64!==56)z.push(0);const h=Math.floor(n/536870912),l=(n*8)>>>0;for(let i=3;i>=0;i--)z.push((h>>>(i*8))&255);for(let i=3;i>=0;i--)z.push((l>>>(i*8))&255);return z;}
const hex32=n=>(n>>>0).toString(16).padStart(8,"0"),rotr=(n,k)=>(n>>>k)|(n<<(32-k));
function sha256(a){const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];let H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];const z=padded(a);for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+4*i]<<24)|(z[o+4*i+1]<<16)|(z[o+4*i+2]<<8)|z[o+4*i+3];for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(rotr(x,7)^rotr(x,18)^(x>>>3))+w[i-7]+(rotr(y,17)^rotr(y,19)^(y>>>10)))|0;}let [a,b,c,d,e,f,g,h]=H;for(let i=0;i<64;i++){const t1=(h+(rotr(e,6)^rotr(e,11)^rotr(e,25))+((e&f)^(~e&g))+K[i]+w[i])|0,t2=((rotr(a,2)^rotr(a,13)^rotr(a,22))+((a&b)^(a&c)^(b&c)))|0;h=g;g=f;f=e;e=(d+t1)|0;d=c;c=b;b=a;a=(t1+t2)|0;}H=H.map((v,i)=>(v+[a,b,c,d,e,f,g,h][i])|0);}return H.map(hex32).join("");}
function sha1(a){let H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];const z=padded(a),rol=(x,n)=>(x<<n)|(x>>>(32-n));for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+i*4]<<24)|(z[o+i*4+1]<<16)|(z[o+i*4+2]<<8)|z[o+i*4+3];for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[a,b,c,d,e]=H;for(let i=0;i<80;i++){const f=i<20?((b&c)|(~b&d)):i<40?(b^c^d):i<60?((b&c)|(b&d)|(c&d)):(b^c^d),k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6,t=(rol(a,5)+f+e+k+w[i])|0;e=d;d=c;c=rol(b,30);b=a;a=t;}H=H.map((x,i)=>(x+[a,b,c,d,e][i])|0);}return H.map(hex32).join("");}
function gitBlob(a){return sha1([...utf8("blob "+a.length+"\0"),...a]);}



function validateA6Controller(I,F,D,files,prepared) {
 const memo=new Map(),P=s=>{if(memo.has(s))return memo.get(s);const b=utf8(s),v={bytes:b.length,sha256:sha256(b),git_blob:gitBlob(b)};memo.set(s,v);return v;};
 const B=x=>typeof x==="string"?x:x.content,J=x=>JSON.stringify(x,null,2)+"\n",eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const checks=[],check=(name,ok,evidence)=>{if(!ok)throw Error(name);checks.push({name,passed:true,...(evidence===undefined?{}:{evidence})});};
 const base=JSON.parse(I.baseline_raw),old=Object.fromEntries(Object.entries(base.files).map(([k,v])=>[k,B(v)]));
 const sp=JSON.parse(I.source_packet_raw),sr=JSON.parse(I.source_review_raw),br=JSON.parse(I.baseline_controller_review_raw),approval=JSON.parse(I.baseline_acceptance_raw);
 const mod=F.module,short=mod.split(".").pop(),prefix="targets/"+short+"/",spec=JSON.parse(files["input.json"]),oldspec=JSON.parse(old["input.json"]);
 const source=files["sources/"+short+".lean.txt"],audit=files["audits/"+short+".lean.txt"],meta=JSON.parse(files[prefix+"ENDPOINTS.json"]);
 check("Exact accepted-controller authority",P(I.baseline_raw).git_blob===F.baseline_controller_blob&&P(I.baseline_raw).sha256==="4c4aa8d7d863a64709463d953dc83308a7b01d7e5894960ad54750f6a92f8cb9");
 check("Exact baseline independent-controller review",P(I.baseline_controller_review_raw).git_blob==="e57abb4f31d263573d6739df96cd91db58f8d410");
 check("Exact new source packet",eq(P(I.source_packet_raw),{bytes:169829,sha256:"58dce60682bc5a804d11e52f6a401e264fbb9d48e281a0cefb325bf52dcdb95c",git_blob:F.source_packet_blob}));
 check("Exact complete independent source review",eq(P(I.source_review_raw),{bytes:35206,sha256:"2f4d05bcbe5a236e0d8d9b8a0f3d3f5c7ad0f934f43dee6e966af2b445c6d9a8",git_blob:F.source_review_blob}));
 check("Independent source roles",sr.source_author==="/root"&&sr.reviewer==="/root/verification_route"&&F.module===sr.module);
 check("Full source review verdict",sr.status==="PASS_INDEPENDENT_FULL1_SOURCE_API_AND_LOCAL_MATHEMATICS_NATIVE_PENDING"&&sr.static_check_count===168&&sr.checks.length===168&&sr.checks.every(c=>c.passed===true)&&sr.mathematical_finding_count===21&&sr.mathematical_findings.length===21&&sr.requested_correction===null);
 check("Source-review scope remains source only",sr.native_execution===false&&sr.provider_original_acquisitions===0&&sr.branch_ref_actions===0);
 for(const [path,file]of Object.entries(sp.files))check("Source packet member "+path,eq(P(B(file)),{bytes:file.bytes,sha256:file.sha256,git_blob:file.git_blob}));
 check("Actual complete source unmodified",source===B(sp.files[short+".lean.txt"])&&eq(P(source),sr.source));
 check("Actual full1 audit unmodified",audit===B(sp.files["ImportedAudit.lean.txt"])&&eq(P(audit),sr.audit));
 check("Complete endpoint metadata unmodified",files[prefix+"ENDPOINTS.json"]===B(sp.files["ENDPOINTS.json"])&&eq(P(files[prefix+"ENDPOINTS.json"]),sr.metadata));
 check("Whole reviewed packet is bound",eq(sr.reviewed_packet,P(I.source_packet_raw)));
 check("Full public declaration retained",meta.declarations.length===1&&meta.declarations[0]===sr.public_declaration&&source.includes(sr.public_declaration.trimEnd()+" := by"));
 check("Literal full1 type retained",eq(meta.type_examples,[sr.expanded_full_type_example])&&audit===sr.full_audit&&meta.audit_header===sr.audit_header);
 const directImports=s=>s.split("\n").filter(l=>l.startsWith("import ")).flatMap(l=>l.slice(7).trim().split(/\s+/));
 const foundation="P196.Foundations.LychrelDigitSums",repeat="P196.Direct196Nongrowth.ElevenFiveFourFiveRepeatZero",incoming="P196.Direct196Nongrowth.ElevenFiveFourFiveRepeatZeroIncoming";
 check("Source has exactly its accepted Incoming import",eq(directImports(source),[incoming]));
 check("One new module and exact scope",spec.modules.length===1&&spec.modules[0].module===mod&&eq(spec.scope,F.scope)&&eq(F.scope,{new_module_count:1,new_endpoint_count:1,new_native_processes:3,old_module_count:3,old_native_processes:0,project_import_closure_count:4}));
 check("No unresolved control placeholders",!JSON.stringify(spec).includes("PENDING"));
 check("New branch/schema exact",spec.schema===F.input_schema&&spec.expected_branch===F.branch);
 check("Only new source authority",eq(Object.keys(spec.source_origins),[mod])&&eq(spec.source_origins[mod],D.origin)&&eq(spec.modules[0].source_origin,D.origin));
 const row=spec.modules[0];
 check("Full1 endpoint scope",row.endpoints.length===1&&row.type_examples.length===1&&eq(row.endpoints,sr.endpoints)&&eq(row.type_examples,meta.type_examples));
 check("Row source and audit pins",row.source_bytes===P(source).bytes&&row.source_sha256===P(source).sha256&&row.audit_bytes===P(audit).bytes&&row.audit_sha256===P(audit).sha256);
 check("Source origin has actual immutable authorities",row.original_source_commit===null&&row.source_origin.source_owner_commit===null&&row.source_origin.packet_blob===F.source_packet_blob&&row.source_origin.review_blob===F.source_review_blob&&row.source_origin.source_blob===P(source).git_blob&&row.source_origin.audit_blob===P(audit).git_blob);
 const rendered=row.audit_header+row.endpoints.map(n=>"#print axioms "+n+"\n").join("")+"\n"+row.type_examples.join("\n");
 check("Query-first full audit renders byte exactly",row.audit_query_order==="queries_then_examples"&&row.audit_layout==="batched"&&rendered===audit);
 check("One literal example and one complete query",audit.split("\n").filter(l=>l==="example"||l.startsWith("example ")).length===1&&audit.split("\n").filter(l=>l.startsWith("#print axioms ")).length===1);
 check("Expected full target import in audit",eq(directImports(audit),[mod]));
 for(const key of ["status","dependencies","accepted_repeat_zero","accepted_incoming","toolchain","checker_commit","runtime"])check("Inherited original input "+key,eq(spec[key],oldspec[key]));
 check("Exact three copied old modules",eq(Object.keys(spec.dependencies).sort(),[foundation,repeat,incoming].sort()));
 check("Incoming original index-one full2 context remains exact",spec.accepted_incoming.original_batch_index===1&&spec.accepted_incoming.original_endpoint_counts[1]===2&&eq(spec.accepted_incoming,oldspec.accepted_incoming));
 check("Validation-only CenterGap prefix retained",spec.accepted_incoming.restoration_scope.original_prefix_objects_restored===false&&eq(spec.accepted_incoming.restoration_scope.restored_modules,[foundation,repeat,incoming])&&spec.accepted_incoming.original_accepted_prefix.length===1);
 check("Source review accepted parent is exact",sr.accepted_parent.module===incoming&&eq(sr.accepted_parent.source,P(files["original-incoming/source.lean.txt"]))&&eq(sr.accepted_parent.approval,P(files["original-incoming/root_acceptance.json"])));
 check("Source packet accepted context is exact",B(sp.files["context/AcceptedIncomingSource.lean.txt"])===files["original-incoming/source.lean.txt"]&&B(sp.files["context/AcceptedIncomingRootApproval.json"])===files["original-incoming/root_acceptance.json"]);
 check("Original accepted parent object pin",eq(sr.accepted_parent.object,Object.fromEntries(["bytes","sha256","git_blob"].map(k=>[k,spec.accepted_incoming.files.object[k]]))));
 const sources={[mod]:source,[incoming]:files["original-incoming/source.lean.txt"],[repeat]:files["original-repeat-zero/source.lean.txt"]};
 const todo=[mod],closure=new Set();
 while(todo.length){const n=todo.pop();if(closure.has(n))continue;closure.add(n);if(n===foundation)continue;check("Available reachable source "+n,typeof sources[n]==="string");for(const i of directImports(sources[n]).filter(x=>x.startsWith("P196.")))todo.push(i);}
 check("Reachable closure is exactly one new and three old",eq([...closure].sort(),[mod,foundation,repeat,incoming].sort()));
 check("No E17/Following or CenterGap staged source",!Object.keys(prepared.files).some(p=>p.startsWith("work/")&&/(?:SeventeenNine|RepeatZeroCenterGap)/.test(p)));
 for(const [folder,key]of [["original-incoming/","accepted_incoming"],["original-repeat-zero/","accepted_repeat_zero"]]){
  for(const [p,raw]of Object.entries(old).filter(([p])=>p.startsWith(folder)))check("Original accepted receipt body "+p,files[p]===raw);
  for(const [role,pin]of Object.entries(spec[key].files)){const local=files[folder+role+(role==="source"?".lean.txt":role==="audit"?".lean.txt":role.endsWith("_log")?".log":".json")];if(local!==undefined)check("Original descriptor pin "+key+"/"+role,["bytes","sha256","git_blob"].every(k=>P(local)[k]===pin[k]));}
 }

 const controls={
  prepare:[old[base.preparer],files[F.preparer]],
  driver:[old[base.driver],files[F.driver]],
  "workflow.template.yml":[old["workflow.template.yml"],files["workflow.template.yml"]],
  "export_console_evidence.py":[old["export_console_evidence.py"],files["export_console_evidence.py"]],
  "save_job_outcomes.py":[old["save_job_outcomes.py"],files["save_job_outcomes.py"]],
  "reproduce_preparation.js":[old["reproduce_preparation.js"],files["reproduce_preparation.js"]]};
 for(const [name,[before,after]]of Object.entries(controls)){
  const recipes=D.recipes.filter(r=>r.file===name);let v=before;
  for(const [i,r]of recipes.entries()){
   const positions=[];let p=0;while((p=v.indexOf(r.before,p))!==-1){positions.push(p);p+=r.before.length;}
   check("Forward recipe "+name+"/"+i,eq(positions,r.positions)&&positions.length===r.count);
   v=v.split(r.before).join(r.after);
  }
  check("Complete forward reconstruction "+name,v===after,{before:P(before),after:P(after),recipes:recipes.length});
  for(const [i,r]of [...recipes].reverse().entries()){
   for(let j=r.positions.length-1;j>=0;j--){const at=r.positions[j]+j*(r.after.length-r.before.length);check("Inverse slice "+name+"/"+i+"/"+j,v.slice(at,at+r.after.length)===r.after);v=v.slice(0,at)+r.before+v.slice(at+r.after.length);}
  }
  check("Complete inverse reconstruction "+name,v===before);
 }
 const functions=s=>{const lines=s.split("\n"),m={};let name=null,buf=[];const save=()=>{if(name)m[name]=buf.join("\n");};for(const l of lines){if(/^(?:def |class |if __name__)/.test(l)){save();name=/^(?:def|class) ([A-Za-z_]\w*)/.exec(l)?.[1]||null;buf=[];}if(name)buf.push(l);}save();return m;};
 const unchanged=[];
 for(const [label,from,to]of [["prepare",old[base.preparer],files[F.preparer]],["driver",old[base.driver],files[F.driver]],["exporter",old["export_console_evidence.py"],files["export_console_evidence.py"]]]){
  const a=functions(from),b=functions(to);check("Same function inventory "+label,eq(Object.keys(a),Object.keys(b)));
  for(const n of Object.keys(a).filter(n=>n!=="main"||label==="exporter")){check("Unchanged function "+label+"."+n,a[n]===b[n]);unchanged.push({file:label,name:n,pin:P(a[n])});}
 }
 for(const p of ["successor_gate.py","consumer_runtime_hydrate.py","lean_source.py","repeat_zero_binding.py","incoming_binding.py","FOUNDATION_ORIGIN.json","incoming/EXPECTED_ROW.json","repeat-zero/EXPECTED_ROW.json","validate_original_incoming_texts.js","validate_original_texts.js"])check("Complete accepted invariant file "+p,files[p]===old[p],P(files[p]));
 const helper=files["successor_gate.py"],native=s=>{const a=s.indexOf('            records.append(h.run_stage("compile",'),z=s.indexOf('            axioms = h.parse_axioms',a);if(a<0||z<a)throw Error("Native block absent");return s.slice(a,z);};
 const nativeBlock=native(files[F.driver]),oldNativeBlock=native(old[base.driver]),runStage=functions(helper).run_stage.replace(/\n+$/,"\n");
 check("Accepted complete native call block unchanged",nativeBlock===oldNativeBlock&&eq(P(nativeBlock),{bytes:686,sha256:"dec056f01ee384b23b9482d99a0e701c1c9c555867c828ece36b3295f09798e5",git_blob:P(nativeBlock).git_blob}));
 check("Actual run_stage function exact",P(runStage).bytes===2118&&P(runStage).sha256==="a2473362d6099c0639a54fb064897496d54adc9ef6213648df9156270751dcb2");
 check("Accepted complete helper exact",P(helper).bytes===29007&&P(helper).sha256===P(old["successor_gate.py"]).sha256);
 check("Native thread and warning policy exact",files[F.driver].includes('LEAN_NUM_THREADS="1"')&&nativeBlock.includes('"-DwarningAsError=true", "-j1"')&&files[F.driver].includes('os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})'));
 check("Exact new stage total and old stage zero",files[F.driver].includes('h.NATIVE_PROCESSES == 3, "Exactly three new native proof stages required"')&&files[F.driver].includes('control["dependency_compilations"] == control["dependency_replays"] == 0')&&files[F.driver].includes('h.NATIVE_PROCESSES == 0, "Data validation cannot execute native proofs"'));
 check("Exact narrow current constants",files[F.driver].includes("MODULES = "+JSON.stringify([mod]))&&files[F.preparer].includes("MODULES="+JSON.stringify([mod]))&&files[F.driver].includes('COUNTS = [1]')&&files[F.preparer].includes('COUNTS=[1]'));
 check("All failed-original handling retained",functions(files[F.driver]).main.includes('"status": "FAILED"')&&files[F.driver].includes('"accepted_modules": accepted')&&files[F.preparer].includes("copied_foundation_blobs=copied"));
 check("Complete source-review block installed",files[F.preparer].includes(files["SOURCE_REVIEW_VALIDATION_BLOCK.py.txt"]));
 const allow=files["export_console_evidence.py"].split("\n").filter(l=>/^    \("/.test(l)).map(l=>{const m=/^    \("([^"]+)", (\d+)\),$/.exec(l);if(!m)throw Error("Allowlist form");return {path:m[1],limit:Number(m[2])};});
 check("Literal bounded current allowlist",allow.length===33&&new Set(allow.map(x=>x.path)).size===33&&allow.every(x=>x.path.startsWith(F.temp_prefix)));
 check("Exactly one new object export",allow.filter(x=>x.path.endsWith(".olean")).length===1&&allow.find(x=>x.path.endsWith(".olean")).path.endsWith(short+".olean"));
 check("Old object and source bodies absent from export",allow.every(x=>!x.path.includes("LychrelDigitSums")&&!x.path.includes("ElevenFiveFourFiveRepeatZero")));
 check("Failure logs and full new audit retained",["compile","replay","audit"].every(stage=>allow.some(x=>x.path.endsWith("/evidence/"+stage+".log"))&&allow.some(x=>x.path.endsWith("/evidence/"+stage+".json")))&&allow.some(x=>x.path.endsWith("/ImportedAudit.lean")));
 check("Exporter has no new process/network/write behavior",functions(files["export_console_evidence.py"]).main===functions(old["export_console_evidence.py"]).main);
 const wf=files["workflow.template.yml"];
 check("Read-only workflow permissions",wf.includes("permissions:\n  contents: read\n  actions: read\n")&&!wf.includes("contents: write"));
 check("Explicit bash pipeline semantics retained",wf.includes("defaults:\n  run:\n    shell: bash\n"));
 check("Runtime artifact unchanged",wf.includes("/actions/artifacts/17786433755/zip")&&wf.includes('sudo mkdir -p /workspace/scratch/ffba608bf883\n          sudo chown "$USER" /workspace/scratch/ffba608bf883'));
 check("Workflow timeout and pinned actions unchanged",wf.includes("timeout-minutes: 210")&&wf.includes("actions/checkout@11bd71901bbe5b1630ceea73d27597364c9af683")&&wf.includes("actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02"));
 check("Exact isolated branch and sparse directory",wf.includes("branches: ["+F.branch+"]")&&wf.includes("sparse-checkout: |\n            "+F.directory));
 check("Native errors and upload always retained",(wf.match(/if: always\(\)/g)||[]).length===3&&wf.includes("cancel-in-progress: false")&&wf.includes("persist-credentials: false"));
 check("No accepted target execution in current workflow",!wf.includes("seventeen-nine-following-two")&&!wf.includes("SeventeenNine")&&!wf.includes("publisher.py")&&!wf.includes("gh api")&&!wf.includes("git push"));
 check("Outcome recorder only retargets schema",D.recipes.filter(r=>r.file==="save_job_outcomes.py").length===1);
 check("Actual baseline control exactly reproduced",I.baseline_actual_control_raw===old["EXPECTED_PREPARED_CONTROL.json"]);
 check("Actual baseline prepared control has known pin",eq(P(I.baseline_actual_control_raw),{bytes:80289,sha256:"a19abd0f03400722fc493a242d324f04714026cb04d324bc45982a79c0e20845",git_blob:"93341976760831c6b024efc50598204a4270b64d"}));
 check("Actual accepted controller approval pin",P(I.baseline_acceptance_raw).git_blob==="03b3cfbcac3d9c4809a475b0195cf8f882ece29d");
 check("Accepted baseline is not a new source dependency",eq(Object.keys(spec.dependencies).sort(),[foundation,repeat,incoming].sort())&&!JSON.stringify(spec.modules).includes("SeventeenNine"));
 for(const [name,key]of [["FOUNDATION_COPY_RECEIPT.json","foundation"],["REPEAT_ZERO_COPY_RECEIPT.json","repeat_zero"],["INCOMING_COPY_RECEIPT.json","incoming"]])check("Actual original copy receipt "+name,prepared.receipts[name].raw===I.baseline_actual_copy_receipts[key],prepared.receipts[name].pin);
 check("Prepared control scope is exact",prepared.control.schema===F.control_schema&&prepared.control.modules.length===1&&prepared.control.dependencies&&Object.keys(prepared.control.dependencies).length===3&&prepared.control.dependency_compilations===0&&prepared.control.dependency_replays===0);
 check("Prepared target source absent object",Object.keys(prepared.files).filter(p=>p.endsWith(".olean")).length===3&&!Object.hasOwn(prepared.files,"work/"+mod.replaceAll(".","/")+".olean"));
 check("Prepared current provenance is precisely complete full source review",["SOURCE_PACKET.json","ENDPOINTS.json","support_source_review.json"].every(n=>Object.hasOwn(prepared.files,"provenance/"+prefix+n))&&!Object.keys(prepared.files).some(p=>p.startsWith("provenance/targets/")&&!p.startsWith("provenance/"+prefix)));
 for(const [p,pin]of Object.entries(prepared.files))check("Prepared member has bounded exact pin "+p,Number.isInteger(pin.bytes)&&pin.bytes>=0&&/^[a-f0-9]{64}$/.test(pin.sha256));
 const retention=JSON.parse(files["BASELINE_RETENTION.json"]);
 check("Every original payload represented exactly once",retention.files.length===137&&new Set(retention.files.map(x=>x.original_path)).size===137);
 for(const r of retention.files)check("Original full payload retained "+r.original_path,old[r.original_path]===files[r.preserved_path]&&eq(P(old[r.original_path]),r.pin));
 for(const [p,raw]of Object.entries(files)){check("Safe payload member "+p,!p.startsWith("/")&&!p.includes("\\")&&p.split("/").every(c=>c&&c!=="."&&c!=="..")&&typeof raw==="string");}
 const findings=[
  "A new actual E8/A6 module is the only native target; the full1 expanded type is retained.",
  "The current source imports exact accepted Incoming, which reaches RepeatZero and Foundation.",
  "All three old sources and objects are copied from the unchanged accepted original identities.",
  "Incoming's original index-one context and genuine CenterGap prefix remain validated; the prefix object is not restored.",
  "The source packet and independent 168-check/21-finding source review are directly pinned.",
  "Source author Root and source reviewer VerificationRoute are disclosed; Support must independently review this controller.",
  "Both original receipt adapters, source policy, complete stage helper, and runtime hydrator remain byte-identical.",
  "All native stages retain the original thread, warning, time, memory, snapshot, runtime, and axiom policy.",
  "Only the source-authority block, module inventory/counts, and isolated path/schema labels change.",
  "The complete old prepared control is independently reproduced and bound to the accepted original carrier.",
  "All three modeled copy receipts equal the accepted actual original receipt bodies.",
  "The complete endpoint audit preserves its original query-first order.",
  "A bounded literal allowlist exports only the new object, source, audit, control, receipts, and partial failure records.",
  "Workflow shell, permissions, pinned actions, runtime artifact, and upload behavior are preserved.",
  "The strict payload excludes Root publication and independent controller-review metadata.",
  "All 137 baseline bodies and original failure histories remain exact current files or explicit history copies.",
  "Only pure JavaScript text/data checks ran; Python AST, generated preparer, Lean, checker, original provider acquisition, and ref actions did not run.",
  "Prepared controls and source review are not native acceptance; Root alone owns final activation and original intake."
 ];
 return {schema:"p196-eight-six-incoming-author-controller-checks-v1",status:"PASS_AUTHOR_STATIC_CONTROLLER_DATA_CHECKS_NATIVE_PENDING",
  controller_author:"/root/verification_route",independent_controller_reviewer:"/root/support_witness_lean",source_author:"/root",independent_source_reviewer:"/root/verification_route",
  check_count:checks.length,checks,finding_count:findings.length,findings,scope:F.scope,
  baseline:P(I.baseline_raw),source_packet:P(I.source_packet_raw),source_review:P(I.source_review_raw),
  input:P(files["input.json"]),prepared_control:prepared.pin,source:P(source),audit:P(audit),
  actual_original_control:P(I.baseline_actual_control_raw),original_copy_receipts:Object.fromEntries(Object.entries(prepared.receipts).map(([k,v])=>[k,v.pin])),
  recipe_count:D.recipes.length,unchanged_functions:unchanged,
  native_call_block:P(nativeBlock),actual_run_stage:P(runStage),
  python_executed:false,ast_executed:false,generated_preparer_executed:false,native_executions:0,old_native_executions:0,
  provider_log_acquisitions:0,provider_proof_archives_acquired:0,branch_ref_actions:0,candidate:null};
}

