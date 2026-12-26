
function utf8(s){const a=[];for(const c of s){const n=c.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>6),128|(n&63));else if(n<65536)a.push(224|(n>>12),128|((n>>6)&63),128|(n&63));else a.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return a;}
function b64decode(s){const tab="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",a=[];let n=0,b=0;for(const c of s){const v=tab.indexOf(c);if(v<0)continue;n=(n<<6)|v;b+=6;if(b>=8){b-=8;a.push((n>>b)&255);}}return a;}
function padded(a){const n=a.length,z=new Uint8Array(Math.ceil((n+9)/64)*64);z.set(a);z[n]=128;const h=Math.floor(n/536870912),l=(n*8)>>>0;for(let i=0;i<4;i++){z[z.length-8+i]=(h>>>((3-i)*8))&255;z[z.length-4+i]=(l>>>((3-i)*8))&255;}return z;}
const hex32=n=>(n>>>0).toString(16).padStart(8,"0"),rotr=(n,k)=>(n>>>k)|(n<<(32-k));
function sha256(a){const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];let H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];const z=padded(a);for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+4*i]<<24)|(z[o+4*i+1]<<16)|(z[o+4*i+2]<<8)|z[o+4*i+3];for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(rotr(x,7)^rotr(x,18)^(x>>>3))+w[i-7]+(rotr(y,17)^rotr(y,19)^(y>>>10)))|0;}let [a,b,c,d,e,f,g,h]=H;for(let i=0;i<64;i++){const t1=(h+(rotr(e,6)^rotr(e,11)^rotr(e,25))+((e&f)^(~e&g))+K[i]+w[i])|0,t2=((rotr(a,2)^rotr(a,13)^rotr(a,22))+((a&b)^(a&c)^(b&c)))|0;h=g;g=f;f=e;e=(d+t1)|0;d=c;c=b;b=a;a=(t1+t2)|0;}H=H.map((v,i)=>(v+[a,b,c,d,e,f,g,h][i])|0);}return H.map(hex32).join("");}
function sha1(a){let H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];const z=padded(a),rol=(x,n)=>(x<<n)|(x>>>(32-n));for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+i*4]<<24)|(z[o+i*4+1]<<16)|(z[o+i*4+2]<<8)|z[o+i*4+3];for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[a,b,c,d,e]=H;for(let i=0;i<80;i++){const f=i<20?((b&c)|(~b&d)):i<40?(b^c^d):i<60?((b&c)|(b&d)|(c&d)):(b^c^d),k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6,t=(rol(a,5)+f+e+k+w[i])|0;e=d;d=c;c=rol(b,30);b=a;a=t;}H=H.map((x,i)=>(x+[a,b,c,d,e][i])|0);}return H.map(hex32).join("");}
function gitBlob(a){const h=utf8("blob "+a.length+"\0"),b=new Uint8Array(h.length+a.length);b.set(h);b.set(a,h.length);return sha1(b);}
function raw(result){const r=result.structuredContent||result;return r.encoding==="base64"?b64decode(r.content):utf8(r.content);}
function pin(result){const a=raw(result);return{bytes:a.length,sha256:sha256(a)};}
function canon(x){if(Array.isArray(x))return"["+x.map(canon).join(",")+"]";if(x&&typeof x==="object")return"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}";return JSON.stringify(x);}
function eq(a,b,l){if(canon(a)!==canon(b))throw Error("Mismatch: "+l);}
function check(v,l){if(!v)throw Error("Check failed: "+l);}

function reviewOneLowOriginal(input) {
 const P=raw=>{const b=utf8(raw);return{bytes:b.length,sha256:sha256(b),git_blob:gitBlob(b)};};
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),checks=[];
 function C(name,value,evidence){checks.push({name,passed:!!value,...(evidence===undefined?{}:{evidence})});if(!value)throw Error(name);}
 function pinCheck(name,raw,p){const q=P(raw);for(const k of ["bytes","sha256","git_blob"])C(name+" "+k,q[k]===p[k],q[k]);}
 const originals=JSON.parse(input.original_inputs),runtime=JSON.parse(input.runtime_context),sourceReview=JSON.parse(input.source_review),packet=JSON.parse(input.source_packet),F=originals.files;
 pinCheck("Source review",input.source_review,{bytes:48813,sha256:"17cc2e58baccfc08b95d3e1c0d27d1e4338d8dd6b95bda79755291006fcd17fa",git_blob:"ac17f41e7bb44eace550f2b1c082b64c7a36efa6"});
 pinCheck("V2 source packet",input.source_packet,{bytes:284264,sha256:"b772e95d760a2b69865f8bed6abf9dc35e042bd5d85bacdd8395375f7bf962d1",git_blob:"93e7da541490ece21974bb6c1f9bfacb3fc9a29e"});
 C("Source review separate full6/source-only scope",sourceReview.checks_count===332&&sourceReview.findings_count===18&&sourceReview.full_endpoints===6&&sourceReview.native_processes_by_reviewer===0);
 C("Original reader read-only",originals.native_processes_by_reader===0&&originals.provider_original_requests===0&&!input.reader_program.includes("subprocess")&&input.reader_program.includes('path.open("rb")'));
 const texts=Object.keys(F).filter(p=>typeof F[p].content==="string");
 for(const p of texts)pinCheck("Original "+p,F[p].content,F[p]);
 const root=originals.root,a2=root+"/attempt2",w2=a2+"/work",mod="P196.Direct196Nongrowth.OneLowTwoBackBoundary",relative="work/P196/Direct196Nongrowth/OneLowTwoBackBoundary",found="work/P196/Foundations/LychrelDigitSums";
 const e1=["ACTIVATION.json","ENDPOINTS.json","ImportedAudit.lean","RESULT.json","evidence/compile.json","evidence/compile.log","evidence/dependency-reuse.json",relative+".lean",found+".lean",found+".olean",found+".trace"];
 const e2=[...e1,"evidence/replay.json","evidence/replay.log","evidence/audit.json","evidence/audit.log",relative+".olean"];
 C("Complete saved attempt membership",same(Object.keys(F).sort(),[...e1.map(p=>"attempt1/"+p),...e2.map(p=>"attempt2/"+p)].sort()),{attempt1:e1.length,attempt2:e2.length});
 const parse=p=>JSON.parse(F[p].content),activation=parse("attempt2/ACTIVATION.json"),result=parse("attempt2/RESULT.json"),failed=parse("attempt1/RESULT.json"),reuse=parse("attempt2/evidence/dependency-reuse.json");
 C("Genuine current Root activation",F["attempt2/ACTIVATION.json"].git_blob==="cc637931763a7dfdc8ffab014a98bfa4607b0ce4"&&activation.status==="RESERVED_ORIGINAL_LOCAL_ATTEMPT"&&activation.owner==="Serotine129");
 C("Current source owner",activation.source_commit==="55959f463db0809c544a9009fd816739ad6db07d"&&result.source_commit===activation.source_commit);
 C("Activation exact current source authority",activation.source.git_blob==="139d6701dc53c4101444fd641a96917c2d38aa4b"&&activation.source_packet.git_blob==="93e7da541490ece21974bb6c1f9bfacb3fc9a29e"&&activation.audit.git_blob==="a6822a978d47da591bff0800cfd6dc31ac563fa1");
 C("Activation full6 arguments",activation.module===mod&&activation.full_endpoints===6&&same(activation.argument_counts,[17,10,9,15,12,23]));
 C("Activation one new module/three stages/old1 native0",same(activation.native_stages,["compile","replay","audit"])&&activation.maximum_native_processes===3&&activation.old_native_processes===0&&activation.old_modules===1);
 C("Local original identity/no provider acquisition",activation.github_run===null&&result.github_run===null&&activation.provider_original_acquisitions===0&&activation.old_closed_intakes_unchanged===true);
 const source=F["attempt2/"+relative+".lean"],oldSource=F["attempt1/"+relative+".lean"],audit=F["attempt2/ImportedAudit.lean"],endpoints=parse("attempt2/ENDPOINTS.json"),names=endpoints.map(e=>mod+"."+e.name);
 C("Actual source equals reviewed V2",source.content===packet.files["OneLowTwoBackBoundary.lean.txt"].content&&same(P(source.content),activation.source));
 C("Failed original source preserved",oldSource.content===packet.files["history/OneLowTwoBackBoundary.v1.lean.txt"].content&&oldSource.git_blob==="95ded216e223c596c7941ed61a50d731ed8fadbc");
 C("Actual audit equals unchanged reviewed audit",audit.content===packet.files["ImportedAudit.lean.txt"].content&&audit.content===F["attempt1/ImportedAudit.lean"].content&&same(P(audit.content),activation.audit));
 C("All six metadata full types",same(endpoints,sourceReview.endpoints)&&F["attempt2/ENDPOINTS.json"].content===packet.files["ENDPOINTS.json"].content&&F["attempt2/ENDPOINTS.json"].content===F["attempt1/ENDPOINTS.json"].content);
 C("Only literal Foundation import",same(source.content.match(/^import .+$/gm),["import P196.Foundations.LychrelDigitSums"]));
 C("Six literal audit queries under the exact opened namespace",audit.content.includes("open "+mod+"\n")&&same([...audit.content.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),endpoints.map(e=>e.name)));
 C("Six complete imported type examples",[...audit.content.matchAll(/^example\b/gm)].length===6&&endpoints.every(e=>audit.content.includes(e.full_type))&&!/\bsorry\b|\badmit\b/.test(audit.content));
 const limits={memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200},object=F["attempt2/"+relative+".olean"];
 C("Exact activation resource profile",same(activation.profile,{...limits,threads:1}));
 C("Whole local actual object",object.whole_local_body_hashed===true&&object.bytes===2724304&&object.sha256==="8560b21e9be10c4756c28ea72cc5301618abc35a0b3d164269a41637ceb1ea41"&&object.git_blob==="26b46645fb1073d673afe58bf50098065ad9b543");
 C("Original result successful but admission pending",result.status==="PASS_NATIVE_PENDING_INDEPENDENT_ADMISSION"&&result.error===null&&result.native_processes===3&&result.old_native===0&&result.acceptance_credit===0&&result.full_endpoints===6);
 C("Result exact activation and input pins",result.activation_blob===F["attempt2/ACTIVATION.json"].git_blob&&result.source_sha256===source.sha256&&result.audit_sha256===audit.sha256);
 C("Three distinct original stages",result.stages.length===3&&same(result.stages.map(x=>x.stage).sort(),["audit","compile","replay"]));
 const commands={compile:[originals.runtime.compiler.path,"-DwarningAsError=true","-j1","-o",a2+"/"+relative+".olean",a2+"/"+relative+".lean"],replay:[originals.runtime.checker.path,mod],audit:[originals.runtime.compiler.path,"-DwarningAsError=true","-j1",a2+"/ImportedAudit.lean"]};
 const seconds={compile:44.95201078900004,replay:19.52246177899997,audit:1.6328053849999833},stages={};
 for(const stage of ["compile","replay","audit"]){
  const rec=parse("attempt2/evidence/"+stage+".json"),log=F["attempt2/evidence/"+stage+".log"];stages[stage]=rec;
  C(stage+" exact aggregate/receipt",same(rec,result.stages.find(x=>x.stage===stage)));
  C(stage+" original rc/status",rec.exit_code===0&&rec.status==="PASS"&&rec.stage===stage);
  C(stage+" exact command",same(rec.command,commands[stage]),rec.command);
  C(stage+" actual source/audit pins",rec.source_sha256===source.sha256&&rec.audit_source_sha256===audit.sha256);
  C(stage+" actual execution environment",rec.cwd===w2&&rec.LEAN_PATH===w2&&rec.LEAN_NUM_THREADS==="1");
  C(stage+" fixed caps",same(rec.limits,limits));
  C(stage+" original time",rec.seconds===seconds[stage]&&rec.seconds>0&&rec.seconds<1200,rec.seconds);
  C(stage+" original log and dependency receipt",rec.log_sha256===log.sha256&&rec.dependency_reuse_sha256===F["attempt2/evidence/dependency-reuse.json"].sha256);
  C(stage+" exact output object",rec.object_sha256===object.sha256&&rec.object_bytes===object.bytes&&!rec.binding_error&&!rec.launch_error);
  C(stage+" fresh-or-same-object input",stage==="compile"?!("input_object_sha256" in rec):rec.input_object_sha256===object.sha256);
 }
 C("Compile/replay empty logs exact",F["attempt2/evidence/compile.log"].bytes===0&&F["attempt2/evidence/replay.log"].bytes===0);
 const axRE=/'([^']+)' depends on axioms:\s*\[([^\]]*)\]/g,axioms={},log=F["attempt2/evidence/audit.log"].content;let m;
 while((m=axRE.exec(log))!==null){C("Unique audit endpoint "+m[1],!(m[1] in axioms));axioms[m[1]]=m[2].split(",").map(x=>x.trim()).filter(Boolean);}
 C("Six exact audit endpoints",same(Object.keys(axioms),names));C("No unexpected audit text",log.replace(axRE,"").trim()==="");
 for(const name of names)C("Standard axiom subset "+name,axioms[name].length>0&&axioms[name].every(a=>["propext","Classical.choice","Quot.sound"].includes(a)),axioms[name]);
 C("Aggregate axiom sets match original raw audit",same(axioms,result.axioms));

 const foundation={lean:{bytes:218799,sha256:"ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57",git_blob:"8a865176625283648a8a20dd2411ed77670eb0a2"},olean:{bytes:13922984,sha256:"a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4",git_blob:"63f80c5d3211e3835241337b7622593246519fb3"},trace:{bytes:24198,sha256:"9af53c037aa6845257c9320960ec6bda44cdcbae6968922b9ec5cfb065966eea",git_blob:"13b62a10abdbdb59c2e643241577588be9d7c70a"}};
 C("Only three Foundation copies",reuse.old_native===0&&same(Object.keys(reuse.files),["LychrelDigitSums.lean","LychrelDigitSums.olean","LychrelDigitSums.trace"]));
 for(const ext of ["lean","olean","trace"]){
  const pin=foundation[ext],file=F["attempt2/"+found+"."+ext],old=F["attempt1/"+found+"."+ext],copy=reuse.files["LychrelDigitSums."+ext];
  C("Whole actual Foundation "+ext,file.whole_local_body_hashed===true&&["bytes","sha256","git_blob"].every(k=>file[k]===pin[k]));
  C("Foundation same across attempts "+ext,["bytes","sha256","git_blob"].every(k=>old[k]===file[k]));
  C("Copy receipt exact destination "+ext,copy.destination===a2+"/"+found+"."+ext&&copy.bytes===file.bytes&&copy.sha256===file.sha256);
  C("Copy source is saved original "+ext,copy.source==="/workspace/scratch/ab208c869d0b/original_artifacts/generic_six_original_full/r91-mirrored-boundary-six-prepare/packet/work/P196/Foundations/LychrelDigitSums."+ext);
 }
 for(const k of ["runner","helper","control","runtime_receipt","runtime_restoration"])pinCheck("Runtime context "+k,runtime[k].content,runtime[k]);
 C("Full manifest hash/projection distinction",runtime.runtime_manifest.projection_only===true&&runtime.runtime_manifest.bytes===1755326&&runtime.runtime_manifest.sha256==="7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9");
 const control=JSON.parse(runtime.control.content),receipt=JSON.parse(runtime.runtime_receipt.content),manifest=runtime.runtime_manifest.projection,restoration=JSON.parse(runtime.runtime_restoration.content);
 C("Exact original runtime control",runtime.control.bytes===93318&&runtime.control.sha256==="51ce4bb5866f5cacc566ec3cc913eb29b20f508b216e0f0e8e3d2ac88068654c");
 C("Runtime receipt/manifest bind original control",control.runtime.export_receipt_sha256===runtime.runtime_receipt.sha256&&control.runtime.manifest_sha256===runtime.runtime_manifest.sha256&&receipt.manifest_sha256===runtime.runtime_manifest.sha256);
 C("Accepted toolchain and checker provenance",control.toolchain==="leanprover/lean4:v4.19.0"&&receipt.status==="PASS_TOOL_EXPORT"&&receipt.toolchain===control.toolchain&&manifest.toolchain===control.toolchain&&control.checker_commit==="e11f65c651edd58d68ba260015d2bfde5102cd7f"&&receipt.checker_commit===control.checker_commit&&manifest.checker_commit===control.checker_commit);
 for(const [key,pin] of Object.entries({compiler:"92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023",checker:"4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"})){
  const field=key==="compiler"?"lean_sha256":"checker_sha256";
  C("Whole local "+key+" equals accepted executable",originals.runtime[key].sha256===pin&&receipt[field]===pin&&manifest[field]===pin&&control.runtime[field]===pin&&restoration[field]===pin);
 }
 C("Restoration context remains separate from export manifest",restoration.status==="PASS_ALL_RUNTIME_BYTES"&&restoration.manifest_entries===5116&&restoration.proof_processes===0&&restoration.runtime_rebuilds===0);
 C("Accepted Foundation pins match original control",control.dependencies["P196.Foundations.LychrelDigitSums"].source_sha256===foundation.lean.sha256&&control.dependencies["P196.Foundations.LychrelDigitSums"].object_sha256===foundation.olean.sha256&&control.dependencies["P196.Foundations.LychrelDigitSums"].trace_sha256===foundation.trace.sha256);
 const helper=runtime.helper.content,runner=runtime.runner.content;
 C("Whole accepted stage helper unchanged",runtime.helper.git_blob==="1168180f307e7f4dd05e81a8a07198923e75fbac"&&runtime.helper.sha256===activation.stage_helper_sha256&&runtime.helper.bytes===29007);
 C("Actual Root runner exact",runtime.runner.git_blob==="6c49c12476674859f76b90db51c5b8d07cc9ece7"&&runtime.runner.bytes===4772);
 C("Runner explicit fresh activation",runner.includes("parser.add_argument('--execute-local',action='store_true',required=True)")&&runner.includes("assert not output.exists()")&&runner.includes("'e2af462bab5c3edeebf8501468f21fadcc6b1097bd51bf3a362ee1f65ea06285'"));
 C("Runner one CPU/thread",runner.includes("LEAN_NUM_THREADS='1'")&&runner.includes("os.sched_setaffinity(0,{min(os.sched_getaffinity(0))})"));
 C("Sequential compile/replay/audit",runner.includes("stages=[('compile'")&&runner.includes("('replay',[str(args.checker),activation['module']])")&&runner.includes("('audit',[str(args.compiler),'-DwarningAsError=true','-j1',str(audit)])")&&runner.includes("for stage,command in stages:h.run_stage("));
 C("Runtime validation before and after",runner.split("h.validate_runtime(args,control)").length===3);
 C("Input and old copy snapshot checks",runner.includes("snapshots={str(p):h.digest(p) for p in [source,audit,helper,activation_path")&&runner.includes("for item in reuse.values():snapshots[item['destination']]=item['sha256']"));
 C("8GiB/1200 CPU limits",helper.includes("resource.setrlimit(resource.RLIMIT_AS, (MEMORY, MEMORY))")&&helper.includes("resource.setrlimit(resource.RLIMIT_CPU, (SECONDS, SECONDS))")&&helper.includes("MEMORY = 8 * 1024**3")&&helper.includes("SECONDS = 1200"));
 C("Wall timeout and process-group kill",helper.includes("process.wait(timeout=SECONDS)")&&helper.includes("os.killpg(process.pid, signal.SIGKILL)")&&helper.includes("preexec_fn=limits, start_new_session=True"));
 C("Same-object guard",helper.includes("record.get('input_object_sha256') == record.get('object_sha256')")&&helper.includes("if stage in {'replay', 'audit'}:"));
 C("Original receipt written before fail-fast",helper.includes("save(args.output / 'evidence' / (stage + '.json'), record)")&&helper.includes("require(record['status'] == 'PASS'"));
 C("Failed V1 remains excluded",failed.status==="FAILED"&&failed.acceptance_credit===0&&failed.old_native===0&&failed.native_processes===1&&failed.stages.length===1&&failed.stages[0].exit_code===1&&failed.axioms===null);
 C("Failed original exact receipt/time/log",same(failed.stages[0],parse("attempt1/evidence/compile.json"))&&failed.stages[0].seconds===45.34164904799991&&failed.stages[0].log_sha256===F["attempt1/evidence/compile.log"].sha256);
 C("Exactly four observed V1 locations",same([...F["attempt1/evidence/compile.log"].content.matchAll(/\.lean:(\d+):\d+: error:/g)].map(m=>Number(m[1])),[264,265,268,269]));
 C("No failed target object/replay/audit",!F["attempt1/"+relative+".olean"]&&!F["attempt1/evidence/replay.json"]&&!F["attempt1/evidence/audit.json"]);
 C("Four old raw records remain inside V2 packet",["RESULT.json","evidence/compile.json","evidence/compile.log","evidence/dependency-reuse.json"].every(p=>packet.files["history/attempt1/"+p].content===F["attempt1/"+p].content));

 const findings=[
 {topic:"Source authority",finding:"Current V2 module, sole Foundation import, full6 types and17/10/9/15/12/23 arguments match separate source review332+18."},
 {topic:"Original success",finding:"Exact Root activation and saved local records bind all3 original stages/rc0. acceptance_credit stays0 until distinct Root admission."},
 {topic:"Execution order",finding:"The runner executes compile/replay/audit sequentially; RESULT lists receipts in alphabetical filename order. The report does not confuse these orders."},
 {topic:"Actual object",finding:"Whole existing local2724304-byte object was independently hashed. Compile output, replay input/output and audit input/output all match8560b21e; reviewer did not rebuild it."},
 {topic:"Full6 audit",finding:"Six complete type examples and queries match the reviewed raw7072-byte audit. Raw output contains exactly six expected endpoint reports."},
 {topic:"Axioms",finding:"Each original set is a subset of propext/Classical.choice/Quot.sound; two endpoints omit Classical.choice."},
 {topic:"Foundation",finding:"Actual source/object/trace match previously accepted Foundation pins and reuse receipts. Old1 copied, old native0."},
 {topic:"Runtime",finding:"Whole compiler/checker files match accepted executable pins. Runtime36 restoration5116 entries and original export5145 records are retained as distinct contexts."},
 {topic:"Caps",finding:"Exact runner/helper enforce8GiB address space,1200-second CPU/wall limits, one thread/CPU and warningAsError/-j1 for compile/audit."},
 {topic:"Helper",finding:"Whole successor_gate.py1168180f is unchanged; snapshots, same-object checks, fail-fast loop and original receipt retention are active."},
 {topic:"Failed original",finding:"V1 failed45.341649s at exactly four final local-alias proofs; no object/replay/audit. Complete original records stay excluded."},
 {topic:"Repair",finding:"Four typed-calc bodies fix T/R definitional aliases. Headers, hypotheses, full audit, resource profile and seven-row mathematics are unchanged."},
 {topic:"Reader",finding:"Independent reader only read and hashed saved local files. Pure report reproduction consumes recorded binary descriptors and claims no new binary read."},
 {topic:"Publication",finding:"This report binds actual local original bytes and computed Git identities. Root separately publishes original object/archive and admits the result; remote object readback is not asserted here."},
 {topic:"Scope",finding:"Proposed acceptance is only this Foundation-only module/full6. Broader cc808 parent remains provenance, not an import or added acceptance."},
 {topic:"Authority",finding:"Reviewer native0, provider-original0, ref actions0, old reruns0 and admission credit0."}
 ];
 const slim=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob});
 return {schema:"p196-support-one-low-two-back-original-review-v1",status:"PASS_PROPOSE_FULL6_ORIGINAL_ADMISSION_ROOT_PENDING",reviewer:"support_witness_lean",
 source_review:P(input.source_review),source_packet:P(input.source_packet),
 inputs:{original_inputs:P(input.original_inputs),runtime_context:P(input.runtime_context),reader_program:P(input.reader_program),reviewer_history:P(input.reviewer_history)},
 module:mod,source:activation.source,audit:activation.audit,full_endpoints:6,endpoints,argument_counts:activation.argument_counts,
 original:{kind:"ROOT_LOCAL_ORIGINAL",source_owner:activation.source_commit,activation:P(F["attempt2/ACTIVATION.json"].content),result:P(F["attempt2/RESULT.json"].content),object:{...slim(object),whole_local_body_hashed:true,remote_publication_not_asserted:true},stage_order:["compile","replay","audit"],stages,axioms,copied_old_modules:1,old_native_processes:0,scope:{new_modules:1,full_endpoints:6,new_native_stages:3,accepted_closure:2}},
 excluded_original_failure:{source_owner:failed.source_commit,result:P(F["attempt1/RESULT.json"].content),compile:P(F["attempt1/evidence/compile.json"].content),log:P(F["attempt1/evidence/compile.log"].content),native_processes:1,old_native_processes:0,acceptance_credit:0},
 runtime:{compiler:originals.runtime.compiler,checker:originals.runtime.checker,helper:slim(runtime.helper),runner:slim(runtime.runner),receipt:slim(runtime.runtime_receipt),manifest:slim(runtime.runtime_manifest),restoration:slim(runtime.runtime_restoration),limits},
 actual_read_scope:{saved_files:Object.keys(F).length,raw_text_files:texts.length,whole_local_hashed_descriptors:Object.keys(F).filter(p=>F[p].whole_local_body_hashed===true).length,whole_runtime_executable_hashes:2,provider_original_requests:0,native_processes:0},
 checks_count:checks.length,checks,findings_count:findings.length,findings,
 native_processes_by_reviewer:0,old_native_processes_by_reviewer:0,provider_original_requests:0,git_ref_actions:0,acceptance_credit:0,root_final_admission_pending:true};
}
