
function utf8(s){const a=[];for(const c of s){const n=c.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>6),128|(n&63));else if(n<65536)a.push(224|(n>>12),128|((n>>6)&63),128|(n&63));else a.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return a;}
function b64decode(s){const tab="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",a=[];let n=0,b=0;for(const c of s){const v=tab.indexOf(c);if(v<0)continue;n=(n<<6)|v;b+=6;if(b>=8){b-=8;a.push((n>>b)&255);}}return a;}
function padded(a){const z=a.slice(),n=z.length;z.push(128);while(z.length%64!==56)z.push(0);const h=Math.floor(n/536870912),l=(n*8)>>>0;for(let i=3;i>=0;i--)z.push((h>>>(i*8))&255);for(let i=3;i>=0;i--)z.push((l>>>(i*8))&255);return z;}
const hex32=n=>(n>>>0).toString(16).padStart(8,"0"),rotr=(n,k)=>(n>>>k)|(n<<(32-k));
function sha256(a){const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];let H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];const z=padded(a);for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+4*i]<<24)|(z[o+4*i+1]<<16)|(z[o+4*i+2]<<8)|z[o+4*i+3];for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(rotr(x,7)^rotr(x,18)^(x>>>3))+w[i-7]+(rotr(y,17)^rotr(y,19)^(y>>>10)))|0;}let [a,b,c,d,e,f,g,h]=H;for(let i=0;i<64;i++){const t1=(h+(rotr(e,6)^rotr(e,11)^rotr(e,25))+((e&f)^(~e&g))+K[i]+w[i])|0,t2=((rotr(a,2)^rotr(a,13)^rotr(a,22))+((a&b)^(a&c)^(b&c)))|0;h=g;g=f;f=e;e=(d+t1)|0;d=c;c=b;b=a;a=(t1+t2)|0;}H=H.map((v,i)=>(v+[a,b,c,d,e,f,g,h][i])|0);}return H.map(hex32).join("");}
function sha1(a){let H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];const z=padded(a),rol=(x,n)=>(x<<n)|(x>>>(32-n));for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+i*4]<<24)|(z[o+i*4+1]<<16)|(z[o+i*4+2]<<8)|z[o+i*4+3];for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[a,b,c,d,e]=H;for(let i=0;i<80;i++){const f=i<20?((b&c)|(~b&d)):i<40?(b^c^d):i<60?((b&c)|(b&d)|(c&d)):(b^c^d),k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6,t=(rol(a,5)+f+e+k+w[i])|0;e=d;d=c;c=rol(b,30);b=a;a=t;}H=H.map((x,i)=>(x+[a,b,c,d,e][i])|0);}return H.map(hex32).join("");}
function gitBlob(a){return sha1([...utf8("blob "+a.length+"\0"),...a]);}
function raw(result){const r=result.structuredContent||result;return r.encoding==="base64"?b64decode(r.content):utf8(r.content);}
function pin(result){const a=raw(result);return{bytes:a.length,sha256:sha256(a)};}
function canon(x){if(Array.isArray(x))return"["+x.map(canon).join(",")+"]";if(x&&typeof x==="object")return"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}";return JSON.stringify(x);}
function eq(a,b,l){if(canon(a)!==canon(b))throw Error("Mismatch: "+l);}
function check(v,l){if(!v)throw Error("Check failed: "+l);}

function validateOffsetSevenOriginalPrefix(controllerRaw, decoded, originalLog, actualCandidate) {
  const p=JSON.parse(controllerRaw),checks=[];
  const check=(name,ok)=>{checks.push({name,pass:!!ok});if(!ok)throw Error(name);};
  const sha=s=>sha256(utf8(s)),pin=s=>({bytes:utf8(s).length,sha256:sha(s),git_blob:gitBlob(utf8(s))});
  const canon=v=>Array.isArray(v)?v.map(canon):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,canon(v[k])])):v;
  const same=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
  const file=path=>{const f=decoded.files[path];check("present "+path,!!f);return f;};
  const text=path=>{const f=file(path);check("text "+path,typeof f.text==="string");return f.text;};
  const json=path=>JSON.parse(text(path));
  const base="r91-offset-seven-wrap-two-",run=base+"run/",prep=base+"prepare/packet/";
  const module="P196.Direct196Nongrowth.ElevenFiveFourTenSevenIncoming",short="ElevenFiveFourTenSevenIncoming",mp=run+"modules/00-"+short+"/",wp="work/P196/Direct196Nongrowth/"+short;
  check("exact controller",pin(controllerRaw).git_blob==="501abba62c2485e5cecb9cb17640f853386055ea");
  check("actual original candidate",actualCandidate.sha==="a37fd1e4564716dee821b954125b60f5bb62cbbd"&&actualCandidate.tree.sha==="21939d3b1dde2e60dba42ef4215a2d7024884f32");
  check("actual sole original parent",actualCandidate.parents.length===1&&actualCandidate.parents[0].sha==="644911635ebfe5ce873e90a3e272bb16eeab30a6");
  check("original log exact",originalLog.bytes===2323193&&originalLog.sha256==="b052d7c9674ad9a49a4993490bef8a9d599f626f74abdab14c76aabab38c3c3b"&&originalLog.git_blob==="4fa6a683948e7be6e91f753a1a775e7092b5105f");
  check("complete decoder",decoded.checks===566&&Object.keys(decoded.files).length===41&&Object.keys(decoded.statuses).length===7&&decoded.footer.members.length===48&&decoded.footer.exported_raw_bytes===1677337);
  const preparedText=text(prep+"control.json"),c=JSON.parse(preparedText);
  check("literal reviewed prepared control",preparedText===p.expected_prepared_control.content);
  check("actual prepared hash",sha(preparedText)==="468c9d4848c2978a6edac7088a7850cdc43da55cb0d697c49dee5dc63b64f4ac");
  check("run control same values",same(json(run+"control.json"),c));
  check("preflight control same values",same(json(base+"preflight/control.json"),c));
  const preparation=json(base+"prepare/preparation.json"),preflight=json(base+"preflight/result.json"),outcome=json(base+"job-outcomes.json");
  check("preparation binds exact candidate",preparation.source_commit===actualCandidate.sha&&preparation.workflow_run==="51920695909");
  check("preparation exact manifest/control",preparation.payload_manifest_sha256===p.manifest.sha256&&preparation.control_sha256===p.expected_prepared_control.sha256);
  check("preparation no native or proof downloads",preparation.native_processes===0&&preparation.dependency_compilations===0&&preparation.dependency_replays===0&&preparation.provider_proof_archives_downloaded===0);
  check("preflight no acceptance/native",preflight.status==="PREPARED_ONLY"&&preflight.native_processes===0&&preflight.accepted_modules.length===0);
  check("preflight exact targets",same(preflight.modules,c.modules.map(m=>m.module))&&same(preflight.endpoints,c.modules.flatMap(m=>m.endpoints)));
  check("actual workflow outcomes retained",outcome.source_commit===actualCandidate.sha&&outcome.workflow_run==="51920695909"&&outcome.workflow_attempt==="1"&&outcome.outcomes.PREPARE_OUTCOME==="success"&&outcome.outcomes.RUNTIME_OUTCOME==="success"&&outcome.outcomes.NATIVE_OUTCOME==="failure"&&outcome.canonical_acceptance_claimed===false);
  const root=json(run+"result.json"),mr=json(mp+"result.json"),mc=json(mp+"evidence/control.json"),spec=c.modules[0];
  check("actual prefix native pass",mr.status==="STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_TYPE_AXIOM_AUDIT_PASS");
  check("exact first module",mr.module===module&&spec.module===module&&same(mc,spec));
  check("source origin exact",mr.original_source_packet_blob==="71a454b006f084fc4cac4bca157abcc1d9a8f9fc"&&mr.independent_source_review_blob==="c8c721fac8f952a803a142a944f5ecf5897d9212"&&mr.original_source_commit===null);
  check("actual module candidate/run",mr.source_commit===actualCandidate.sha&&mr.workflow_run==="51920695909");
  check("module source/control/driver",mr.source_sha256===spec.source_sha256&&mr.control_sha256===p.expected_prepared_control.sha256&&mr.driver_sha256===p.files[p.driver].sha256);
  const source=p.files["sources/"+short+".lean.txt"].content,audit=p.files["audits/"+short+".lean.txt"].content;
  check("original prepared source exact",text(prep+wp+".lean")===source);
  check("original compiled source exact",text(run+wp+".lean")===source);
  check("original prepared full audit exact",text(prep+spec.audit_path)===audit);
  check("actual imported full audit exact",text(mp+"ImportedAudit.lean")===audit);
  check("source/audit hashes",sha(source)===spec.source_sha256&&sha(audit)===spec.audit_sha256&&spec.source_bytes===utf8(source).length&&spec.audit_bytes===utf8(audit).length);
  check("sole semantic Foundation import",same(source.split("\n").filter(l=>l.startsWith("import ")),["import P196.Foundations.LychrelDigitSums"]));
  check("source has no holes or custom axioms",!/(^|[^A-Za-z0-9_])(sorry|admit|axiom|native_decide)([^A-Za-z0-9_]|$)/m.test(source));
  check("one actual complete explicit type",mr.full_type_examples===1&&same(mr.explicit_type_examples,spec.type_examples)&&same(mr.endpoints,spec.endpoints)&&mr.audit_sha256===spec.audit_sha256);
  check("audit uses exact literal type",audit.includes(spec.type_examples[0])&&(audit.match(/^example/gm)||[]).length===1);
  const object=file(run+wp+".olean");
  check("original object bytes/hash",object.bytes===1297152&&object.sha256==="43f0b7839c8a70058dd4c6e8eda5985b930f94f5a2ffc2aacabbf101694b04e4"&&mr.object_bytes===object.bytes&&mr.object_sha256===object.sha256);
  check("exact three successful native stages",mr.native_processes===3&&mr.records.length===3&&same(mr.records.map(r=>r.stage),["compile","replay","audit"]));
  check("no original dependency native stages",mr.dependency_compilations===0&&mr.dependency_replays===0);
  const depText=text(mp+"evidence/dependency-reuse.json"),dep=JSON.parse(depText);
  check("three original copied dependencies exact",same(dep.original_dependencies,c.dependencies)&&Object.keys(dep.original_dependencies).length===3);
  check("no accepted prior target for index0",dep.accepted_prior_targets.length===0&&dep.dependency_compilations===0&&dep.dependency_replays===0);
  for(const record of mr.records){
    const stage=record.stage,receipt=json(mp+"evidence/"+stage+".json"),log=text(mp+"evidence/"+stage+".log");
    check(stage+" exact original record",same(receipt,record));
    check(stage+" success and bounded time",record.status==="PASS"&&record.exit_code===0&&record.seconds>0&&record.seconds<=1200);
    check(stage+" exact sources",record.source_sha256===spec.source_sha256&&record.audit_source_sha256===spec.audit_sha256);
    check(stage+" exact same object",record.object_sha256===object.sha256&&record.object_bytes===object.bytes&&(stage==="compile"||record.input_object_sha256===object.sha256));
    check(stage+" original log hash",sha(log)===record.log_sha256);
    check(stage+" original dependency receipt",sha(depText)===record.dependency_reuse_sha256);
    check(stage+" exact limits",record.limits.memory_bytes===8589934592&&record.limits.cpu_seconds===1200&&record.limits.wall_seconds===1200);
    check(stage+" exact cwd and environment",record.cwd==="/home/runner/work/_temp/r91-offset-seven-wrap-two-run/work"&&record.LEAN_PATH===record.cwd&&record.LEAN_NUM_THREADS==="1");
    if(stage==="compile")check("strict original compile command",same(record.command,["/workspace/scratch/ffba608bf883/native_runtime/runtime/toolchain/bin/lean","-DwarningAsError=true","-j1","-o",record.cwd+"/P196/Direct196Nongrowth/"+short+".olean",record.cwd+"/P196/Direct196Nongrowth/"+short+".lean"]));
    if(stage==="replay")check("official exact object replay command",same(record.command,["/workspace/scratch/ffba608bf883/native_runtime/runtime/checker/.lake/build/bin/lean4checker","-v",module]));
    if(stage==="audit")check("strict full imported audit command",same(record.command,["/workspace/scratch/ffba608bf883/native_runtime/runtime/toolchain/bin/lean","-DwarningAsError=true","-j1","/home/runner/work/_temp/r91-offset-seven-wrap-two-run/modules/00-"+short+"/ImportedAudit.lean"]));
    if(stage==="compile"||stage==="audit")check(stage+" permitted axiom output",log.replace(/\s+/g," ").trim()==="'"+module+".physical_ten_seven_incoming' depends on axioms: [propext, Classical.choice, Quot.sound]");
  }
  check("exact endpoint axiom set",same(mr.axioms,{[module+".physical_ten_seven_incoming"]:["propext","Classical.choice","Quot.sound"]}));
  for(const name of ["FOUNDATION_COPY_RECEIPT.json","REPEAT_ZERO_COPY_RECEIPT.json","INCOMING_COPY_RECEIPT.json"]){
    const path="provenance/"+name,raw=text(prep+path),receipt=JSON.parse(raw);
    check(name+" reviewed projected receipt",sha(raw)===c.files[path].sha256&&utf8(raw).length===c.files[path].bytes);
    check(name+" no old compile/replay",receipt.native_processes===0&&receipt.dependency_compilations===0&&receipt.dependency_replays===0);
  }
  const runtime=json(base+"runtime-receipt.json");
  check("exact accepted runtime hydrated",runtime.status==="EXACT_ACCEPTED_RUNTIME_HYDRATED_NO_NATIVE_LAUNCH"&&runtime.artifact_id===17786433755&&runtime.bundle_sha256==="0afe2758510887ad4ed57fbe0e38e7be76732d550f2a0fc3e4ec44f650d87f80"&&runtime.manifest_sha256==="7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9"&&runtime.export_receipt_sha256===c.runtime.export_receipt_sha256);
  check("complete runtime file verification",runtime.records_verified===5145&&runtime.regular_files_verified===4672);
  check("runtime old failure and zero native preserved",runtime.source_workflow_catalogue_failure_preserved===true&&runtime.source_workflow_outcomes.outcomes.CATALOG_OUTCOME==="failure"&&runtime.native_processes_launched===0&&runtime.runtime_builds===0&&runtime.p196_compilations===0&&runtime.p196_replays===0);
  check("failed aggregate retained",root.status==="FAILED"&&root.failed_module==="P196.Direct196Nongrowth.ElevenFiveFourSeventeenNineIncoming"&&root.native_processes===4&&root.source_commit===actualCandidate.sha&&root.workflow_run==="51920695909");
  check("only first complete module accepted",root.accepted_modules.length===1&&root.accepted_modules[0].module===module);
  const rootRow={...root.accepted_modules[0]};delete rootRow.result_path;delete rootRow.result_sha256;
  check("aggregate prefix equals full module result",same(rootRow,mr)&&root.accepted_modules[0].result_sha256===file(mp+"result.json").sha256&&root.accepted_modules[0].result_path==="modules/00-"+short+"/result.json");
  const failed="r91-offset-seven-wrap-two-run/modules/01-ElevenFiveFourSeventeenNineIncoming/",fr=json(failed+"result.json"),fc=json(failed+"evidence/compile.json"),fl=text(failed+"evidence/compile.log");
  check("second module actual compile failure",fr.status==="FAILED"&&fc.status==="FAIL"&&fc.exit_code===1&&fc.source_sha256===c.modules[1].source_sha256&&fc.log_sha256===sha(fl));
  check("only four actual processes",fr.native_processes_total===4&&root.native_processes===4);
  check("failed second axiom output not admitted",fl.includes("180:56: error: omega could not prove the goal")&&fl.includes("184:56: error: omega could not prove the goal")&&fl.includes("sorryAx"));
  for(const path of [run+"work/P196/Direct196Nongrowth/ElevenFiveFourSeventeenNineIncoming.olean",failed+"evidence/replay.json",failed+"evidence/replay.log",failed+"evidence/audit.json",failed+"evidence/audit.log"])check("failed stage remains absent "+path,decoded.statuses[path]?.status==="ABSENT"&&!decoded.files[path]);
  check("new source failure bytes exact",text(run+"work/P196/Direct196Nongrowth/ElevenFiveFourSeventeenNineIncoming.lean")===p.files["sources/ElevenFiveFourSeventeenNineIncoming.lean.txt"].content);
  return {schema:"p196-root129-original-offset-seven-prefix-acceptance-v1",status:"ACCEPTED_ORIGINAL_FIRST_FULL1_AGGREGATE_FAILED",checks_passed:checks.length,checks,decoder_checks:decoded.checks,candidate:actualCandidate.sha,tree:actualCandidate.tree.sha,run:51920695909,job:160526983325,attempt:1,group:"five_four_ten_seven_incoming1",module,endpoints:mr.endpoints,source:pin(source),audit:pin(audit),object:{bytes:object.bytes,sha256:object.sha256},original_result:pin(text(mp+"result.json")),records:mr.records,axioms:mr.axioms,full_type_examples:mr.explicit_type_examples,original_log:originalLog,aggregate:{status:root.status,failed_module:root.failed_module,native_processes:4,accepted_modules:1},unaccepted_failure:{module:fr.module,compile:fc,compile_log:pin(fl),object_absent:true,replay_audit_not_reached:true},dependency_compilations:0,dependency_replays:0,original_provider_intake:{logs:1,archives:0},scope:"Only the complete original TenSeven full1 endpoint is accepted. Its actual A/E growth and U9 premises are retained. The later E17 module failed; no original196 entry or global recurrence is established."};
}
