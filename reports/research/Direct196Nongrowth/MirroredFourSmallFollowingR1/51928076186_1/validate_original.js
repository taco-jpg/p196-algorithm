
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


function validateOriginalMirroredFourR1(decoded,controller,meta){
 const checks=[],ck=(name,ok)=>{checks.push({name,pass:!!ok});if(!ok)throw Error(name);};
 const base="r91-mirrored-four-small-following-r1-",root=base+"run/",leaf="ElevenFiveFourMirroredFourSmallFollowing",module="P196.Direct196Nongrowth."+leaf,dir=root+"modules/00-"+leaf+"/";
 const file=path=>{ck("Present "+path,!!decoded.files[path]);return decoded.files[path];};
 const json=path=>JSON.parse(file(path).text),hash=s=>sha256(utf8(s));
 const prepared=JSON.parse(controller.expected_prepared_control.content),target=prepared.modules[0];
 ck("Exact one full3 target",prepared.modules.length===1&&target.module===module&&target.endpoints.length===3&&target.type_examples.length===3);
 ck("Prepared full-source R1 pin",target.source_sha256==="0e4a660b80a1f16add7505e270e7c56422a03d8716d94d092f1291847c85f28e");
 for(const path of ["prepare/packet/control.json","preflight/control.json","run/control.json"])ck("Whole frozen control "+path,canon(json(base+path))===canon(prepared));
 ck("Whole frozen module control",canon(json(dir+"evidence/control.json"))===canon(target));
 for(const path of [base+"prepare/packet/work/P196/Direct196Nongrowth/"+leaf+".lean",root+"work/P196/Direct196Nongrowth/"+leaf+".lean"]){
  const f=file(path);ck("Original source exact "+path,f.text===controller.files["sources/"+leaf+".lean.txt"].content&&f.sha256===target.source_sha256&&f.bytes===target.source_bytes);
 }
 for(const path of [base+"prepare/packet/audits/"+leaf+".lean.txt",dir+"ImportedAudit.lean"]){
  const f=file(path);ck("Original full3 audit exact "+path,f.text===controller.files["audits/"+leaf+".lean.txt"].content&&f.sha256===target.audit_sha256&&f.bytes===target.audit_bytes);
 }
 ck("Original source authority input exact",file(base+"prepare/packet/provenance/input.json").text===controller.files["input.json"].content);
 ck("Original Foundation origin exact",file(base+"prepare/packet/provenance/FOUNDATION_ORIGIN.json").text===controller.files["FOUNDATION_ORIGIN.json"].content);
 const pre=json(base+"prepare/preparation.json"),pf=json(base+"preflight/result.json"),agg=json(root+"result.json"),m=json(dir+"result.json"),outcome=json(base+"job-outcomes.json");
 for(const [label,x]of [["preparation",pre],["module",m],["aggregate",agg],["outcome",outcome]]){
  ck("Actual candidate "+label,x.source_commit===meta.candidate);
  ck("Actual original run "+label,String(x.workflow_run)===String(meta.run));
 }
 ck("Actual attempt1 and branch",String(outcome.workflow_attempt)==="1"&&outcome.branch===controller.branch&&outcome.repository==="taco-jpg/p196-algorithm");
 ck("All three actual workflow stages passed",Object.values(outcome.outcomes).length===3&&Object.values(outcome.outcomes).every(x=>x==="success"));
 ck("Preparation binds current manifest/control",pre.control_sha256===controller.expected_prepared_control.sha256&&pre.payload_manifest_sha256===controller.manifest.sha256);
 ck("Preparation contains only new target",canon(pre.modules)===canon([module]));
 ck("Preparation no native or proof archive",pre.native_processes===0&&pre.dependency_compilations===0&&pre.dependency_replays===0&&pre.provider_proof_archives_downloaded===0);
 ck("Preflight no acceptance/native",pf.status==="PREPARED_ONLY"&&pf.native_processes===0&&pf.accepted_modules.length===0);
 ck("Preflight preserves all full3 endpoints",canon(pf.endpoints)===canon(target.endpoints));
 ck("Actual module strict three-stage success",m.status==="STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_TYPE_AXIOM_AUDIT_PASS"&&m.module===module&&m.native_processes===3);
 ck("Aggregate one accepted module",agg.status==="ONE_MODULE_THREE_ENDPOINTS_PASS"&&agg.accepted_modules.length===1&&agg.native_processes===3);
 ck("Aggregate full endpoints exact",canon(agg.endpoints)===canon(target.endpoints)&&canon(m.endpoints)===canon(target.endpoints));
 ck("Original explicit full types unchanged",m.full_type_examples===3&&canon(m.explicit_type_examples)===canon(target.type_examples));
 ck("Module source/audit/control pins exact",m.source_sha256===target.source_sha256&&m.audit_sha256===target.audit_sha256&&m.control_sha256===controller.expected_prepared_control.sha256);
 ck("Module actual driver pin",m.driver_sha256===controller.files[controller.driver].sha256);
 ck("Actual source and independent delta authority",m.original_source_packet_blob==="32e72832f2428b3faef9a7eb6c128faf2f9e5e34"&&m.independent_source_review_blob==="b26a7efd00de3aaac34c852ade35bc49313d03a9");
 const {result_path,result_sha256,...aggregateModule}=agg.accepted_modules[0];
 ck("Aggregate embeds exact module result",canon(aggregateModule)===canon(m));
 ck("Aggregate points to exact original result",result_path==="modules/00-"+leaf+"/result.json"&&result_sha256===file(dir+"result.json").sha256);
 ck("Original dependencies never rerun",m.dependency_compilations===0&&m.dependency_replays===0&&agg.dependency_compilations===0&&agg.dependency_replays===0);
 const dep=json(dir+"evidence/dependency-reuse.json");
 ck("Only exact accepted Foundation reused",canon(dep.original_dependencies)===canon(prepared.dependencies)&&Object.keys(dep.original_dependencies).length===1&&dep.accepted_prior_targets.length===0);
 ck("Dependency reuse no native",dep.dependency_compilations===0&&dep.dependency_replays===0);

 const objectPath=root+"work/P196/Direct196Nongrowth/"+leaf+".olean",object=file(objectPath),bytes=[];
 for(const chunk of object.base64_chunks)for(const x of b64decode(chunk))bytes.push(x);
 ck("Original object full bytes",bytes.length===object.bytes&&sha256(bytes)===object.sha256);
 ck("Object agrees with native module",m.object_bytes===bytes.length&&m.object_sha256===object.sha256);
 const objectGit=gitBlob(bytes),records=[];
 const work="/home/runner/work/_temp/"+base+"run/work",nativeDir="/home/runner/work/_temp/"+base+"run/modules/00-"+leaf;
 const compiler="/workspace/scratch/ffba608bf883/native_runtime/runtime/toolchain/bin/lean",checker="/workspace/scratch/ffba608bf883/native_runtime/runtime/checker/.lake/build/bin/lean4checker";
 const commands={compile:[compiler,"-DwarningAsError=true","-j1","-o",work+"/P196/Direct196Nongrowth/"+leaf+".olean",work+"/P196/Direct196Nongrowth/"+leaf+".lean"],replay:[checker,"-v",module],audit:[compiler,"-DwarningAsError=true","-j1",nativeDir+"/ImportedAudit.lean"]};
 ck("Exactly three original records",m.records.length===3);
 for(const [i,stage]of ["compile","replay","audit"].entries()){
  const r=json(dir+"evidence/"+stage+".json"),log=file(dir+"evidence/"+stage+".log");
  ck("Exact aggregate record "+stage,canon(r)===canon(m.records[i]));
  ck("Original stage success "+stage,r.stage===stage&&r.status==="PASS"&&r.exit_code===0);
  ck("Original command "+stage,canon(r.command)===canon(commands[stage]));
  ck("Same isolated context "+stage,r.cwd===work&&r.LEAN_PATH===work&&r.LEAN_NUM_THREADS==="1");
  ck("Same source and full audit "+stage,r.source_sha256===target.source_sha256&&r.audit_source_sha256===target.audit_sha256);
  ck("Same bounded resources "+stage,canon(r.limits)===canon({memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200}));
  ck("Original measured execution "+stage,typeof r.seconds==="number"&&r.seconds>=0&&r.seconds<=1200);
  ck("Original exact log "+stage,r.log_sha256===log.sha256&&hash(log.text)===log.sha256);
  ck("Same original object after "+stage,r.object_sha256===object.sha256&&r.object_bytes===object.bytes);
  if(stage!=="compile")ck("Original object supplied to "+stage,r.input_object_sha256===object.sha256);
  ck("Original copied dependency receipt "+stage,r.dependency_reuse_sha256===file(dir+"evidence/dependency-reuse.json").sha256);
  ck("No admitted axiom in original output "+stage,!/\bsorryAx\b|\badmit\b/.test(log.text));
  records.push(r);
 }
 const parsed={};
 for(const x of file(dir+"evidence/audit.log").text.matchAll(/'([^']+)' depends on axioms:\s*\[([\s\S]*?)\]/g)){
  ck("Unique imported axiom query "+x[1],!parsed[x[1]]);
  parsed[x[1]]=x[2].split(",").map(s=>s.trim()).filter(Boolean);
 }
 ck("All three imported axiom reports exact",canon(parsed)===canon(m.axioms)&&Object.keys(parsed).length===3);
 for(const endpoint of target.endpoints)ck("Only permitted axioms "+endpoint,!!parsed[endpoint]&&parsed[endpoint].every(x=>["propext","Classical.choice","Quot.sound"].includes(x)));
 const rt=json(base+"runtime-receipt.json");
 ck("Exact original runtime identity",rt.artifact_id===17786433755&&rt.bundle_sha256==="0afe2758510887ad4ed57fbe0e38e7be76732d550f2a0fc3e4ec44f650d87f80"&&rt.manifest_sha256===prepared.runtime.manifest_sha256&&rt.export_receipt_sha256===prepared.runtime.export_receipt_sha256);
 ck("Complete runtime inventory",rt.records_verified===5145&&rt.regular_files_verified===4672);
 ck("Runtime restored without proofs or builds",rt.native_processes_launched===0&&rt.runtime_builds===0&&rt.p196_compilations===0&&rt.p196_replays===0&&rt.proof_acceptance_credit===0);
 ck("Historical runtime catalogue failure preserved",rt.source_workflow_catalogue_failure_preserved===true&&rt.source_workflow_outcomes.outcomes.CATALOG_OUTCOME==="failure");
 const copy=json(base+"prepare/packet/provenance/FOUNDATION_COPY_RECEIPT.json");
 ck("Original Foundation carrier and zero native",copy.carrier==="17b2cf7b36f12dc5536cda75ca7510ac842755c3"&&copy.native_processes===0&&copy.dependency_compilations===0&&copy.dependency_replays===0&&copy.provider_proof_archives_downloaded===0);
 const foundation=prepared.dependencies["P196.Foundations.LychrelDigitSums"];
 const expected=[[".lean",218799,foundation.source_sha256],[".olean",13922984,foundation.object_sha256],[".trace",24198,foundation.trace_sha256]];
 ck("All three original Foundation files",copy.files.length===3);
 for(const [suffix,n,sha]of expected){const f=copy.files.find(x=>x.suffix===suffix);ck("Exact Foundation "+suffix,!!f&&f.bytes===n&&f.sha256===sha);}
 ck("Complete thirty-one-member ordered inventory",canon(decoded.footer.members.map(x=>x.path))===canon(meta.expected_paths)&&decoded.footer.members.length===31);
 ck("Thirty original members and optional trace absence",Object.keys(decoded.files).length===30&&Object.keys(decoded.statuses).length===1&&decoded.statuses[root+"work/P196/Direct196Nongrowth/"+leaf+".trace"]?.status==="ABSENT");
 ck("Original intake counters",meta.log.original_log_acquisitions===1&&meta.log.original_archive_acquisitions===0);
 ck("Artifact metadata actual original source",meta.artifact.workflow_run.id===meta.run&&meta.artifact.workflow_run.head_sha===meta.candidate&&meta.artifact.workflow_run.head_branch===controller.branch);
 ck("No archive acquisition",meta.archive_acquisitions===0);
 return{schema:"p196-mirrored-four-r1-original-acceptance-v1",status:"ORIGINAL_STRICT_COMPILE_SAME_OBJECT_REPLAY_FULL3_AUDIT_PASS",candidate:meta.candidate,tree:meta.tree,run:meta.run,job:meta.job,attempt:1,accepted_increment:1,accepted_total:171,module,endpoints:target.endpoints,source:{bytes:target.source_bytes,sha256:target.source_sha256,git_blob:controller.files["sources/"+leaf+".lean.txt"].git_blob},audit:{bytes:target.audit_bytes,sha256:target.audit_sha256,git_blob:controller.files["audits/"+leaf+".lean.txt"].git_blob},object:{bytes:object.bytes,sha256:object.sha256,git_blob:objectGit},module_result:m,module_result_sha256:file(dir+"result.json").sha256,records,axioms:parsed,original_log:meta.log,artifact_metadata:meta.artifact,original_log_acquisitions:1,original_archive_acquisitions:0,decoder_checks:decoded.checks,root_check_count:checks.length,root_checks:checks,limits:{memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200,threads:1},source_review:"b26a7efd00de3aaac34c852ade35bc49313d03a9",controller_review:"e1463d4245d227f28755b10a9be505a894bc7334",root_binding:"020b4679bd22aee14313e330f6a7d8938cc65615",original_failure_preserved:"362b41db38326f9011aa86871f7c6d77d09f7e6e",mathematical_scope:"Original complete full3 interfaces retained: small U2/3/4 restriction; exact six mirrored rows; actual E growth excludes only U2 and keeps the five other rows plus all E0/9 and E1/10 alternatives.",global_P196_status:"UNDECIDED"};
}
