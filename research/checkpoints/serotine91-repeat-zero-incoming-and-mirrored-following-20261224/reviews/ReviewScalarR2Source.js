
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


function reviewScalarR2(packetRawInput, refs){
 const P=JSON.parse(packetRawInput),checks=[],findings=[],body=x=>typeof x==="string"?x:x.content,memo=new Map();
 const id=s=>{if(memo.has(s))return memo.get(s);const b=utf8(s),r={bytes:b.length,sha256:sha256(b),git_blob:gitBlob(b)};memo.set(s,r);return r;};
 const ck=(ok,label,evidence)=>{if(!ok)throw Error(label);checks.push({status:"PASS",label,...(evidence===undefined?{}:{evidence})});};
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),f=n=>body(P.files[n]);
 const s=f("ElevenFiveFourFiveNextScalar.r2.lean.txt"),audit=f("ImportedAudit.lean.txt"),M=JSON.parse(f("ENDPOINTS.json")),recipe=JSON.parse(f("DELTA_RECIPE.json"));
 const oldPacket=JSON.parse(f("history/R1_SOURCE_PACKET.json")),old=body(oldPacket.files["ElevenFiveFourFiveNextScalar.lean.txt"]),oldReview=JSON.parse(f("history/R1_SOURCE_REVIEW.json"));
 ck(id(packetRawInput).git_blob==="76f1b627dcd1dd7c062f19d9c4dd0386f09df5f4"&&id(packetRawInput).bytes===813705&&id(packetRawInput).sha256==="17981c69378137aacb13b7d84918d81d93b7aac633c1bb5174e8cd9782575ce5","Complete exact R2 source packet");
 ck(Object.keys(P.files).length===18&&Object.keys(P.file_inventory).length===18,"All eighteen current and original-custody files");
 for(const[n,v]of Object.entries(P.files)){
  ck(!n.startsWith("/")&&!n.includes("\\")&&!n.split("/").some(p=>!p||p==="."||p===".."),"Safe packet path "+n);
  ck(same(id(body(v)),{bytes:v.bytes,sha256:v.sha256,git_blob:v.git_blob})&&same(id(body(v)),P.file_inventory[n]),"Whole exact packet member "+n);
 }
 ck(same(id(s),P.source)&&same(id(s),M.source)&&same(id(s),recipe.new_source)&&id(s).bytes===5586&&id(s).sha256==="97bbfbb023e36efde04df783c7056988641d0c38dfa9881606c946bc06e22001","Current source identity agrees across packet, metadata and exact recipe");
 ck(same(id(audit),P.audit)&&same(id(audit),M.audit)&&id(audit).bytes===1954&&id(audit).sha256==="7e14f02a8580d50b7ad1db873b2fc670d8e14bf35a435ffd9bd794505da95673","Unchanged complete full1 audit identity");
 ck(f("history/R1_SOURCE_PACKET.json")===refs.priorPacket&&f("history/R1_SOURCE_REVIEW.json")===refs.priorReview,"Previously held R1 source and independent review retained verbatim");
 ck(id(refs.priorPacket).git_blob==="5f3b185f40a67e3cd5f21a06fb81bdc2d6a408a2"&&id(refs.priorReview).git_blob==="fe9e02e6b7867920c170389461f2bbeadd214f55","Exact R1 source and review authorities");
 ck(same(id(old),recipe.old_source)&&id(old).sha256==="41abd5853e9e5dfc13da06b2ceb1c9a3c430134a79cc28d3ae42254a55911d80","The repaired baseline is the exact original R1 compiled source");
 ck(recipe.edits.length===2&&P.source_repair.exact_edit_count===2,"Exactly two proof-only edits");
 let forward=old;
 for(const edit of recipe.edits){
  if(edit.kind==="insert_before"){ck(forward.split(edit.anchor).length===2,"Unique inserted-helper anchor");forward=forward.replace(edit.anchor,edit.content+edit.anchor);}
  else if(edit.kind==="replace_once"){ck(forward.split(edit.old).length===2,"Unique classifier suffix replacement");forward=forward.replace(edit.old,edit.new);}
  else throw Error("Unexpected edit kind");
 }
 ck(forward===s,"Entire forward two-edit reconstruction exact");
 let backward=s;
 for(const edit of [...recipe.edits].reverse()){
  if(edit.kind==="insert_before"){ck(backward.split(edit.content+edit.anchor).length===2,"Unique inverse helper insertion");backward=backward.replace(edit.content+edit.anchor,edit.anchor);}
  else{ck(backward.split(edit.new).length===2,"Unique inverse classifier suffix");backward=backward.replace(edit.new,edit.old);}
 }
 ck(backward===old,"Entire inverse reconstruction returns exact original R1 bytes");
 const helper="private theorem value_of_add_eq (v b c : Nat) (h : v+b=c) :\n    v=c-b := by omega\n\n";
 ck(recipe.edits[0].content===helper&&s.includes(helper),"Only new helper is isolated Nat addition cancellation");
 const suffix="  all_goals\n    subst t\n    subst dt\n    have hrValue := value_of_add_eq _ _ _ hr\n    subst r\n    subst dr\n    have hqValue := value_of_add_eq _ _ _ hq\n    subst q\n    first | decide | omega\n";
 ck(recipe.edits[1].old==="  all_goals omega\n"&&recipe.edits[1].new===suffix,"Classifier keeps its exact branches and replaces only the broad final solver");
 const decl=(text,marker)=>{const i=text.indexOf(marker);if(i<0)throw Error("Missing declaration "+marker);const rest=text.slice(i),next=rest.slice(marker.length).search(/\n(?:private theorem|theorem|def|end) /);return (next<0?rest:rest.slice(0,marker.length+next)).trimEnd();};
 for(const name of ["mid_division","small_two_step_values","five_predecessor_q_values","following_q_bound"])
  ck(decl(s,"private theorem "+name)===decl(old,"private theorem "+name),"Unchanged complete earlier helper "+name);
 ck(decl(s,"def NineRows ")===decl(old,"def NineRows "),"NineRows definition and all nine correlated rows unchanged");
 const publicMarker="theorem following_nine_rows\n",publicStart=s.indexOf(publicMarker),publicOld=old.indexOf(publicMarker);
 ck(s.slice(publicStart)===old.slice(publicOld),"Entire public endpoint, proof, namespace ending and axiom print unchanged");
 const cls=decl(s,"private theorem nine_rows_of_allowed_q"),oldCls=decl(old,"private theorem nine_rows_of_allowed_q"),clsEnd=cls.indexOf(" := by\n");
 ck(cls.slice(0,clsEnd)===oldCls.slice(0,oldCls.indexOf(" := by\n")),"Private classifier statement retains every original assumption");
 ck(cls.slice(0,cls.indexOf("  all_goals\n"))===oldCls.slice(0,oldCls.indexOf("  all_goals omega")),"Whole original binary/three-way split prefix unchanged");
 ck(cls.includes("rcases hx with rfl | rfl | rfl <;>")&&(cls.match(/rcases h(?:eta|theta|phi)Cases with rfl \| rfl/g)||[]).length===3,"Only the pre-existing 3 times 2 times 2 times 2 branches");
 ck(cls.includes("have hrValue := value_of_add_eq _ _ _ hr")&&cls.includes("have hqValue := value_of_add_eq _ _ _ hq"),"Both cancellations use their actual retained add equations");
 ck(cls.includes("subst t\n    subst dt")&&cls.includes("subst r\n    subst dr")&&cls.includes("subst q\n    first | decide | omega"),"Defining values are substituted in acyclic order before the numeric goal check");
 ck(audit===body(oldPacket.files["ImportedAudit.lean.txt"])&&audit===oldReview.full_imported_audit,"Full literal audit remains identical to its previously reviewed original");
 ck(P.module==="P196.Direct196Nongrowth.ElevenFiveFourFiveNextScalar"&&M.module===P.module&&P.endpoints.length===1&&M.endpoints.length===1&&M.endpoints[0].name===P.endpoints[0],"Sole public module and endpoint remain exact");
 const publicHeader=s.slice(publicStart+publicMarker.length,s.indexOf(" := by\n",publicStart)),E=M.endpoints[0];
 ck(E.type===publicHeader,"Metadata public type is the complete current declaration");
 const rows=decl(s,"def NineRows ").split(" : Prop :=\n")[1],expanded=publicHeader.replace("    NineRows x t r q eta theta phi","    "+rows.trimStart());
 ck(E.expanded_type===expanded&&audit.includes("example\n"+expanded+" := by\n"),"All nine full rows are literally expanded in the audit");
 const auditHeader=audit.slice(0,audit.indexOf("example\n")),print="#print axioms "+P.endpoints[0]+"\n",example=audit.slice(audit.indexOf("example\n"),audit.indexOf("\n\n#print axioms")).trimEnd()+"\n";
 ck(audit===auditHeader+example+"\n"+print&&audit===auditHeader+example.trimEnd()+"\n\n"+print,"Both full1 audit renderers preserve exact bytes");
 ck(E.axiom_command.trim()===print.trim()&&(audit.match(/^example\b/gm)||[]).length===1&&(audit.match(/^#print axioms /gm)||[]).length===1,"One complete example and one exact public axiom print");
 ck(s.startsWith("import P196.Foundations.LychrelDigitSums\n")&&(s.match(/^import /gm)||[]).length===1,"Unchanged sole Foundation import");
 for(const option of ["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"])ck(s.includes("set_option "+option),"Unchanged source option "+option);
 const clean=s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
 ck(!/\b(?:sorry|admit|axiom|native_decide|unsafe|run_tac|elab|macro)\b/.test(clean)&&!s.includes("set_option linter"),"No proof bypass, linter suppression or replacement native computation");


 const failure=JSON.parse(f("history/R1_COMPLETE_FAILURE_CUSTODY.json")),run="r91-q5-nine-rows-r1-run/",ev=run+"modules/00-ElevenFiveFourFiveNextScalar/evidence/";
 ck(same(id(f("history/R1_COMPLETE_FAILURE_CUSTODY.json")),P.source_repair.original_complete_failure)&&id(f("history/R1_COMPLETE_FAILURE_CUSTODY.json")).git_blob==="f09389d7db03a154c953311551a8aa988050839a","Complete Root-preserved original failure packet is unchanged");
 ck(same(id(f("history/R1_ORIGINAL_JOB.log")),P.source_repair.original_raw_log)&&same(id(f("history/R1_ORIGINAL_JOB.log")),failure.raw_log),"Exact already-acquired original job log is retained without a new provider read");
 ck(failure.native_source_packet===id(refs.priorPacket).git_blob&&failure.original_candidate===P.source_repair.original_candidate,"Original failure is bound to the reviewed R1 packet and actual candidate");
 ck(Object.keys(failure.decoded.files).length===27&&Object.keys(failure.decoded.statuses).length===19&&failure.decoded.checks===312,"Original complete 27-file failure projection and 19 explicit absences remain recorded");
 for(const[n,v]of Object.entries(P.files).filter(([n])=>n.startsWith("original_r1/"))){
  const originalPath=n.slice("original_r1/".length),cached=failure.decoded.files[originalPath];
  ck(cached&&cached.text===body(v)&&cached.bytes===id(body(v)).bytes&&cached.sha256===id(body(v)).sha256,"Current failure-context file matches Root custody "+originalPath);
 }
 const compile=JSON.parse(f("original_r1/"+ev+"compile.json")),log=f("original_r1/"+ev+"compile.log"),result=JSON.parse(f("original_r1/"+run+"result.json"));
 ck(f("original_r1/"+run+"work/P196/Direct196Nongrowth/ElevenFiveFourFiveNextScalar.lean")===old,"Actual failed native source is exactly the R1 baseline");
 ck(compile.status==="FAIL"&&compile.exit_code===1&&compile.seconds===359.35025857&&log==="INTERNAL PANIC: out of memory\n"&&compile.log_sha256===id(log).sha256,"Exact R1 failure and unlocalized out-of-memory diagnostic");
 ck(compile.source_sha256===id(old).sha256&&compile.audit_source_sha256===id(audit).sha256,"Original failed compile receipt binds unchanged source and full audit");
 ck(same(compile.limits,{memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200})&&compile.LEAN_NUM_THREADS==="1","Original resource limits and single thread are preserved as historical data");
 ck(result.source_commit==="ff046bcb165d6ea0e86ea4065ea77744e1473414"&&result.workflow_run==="51903096082"&&result.native_processes===1&&result.accepted_modules.length===0,"Actual R1 run/head, one failed process and no accepted prefix");
 for(const path of [run+"work/P196/Direct196Nongrowth/ElevenFiveFourFiveNextScalar.olean",ev+"replay.json",ev+"audit.json",run+"modules/01-ElevenFiveFourFiveNextPhysical/evidence/compile.json"])
  ck(failure.decoded.statuses[path]?.status==="ABSENT","Actual absent object or unrun stage "+path);
 ck(P.source_repair.original_error_location===null&&P.source_repair.performance_improvement_verified===false,"No original failure-location or repaired-performance claim");
 ck(P.source_repair.prior_distinct_run===51898797312&&P.source_repair.prior_distinct_seconds===417.927899204,"Earlier R0 heartbeat timeout remains separate from R1 out of memory");
 ck(Object.values(P.execution).every(x=>x===0)&&P.independent_review.status==="PENDING"&&P.publication.ref_mutations===0,"Source-author packet makes no native, provider, acceptance or ref claim");
 findings.push(
 {id:"S1",finding:"The complete current source differs from the actual failed R1 source by exactly the two recorded edits; the inverse reconstructs every original byte."},
 {id:"S2",finding:"The new helper proves only v+b=c -> v=c-b over Nat. The add equation supplies the bound needed for truncated subtraction, so no unsupported subtraction premise is introduced."},
 {id:"S3",finding:"The classifier keeps all original parameters, hypotheses, three-way x split and three binary carry splits. Its existing twenty-four branches are unchanged; no new assignment search was performed."},
 {id:"S4",finding:"After each original case split, ht determines t, and hdt determines dt. The r cancellation uses the original hr relation, so its right side contains no r; substitution is acyclic."},
 {id:"S5",finding:"The original hdr determines dr after r is substituted. The q cancellation then uses hq with a right side independent of q, allowing the final substitution without a replacement value."},
 {id:"S6",finding:"After these substitutions the unfolded NineRows target contains only the fixed numerals from the existing branch. Ordinary decide proves a true numeric target; the omega alternative retains the original hypotheses for impossible branches."},
 {id:"S7",finding:"No assumption is removed by this source edit. In particular the back-carry bounds, additive balances, allowed-Q cover and remainder identities remain in the private classifier statement."},
 {id:"S8",finding:"NineRows, the original three arithmetic helpers, following_q_bound, the complete public declaration and its proof, and the original full imported audit are byte-identical."},
 {id:"S9",finding:"The metadata records the exact repaired source and unchanged audit. Its full expanded type reproduces all nine original correlated rows and the complete current public premise block."},
 {id:"S10",finding:"The source keeps the original Foundation-only import, four-million-heartbeat setting and other lexical controls. It adds no unsafe mechanism, custom elaborator, linter suppression or native decision procedure."},
 {id:"S11",finding:"The actual R1 log reports only INTERNAL PANIC: out of memory, after 359.35025857 seconds. No declaration or tactic position is supplied; this proof-architecture change does not localize that failure."},
 {id:"S12",finding:"The earlier R0 heartbeat timeout is separately preserved. The complete R1 failure projection retains the exact failed source/audit/log/receipt, absent object, unrun replay/audit and unstarted physical module."},
 {id:"S13",finding:"The current verdict is an independent proof-delta/API review. Compilation, replay, full audit acceptance and any performance improvement remain unverified; no native or original-provider action was taken."}
 );
 return {schema:"p196-independent-scalar-nine-r2-source-delta-review-v1",
 status:"PASS_EXACT_TWO_PROOF_EDITS_PUBLIC_FULL1_UNCHANGED_NATIVE_PENDING",
 reviewer:"/root/support_witness_lean",source_author:"/root/verification_route",architecture_proposer:"/root",
 module:P.module,endpoints:P.endpoints,packet:id(packetRawInput),source:id(s),audit:id(audit),old_source:id(old),
 prior_source_packet:id(refs.priorPacket),prior_source_review:id(refs.priorReview),
 check_count:checks.length,checks,mathematical_finding_count:findings.length,mathematical_findings:findings,
 reviewed_public_type:publicHeader,full_imported_audit:audit,inverse_delta:recipe,
 original_failure:{packet:id(f("history/R1_COMPLETE_FAILURE_CUSTODY.json")),raw_job_log:id(f("history/R1_ORIGINAL_JOB.log")),run:51903096082,job:160470932308,candidate:result.source_commit,compile,compile_log:log,accepted_prefix:[],source_location:null},
 public_statement_unchanged:true,public_proof_unchanged:true,full_audit_unchanged:true,correction_requested:false,
 execution:{javascript_exact_byte_checks:true,new_assignment_search:0,host_calls:0,python_runs:0,native_runs:0,old_native_runs:0,provider_archive_acquisitions:0,provider_job_log_acquisitions:0,ref_mutations:0},
 limitations:["No repaired native compilation or performance success is claimed.","Only already-preserved immutable original custody was read; no original intake was repeated.","The original unlocalized out-of-memory diagnostic is not attributed to a specific helper."],
 validation_program:refs.program};
}

