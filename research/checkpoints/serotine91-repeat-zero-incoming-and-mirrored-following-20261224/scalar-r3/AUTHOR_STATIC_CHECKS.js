
function utf8(s){const a=[];for(const c of s){const n=c.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>6),128|(n&63));else if(n<65536)a.push(224|(n>>12),128|((n>>6)&63),128|(n&63));else a.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return a;}
function b64decode(s){const tab="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",a=[];let n=0,b=0;for(const c of s){const v=tab.indexOf(c);if(v<0)continue;n=(n<<6)|v;b+=6;if(b>=8){b-=8;a.push((n>>b)&255);}}return a;}
function padded(a){const z=a.slice(),n=z.length;z.push(128);while(z.length%64!==56)z.push(0);const h=Math.floor(n/536870912),l=(n*8)>>>0;for(let i=3;i>=0;i--)z.push((h>>>(i*8))&255);for(let i=3;i>=0;i--)z.push((l>>>(i*8))&255);return z;}
const hex32=n=>(n>>>0).toString(16).padStart(8,"0"),rotr=(n,k)=>(n>>>k)|(n<<(32-k));
function sha256(a){const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];let H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];const z=padded(a);for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+4*i]<<24)|(z[o+4*i+1]<<16)|(z[o+4*i+2]<<8)|z[o+4*i+3];for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(rotr(x,7)^rotr(x,18)^(x>>>3))+w[i-7]+(rotr(y,17)^rotr(y,19)^(y>>>10)))|0;}let [a,b,c,d,e,f,g,h]=H;for(let i=0;i<64;i++){const t1=(h+(rotr(e,6)^rotr(e,11)^rotr(e,25))+((e&f)^(~e&g))+K[i]+w[i])|0,t2=((rotr(a,2)^rotr(a,13)^rotr(a,22))+((a&b)^(a&c)^(b&c)))|0;h=g;g=f;f=e;e=(d+t1)|0;d=c;c=b;b=a;a=(t1+t2)|0;}H=H.map((v,i)=>(v+[a,b,c,d,e,f,g,h][i])|0);}return H.map(hex32).join("");}
function sha1(a){let H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];const z=padded(a),rol=(x,n)=>(x<<n)|(x>>>(32-n));for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+i*4]<<24)|(z[o+i*4+1]<<16)|(z[o+i*4+2]<<8)|z[o+i*4+3];for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[a,b,c,d,e]=H;for(let i=0;i<80;i++){const f=i<20?((b&c)|(~b&d)):i<40?(b^c^d):i<60?((b&c)|(b&d)|(c&d)):(b^c^d),k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6,t=(rol(a,5)+f+e+k+w[i])|0;e=d;d=c;c=rol(b,30);b=a;a=t;}H=H.map((x,i)=>(x+[a,b,c,d,e][i])|0);}return H.map(hex32).join("");}
function gitBlob(a){return sha1([...utf8("blob "+a.length+"\0"),...a]);}

function verifyScalarR3(packet) {
 const checks=[],check=(b,n)=>{if(!b)throw Error(n);checks.push(n);};
 const body=r=>typeof r==="string"?r:r.content;
 const P=s=>{const b=utf8(s);return {bytes:b.length,sha256:sha256(b),git_blob:gitBlob(b)};};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const files=packet.files,source=body(files["ElevenFiveFourFiveNextScalar.r3.lean.txt"]),audit=body(files["ImportedAudit.lean.txt"]);
 const priorRaw=body(files["history/R2_SOURCE_PACKET.json"]),prior=JSON.parse(priorRaw);
 const old=body(prior.files["ElevenFiveFourFiveNextScalar.r2.lean.txt"]),oldAudit=body(prior.files["ImportedAudit.lean.txt"]);
 const meta=JSON.parse(body(files["ENDPOINTS.json"])),oldMeta=JSON.parse(body(prior.files["ENDPOINTS.json"]));
 const recipe=JSON.parse(body(files["DELTA_RECIPE.json"])),trace=JSON.parse(body(files["CASE_TRACE.json"]));
 check(P(priorRaw).git_blob==="76f1b627dcd1dd7c062f19d9c4dd0386f09df5f4","Exact reviewed R2 source packet retained");
 check(P(old).git_blob==="8c548426572358c3fd57a16c54b74c5338bd8e28"&&P(old).bytes===5586,"Exact actual R2 source baseline");
 check(P(source).git_blob==="b1fb81bde5555d1183cd2c47e604611a5467e828"&&P(source).bytes===12953,"Exact frozen R3 source");
 check(eq(P(source),packet.source)&&eq(P(audit),packet.audit),"Current source/audit top-level identities");
 check(audit===oldAudit&&P(audit).git_blob==="70c9c0dc7b647eeff15a22656d67583b267a38e7","Full literal 1954-byte audit unchanged");
 check(eq(meta.source,P(source))&&eq(meta.audit,P(audit)),"Metadata exact current source/audit pins");
 check(eq(meta.endpoints,oldMeta.endpoints)&&meta.module===oldMeta.module,"Entire full public endpoint metadata unchanged");
 check(meta.public_type_changed===false&&meta.public_proof_changed===false&&meta.full_literal_audit_changed===false,"No public statement/proof/audit change claimed");
 check(source.slice(source.indexOf("theorem following_nine_rows\n"))===old.slice(old.indexOf("theorem following_nine_rows\n")),"Whole public theorem header/body/end/axiom command byte-exact");
 function decls(text){const out={},re=/^(?:private )?(?:theorem|def) ([A-Za-z_][A-Za-z_0-9]*)\b/gm,m=[...text.matchAll(re)];for(let i=0;i<m.length;i++)out[m[i][1]]=text.slice(m[i].index,i+1<m.length?m[i+1].index:text.length);return out;}
 const od=decls(old),nd=decls(source);
 for(const n of ["mid_division","small_two_step_values","five_predecessor_q_values","NineRows","following_q_bound"]){
  check(nd[n]===od[n],"Exact earlier declaration "+n);
 }
 check(nd.value_of_add_eq.trimEnd()===od.value_of_add_eq.trimEnd(),"Existing three-variable subtraction helper unchanged");
 const oldClass=od.nine_rows_of_allowed_q,newClass=nd.nine_rows_of_allowed_q;
 const oh=oldClass.slice(0,oldClass.indexOf(" := by\n")),nh=newClass.slice(0,newClass.indexOf(" := by\n"));
 check(nh.replace("(_hrbound : r≤18)","(hrbound : r≤18)")===oh,"Private classifier header differs only by unused-binder alpha-renaming");
 check(newClass.includes("(_hrbound : r≤18)")&&!newClass.includes("(hrbound : r≤18)"),"Private unused bound deliberately retains the same premise");
 const added=["scalar_bit_cases","allowed_q_not_small","allowed_q_not_seven_eight","allowed_q_not_ten_twelve","allowed_q_not_large","nine_rows_two_zero","nine_rows_two_one","nine_rows_three_zero","nine_rows_three_one","nine_rows_four_zero","nine_rows_four_one"];
 check(eq(Object.keys(nd).filter(n=>!Object.hasOwn(od,n)),added),"Exactly eleven new private scalar helpers");
 for(const n of added)check(nd[n].startsWith("private theorem "+n+"\n")||nd[n].startsWith("private theorem "+n+" ("),"New helper remains private "+n);
 check(recipe.edits.length===1,"Single explicit replacement region for inverse");
 const e=recipe.edits[0];
 check(old.slice(e.offset_utf16,e.offset_utf16+e.before.length)===e.before,"Exact original private block at recorded offset");
 check(old.slice(0,e.offset_utf16)+e.after+old.slice(e.offset_utf16+e.before.length)===source,"Exact forward source construction");
 check(source.slice(e.offset_utf16,e.offset_utf16+e.after.length)===e.after,"Exact replacement block at same offset");
 check(source.slice(0,e.offset_utf16)+e.before+source.slice(e.offset_utf16+e.after.length)===old,"Exact inverse recovers whole actual R2 source");
 check(eq(recipe.baseline_source,P(old))&&eq(recipe.current_source,P(source)),"Inverse pins actual old/new bytes");
 check(eq((source.match(/^import .+$/gm)||[]),["import P196.Foundations.LychrelDigitSums"]),"Literal Foundation-only import unchanged");
 check(eq(source.match(/^set_option .+$/gm),old.match(/^set_option .+$/gm)),"All source resource/elaboration options unchanged");
 check(source.includes("set_option maxHeartbeats 4000000"),"Four-million-heartbeat source limit unchanged");
 check(!/\b(?:sorry|admit|axiom|unsafe|partial|native_decide|by_contra|implemented_by)\b/.test(source),"No trusted escape or unavailable by_contra introduced");
 check(!source.includes("unfold NineRows")&&!source.includes("first | decide | omega")&&!source.includes("all_goals"),"Global NineRows unfolding and tactic fallthrough removed");
 const constructorLines=source.split("\n").filter(l=>l.trim().startsWith("exact Or."));
 check(constructorLines.length===9,"Exactly nine direct row constructions");
 constructorLines.forEach((line,i)=>{
  check((line.match(/Or\.inr/g)||[]).length===i&&((line.match(/Or\.inl/g)||[]).length===(i<8?1:0)),"Direct disjunct constructor path "+(i+1));
  check((line.match(/\brfl\b/g)||[]).length===7,"Seven explicit row equalities "+(i+1));
  check([...line].filter(c=>c==="(").length===[...line].filter(c=>c===")").length,"Balanced constructor term "+(i+1));
 });
 const qEq=[...source.matchAll(/have hq[A-Za-z]+ : q=(\d+) := value_of_add_eq q (\d+) (\d+) hq/g)];
 check(qEq.length===20,"Twenty closed addition-equation q substitutions");
 for(const m of qEq)check(Number(m[3])-Number(m[2])===Number(m[1])&&[10,20].includes(Number(m[2])),"Closed q subtraction "+m[1]+" from "+m[3]+" minus "+m[2]);
 check(source.includes("have hrNine : r=9 := value_of_add_eq r 10 19 hr"),"The t=9 case uses its actual r+10=19 balance");
 check((source.match(/\(by decide\)/g)||[]).length===6&&!source.includes("first |"),"Only six closed small-numeral decide arguments remain");

 const rows=[...od.NineRows.matchAll(/\(x=(\d+) ∧ t=(\d+) ∧ r=(\d+) ∧ q=(\d+) ∧ eta=(\d+) ∧ theta=(\d+) ∧ phi=(\d+)\)/g)].map(m=>m.slice(1).map(Number));
 check(rows.length===9,"The preserved NineRows definition has exactly its original nine literal rows");
 check(trace.cases.length===24&&trace.survivor_count===9,"Only the existing twenty-four classifier cuts are cross-checked");
 const pairs=[[2,0,4,0],[2,1,5,0],[3,0,6,0],[3,1,7,0],[4,0,8,0],[4,1,9,1]];
 const seen=new Set(),survivors=[];
 for(const c of trace.cases){
  check(pairs.some(p=>eq(p,[c.x,c.eta,c.t,c.dt]))&&[0,1].includes(c.theta)&&[0,1].includes(c.phi),"Exact six-pair proof cut "+[c.x,c.eta,c.theta,c.phi].join("/"));
  const id=[c.x,c.eta,c.theta,c.phi].join("/");check(!seen.has(id),"Unique original proof cut "+id);seen.add(id);
  check(c.t===2*c.x+c.eta&&c.dt===Math.floor((c.t+1)/10)&&c.r+10*c.dt===2*c.t+1+c.theta&&c.dr===Math.floor(c.r/10)&&c.q+10*(c.dr+1)===2*c.r+c.phi,"Exact original scalar equations "+id);
  let expected=c.t+c.theta>9?"T_back_balance":c.r+c.phi<10?"R_back_balance":c.q<=3?"allowed_q_not_small":[7,8].includes(c.q)?"allowed_q_not_seven_eight":[10,11,12].includes(c.q)?"allowed_q_not_ten_twelve":c.q>=16?"allowed_q_not_large":"surviving_NineRows_constructor";
  check(c.reason===expected,"Exact proof disposition "+id);
  if(expected==="surviving_NineRows_constructor"){
   const r=[c.x,c.t,c.r,c.q,c.eta,c.theta,c.phi];
   check(rows.some(row=>eq(row,r))&&[4,5,6,9,13,14,15].includes(c.q),"Survivor is an original displayed row "+id);
   survivors.push(r);
  }
 }
 check(eq(survivors,rows),"All nine rows survive in the original displayed order");
 check((audit.match(/^example\b/gm)||[]).length===1&&(audit.match(/^#print axioms /gm)||[]).length===1,"Exactly one full literal imported type and axiom command");
 check(audit.includes(meta.endpoints[0].expanded_type.trim())&&audit.includes(meta.endpoints[0].axiom_command),"Expanded public type and exact axiom command retained");
 const custRaw=body(files["history/R2_COMPLETE_FAILURE_CUSTODY.json"]),cust=JSON.parse(custRaw);
 check(P(custRaw).git_blob==="4257044c1f08d026ff0a929d3107fbcab1319a91","Complete original R2 failure custody preserved");
 check(cust.status==="EXACT_ORIGINAL_NATIVE_OOM"&&cust.binding.status==="EXACT_ORIGINAL_SCALAR_OOM_NO_ACCEPTED_PREFIX","Original observed R2 status retained");
 const b=cust.binding;
 check(b.candidate==="f2a80c2028ac6ea1f9fd0f2d96353f3f6e2a2d37"&&b.run===51909382398&&b.job===160490909367&&b.attempt===1,"Original R2 candidate/run/job/attempt");
 check(b.literal_diagnostic==="INTERNAL PANIC: out of memory\n"&&b.missing_declaration_position===true&&b.claimed_failure_location===null,"Original memory panic has no inferred declaration location");
 check(b.compile.stage==="compile"&&b.compile.status==="FAIL"&&b.compile.exit_code===1&&Math.abs(b.compile.seconds-240.56886520400002)<1e-12,"Exact original failed compile receipt and measured duration");
 check(b.compile.source_sha256===P(old).sha256&&b.compile.audit_source_sha256===P(audit).sha256,"Actual failed source/audit bound to unchanged API baseline");
 check(eq(b.compile.limits,{memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200})&&b.compile.LEAN_NUM_THREADS==="1","Original fixed memory/CPU/wall/thread limits");
 check(b.compile.command.includes("-DwarningAsError=true")&&b.compile.command.includes("-j1"),"Original strict compiler command retained");
 check(!Object.hasOwn(b.compile,"object_sha256")&&cust.accepted_prefix.length===0&&b.new_native_executions===1&&b.old_native_executions===0,"No original object or accepted prefix; one real new compile");
 check(b.prepared_result_counter_note.includes("PREPARED_ONLY")&&b.original_log_acquisitions===1&&b.original_archive_acquisitions===0,"Prepared snapshot and actual native count kept distinct; acquisition history unchanged");
 check(Object.keys(cust.original).length===27&&Object.keys(cust.original_absent_members).length===19,"Full original 27 present and 19 absent outcomes retained");
 for(const [path,rec]of Object.entries(cust.original)){
  const p=P(rec.content);check(p.bytes===rec.bytes&&p.sha256===rec.sha256&&p.git_blob===rec.git_blob,"Exact original R2 raw member "+path);
 }
 const prefix="r91-q5-nine-rows-r2-run/";
 check(cust.original[prefix+"work/P196/Direct196Nongrowth/ElevenFiveFourFiveNextScalar.lean"].content===old,"Actual failed work source equals exact R2 baseline");
 check(cust.original[prefix+"modules/00-ElevenFiveFourFiveNextScalar/ImportedAudit.lean"].content===audit,"Actual intended scalar audit remains exact");
 check(cust.original[prefix+"modules/00-ElevenFiveFourFiveNextScalar/evidence/compile.log"].content===b.literal_diagnostic,"Literal failed native log retained exactly");
 check(P(body(files["history/R0_COMPLETE_FAILURE_CUSTODY.json"])).git_blob==="69e70438e6ae196f1e1567c641f43e8366455eff","Full earlier R0 heartbeat-timeout custody preserved");
 check(P(body(prior.files["history/R1_COMPLETE_FAILURE_CUSTODY.json"])).git_blob==="f09389d7db03a154c953311551a8aa988050839a","Full earlier R1 unlocalized OOM custody preserved inside the exact prior packet");
 check(P(body(files["history/R2_PREPARATION_METADATA_FAILURE.log"])).git_blob==="6cc051b8e6c98354c26908cb9f0967341c099d98","Separate preparation-only metadata failure preserved");
 check(P(body(files["history/R2_SOURCE_REVIEW.json"])).git_blob==="33aed5a6765dc7ad013cbf913ca5e1d1f414cbe0","Prior full1/R2 independent source review preserved");
 for(const [name,rec]of Object.entries(files)){
  if(typeof rec==="string"||name==="AUTHOR_STATIC_CHECKS.json")continue;
  const p=P(rec.content);check(p.bytes===rec.bytes&&p.sha256===rec.sha256&&p.git_blob===rec.git_blob,"Current artifact body identity "+name);
 }
 check(packet.execution.new_native_executions===0&&packet.execution.old_native_executions===0&&packet.execution.provider_acquisitions===0&&packet.execution.ref_mutations===0,"Author performed no native/provider/ref action");
 check(packet.source_repair.claimed_oom_declaration===null&&packet.source_repair.performance_verified===false,"No unsupported failure localization or performance claim");
 return {schema:"p196-scalar-nine-r3-author-static-v1",status:"PASS_SOURCE_RECONSTRUCTION_AND_FIXED_CASES_NO_NATIVE",check_count:checks.length,checks,source:P(source),audit:P(audit),old_source:P(old),whole_public_declaration_unchanged:true,nine_rows_unchanged:true,original_native_failure:b,new_native_executions:0,old_native_executions:0,provider_acquisitions:0,ref_mutations:0,lean_compilation_claimed:false,performance_verified:false};
}
