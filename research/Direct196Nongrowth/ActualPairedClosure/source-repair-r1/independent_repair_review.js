(function reviewActual20Repair(input){

function utf8(s){let n=0;for(const c of s){const v=c.codePointAt(0);n+=v<128?1:v<2048?2:v<65536?3:4;}const a=new Uint8Array(n);let i=0;for(const c of s){const v=c.codePointAt(0);if(v<128)a[i++]=v;else if(v<2048){a[i++]=192|(v>>6);a[i++]=128|(v&63);}else if(v<65536){a[i++]=224|(v>>12);a[i++]=128|((v>>6)&63);a[i++]=128|(v&63);}else{a[i++]=240|(v>>18);a[i++]=128|((v>>12)&63);a[i++]=128|((v>>6)&63);a[i++]=128|(v&63);}}return a;}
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

function pinText(s){const b=utf8(s);return{bytes:b.length,sha256:sha256(b),git_blob:gitBlob(b)}}


const rows=[];
function verify(name,condition){if(!condition)throw Error(name);rows.push({name,pass:true});}
function ident(actual,expected,name){verify(name,actual.bytes===expected.bytes&&actual.sha256===expected.sha256&&actual.git_blob===expected.git_blob);}
function exact(a,b,name){verify(name,canon(a)===canon(b));}
const packet=JSON.parse(input.packet_raw),R=JSON.parse(packet.files["REPAIR.json"].content),plan=JSON.parse(input.plan_raw),F=JSON.parse(input.failure_raw),receipt=JSON.parse(input.compile_receipt_raw);
ident(pinText(input.packet_raw),{bytes:1081842,sha256:"acce9217f52c92f4184d4f81176e3c8f51ba74f5e80c1c08d19751dfb2c48be7",git_blob:"2c2c3b953c319c79b2d3edcabb064dcafd6339e8"},"Exact current source-only packet");
ident(pinText(input.plan_raw),R.original_plan,"Immutable original twenty-module plan");
ident(pinText(input.failure_raw),R.original_failure_report,"Original first-compile failure assessment");
verify("Forty packet members",Object.keys(packet.files).length===40);
for(const [path,v] of Object.entries(packet.files))ident(pinText(v.content),v,"Packet member "+path);
const origModules=plan.modules;
verify("Twenty modules and twenty-two full endpoints",R.modules.length===20&&R.modules.reduce((n,m)=>n+m.full_endpoint_count,0)===22);
exact(R.scope,{new_modules:20,full_endpoints:22,changed_sources:15,unchanged_sources:5,carry_recurrence_changes:1,outer_let_intro_changes:15,old_modules:57,old_native_processes:0,closure:77},"Exact retained scope");
exact(packet.repair_scope,R.scope,"Packet scope matches repair scope");
verify("Source-only status",packet.status==="SOURCE_ONLY_NATIVE_PENDING"&&R.status==="SOURCE_ONLY_NATIVE_PENDING"&&!R.hypotheses_changed&&!R.admissions_added);
verify("Exact original identity",R.original_candidate==="db7b9622445ad439e6a206e1f700a370bdae95c7"&&R.original_run===51985020796&&R.original_job===160729996107&&R.original_attempt===1);
exact([F.run.head,F.run.id,F.run.job,F.run.attempt],[R.original_candidate,R.original_run,R.original_job,R.original_attempt],"Failure identity equals source repair identity");
verify("One original failed compile and no acceptance",F.actual.native_processes===1&&F.actual.accepted_modules.length===0&&F.actual.unattempted_modules===19&&F.actual.compile_exit_code===1);
verify("Original ZIP closed and no original log acquisition",F.intake.ZIP===1&&F.intake.ZIP_status==="SPENT_CLOSED"&&F.intake.LOG===0&&F.intake.reacquisition_prohibited===true);
verify("Partial semantic extraction limitation retained",F.original_archive.all_member_semantic_binding_completed===false);
const logDescriptor=F.selected_originals.find(x=>x.path.endsWith("/evidence/compile.log")),receiptDescriptor=F.selected_originals.find(x=>x.path.endsWith("/evidence/compile.json"));
ident(pinText(input.compile_log),logDescriptor,"Saved original compile log exact");
ident(pinText(input.compile_receipt_raw),receiptDescriptor,"Saved original compile receipt exact");
verify("Two concrete source positions in saved original log",input.compile_log.includes(".lean:70:36: error: omega could not prove the goal:")&&input.compile_log.includes(".lean:398:9: error: type mismatch"));
verify("Actual failed goal and elaboration diagnostic retained",input.compile_log.includes("b := ↑(carry e 13)")&&input.compile_log.includes("Q 5 = 16\nhas type\n  Prop : Type\nbut is expected to have type\n  Type : Type 1"));
verify("Failed sorryAx is not acceptance",input.compile_log.includes("sorryAx")&&F.proof_credit===false);
verify("Actual receipt confirms failed original, source, audit, log",receipt.stage==="compile"&&receipt.exit_code===1&&receipt.status==="FAIL"&&receipt.source_sha256===R.modules[0].original_source.sha256&&receipt.audit_source_sha256===R.modules[0].audit.sha256&&receipt.log_sha256===logDescriptor.sha256);
exact(receipt.limits,{memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200},"Original runtime limits preserved in custody");
verify("Original warning and single-thread arguments",receipt.command.includes("-DwarningAsError=true")&&receipt.command.includes("-j1")&&receipt.LEAN_NUM_THREADS==="1");
function declarations(s){
 const ms=[...s.matchAll(/^(private\s+)?(theorem|def)\s+([A-Za-z_][A-Za-z_0-9']*)\b/gm)],out=[];
 for(let i=0;i<ms.length;i++){
  const m=ms[i],end=i+1<ms.length?ms[i+1].index:s.length,raw=s.slice(m.index,end);
  const sep=m[2]==="theorem"?/\s:=\s*by\b/.exec(raw):/\s:=/.exec(raw);
  if(!sep)throw Error("Missing declaration separator "+m[3]);
  out.push({name:m[3],private:!!m[1],kind:m[2],start:m.index,end,header:raw.slice(0,sep.index),proof_start:m.index+sep.index+sep[0].length,body:raw.slice(sep.index+sep[0].length)});
 }
 return out;
}
function headerGoal(header){
 let s=header.replace(/^(?:private\s+)?(?:theorem|def)\s+[A-Za-z_][A-Za-z_0-9']*/,""),depth=0;
 for(let i=0;i<s.length;i++){if(s[i]==="(")depth++;if(s[i]===")")depth--;if(s[i]===":"&&depth===0)return s.slice(i+1).trim();}
 throw Error("No public goal");
}
function secondConj(goal){
 let d=0,end=-1;if(goal[0]!=="(")throw Error("Not a wrapped original parent");
 for(let i=0;i<goal.length;i++){d+=(goal[i]==="(")-(goal[i]===")");if(d===0){end=i;break;}}
 const tail=goal.slice(end+1).trim();if(!tail.startsWith("∧ (")||!tail.endsWith(")"))throw Error("Second conjunct missing");
 return tail.slice(3,-1).trim();
}
const carryOld="  have hel13 : carry e 13 = 0 := by omega";
const carryNew="  have hel13 : carry e 13 = 0 := by\n    change (e 12+carry e 12)/10 = 0\n    rw [he12,hel12]";
const introOld="  refine ⟨hparent,?_⟩\n  intro h16";
const introNew="  refine ⟨hparent,?_⟩\n  dsimp only\n  intro h16";
const expectedIndices=[0,1,2,4,5,8,9,11,12,13,14,15,16,18,19],moduleTable=[],publicTable=[];
let carry=0,zeta=0,observed=0,preventive=0,allDecls=0,allPublic=0;
for(const m of R.modules){
 const o=origModules[m.index],short=m.module.split(".").pop(),old=packet.files["original/"+short+".lean.txt"].content,cur=m.source_changed?packet.files["repaired/"+short+".lean.txt"].content:old;
 verify(short+": exact module order",o.module===m.module&&o.index===m.index);
 exact(m.original_source,o.source,short+": original source plan identity");
 ident(pinText(old),m.original_source,short+": original whole source");
 ident(pinText(cur),m.repaired_source,short+": current whole source");
 exact(m.audit,o.audit,short+": unchanged original complete audit pin");
 exact(m.endpoints_file,o.endpoints_file,short+": unchanged endpoint inventory pin");
 exact(m.endpoints,o.endpoints,short+": unchanged endpoint names");
 verify(short+": full endpoint count",m.full_endpoint_count===o.full_endpoint_count&&m.full_endpoint_count===m.endpoints.length);
 const oldDs=declarations(old),curDs=declarations(cur);
 exact(oldDs.map(x=>[x.name,x.private,x.kind,x.header]),curDs.map(x=>[x.name,x.private,x.kind,x.header]),short+": every public/private declaration header unchanged");
 const pubs=oldDs.filter(x=>x.kind==="theorem"&&!x.private);allPublic+=pubs.length;allDecls+=oldDs.length;
 exact(pubs.map(x=>m.module+"."+x.name),m.endpoints,short+": actual public declarations match complete endpoint inventory");
 for(const d of pubs)publicTable.push({module:m.module,endpoint:m.module+"."+d.name,exact_original_and_current_header:pinText(d.header)});
 exact((old.match(/^import .*$/gm)||[]),(cur.match(/^import .*$/gm)||[]),short+": imports unchanged");
 exact((old.match(/^set_option .*$/gm)||[]),(cur.match(/^set_option .*$/gm)||[]),short+": source options and caps unchanged");
 let rebuilt=old,lastOffset=-1;const edits=[];
 for(const ch of m.changes){
  verify(short+": ordered unique exact source span "+ch.kind,ch.old_offset>lastOffset&&old.slice(ch.old_offset,ch.old_offset+ch.old.length)===ch.old&&old.split(ch.old).length===2);
  lastOffset=ch.old_offset;
  const owner=oldDs.find(d=>ch.old_offset>=d.proof_start&&ch.old_offset+ch.old.length<=d.end);
  verify(short+": replacement confined to existing proof "+ch.kind,!!owner);
  if(ch.kind==="carry13_recurrence"){
   verify("Single specific carry proof replacement",m.index===0&&ch.old===carryOld&&ch.new===carryNew&&owner.name==="incoming_twelve_bound"&&owner.private);carry++;
  }else if(ch.kind==="outer_let_zeta_before_intro"){
   verify(short+": exact zeta-only introduction edit",ch.old===introOld&&ch.new===introNew&&!owner.private);
   const goal=secondConj(headerGoal(owner.header));
   verify(short+": actual outer let target before hypotheses",/^let u := columnSum d L\s+let T := nextColumns u L\s+let R := nextColumns T L\s+let Q := nextColumns R L\s+Q 5\s*=\s*16 → u 10\s*=\s*5 → Q 11\s*=\s*9 →/.test(goal));
   const bodyBefore=old.slice(owner.proof_start,ch.old_offset);
   verify(short+": existing local same-row definitions",bodyBefore.includes("let u := columnSum d L")&&bodyBefore.includes("let T := nextColumns u L")&&bodyBefore.includes("let R := nextColumns T L")&&bodyBefore.includes("let Q := nextColumns R L"));
   zeta++;
  }else throw Error("Unexpected edit "+ch.kind);
  verify(short+": observed versus preventive correctly classified",ch.native_error_observed===(m.index===0));
  if(ch.native_error_observed)observed++;else preventive++;
  rebuilt=rebuilt.replace(ch.old,ch.new);
  edits.push({kind:ch.kind,declaration:owner.name,private:owner.private,original_offset:ch.old_offset,old:ch.old,new:ch.new,native_error_observed:ch.native_error_observed});
 }
 verify(short+": exact complete forward reconstruction",rebuilt===cur);
 let inverse=cur;for(const ch of [...m.changes].reverse()){verify(short+": unique inverse span "+ch.kind,inverse.split(ch.new).length===2);inverse=inverse.replace(ch.new,ch.old);}
 verify(short+": exact whole-source inverse",inverse===old);
 verify(short+": current source changed flag and byte delta",m.source_changed===(cur!==old)&&m.source_changed===expectedIndices.includes(m.index)&&pinText(cur).bytes-pinText(old).bytes===(m.index===0?63:m.source_changed?13:0));
 verify(short+": no new admission or unsupported tactic",!/\b(sorry|sorryAx|admit|axiom|native_decide|by_contra)\b/.test(m.changes.map(c=>c.new).join("\n")));
 moduleTable.push({index:m.index,module:m.module,original_source:pinText(old),current_source:pinText(cur),source_changed:m.source_changed,public_endpoints:m.endpoints,unchanged_audit:m.audit,unchanged_endpoint_inventory:m.endpoints_file,edits});
}
verify("All twenty-two complete public headers preserved",allPublic===22);
verify("Exactly sixteen bounded changes and two observed diagnostics",carry===1&&zeta===15&&observed===2&&preventive===14);
verify("Exactly fifteen changed source bodies and five unchanged",moduleTable.filter(x=>x.source_changed).length===15&&moduleTable.filter(x=>!x.source_changed).length===5);
const first=packet.files["repaired/ElevenSixFourteenQSixteenFiveNineContinuation.lean.txt"].content;
verify("Prior scalar facts already derive e12=9 and carry12=0",first.includes("have he12 : e 12 = 9 := by omega\n"+carryNew)&&first.includes("have hel12 : carry e 12 = 0 := by\n    change (e 11+carry e 11)/10 = 0\n    rw [he11,hel11]"));
verify("Numerical successor carry calculation is zero",Math.floor((9+0)/10)===0);
verify("Carry recurrence conclusion and returned tuple unchanged",first.includes("exact ⟨he12,hel12,hel13,heb12,heb13⟩"));
const findings=[
 {topic:"scope",finding:"Only one missing definitional carry recurrence and fifteen outer-let zeta reductions change. No theorem statement, helper signature, import, source option, resource cap or endpoint inventory changes."},
 {topic:"carry",finding:"Existing he12 and hel12 give e 12 = 9 and carry e 12 = 0. The explicit successor-carry reduction changes the goal definitionally to (e 12 + carry e 12)/10 = 0; rewriting those two existing facts leaves the closed numeral identity 9/10 = 0."},
 {topic:"elaboration",finding:"All fifteen affected right conjuncts start with the same four local lets u,T,R,Q before Q5=16, U10=5 and Q11=9 hypotheses. dsimp only performs definitional reduction before the unchanged intro. It introduces no assumption or new rewrite lemma."},
 {topic:"same_rows",finding:"Each wrapper keeps its existing local u,T,R,Q definitions and complete original parent conjunct. Later change/obtain/call/witness/projection text is reproduced exactly by the inverse."},
 {topic:"full_type",finding:"All twenty-two public theorem headers and every private declaration header were compared as complete literal source strings, including the theorem whose := by begins on its own line."},
 {topic:"audit_scope",finding:"All twenty original complete-audit and endpoint-inventory descriptors equal the separately fetched immutable original plan. Their raw bodies were not newly fetched or revalidated in this narrow source-only review; prior full controller/audit verification remains the authority."},
 {topic:"observed",finding:"The saved original compile.log and compile.json are directly read and hashed. They locate only first-module errors at lines70 and398; the failed sorryAx print conveys no proof credit."},
 {topic:"preventive",finding:"The fourteen later matching wrapper sites were not executed in the original run. Their same-pattern correction is preventive, not evidence of fourteen observed failures."},
 {topic:"original_intake",finding:"Original ZIP1 is spent and preserved in Library. Original LOG0 and incomplete600-member semantic extraction are kept exactly as recorded. This review reads only already-created Git data and performs no provider acquisition."},
 {topic:"native",finding:"No Lean/compiler/checker/object replay or native execution is performed. The proposed proof elaboration remains subject to the unchanged canonical full compile/same-object replay/full-type-and-axiom audit."},
 {topic:"acceptance",finding:"Original accepted prefix is empty. This source review grants no acceptance or theorem proof credit and does not change old57 copy-only semantics."},
 {topic:"reviewer",finding:"Root authored the repair; verification_route independently checked the exact delta and its mathematics. The author's144-check result is preserved but is not substituted for this independent review."}
];
return {schema:"p196-actual20-repair-r1-independent-source-delta-review-v1",status:"PASS_SOURCE_DELTA_API_NATIVE_PENDING",reviewer:"verification_route",author:"root",input_pins:{packet:pinText(input.packet_raw),original_plan:pinText(input.plan_raw),failure_assessment:pinText(input.failure_raw),original_compile_log:pinText(input.compile_log),original_compile_receipt:pinText(input.compile_receipt_raw)},scope:R.scope,counts:{checks:rows.length,findings:findings.length,public_headers:allPublic,all_declaration_headers:allDecls,changes:carry+zeta,observed_changes:observed,preventive_changes:preventive},checks:rows,findings,modules:moduleTable,complete_public_header_pins:publicTable,execution:{cloud_javascript:true,host:false,python:false,native:0,provider_original_acquisitions:0,ref_mutations:0},correction_requested:false};

})