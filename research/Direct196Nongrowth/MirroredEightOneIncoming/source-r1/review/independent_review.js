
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

function pinText(raw) { const b=utf8(raw); return {bytes:b.length,sha256:sha256(b),git_blob:gitBlob(b)}; }
function reviewEightOneR1(input) {
 const P=pinText,J=v=>JSON.stringify(v),body=v=>typeof v==="string"?v:v.content,checks=[];
 const check=(name,ok)=>{if(!ok)throw Error("REVIEW_BLOCKER: "+name);checks.push(name);};
 const same=(a,b)=>J(a)===J(b);
 const pkt=JSON.parse(input.packetRaw),f=pkt.files,read=n=>{check("Required repair file: "+n,Object.hasOwn(f,n));return body(f[n]);};
 const source=read("source/ElevenFiveFourMirroredEightOneIncoming.lean"),audit=read("ImportedAudit.lean.txt"),old=read("original/ElevenFiveFourMirroredEightOneIncoming.lean");
 const metadataRaw=read("CURRENT_ENDPOINTS.json"),metadata=JSON.parse(metadataRaw),oldMetadata=JSON.parse(read("original/ENDPOINTS.json"));
 const oldPacketRaw=read("original/SOURCE_PACKET.json"),oldPacket=JSON.parse(oldPacketRaw);
 const oldReviewRaw=read("original/INDEPENDENT_SOURCE_REVIEW.json"),oldReview=JSON.parse(oldReviewRaw);
 const log=read("original/compile.log"),receiptRaw=read("original/compile.json"),receipt=JSON.parse(receiptRaw);
 check("Complete exact R1 packet pin",same(P(input.packetRaw),{bytes:344438,sha256:"28d2a52d9c022a97ab1cc4cbc6a8e69f9d2ed2248c62db1af4656907cce17579",git_blob:"be7d2de2a4ed8c33d4511e2273b7550f898d45b0"}));
 check("Exact twelve-file repair packet",Object.keys(f).length===12);
 check("Current source pin",same(P(source),{bytes:22775,sha256:"18608f13622849796789021eeb51e58095a3a21637e6c3a6068d9228f641c44b",git_blob:"c028d53ca89c034ebdfe1ea3d0654f106f61356c"}));
 check("Complete unchanged full2 audit pin",same(P(audit),{bytes:5053,sha256:"79fd3db36767b892d4bf9ba55cacd6576d0936585d7389c4850209cfc2aa00eb",git_blob:"3f0e5fe3f10145611227ecd391842e818260cd29"}));
 check("Failed-original source pin",same(P(old),{bytes:22742,sha256:"7724cfd27924fd96cacf3a44689bfc96df965d8697c76f1f2de810b44867f44b",git_blob:"9988a70944a1effc19bfdd7fc106a5dc019d2fdc"}));
 check("Failed original equals held reviewed R2 baseline body",old===input.baselineSourceRaw);
 check("Audit equals held reviewed R2 baseline body",audit===input.baselineAuditRaw);
 check("Old independent full source review equals held baseline",oldReviewRaw===input.baselineReviewRaw);
 check("Original packet exact immutable identity",same(P(oldPacketRaw),{bytes:209569,sha256:"5aabd23dfd4e84d4a1c432ea2e05ac73e305c109cc0fd15161eab151f2585c41",git_blob:"87482f3f01bcc9e56ad23920962212cdd3a3ac9b"}));
 for(const [name,record]of Object.entries(oldPacket.files)){
   if(typeof record!=="string"&&Object.hasOwn(record,"content"))check("Original packet leaf identity: "+name,same(P(record.content),{bytes:record.bytes,sha256:record.sha256,git_blob:record.git_blob}));
 }
 check("Original packet binds failed source",body(oldPacket.files["ElevenFiveFourMirroredEightOneIncoming.lean.txt"])===old);
 check("Original packet binds entire audit",body(oldPacket.files["ImportedAudit.lean.txt"])===audit);
 check("Prior full review original-source binding",same(oldReview.source,P(old)));
 check("Prior full review complete-audit binding",same(oldReview.audit,P(audit)));
 check("Prior full review status and scope",oldReview.status==="PASS_INDEPENDENT_FULL2_SOURCE_API_NATIVE_PENDING"&&oldReview.check_count===128&&oldReview.finding_count===20&&oldReview.source_corrections_requested.length===0);
 check("Prior review remains source-only",oldReview.execution.new_native_invocations===0&&oldReview.execution.old_native_invocations===0&&oldReview.execution.provider_original_acquisitions===0);
 const insertion="    rw [Nat.zero_add] at hOffset\n";
 const anchor="    have hA := zero_base_cases (a w) alpha delta beta (carry a (w+1))\n";
 const offset=old.indexOf(anchor);
 check("Unique unchanged zero-base application",old.split(anchor).length===2);
 check("Exact independent insertion reconstructs current source",source===old.slice(0,offset)+insertion+old.slice(offset));
 check("Only thirty-three UTF8 bytes added",P(insertion).bytes===33&&P(source).bytes-P(old).bytes===33);
 check("Exact inverse reconstructs full failed original",source.slice(0,offset)+source.slice(offset+insertion.length)===old);
 check("Every preceding source byte unchanged",source.slice(0,offset)===old.slice(0,offset));
 check("Every following source byte unchanged",source.slice(offset+insertion.length)===old.slice(offset));
 check("Rewrite follows zero specialization",old.slice(0,offset).endsWith("      (e w) 0 hE hBalance\n"));
 check("Actual balance remains subtraction-free",old.includes("(hE : e=base+1) (hBalance : a+back+1=e+10*low) :\n    a+back=base+10*low := by\n  omega"));
 check("Callee requires normalized zero-base balance",old.includes("(hBalance : a+back=10*low) :\n    (a=0 ∧ back=0 ∧ low=0) ∨"));
 const decls=s=>{const starts=[...s.matchAll(/^(private )?theorem ([A-Za-z0-9_]+)/gm)];return starts.map((m,i)=>({name:m[2],private:!!m[1],text:s.slice(m.index,i+1<starts.length?starts[i+1].index:s.indexOf("\nend P196.",m.index))}));};
 const od=decls(old),nd=decls(source);
 check("Complete theorem declaration order unchanged",same(od.map(d=>[d.name,d.private]),nd.map(d=>[d.name,d.private])));
 const publicTypes=[];
 for(let i=0;i<od.length;i++){
   const o=od[i],n=nd[i],end=o.text.indexOf(":= by"),nend=n.text.indexOf(":= by");
   check("Full theorem header unchanged: "+o.name,end>=0&&nend>=0&&o.text.slice(0,end)===n.text.slice(0,nend));
   if(o.name!=="physical_eight_one_incoming_rows")check("Entire unchanged theorem proof: "+o.name,o.text===n.text);
   if(!o.private)publicTypes.push(o.text.slice(0,end));
 }
 check("Exactly two public theorem types retained",publicTypes.length===2);
 check("Two current public endpoints unchanged",same(pkt.endpoints,metadata.endpoints)&&same(metadata.endpoints,oldMetadata.endpoints)&&same(metadata.endpoints,oldReview.endpoints));
 check("Public argument names retain all 15 and 32 positions",same(oldReview.public_argument_names.map(v=>v.length),[15,32]));
 for(const key of ["module","imports","endpoints","audit_header","type_examples","audit_layout","audit_query_order"])
   check("Complete current metadata unchanged: "+key,same(metadata[key],oldMetadata[key]));
 check("Current source metadata corrected",same(metadata.source,P(source))&&same(pkt.source,P(source)));
 check("Current audit metadata unchanged",same(metadata.audit,P(audit))&&same(pkt.audit,P(audit)));
 check("Original packet metadata remains original",same(metadata.original_source_packet,P(oldPacketRaw)));
 const render=metadata.audit_header+metadata.type_examples.join("\n")+"\n"+metadata.endpoints.map(n=>"#print axioms "+n+"\n").join("");
 check("Independent full2 audit rendering exact",render===audit&&metadata.type_examples.length===2);
 check("Literal audit example and axiom query counts retained",(audit.match(/^example(?:\s|:|$)/gm)||[]).length===2&&(audit.match(/^#print axioms /gm)||[]).length===2);
 check("Literal imports unchanged",same(source.split("\n").filter(l=>l.startsWith("import ")),old.split("\n").filter(l=>l.startsWith("import "))));
 check("Exact options unchanged",same(source.split("\n").filter(l=>l.startsWith("set_option ")),old.split("\n").filter(l=>l.startsWith("set_option "))));
 check("No new admission or execution token in inserted code",!/\b(sorry|admit|axiom|unsafe|native_decide|set_option|run_tac|IO)\b/.test(insertion));
 check("Exact original compile diagnostic pin",same(P(log),pkt.original_failure.compile_log));
 check("Exact original compile receipt pin",same(P(receiptRaw),pkt.original_failure.compile_receipt));
 check("Receipt binds old source and full audit",receipt.source_sha256===P(old).sha256&&receipt.audit_source_sha256===P(audit).sha256);
 check("Receipt binds complete original diagnostic",receipt.log_sha256===P(log).sha256);
 check("Recorded original compile failure has no object",receipt.status==="FAIL"&&receipt.exit_code===1&&!Object.hasOwn(receipt,"object_sha256")&&!Object.hasOwn(receipt,"object_bytes")&&!Object.hasOwn(receipt,"input_object_sha256"));
 check("Exact single source diagnostic at old line512:60",(log.match(/: error:/g)||[]).length===1&&log.includes(".lean:512:60: error: application type mismatch"));
 check("Diagnostic records actual extra zero-add RHS",log.includes("a w + beta = 0 + 10 * carry a (w + 1) : Prop")&&log.includes("a w + beta = 10 * carry a (w + 1) : Prop"));
 check("Failed elaboration sorryAx retained only as failure evidence",log.includes("sorryAx")&&!/\bsorryAx\b/.test(source));
 check("Original strict caps unchanged",same(receipt.limits,{memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200})&&receipt.LEAN_NUM_THREADS==="1"&&receipt.command.includes("-j1")&&receipt.command.includes("-DwarningAsError=true"));
 check("Source-only repair and original failure distinct",pkt.native_executions===0&&pkt.original_failure.native_executions===1&&pkt.original_failure.accepted_endpoints===0);
 check("Exact original candidate/run/job identity",pkt.original_failure.candidate==="884f6d51c1f106dbb0c8ba17a7096813020dd21c"&&pkt.original_failure.run===51965751021&&pkt.original_failure.job===160668996244&&pkt.original_failure.attempt===1);
 const findings=[
  "The 33-byte rewrite is the complete source delta. It normalizes only the actual zero-specialized hOffset immediately before zero_base_cases.",
  "The original application mismatch is a w + beta = 0 + 10 * carry a (w + 1) versus a w + beta = 10 * carry a (w + 1). Nat.zero_add is exactly the required Nat left-zero identity.",
  "Both public statements, all 15/32 ordered arguments, every private declaration and all other proof bytes remain unchanged; no premise, row, alias, room or carry assumption is added.",
  "The complete 5053-byte full2 imported audit renders exactly from the unchanged header and two expanded intended-type examples; both axiom queries remain.",
  "The prior 128+20 full source review is preserved as original-byte authority. This report covers the actual R1 delta and current source pin; it does not relabel the old report.",
  "The actual compile receipt and 846-byte diagnostic are bound to the failed original source, strict limits and run identity. No provider-original data was acquired for this review.",
  "The generated sorryAx in the failed elaboration log is retained as failure evidence; the repaired source does not introduce sorry, admit, an axiom or native_decide.",
  "This is source/API/delta approval only. No compile, replay, imported-audit execution, performance improvement or theorem acceptance is claimed.",
  "The first MirroredNext prefix is outside this source repair. Its genuine original admission and copy-only object restoration must be bound separately before the suffix-three controller is frozen.",
  "The active controller may bind this actual current-source/full-audit report while retaining the original full review and failed original bytes in history."
 ];
 return{schema:"p196-independent-eight-one-r1-delta-review-v1",status:"PASS_INDEPENDENT_R1_DELTA_API_NATIVE_PENDING",reviewer:"/root/support_witness_lean",source_author:"/root",packet:P(input.packetRaw),module:pkt.module,endpoints:pkt.endpoints,source:P(source),audit:P(audit),metadata:P(metadataRaw),baseline_source:P(old),baseline_full_review:{...P(oldReviewRaw),status:oldReview.status,check_count:128,finding_count:20},public_argument_names:oldReview.public_argument_names,public_full_types:publicTypes,expanded_type_examples:metadata.type_examples,exact_delta:{source_byte_offset:P(old.slice(0,offset)).bytes,added_utf8_bytes:33,inserted_text:insertion,following_anchor:anchor,inverse_recovers_complete_original:true},original_failure:pkt.original_failure,check_count:checks.length,checks,all_checks_pass:true,finding_count:findings.length,findings,source_corrections_requested:[],execution:{independent_javascript_executed:true,author_programs_executed:false,lean_invocations:0,checker_invocations:0,old_native_invocations:0,new_native_invocations:0,provider_original_acquisitions:0,ref_mutations:0}};
}
