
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

function reviewCenterGapR2(packetText,priorReviewText) {
 const checks=[],C=(label,ok)=>{if(!ok)throw Error(label);checks.push({status:"PASS",label});},E=(a,b)=>canon(a)===canon(b);
 const P=s=>{const b=utf8(s);return{bytes:b.length,sha256:sha256(b),git_blob:gitBlob(b)};};
 const p=JSON.parse(packetText),f=p.files,oldp=JSON.parse(f["history/CenterR1Packet.json"].content),failure=JSON.parse(f["history/OriginalThreeModuleFailure.json"].content),priorReview=JSON.parse(priorReviewText);
 const source=f["ElevenFiveFourFiveRepeatZeroCenterGap.lean.txt"].content,audit=f["ImportedAudit.lean.txt"].content,old=oldp.files["ElevenFiveFourFiveRepeatZeroCenterGap.lean.txt"].content;
 const m=JSON.parse(f["ENDPOINTS.json"].content),input=JSON.parse(f["REPAIR_INPUTS.json"].content),b=failure.binding;
 C("Exact whole R2 repair packet",E(P(packetText),{bytes:865648,sha256:"9eb3ca6598d6f8a9ba03b4febd6a52a2f4fef84f8ab6c68f5ff5c4f2036ddd4c",git_blob:"3c184c25634bb72ec99212d826f3f1ae503c842d"}));
 C("Eight complete current/history files",Object.keys(f).length===8);
 for(const [n,v]of Object.entries(f))C("Whole file identity "+n,E(P(v.content),{bytes:v.bytes,sha256:v.sha256,git_blob:v.git_blob}));
 C("Current source and unchanged audit are pinned at top level",E(P(source),{bytes:p.source.bytes,sha256:p.source.sha256,git_blob:p.source.git_blob})&&p.source.content===source&&E(P(audit),{bytes:p.audit.bytes,sha256:p.audit.sha256,git_blob:p.audit.git_blob})&&p.audit.content===audit);
 C("Exact prior R1 source packet retained",P(f["history/CenterR1Packet.json"].content).git_blob==="18a994c8e8afd61b9762fb259c81df9f3df56d0f");
 C("Prior independent full1 review remains original-byte history",P(priorReviewText).git_blob==="c0c4eb87052ffc809e3e6ff887677f6dee7a7462"&&priorReview.source.sha256===P(old).sha256&&priorReview.audit.sha256===P(audit).sha256);
 const before="(hx : x=5 ∨ x=14) (hb : b≤1) (heq : x=3+9*b) : False := by",after="(hx : x=5 ∨ x=14) (_hb : b≤1) (heq : x=3+9*b) : False := by";
 C("Exactly one old binder site",old.split(before).length===2);
 C("Exact one-character forward source delta",old.replace(before,after)===source&&P(source).bytes===P(old).bytes+1);
 C("Exact whole-source inverse",source.split(after).length===2&&source.replace(after,before)===old);
 const publicMarker="theorem physical_repeat_zero_center_gap";
 C("Entire public theorem, proof, namespace ending and axiom print unchanged",source.slice(source.indexOf(publicMarker))===old.slice(old.indexOf(publicMarker)));
 const privateStart=source.indexOf("private theorem incompatible_a_values"),privateEnd=source.indexOf(publicMarker);
 const opStart=old.indexOf("private theorem incompatible_a_values"),opEnd=old.indexOf(publicMarker);
 C("Private arithmetic proof body is unchanged",source.slice(privateStart,privateEnd).replace(after,before)===old.slice(opStart,opEnd)&&source.slice(privateStart,privateEnd).endsWith("  omega\n\n"));
 C("Private bound remains the same Nat proposition",source.includes("(_hb : b≤1)")&&source.includes("incompatible_a_values (a k) _ hAK hBit (hSym.symm.trans hAP)"));
 C("Earlier helper and entire import/options prefix remain byte-identical",source.slice(0,privateStart)===old.slice(0,opStart));
 C("Original full1 audit and endpoint metadata remain byte-identical",audit===oldp.files["ImportedAudit.lean.txt"].content&&f["ENDPOINTS.json"].content===oldp.files["ENDPOINTS.json"].content);
 C("Canonical full1 audit renderer reproduces exact bytes",m.audit_header+m.type_examples.join("\n")+"\n"+m.audit_print_names.map(n=>"#print axioms "+n+"\n").join("")===audit&&m.type_examples.length===1);
 C("Public type in the audit remains exact",audit.includes(source.slice(source.indexOf(publicMarker)+publicMarker.length,source.indexOf(" := by\n",source.indexOf(publicMarker))).trim()));
 C("No source linter suppression, option change or proof escape",!source.includes("set_option linter.")&&E(source.match(/^set_option .+$/gm),old.match(/^set_option .+$/gm))&&!/\b(?:sorry|admit|axiom|unsafe|native_decide|implemented_by|run_tac|elab)\b|#eval/.test(source));
 C("Complete genuine original failure packet is retained",P(f["history/OriginalThreeModuleFailure.json"].content).git_blob==="ed59617a5bea714b62ccbc1ef2e9b7626f5c498b");
 C("Actual original candidate/run/job/attempt are preserved",b.candidate==="316a226c674e1b2a6190fe49c76912ece12d969c"&&b.run===51911898703&&b.job===160498879486&&b.attempt===1);
 C("Exactly the recorded unused hb diagnostic motivates the edit",b.raw_diagnostic===input.diagnostic&&b.raw_diagnostic.includes(".lean:18:23: error: unused variable \x60hb\x60")&&(b.raw_diagnostic.match(/error:/g)||[]).length===1);
 C("Original diagnostic line binds the exact old source",old.split("\n")[17].includes("(hb : b≤1)")&&b.compile.source_sha256===P(old).sha256&&b.compile.audit_source_sha256===P(audit).sha256);
 C("Original receipt is failed strict single-thread compilation",b.compile.stage==="compile"&&b.compile.status==="FAIL"&&b.compile.exit_code===1&&b.compile.seconds===1.5213496869999972&&b.compile.command.includes("-DwarningAsError=true")&&b.compile.command.includes("-j1")&&b.compile.LEAN_NUM_THREADS==="1");
 C("Original resource limits and old-native-zero remain exact",E(b.compile.limits,{memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200})&&b.old_native_executions===0&&b.new_native_executions===1);
 C("Complete31 present/31 absent original inventory is preserved",Object.keys(failure.original).length===31&&Object.keys(failure.absent).length===31&&Object.values(failure.original).every(v=>E(P(v.content),{bytes:v.bytes,sha256:v.sha256,git_blob:v.git_blob})));
 const prefix="r91-zero-following-three-run/";
 C("Actual failed source and audit match the prior reviewed files",failure.original[prefix+"work/P196/Direct196Nongrowth/ElevenFiveFourFiveRepeatZeroCenterGap.lean"].content===old&&failure.original[prefix+"modules/00-ElevenFiveFourFiveRepeatZeroCenterGap/ImportedAudit.lean"].content===audit);
 C("Actual diagnostic body is exact",failure.original[prefix+"modules/00-ElevenFiveFourFiveRepeatZeroCenterGap/evidence/compile.log"].content===b.raw_diagnostic);
 C("No accepted prefix, successful replay or full audit is inferred",failure.accepted_prefix.length===0&&p.accepted_prefix.length===0&&["modules/00-ElevenFiveFourFiveRepeatZeroCenterGap/evidence/replay.json","modules/00-ElevenFiveFourFiveRepeatZeroCenterGap/evidence/audit.json"].every(n=>failure.absent[prefix+n]?.status==="ABSENT"));
 C("No original provider reacquisition is part of this packet",failure.original_log_acquisitions===1&&failure.original_archive_acquisitions===0);
 const rebuilt=new Function(f["REPAIR.js"].content+";return repairCenterUnusedBinder;")()(input);
 C("Inspected pure-text repair reproduces exact current bytes",rebuilt.source===source&&rebuilt.check_count===10&&input.source===old&&input.audit===audit);
 C("Current repair still has zero new native executions",p.native_executions===0&&p.repair.byte_delta===1&&p.repair.compiler_checks_unchanged===true);
 const findings=[
  ["C1","The complete current source differs by one ASCII underscore in the private incompatible_a_values binder hb -> _hb. The inverse recovers every original source byte."],
  ["C2","The private b<=1 hypothesis remains in the same position. Its caller still supplies the actual carry bound; no public or private premise is removed."],
  ["C3","The private arithmetic body, earlier half-boundary helper, complete public theorem/proof and imported full1 audit remain byte-identical."],
  ["C4","The renamed argument is not mathematically needed for the helper's contradiction: neither 5 nor 14 is 3 modulo 9. The edit uses ordinary unused-binder spelling and does not disable the linter."],
  ["C5","The actual failed original compile reports only unused variable hb at line18:23. Its exact source, diagnostic, receipt and full31-present/31-absent custody are preserved."],
  ["C6","The failed strict compile and standard-axiom print are not treated as acceptance. No object/replay/audit or later-target success is inferred from this history."],
  ["C7","The unchanged expanded type and batched renderer bind the original full1 endpoint. The prior source review remains explicitly tied to its original bytes, while this delta review binds R2."],
  ["C8","This is a limited source/API repair review. No Lean execution, provider acquisition, ref action or new arithmetic classification occurred; repaired native verification remains pending."]
 ].map(([id,finding])=>({id,finding}));
 return{schema:"p196-independent-repeat-zero-center-r2-delta-review-v1",status:"PASS_EXACT_ONE_BYTE_PRIVATE_ALPHA_REPAIR_FULL1_UNCHANGED_NATIVE_PENDING",reviewer:"/root/support_witness_lean",source_author:"/root",module:p.module,endpoints:p.endpoints,packet:P(packetText),source:P(source),audit:P(audit),prior_source_packet:P(f["history/CenterR1Packet.json"].content),prior_source:P(old),prior_independent_review:P(priorReviewText),check_count:checks.length,checks,mathematical_finding_count:findings.length,mathematical_findings:findings,repair:p.repair,full_imported_audit:audit,original_failure:{packet:P(f["history/OriginalThreeModuleFailure.json"].content),binding:b},public_statement_unchanged:true,public_proof_unchanged:true,full_audit_unchanged:true,correction_requested:false,execution:{javascript_byte_checks:true,pure_text_reconstruction:true,host_calls:0,python_runs:0,native_runs:0,old_native_runs:0,provider_acquisitions:0,ref_mutations:0},limitations:["Original compile failed and accepted_prefix remains empty.","This review does not claim repaired compilation or performance."]};
}
