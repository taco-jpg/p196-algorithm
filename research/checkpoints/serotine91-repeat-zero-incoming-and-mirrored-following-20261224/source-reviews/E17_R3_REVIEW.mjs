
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

function reviewE17R3(packetRaw){
const P=s=>{const b=utf8(s);return{bytes:b.length,sha256:sha256(b),git_blob:gitBlob(b)}};
const checks=[];const ck=(name,pass,detail)=>{checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});if(!pass)throw Error("Independent check failed: "+name)};
const eq=(name,a,b)=>ck(name,a===b);const pinEq=(name,s,e)=>{const a=P(s);ck(name,a.bytes===e.bytes&&a.sha256===e.sha256&&(!e.git_blob||a.git_blob===e.git_blob),a);return a};
const norm=s=>s.replace(/\s+/g," ").trim();
const packet=JSON.parse(packetRaw),f=Object.fromEntries(Object.entries(packet.files).map(([k,v])=>[k,v.content]));
pinEq("Exact reviewed R3 packet",packetRaw,{bytes:386271,sha256:"8de143c28a9ce203bfa536103d879dd7a6770d3ff739b699b689a8ebb5ce6f33",git_blob:"bd720d5b91150485dfde5bc30f71874f9edfec89"});
eq("Complete 18-file membership",Object.keys(f).length,18);for(const[k,v]of Object.entries(packet.files))pinEq("Declared file identity: "+k,v.content,v);
const source=f["ElevenFiveFourMirroredSeventeenNineIncoming.lean.txt"],audit=f["ImportedAudit.lean.txt"],r2=f["context/R2_SOURCE.lean.txt"],repair=JSON.parse(f["SOURCE_REPAIR.json"]),before=f["private/scalar_mirrored_seven_rows.before.lean.txt"],after=f["private/scalar_mirrored_seven_rows.after.lean.txt"],oldPacket=JSON.parse(f["context/ORIGINAL_SOURCE_PACKET.json"]),old=oldPacket.files["ElevenFiveFourMirroredSeventeenNineIncoming.lean.txt"].content;
const sourcePin=pinEq("Current actual source",source,{bytes:16201,sha256:"67ca36e5a9293f0ef8c6b9b9dbd905bb3f7b0df01425234ea2d8e406287227bc",git_blob:"1759466e0858008f23e6d2e4315880c19ca0e60d"});
const auditPin=pinEq("Unchanged full audit",audit,{bytes:3630,sha256:"065ee2447f06055fa85c0c55057486e3bef25f438888d2c8305cb2c9faa285d4",git_blob:"cceb8c735315aa47574dbf707e2c315db7d849d6"});
pinEq("R2 exact failed source",r2,{bytes:13915,sha256:"6da9355754d5663d857bfa3884a31eeaae3f714016cfb91dc834ecfbc6dbab1e",git_blob:"6fde4305a6306b8bb366b5cd8045b8df0edc9151"});
pinEq("Original full-source packet",f["context/ORIGINAL_SOURCE_PACKET.json"],{bytes:104913,sha256:"d2acb6a678d623cac9944758de0cbdf5e6377878e1493db016a47ee493d6c60d",git_blob:"7ac333aebbff616dfea0911360ac7abb58027f00"});
const originalReview=JSON.parse(f["context/ORIGINAL_FULL_SOURCE_REVIEW.json"]),r2Review=JSON.parse(f["context/R2_SOURCE_REVIEW.json"]);
eq("Original full review exact Git binding",P(f["context/ORIGINAL_FULL_SOURCE_REVIEW.json"]).git_blob,r2Review.original_full_source_review.git_blob);
eq("R2 delta review exact Git binding",P(f["context/R2_SOURCE_REVIEW.json"]).git_blob,"707b59d016c8945aeaca66fa96cb15b68009a7e2");
ck("Original full review scope210 plus17",originalReview.check_count===210&&originalReview.mathematical_finding_count===17&&originalReview.all_checks_pass===true);
ck("R2 delta review scope74 plus8",r2Review.check_count===74&&r2Review.finding_count===8&&r2Review.all_checks_pass===true);
eq("Single old scalar declaration",r2.split(before).length-1,1);eq("Single new scalar declaration",source.split(after).length-1,1);
eq("Exact forward whole-source replacement",r2.replace(before,after),source);eq("Exact inverse whole-source replacement",source.replace(after,before),r2);
eq("Metadata old declaration",repair.before,before);eq("Metadata new declaration",repair.after,after);
const delimiter=" := by\n",header=x=>x.slice(0,x.indexOf(delimiter)+delimiter.length);
eq("Full scalar statement unchanged",header(before),header(after));eq("Scalar-only byte delta",sourcePin.bytes-P(r2).bytes,P(after).bytes-P(before).bytes);
eq("R2 history differs from original only by41-byte unfold",r2.replace("  all_goals unfold MirroredSeventeenRows\n",""),old);
const allDecls=s=>{const matches=[...s.matchAll(/^(?:private )?(?:theorem|def) ([A-Za-z0-9_']+)/gm)];return matches.map((m,i)=>{const block=s.slice(m.index,i+1<matches.length?matches[i+1].index:s.indexOf("\n#print",m.index));const j=block.indexOf(" := ");return{name:m[1],block,header:block.slice(0,j)}})};
const currDecls=allDecls(source),prevDecls=allDecls(r2);
eq("Declaration name and order map",JSON.stringify(currDecls.map(x=>x.name)),JSON.stringify(prevDecls.map(x=>x.name)));
for(let i=0;i<currDecls.length;i++){eq("Complete declaration header: "+currDecls[i].name,currDecls[i].header,prevDecls[i].header);if(currDecls[i].name!=="scalar_mirrored_seven_rows")eq("Unchanged complete declaration: "+currDecls[i].name,currDecls[i].block,prevDecls[i].block)}
const publicMarker="theorem physical_mirrored_seventeen_nine_incoming",publicTail=s=>s.slice(s.indexOf(publicMarker));
eq("Public declaration/proof/axiom query and namespace suffix exact",publicTail(source),publicTail(r2));eq("Original public suffix exact",publicTail(source),publicTail(old));
eq("Full public type bound to original review",f["public/physical_mirrored_seventeen_nine_incoming.lean.txt"].trimEnd(),originalReview.full_endpoint_type.trimEnd());
eq("Full public type bound to R2 review",f["public/physical_mirrored_seventeen_nine_incoming.lean.txt"],r2Review.full_endpoint_type);
ck("Public type/proof files reproduce source",source.includes(f["public/physical_mirrored_seventeen_nine_incoming.lean.txt"].trimEnd()+" := by\n"+f["proofs/physical_mirrored_seventeen_nine_incoming.lean.txt"]));
eq("Full audit byte-identical to original packet",audit,oldPacket.files["ImportedAudit.lean.txt"].content);
eq("Full audit byte-identical to full source review",audit,originalReview.full_audit);eq("Full audit byte-identical to R2 review",audit,r2Review.full_audit);
eq("Public arguments33 retained",originalReview.public_arguments.length,33);eq("Public arguments map retained",JSON.stringify(originalReview.public_arguments),JSON.stringify(r2Review.public_arguments));
eq("Module exact",packet.module,"P196.Direct196Nongrowth.ElevenFiveFourMirroredSeventeenNineIncoming");
eq("Only original Foundation import",JSON.stringify(source.match(/^import .+$/gm)),JSON.stringify(["import P196.Foundations.LychrelDigitSums"]));
eq("Native/resource options unchanged",JSON.stringify(source.match(/^set_option .+$/gm)),JSON.stringify(r2.match(/^set_option .+$/gm)));
ck("Original heartbeat and recursion caps retained",source.includes("set_option maxHeartbeats 4000000\n")&&source.includes("set_option maxRecDepth 100000\n"));
const clean=source.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
ck("Protected source guard",!/\b(?:sorry|admit|axiom|opaque|unsafe|partial|native_decide|implemented_by|run_tac|elab|macro)\b/.test(clean)&&!/\b(?:set_option\s+(?:linter|warningAsError)|run_cmd|sorryAx)\b/.test(clean));
eq("Private proof has four exact x branches",(after.match(/^  · /gm)||[]).length,4);
ck("Q lower bound derives from all original alternatives",after.includes("have hQLower : 9≤q := by\n    rcases hAllowed with h9 | h10 | h11 | h14 <;> omega"));
ck("Predicate unfolded before branch split",after.indexOf("  unfold MirroredSeventeenRows")<after.indexOf("  rcases hValues"));
ck("No broad decide/fallthrough retained",!after.includes("first | decide")&&!after.includes("subst ")&&!after.includes("rcases hEtaCases"));
const exacts=[...after.matchAll(/exact (Or\.[\s\S]*?)(?=\n\s*(?:·|have|by_cases)|\n$)/g)].map(m=>m[1]);
eq("Seven explicit disjunct constructors",exacts.length,7);
for(let i=0;i<7;i++){eq("Row"+(i+1)+" constructor depth",(exacts[i].match(/Or\.inr/g)||[]).length,i);eq("Row"+(i+1)+" terminal constructor",(exacts[i].match(/Or\.inl/g)||[]).length,i<6?1:0);eq("Row"+(i+1)+" ten conjunction entries",exacts[i].slice(exacts[i].indexOf("⟨")+1,exacts[i].indexOf("⟩")).split(",").length,10)}
const predicate=currDecls.find(d=>d.name==="MirroredSeventeenRows").block.trim(),names=["x","t","r","q","eta","theta","phi","ul","tl","rl"];
const rows=[[9,9,9,9,1,0,1,0,1,0],[12,4,9,9,0,0,1,1,0,0],[13,6,14,9,0,1,1,1,0,1],[13,7,15,10,1,0,0,1,0,1],[13,7,15,11,1,0,1,1,0,1],[14,8,17,14,0,0,0,1,0,1],[14,9,9,9,1,0,1,1,1,0]];
const expectedRows=rows.map(r=>"("+r.map((v,i)=>names[i]+"="+v).join(" ∧ ")+")").join(" ∨ ");
eq("Seven declared rows exactly match retained predicate",norm(predicate.slice(predicate.indexOf(":=")+2)),norm(expectedRows));
const rowReceipts=[];for(let i=0;i<rows.length;i++){const[x,t,r,q,eta,theta,phi,ul,tl,rl]=rows[i],results=[eta<=1&&theta<=1&&phi<=1,Math.floor((x+eta)/10)===1&&Math.floor((t+theta)/10)===0&&Math.floor((r+phi)/10)===1,t===x%10+(x+eta)%10,r===(t+1)%10+(t+theta)%10,q===r%10+(r+phi)%10,ul===Math.floor(x/10)&&tl===Math.floor((t+1)/10)&&rl===Math.floor(r/10),[9,12,13,14].includes(x)&&[9,10,11,14].includes(q)];ck("Declared row"+(i+1)+" exact equations and covers",results.every(Boolean));rowReceipts.push({row:rows[i],groups:results.length,passed:true})}
ck("x12 narrowed through original Q lower bound",after.includes("have hTBounds : 4≤t ∧ t≤5")&&after.includes("have hRBounds : 9≤r ∧ r≤12")&&after.includes("have hRNine : r=9"));
ck("x13 eta0 uses R13..14 and retains theta1/phi1",after.includes("have hRBounds : 13≤r ∧ r≤14")&&after.includes("have hRFourteen : r=14")&&after.includes("have hThetaOne : theta=1"));
ck("x13 eta1 retains both phi values",after.includes("have hRValue : r=15+theta")&&after.includes("rcases hPhiCases with hPhiZero | hPhiOne"));
ck("x14 eta0 uses original allowed cover twice",after.includes("have hRValue : r=17+theta")&&(after.match(/rcases hAllowed with h9 \| h10 \| h11 \| h14/g)||[]).length===4);
const built=new Function(f["build_source.mjs"]+";return buildE17R3DeductiveRepair;")()(r2);
eq("Inspected pure-text builder reproduces current source",built.source,source);eq("Builder exact before",built.old_block,before);eq("Builder exact after",built.new_block,after);
const failure=JSON.parse(f["context/R2_FAILURE.json"]),manifest=JSON.parse(f["context/R2_FAILURE_MANIFEST.json"]),log=f["context/R2_COMPILE.log"];
eq("Actual failed run",failure.run,51944433947);eq("Actual failed job",failure.job,160602121003);eq("Rejected source identity",failure.source.sha256,P(r2).sha256);
eq("Actual error log matches failed compile record",P(log).sha256,failure.compile.log_sha256);eq("Actual failure report immutable binding",P(f["context/R2_FAILURE.json"]).git_blob,"9bfeb33e930d05ce1cb5ae0a374550c1d4ab193a");
ck("Actual heartbeat diagnostic retained",log.includes("116:60: error: (deterministic) timeout at \x60whnf\x60, maximum number of heartbeats (4000000)")&&log.includes("unknown identifier 'scalar_mirrored_seven_rows'"));
ck("Original failed stage no acceptance",failure.status==="ORIGINAL_COMPILE_FAILED_NO_ACCEPTANCE"&&failure.compile.exit_code===1&&failure.original_intake.log===1&&failure.original_intake.archive===0&&failure.original_intake.status==="CLOSED");
ck("Complete failure custody inventory24 present and7 absent",manifest.exact_original_members===24&&Object.keys(manifest.explicit_absent_members).length===7&&Object.keys(manifest.files).length===31);
ck("No original object replay or audit",Object.keys(manifest.explicit_absent_members).some(k=>k.endsWith(".olean"))&&["replay.json","replay.log","audit.json","audit.log"].every(x=>Object.keys(manifest.explicit_absent_members).some(k=>k.endsWith("/"+x))));
const findings=[
{topic:"Exact repair boundary",result:"Only scalar_mirrored_seven_rows proof body changes. Every declaration header, other declaration body, public33-argument type/proof, full imported audit, and resource option is byte-identical."},
{topic:"Q cover use",result:"The original Q alternatives imply q>=9; later x13/eta1 and x14/eta0 branches also retain the full original disjunction when excluding intermediate Q12/13/15/16/17."},
{topic:"x9",result:"U-back1 forces eta1; T9 and T-back0 force theta0; R9 and R-back1 force phi1. The first row is selected."},
{topic:"x12",result:"T in4..5 gives R in9..12. Q>=9 excludes R10..12, giving T4,R9,eta0,theta0,phi1. The second row is selected."},
{topic:"x13 eta0",result:"T6 gives R13..14; Q>=9 forces R14 and phi1, hence theta1. The third row is selected."},
{topic:"x13 eta1",result:"T7 gives R15+theta. Theta1 would give Q12 or13, outside the original cover. Theta0 leaves both phi0/Q10 and phi1/Q11; rows4 and5 are retained."},
{topic:"x14 eta0",result:"T8 gives R17+theta. The original cover excludes theta1/Q16-or17 and phi1/Q15, leaving row6 with theta0,phi0,Q14."},
{topic:"x14 eta1",result:"T9 and T-back0 force theta0; R9 and R-back1 force phi1, giving row7 and TL-next1."},
{topic:"Constructor/API typing",result:"Seven explicit Or destinations agree with the right-associated seven-row predicate; each constructor supplies all ten fields in declaration order. unfold exposes the original goal; no new external theorem API is used."},
{topic:"Actual-row public boundary",result:"Public conclusions keep four actual incoming profiles and conditional selected-Q refinement. The scalar lemma does not introduce free carries, room assumptions, or an unconditional Q cover."},
{topic:"Audit and provenance",result:"The full expanded example and axiom query are identical to the original210+17 and R2 74+8 reviewed audit. Those records remain historical inputs, separate from this current delta review."},
{topic:"Failure and validation limits",result:"The original R2 heartbeat timeout and absent object/replay/audit remain rejected custody. This is independent source/API/arithmetic review, with zero native/provider/ref operations and no measured runtime improvement or canonical acceptance claim."}
];
return{schema:"p196-support-e17-r3-independent-source-delta-review-v1",status:"PASS_INDEPENDENT_SOURCE_DELTA_API_MATH_REVIEW_NATIVE_PENDING",reviewer:"/root/support_witness_lean",source_author:"/root",module:packet.module,endpoints:originalReview.endpoints,packet:P(packetRaw),source:sourcePin,audit:auditPin,original_full_source_review:{...P(f["context/ORIGINAL_FULL_SOURCE_REVIEW.json"]),checks:210,findings:17},prior_r2_delta_review:{...P(f["context/R2_SOURCE_REVIEW.json"]),checks:74,findings:8},delta:{declaration:"scalar_mirrored_seven_rows",before_pin:P(before),after_pin:P(after),whole_source_byte_delta:sourcePin.bytes-P(r2).bytes,exact_forward_inverse:true,scalar_header_unchanged:true,public_type_proof_audit_unchanged:true},full_endpoint_type:originalReview.full_endpoint_type,full_expanded_example:originalReview.full_expanded_example,full_audit:audit,public_arguments:originalReview.public_arguments,scalar_statement:header(after),scalar_proof:after.slice(header(after).length),declared_rows:rows,supplied_row_receipts:rowReceipts,file_pins:Object.fromEntries(Object.entries(f).map(([k,v])=>[k,P(v)])),original_failure:{commit:"c564fb1a6421a38458389f75999a7eb38b91c5a8",report:P(f["context/R2_FAILURE.json"]),manifest:P(f["context/R2_FAILURE_MANIFEST.json"]),compile_log:P(log),run:failure.run,job:failure.job,intake:failure.original_intake,accepted:false},check_count:checks.length,checks,all_checks_pass:true,finding_count:findings.length,findings,execution:{javascript_byte_structural_and_fixed_supplied_row_checks:true,host_probes:0,native:0,old_native:0,provider_original_reads:0,ref_mutations:0,new_assignment_search:0},limitations:["Static and mathematical source review only; Lean elaboration, compilation, same-object replay, full audit execution and canonical acceptance remain pending.","Seven fixed declared rows were substituted; no assignment-space or orbit search was performed.","No cap or runtime increase and no measured performance conclusion."]};
}
