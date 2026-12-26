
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

function reviewOneLow(input){
 const checks=[],check=(x,n,d)=>{if(!x)throw Error(n);checks.push({name:n,passed:true,...(d?{detail:d}:{})});};
 const P=s=>{const b=utf8(s);return{bytes:b.length,sha256:sha256(b),git_blob:gitBlob(b)};};
 const core=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob}),eq=(a,b)=>canon(a)===canon(b);
 const old=JSON.parse(input.originalPacket),current=JSON.parse(input.currentPacket),parent=JSON.parse(input.parentPacket);
 check(P(input.originalPacket).git_blob==="026500715fb840f946544338308c9e9975b22e08","Exact original packet");
 check(P(input.currentPacket).git_blob==="93e7da541490ece21974bb6c1f9bfacb3fc9a29e","Exact current V2 packet");
 check(P(input.parentPacket).git_blob==="cc80841a2829be4eb350802fc255224cdb07195a","Exact cc808 provenance packet");
 for(const[label,p]of[["original",old],["current",current]])for(const[n,r]of Object.entries(p.files))check(eq(P(r.content),core(r)),label+" complete file "+n);
 const source=current.files["OneLowTwoBackBoundary.lean.txt"].content,original=old.files["OneLowTwoBackBoundary.lean.txt"].content,
 audit=current.files["ImportedAudit.lean.txt"].content,meta=JSON.parse(current.files["ENDPOINTS.json"].content);
 const parentSource=parent.files["ElevenFiveFourMirroredOneTenZeroElevenAdvance.lean.txt"].content;
 check(P(parentSource).sha256==="b7783e2c844b81d32a47a9e225e57a2dbda95cb8b3e92c7a6264bb9a0239ff7c","Exact parent source provenance");
 check(P(source).git_blob==="139d6701dc53c4101444fd641a96917c2d38aa4b"&&P(source).sha256==="296eb0bc699a74268615efed62b6e11f384d8645a07e0125d96b5cf4b0ec17fb","Current source pin");
 check(audit===old.files["ImportedAudit.lean.txt"].content&&P(audit).git_blob==="a6822a978d47da591bff0800cfd6dc31ac563fa1","Unchanged full6 audit");
 check(current.files["ENDPOINTS.json"].content===old.files["ENDPOINTS.json"].content,"Unchanged full6 metadata");
 const foundation=current.files["context/LychrelDigitSums.lean.txt"].content;
 check(P(foundation).sha256==="ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57","Exact accepted Foundation source");
 check(eq(source.match(/^import .+$/gm),["import P196.Foundations.LychrelDigitSums"]),"Sole accepted Foundation import");
 check(!/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(source),"No incomplete or native proof directive");
 for(const v of["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"])check(source.includes("set_option "+v),"Unchanged option "+v);
 const repair=JSON.parse(current.files["ALIAS_REPAIR.json"].content);
 let changed=original;for(const[at,r]of repair.changes.entries()){check(changed.split(r.old).length===2,"Unique observed alias proof "+at);changed=changed.replace(r.old,r.current);}
 check(changed===source,"All current source bytes are four exact alias edits");
 let inverse=source;for(const r of repair.changes.slice().reverse())inverse=inverse.replace(r.current,r.old);
 check(inverse===original,"Whole source inverse exact");
 check(repair.changes.length===4&&eq(repair.observed_sites,[264,265,268,269]),"Exactly four observed sites");
 const names=["scalar_boundary_rows","strict_with_seven_lower","selected_boundary_rows","actual_boundary_rows","matched_eight_predecessor_lower","actual_matched_eight_strict"];
 function theorem(s,name){const marker="theorem "+name,at=s.indexOf(marker);check(at>=0,"Declaration present "+name);const proof=s.indexOf(" := by",at);return{header:s.slice(at+marker.length,proof),body:s.slice(proof+6,s.indexOf("\n\n",proof+6))};}
 function args(header){const out=[];let i=0;while(i<header.length){while(/\s/.test(header[i]||"")&&i<header.length)i++;if(header[i]!== "(")break;let depth=1,j=i+1;while(j<header.length&&depth){if(header[j]==="(")depth++;if(header[j]===")")depth--;j++;}check(depth===0,"Balanced public binder");const group=header.slice(i+1,j-1),colon=group.indexOf(":");check(colon>0,"Typed public binder");out.push(...group.slice(0,colon).trim().split(/\s+/));i=j;}return out;}
 const normal=s=>s.replace(/\s+/g,"");
 const defStart=source.indexOf("def BoundaryRows"),bodyStart=source.indexOf(":=\n",defStart)+3,bodyEnd=source.indexOf("\ntheorem ",bodyStart),definition=source.slice(bodyStart,bodyEnd).trim();
 function expand(s){let cursor=0;for(;;){const at=s.indexOf("BoundaryRows ",cursor);if(at<0)break;let i=at+"BoundaryRows".length,terms=[];for(let n=0;n<7;n++){while(/\s/.test(s[i]))i++;let start=i;if(s[i]==="("){let dep=1;i++;while(dep){if(s[i]==="(")dep++;if(s[i]===")")dep--;i++;}}else{while(/[A-Za-z0-9_']/.test(s[i]||"")&&i<s.length)i++;}terms.push(s.slice(start,i));}const vars=["x","y","z","q","eta","theta","phi"],map=Object.fromEntries(vars.map((v,k)=>[v,terms[k]]));const repl="("+definition.replace(/\b(x|y|z|q|eta|theta|phi)\b/g,v=>"("+map[v]+")")+")";s=s.slice(0,at)+repl+s.slice(i);cursor=at+repl.length;}return s;}
 const actualPublic=Array.from(source.matchAll(/^theorem (\w+)/gm),m=>m[1]);
 check(eq(actualPublic,names)&&eq(meta.map(r=>r.name),names),"Exactly six public endpoints in exact order");
 const counts=[17,10,9,15,12,23],fullTypes=[];
 const examples=Array.from(audit.matchAll(/^example\b/gm),m=>m.index);
 check(examples.length===6&&(audit.match(/^#print axioms /gm)||[]).length===6,"Six full audit examples and six axiom queries");
 for(let i=0;i<6;i++){
   const n=names[i],a=theorem(source,n),b=theorem(original,n),argumentNames=args(a.header);
   check(a.header===b.header,"Whole unchanged public header "+n);
   check(argumentNames.length===counts[i]&&eq(argumentNames,meta[i].argument_names),"Complete argument inventory "+n);
   const expanded=expand(a.header);check(normal(expanded)===normal(meta[i].full_type),"Independent definition-expanded full type "+n);
   const block=audit.slice(examples[i],i<5?examples[i+1]:audit.length),end=block.indexOf(" := by");
   check(normal(block.slice(7,end))===normal(expanded),"Literal full audit hypotheses/result "+n);
   check(block.includes("using ("+n+" "+argumentNames.join(" ")+")"),"Audit exact theorem application "+n);
   check((block.match(/^#print axioms /gm)||[]).length===1&&block.includes("#print axioms "+n),"Exact endpoint axiom query "+n);
   fullTypes.push({name:n,arguments:counts[i],argument_names:argumentNames,full_type:meta[i].full_type});
 }

 function decl(s,name,privateFlag=false){const re=new RegExp("^(?:"+ (privateFlag?"private ":"")+"(?:theorem|def)) "+name+"\\b","m"),m=re.exec(s);check(!!m,"Exact helper/API declaration "+name);const end=s.indexOf("\n\n",m.index);return s.slice(m.index,end<0?s.length:end);}
 for(const n of["back_equation","growth_identity"])check(decl(source,n,true)===decl(parentSource,n,true),"Literal cc808 private helper "+n);
 const foundationAPIs={};for(const n of["Admissible","carry_bounded","folded_carry_transition","folded_emission_no_overflow","next_column_overflow_interior","column_equation","admissible_next","nextWidth"]){foundationAPIs[n]=decl(foundation,n);check(foundationAPIs[n].length>30,"Actual Foundation API "+n);}
 check(source.includes("hWU : nextWidth u L=L := by\n    unfold nextWidth\n    exact if_pos (show carry u L=0 from hU0)")&&source.includes("hWT : nextWidth T L=L := by\n    unfold nextWidth\n    exact if_pos (show carry T L=0 from hTNG)"),"Typed actual width equalities");
 check(source.includes("NormalizationBridge.admissible_next u L hu")&&source.includes("NormalizationBridge.admissible_next T L hTAdm"),"Same-row admissibility transports");
 check((source.match(/Nat.sub_le L \(i\+1\)/g)||[]).length===3,"Three actual reflected-inner bit bounds");
 check(source.includes("rw [hUB] at hUBEq")&&source.includes("rw [hTB] at hTBEq")&&source.includes("rw [hRB] at hRBEq"),"Back clocks0/1/1 supplied at actual indices");
 check(source.includes("rw [hIndex,hUL] at hTF")&&source.includes("rw [hIndex,hTL,Nat.add_zero] at hRF")&&source.includes("rw [hIndex,hRL,Nat.add_zero] at hQF"),"Low clocks1/0/0 retained in emission identities");
 const expectedRows=[[4,9,9,9,0,1,1],[6,14,9,9,1,1,1],[8,17,14,9,0,0,1],[8,17,15,10,0,1,0],[8,17,15,11,0,1,1],[8,18,17,14,1,1,0],[9,9,9,9,0,1,1]];
 const rows=definition.split("∨").map(r=>Array.from(r.matchAll(/(?:x|y|z|q|eta|theta|phi)=(\d+)/g),m=>Number(m[1])));
 check(eq(rows,expectedRows),"Exact seven correlated rows");
 const corroboration=[];
 for(const[i,r]of rows.entries()){const[x,y,z,q,e,t,p]=r,tests={
 x_back:Math.floor((x+e)/10)===0,y_back:Math.floor((y+t)/10)===1,z_back:Math.floor((z+p)/10)===1,
 y_emission:y===(x+1)%10+(x+e)%10,z_emission:z===y%10+(y+t)%10,q_emission:q===z%10+(z+p)%10,
 cover:[9,10,11,14].includes(q),bits:[e,t,p].every(b=>b===0||b===1)};
 for(const[k,v]of Object.entries(tests))check(v,"Declared row"+i+" "+k);
 corroboration.push({row:r,outgoing_low:[Math.floor((x+1)/10),Math.floor(y/10),Math.floor(z/10)]});
 }
 const strict=rows.filter(r=>r[0]>=7&&r[3]===9),exit=rows.filter(r=>[10,11,14].includes(r[3]));
 check(eq(strict,[rows[2],rows[6]]),"Seven-lower plusQ9 retains exactly8 and9");
 check(eq(exit,[rows[3],rows[4],rows[5]]),"Selected Q10/11/14 retains all three rows");
 const steps=[
 "have hX9 : x≤9 := by omega","by_cases hNine : x=9","have hE0 : eta=0 := by omega",
 "have hYLinear : y=2*x+1+eta","have hYRange : 9≤y ∧ y≤18",
 "by_cases hYNine : y=9","have hZLinear : z+20=2*y+theta",
 "have hZRange : 9≤z ∧ z≤17","by_cases hZNine : z=9","have hQLinear : q+20=2*z+phi",
 "rcases hCover with hQ9 | hQ10 | hQ11 | hQ14"];
 for(const n of steps)check(source.includes(n),"Constructive completeness step "+n);
 check(!source.includes("interval_cases")&&!source.includes("native_decide"),"No assignment-search proof mechanism");
 check(source.includes("rw [heu i hiL,hPrevious] at hG")&&source.includes("have hB := carry_bounded e E"),"Matched E8/17 predecessor lower bound uses actual growth and bounded back");
 const frame=decl(parentSource,"ElevenControlledFourteen");
 for(const token of["k+1<E","carry u (L-(k+1))=0","carry T (L-(k+1))=1","carry R (L-(k+1))=1","carry u (k+1)=1","carry T (k+1)=0","carry R (k+1)=0","e k=8+9*carry e (E-k)"])check(frame.includes(token),"Exact pending cc808 supplier field "+token);
 check(decl(parentSource,"ElevenSelectedAdvancedFrame").includes("k+1=selected"),"Pending selected equality remains present");
 const failure=JSON.parse(current.files["history/attempt1/RESULT.json"].content),receipt=JSON.parse(current.files["history/attempt1/evidence/compile.json"].content),log=current.files["history/attempt1/evidence/compile.log"].content,reuse=JSON.parse(current.files["history/attempt1/evidence/dependency-reuse.json"].content);
 check(failure.status==="FAILED"&&failure.native_processes===1&&failure.old_native===0&&failure.stages.length===1,"Actual original compile-only failure context");
 check(eq(failure.stages[0],receipt)&&receipt.exit_code===1&&receipt.status==="FAIL","Original receipt matches full result");
 check(receipt.source_sha256===P(original).sha256&&receipt.audit_source_sha256===P(audit).sha256,"Original failed source and unchanged audit");
 check(receipt.log_sha256===P(log).sha256&&repair.log_sha256===P(log).sha256,"Exact actual failure log");
 check(eq(Array.from(log.matchAll(/\.lean:(\d+):37: error:/g),m=>Number(m[1])),[264,265,268,269]),"Four exact observed alias diagnostics");
 check(receipt.dependency_reuse_sha256===P(current.files["history/attempt1/evidence/dependency-reuse.json"].content).sha256&&reuse.old_native===0,"Original oldFoundation copy receipt");
 check(reuse.files["LychrelDigitSums.lean"].sha256===P(foundation).sha256,"Original Foundation source identity");
 check(reuse.files["LychrelDigitSums.olean"].sha256==="a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4","Existing accepted Foundation object descriptor; no reread");
 check(receipt.limits.memory_bytes===8589934592&&receipt.limits.cpu_seconds===1200&&receipt.limits.wall_seconds===1200&&receipt.command.includes("-j1")&&receipt.command.includes("-DwarningAsError=true"),"Actual strict bounded original compile");

 const findings=[
 {topic:"Scope",finding:"Six public endpoints are reviewed in full: argument counts17,10,9,15,12,23. The module literally imports only the accepted Foundation."},
 {topic:"Scalar hypotheses",finding:"The scalar supplier preserves three quotient constraints0/1/1, inner bits at most1, all modular emissions and the explicit Q cover."},
 {topic:"Completeness",finding:"The proof splits x=9, then y=9 and z=9; all remaining branches use q+20=2z+phi and the supplied Q alternatives. This is deductive classification, not an assignment census."},
 {topic:"Wrap boundary",finding:"x=9 forces eta0 and y=z=q=9 with theta=phi=1. The wrap case is retained explicitly."},
 {topic:"Small rows",finding:"The y=9 branch gives x4/eta0; the z=9 branch gives x6/eta1. These rows are excluded only after the separate lower7 hypothesis."},
 {topic:"Nonwrap rows",finding:"For q9,10,11,14 with z>=10 the balances give(8,17,14,9),(8,17,15,10),(8,17,15,11),(8,18,17,14), preserving correlated bits."},
 {topic:"Physical API",finding:"Actual U/T/R admissibility and widths come from accepted Foundation APIs. Each nongrowth premise is retained; actual Q cover remains explicit."},
 {topic:"Indices",finding:"The physical theorem requires i<L and uses reflected clocksL-i,L-(i+1) and outgoing lowi+1. Growing history separately requires0<i<E."},
 {topic:"Growing predecessor",finding:"The SAME E historye(i-1)=8+9b and growth give u(i)+b=output e(i)+8+c. Natural output/c andb<=1 yield u(i)>=7 without an added E-low assumption."},
 {topic:"Strict branch",finding:"Lower7/Q9 retains exactly U8/T17/R14 and U9/T9/R9, with all six actual outgoing low/reflected carries."},
 {topic:"Selected equality",finding:"The selected scalar theorem retains Q10,Q11,Q14 with full rows. It asserts no unconditional recurrence or new first-exit selection."},
 {topic:"Audit",finding:"All six full hypotheses/results are independently expanded and matched to literal audit examples, argument applications and axiom queries. Audit7072/f492 remains exact."},
 {topic:"Helper provenance",finding:"Both private wrappers match cc808 byte-exactly; their underlying Foundation statements were read directly."},
 {topic:"Parent compatibility",finding:"At i=k+1, cc808 supplies exactly low100/back011,roomi<E and E8/17 history. Its selected equality survives; the pending parent is provenance, not an import."},
 {topic:"Original failure",finding:"Exactattempt1 failed compile45.34164904799991s with four alias mismatches264/265/268/269; native1/old0, no object/replay/audit or acceptance."},
 {topic:"V2 repair",finding:"Only four observed simpa bodies become typed calc: definitional equality accepts hOutT/R, then scalar rewriting closes the numeral. All remaining bytes, headers and full audit inverse exactly."},
 {topic:"Qualification",finding:"This is a source/API/math review ofV2. Seven supplied-row substitutions corroborate rows only; completeness comes from the inspected proof. Reviewer native0."},
 {topic:"Evidence gate",finding:"Root prototype completion and final original evidence are a separate review/admission step. Originalattempt1 failure provides no acceptance credit."}
 ];
 return{schema:"p196-one-low-two-back-independent-source-review-v1",status:"PASS_SOURCE_API_MATH_CURRENT_V2",
 reviewer:"support_witness_lean",independence:"Root authored source and repair; reviewer authored neither and performed no native.",
 packet:P(input.currentPacket),original_packet:P(input.originalPacket),parent_packet:P(input.parentPacket),
 module:"P196.Direct196Nongrowth.OneLowTwoBackBoundary",source:P(source),audit:P(audit),foundation:P(foundation),
 full_endpoints:6,endpoints:fullTypes,argument_counts:counts,current_source_correction_by_reviewer:false,
 checks_count:checks.length,checks,findings_count:findings.length,findings,literal_rows:corroboration,
 foundation_api_statements:foundationAPIs,helper_provenance:"cc80841a2829be4eb350802fc255224cdb07195a",
 current_repair:{four_exact_inverse_spans:true,old_source:P(original),current_source:P(source),repair:P(current.files["ALIAS_REPAIR.json"].content),original_failure:failure,original_log:P(log)},
 native_processes_by_reviewer:0,old_native_processes_by_reviewer:0,provider_original_requests:0,git_ref_actions:0,assignment_searches:0,
 mathematical_scope:"Exact local low100/back011 and conditional matchedE8/17 lower/strict specializations. No whole196 conclusion, witness change or closed recurrence."
 };
}
