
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

function reviewMirroredFourSmall(rawPacket,acceptedCore){
 const checks=[],ok=(name,v)=>{if(!v)throw Error(name);checks.push({name,passed:true});},pin=s=>({bytes:utf8(s).length,sha256:sha256(utf8(s)),git_blob:gitBlob(utf8(s))});
 const p=JSON.parse(rawPacket),f=p.files,get=k=>{if(!f[k]||typeof f[k].content!=="string")throw Error("Missing complete file "+k);return f[k].content;};
 ok("Exact frozen source packet",pin(rawPacket).git_blob==="d38f38c1c0998b6d016da49a8a56fef85d5e2f76"&&pin(rawPacket).sha256==="14d705c89908e6e53cf411353a0aa7a7acaba6a731613d9df2572a43c0191b00");
 ok("Exactly23 complete packet bodies",Object.keys(f).length===23);
 for(const [path,v]of Object.entries(f)){const q=pin(v.content);ok("Whole length "+path,q.bytes===v.bytes);ok("Whole SHA256 "+path,q.sha256===v.sha256);ok("Git object identity "+path,q.git_blob===v.git_blob);ok("Safe relative path "+path,!path.startsWith("/")&&!path.split("/").includes(".."));}
 const source=get("ElevenFiveFourMirroredFourSmallFollowing.lean.txt"),audit=get("ImportedAudit.lean.txt"),meta=JSON.parse(get("ENDPOINTS.json")),construction=JSON.parse(get("CONSTRUCTION.json"));
 const moduleName="P196.Direct196Nongrowth.ElevenFiveFourMirroredFourSmallFollowing",names=["physical_low_zero_one_back_zero_zero_one","physical_mirrored_low_zero_one_rows","physical_mirrored_four_incoming_rows"],full=names.map(n=>moduleName+"."+n);
 ok("Source exact frozen identity",pin(source).bytes===22964&&pin(source).sha256==="82da5130269531fee3e5f5c42583c116a49788fa810ca3a67e51ae3a9ba12668"&&pin(source).git_blob===p.source.git_blob);
 ok("Audit exact frozen identity",pin(audit).bytes===7137&&pin(audit).sha256==="a97c77b7ca5c4d300f4389d116205ff05e23812ebb98503384976874735a3ac4"&&pin(audit).git_blob===p.audit.git_blob);
 ok("One unchanged Foundation import",canon(source.match(/^import .+$/gm))===canon(["import P196.Foundations.LychrelDigitSums"]));
 ok("Exact public namespace",source.includes("\nnamespace "+moduleName+"\n")&&source.endsWith("end "+moduleName+"\n"));
 ok("Three current endpoints",canon(meta.endpoints)===canon(full));
 ok("Three source declarations and audits",(source.match(/^theorem /gm)||[]).length===3&&(audit.match(/^example\b/gm)||[]).length===3);
 ok("No source proof escape",!/\b(sorry|admit|axiom|unsafe|implemented_by|native_decide|run_tac)\b|#eval|extern/.test(source));
 ok("No unavailable tactic",!/\b(by_contra|norm_num|interval_cases|aesop)\b/.test(source));
 ok("No free implicit variables",source.includes("set_option autoImplicit false")&&audit.includes("set_option autoImplicit false"));
 ok("Unchanged finite resource options",[source,audit].every(s=>s.includes("set_option maxHeartbeats 4000000")&&s.includes("set_option Elab.async false")&&!s.includes("maxHeartbeats 0")));
 function split(text,marker){const start=text.indexOf(marker);if(start<0)throw Error(marker);const begin=start+marker.length;let d=0,colon=-1;for(let i=begin;i<text.length;i++){if("([{".includes(text[i]))d++;else if(")]}".includes(text[i]))d--;if(d===0&&text[i]===":"&&text[i+1]!=="="&&colon<0)colon=i;if(d===0&&colon>=0&&text.startsWith(":= by",i))return{binders:text.slice(begin,colon).trim(),result:text.slice(colon+1,i).trim(),header:text.slice(start,i+5)};}throw Error("Type boundary "+marker);}
 const declarations=names.map(n=>split(source,"theorem "+n)),examples=meta.type_examples.map(e=>split(e,"example"));
 ok("All full examples explicit",meta.type_examples.length===3&&!/FollowingRows|NineRows|Profile/.test(audit));
 for(let i=0;i<3;i++){ok("Literal complete binders "+names[i],declarations[i].binders===examples[i].binders);ok("Literal complete result "+names[i],declarations[i].result===examples[i].result);ok("One exact endpoint call in full audit "+i,meta.type_examples[i].includes("exact "+full[i]+" "));ok("Stored public declaration exact "+i,source.includes(get("public/"+names[i]+".lean.txt")));ok("Stored proof exact "+i,source.includes(get("proofs/"+names[i]+".lean.txt")));ok("Current carries are derived, not free bits "+i,!/\((eta|theta|phi)\b/.test(declarations[i].binders));}
 const rendered=meta.audit_header+meta.type_examples.map(s=>s.trimEnd()).join("\n\n")+"\n\n"+full.map(n=>"#print axioms "+n).join("\n")+"\n";
 ok("Complete canonical audit reconstruction",rendered===audit);
 ok("Exact source construction inverse",source===construction.header+construction.private_parts.map(s=>s.trimEnd()).join("\n\n")+"\n\n"+construction.heads.map((h,i)=>h+construction.proofs[i]).join("\n")+"\n"+construction.prints+"end "+moduleName+"\n");
 ok("Actual accepted precursor source identity",pin(acceptedCore).bytes===8365&&pin(acceptedCore).sha256==="536dc24c17608cabc9e6f9c4fa78c8928421436be7dd0b99910f14a69d9e0d2d"&&pin(acceptedCore).git_blob==="96859909ab81043347079d4b78b1f7fbaf79826a");
 ok("Packet precursor equals Root-held accepted body",get("context/IncomingCore.accepted.lean.txt")===acceptedCore);
 for(const name of ["back_equation","growth_identity","small_following_input"]){const a=acceptedCore.indexOf("private theorem "+name),next=/\n(?:private )?theorem /g;next.lastIndex=a+1;const hit=next.exec(acceptedCore),body=acceptedCore.slice(a,hit?hit.index:acceptedCore.indexOf("\n#print",a)).trimEnd()+"\n";ok("Exact accepted helper "+name,body===get("copied/"+name+".lean.txt"));ok("Unchanged helper embedded "+name,source.includes(body.trimEnd()));}
 const begin=acceptedCore.indexOf("  have hTNG : carry T L=0 := hT0"),end=acceptedCore.indexOf("  have hEAt",begin),prefix=acceptedCore.slice(begin,end);
 ok("Exact accepted physical precursor prefix",get("copied/ACCEPTED_PHYSICAL_PREFIX.lean.txt")===prefix&&construction.accepted_prefix===prefix);
 ok("Public precursor uses exact accepted prefix",construction.proofs[0].includes(prefix)&&construction.proofs[0].endsWith("  exact hUCases\n"));
 ok("Public precursor has no A/E/Q cover assumptions",!/(Admissible E|Admissible A|hEPrevious|hAPrevious|hCover|hR0)/.test(declarations[0].binders));
 ok("Six-row result uses precursor directly",construction.proofs[1].includes("have hUCases := physical_low_zero_one_back_zero_zero_one"));
 const rows=JSON.parse(get("SUPPLIED_SIX_ROWS.json")),expected=[[2,4,9,9,0,0,1],[3,6,14,9,0,1,1],[3,7,15,10,1,0,0],[3,7,15,11,1,0,1],[4,8,17,14,0,0,0],[4,9,9,9,1,0,1]];
 ok("All six literal correlations retained",canon(rows.map(r=>[r.u,r.T,r.R,r.Q,r.eta,r.theta,r.phi]))===canon(expected));
 const rowText=r=>"(u k="+r.u+" ∧ T k="+r.T+" ∧ R k="+r.R+" ∧ Q k="+r.Q+" ∧ carry u (L-(k+1))="+r.eta+" ∧ carry T (L-(k+1))="+r.theta+" ∧ carry R (L-(k+1))="+r.phi+" ∧ carry u (k+1)="+r.next_low[0]+" ∧ carry T (k+1)="+r.next_low[1]+" ∧ carry R (k+1)="+r.next_low[2]+")";
 rows.forEach((r,i)=>{ok("Supplied row U emission "+i,r.T===r.u%10+(r.u+r.eta)%10);ok("Supplied row T emission "+i,r.R===(r.T+1)%10+(r.T+r.theta)%10);ok("Supplied row R emission "+i,r.Q===r.R%10+(r.R+r.phi)%10);ok("Supplied reflected cuts "+i,Math.floor((r.u+r.eta)/10)===0&&Math.floor((r.T+r.theta)/10)===0&&Math.floor((r.R+r.phi)/10)===1);ok("Supplied next low cuts "+i,canon(r.next_low)===canon([Math.floor(r.u/10),Math.floor((r.T+1)/10),Math.floor(r.R/10)]));ok("Full public supplied row "+i,declarations[1].result.includes(rowText(r)));if(i>0)ok("All surviving rows retained "+i,declarations[2].result.includes(rowText(r)));});
 ok("Scalar proof covers each original x and actual bit alternative",source.includes("rcases hx with hx | hx | hx <;>")&&source.includes("rcases heCases with he0 | he1 <;>")&&source.includes("rcases htCases with ht0 | ht1 <;>")&&source.includes("rcases hpCases with hp0 | hp1 <;> omega"));
 ok("No preceding-Q5 substitution",!/(physical_five_tail_nine_rows|hQPrevious|Q[^\n]*k-1[^\n]*=5)/.test(source));
 ok("Exact cover includes Q10 and Q11",declarations[1].binders.includes("L k=10")&&declarations[1].binders.includes("L k=11"));
 ok("Incoming preserves entire preceding point",declarations[2].result.includes(declarations[1].result));
 ok("Actual previous E3+9epsilon and matching low retained",declarations[2].binders.includes("e (k-1)=3+9*carry e (E-(k-1))")&&declarations[2].binders.includes("carry e k=carry e (E-(k-1))"));
 ok("Exactly sufficient next-column physical room",declarations[2].binders.includes("(hRoom : k+1<E)")&&declarations[2].binders.includes("(hk0 : 0<k)"));
 ok("No A or selector or next-Q hypothesis",!/(selected|Admissible A|hAPrevious|L \(k\+1\)=)/.test(declarations[2].binders));
 const proof=construction.proofs[2];
 ok("Actual E column balance uses retained growth and low",proof.includes("rw [heu k hkL,hEPrevious] at hEGrowth")&&proof.includes("rw [hELow] at hEColumn")&&proof.includes("e k+carry e (E-k)+3=u k+10*carry e (k+1) := by omega"));
 ok("All four E bit bounds retained",["hEpsilon","hNu","hDelta","hEll"].every(n=>proof.includes("have "+n+" : carry e ")));
 ok("Current and next E widths derived",proof.includes("have hkE : k<E := by omega")&&proof.includes("have hNextL : k+1<L := by omega"));
 ok("U2 forces exact E9/back0 through quotient split",proof.includes("have hEProfile := two_incoming_e_profile")&&proof.includes("have hENine : e k=9 := hEProfile.1")&&proof.includes("have hNuZero : carry e (E-k)=0 := hEProfile.2.1"));
 ok("U2 uses actual outgoing cuts from the six-row theorem",proof.includes("obtain ⟨_hU,_hT,_hR,_hQ,hUBNext,hTBNext,_hRBNext,hULNext,_hTLNext,_hRLNext⟩ := h1")&&proof.includes("exact ⟨hULNext,hUBNext,hTBNext⟩"));
 ok("Same E successor growth gives U lower bound",proof.includes("growth_identity e E (k+1) he heg hNext0 hRoom")&&proof.includes("rw [hNextPrevious,heu (k+1) hNextL,hENine,hNuZero] at hNextGrowth")&&proof.includes("have hLower : 9≤u (k+1) := by omega"));
 ok("Actual U reflected cut forces nine and inner zero",proof.includes("rw [hUBNext] at hNextUBack")&&proof.includes("have hUNine : u (k+1)=9 := by omega")&&proof.includes("have hInnerZero : carry u (L-((k+1)+1))=0 := by omega"));
 ok("Exact next emission yields18 and actual T-back0 contradiction",proof.includes("rw [hUNine,hULNext,hInnerZero] at hNextTF")&&proof.includes("have hTEighteen : T (k+1)=18 := by omega")&&proof.includes("rw [hTBNext,hTEighteen] at hNextTBack\n    omega"));
 ok("Only U2 row is eliminated",proof.includes("exact False.elim (hNoTwo h1.1)")&&["Or.inl h2","Or.inl h3","Or.inl h4","Or.inl h5","Or.inr (h6)"].every(s=>proof.includes(s)));
 ok("Three intervals explicitly normalized in E quotient helpers",["by_cases hSmall : e≤8","by_cases hNine : e=9","have hTen : 10≤e","have hBDiv : (e+delta)/10=delta","have hDiv : (e+delta)/10=0","have hDiv : (e+delta)/10=1"].every(s=>source.includes(s)));
 ok("Both U3 E0/E9 alternatives explicit",declarations[2].result.includes("u k=3 ∧ ((e k=0")&&declarations[2].result.includes("e k=9 ∧ carry e (E-k)=1 ∧ carry e (E-(k+1))=1"));
 ok("E9 previous bit1 retained",declarations[2].result.includes("carry e (k+1)=1 ∧ carry e (E-(k-1))=1"));
 ok("Both U4 E1/E10 alternatives explicit",declarations[2].result.includes("u k=4 ∧ ((e k=1")&&declarations[2].result.includes("e k=10 ∧ carry e (E-k)=1 ∧ carry e (k+1)=1"));
 ok("No original196 or recurrence assertion",!/theorem[^\n]*(original196|recurrence|lychrel|nonpalindrom)/i.test(source));
 for(const [label,text]of [["source",source],["audit",audit]])for(const [a,b]of [["(",")"],["[","]"],["⟨","⟩"]]){let depth=0;for(const c of text){if(c===a)depth++;if(c===b)depth--;if(depth<0)throw Error(label+" unmatched "+a);}ok(label+" balanced "+a+b,depth===0);}
 const findings=[
 "The sole project import is accepted Foundation. The first public endpoint exposes an existing accepted private precursor without an A/E or Q premise.",
 "Root independently binds the saved IncomingCore body to the previously held accepted original source, not just to packet metadata.",
 "The three copied helpers and complete physical prefix remain byte-identical to the accepted source. Existing arithmetic is reused.",
 "At current low010/back001, actual backU0 and backT0 give the small U domain2/3/4 through the accepted precursor.",
 "The new scalar split is exhaustive over this domain and the actual three carry bits. Q10 and Q11 are preserved.",
 "All six supplied tuples satisfy the three actual emissions and reflected cuts. Their next low bits are computed from the actual current values.",
 "The second endpoint retains all six complete correlated tuples with the three next reflected bits and three next low bits.",
 "The third endpoint retains the entire second result as its first conjunct, including the U2 implication before its separate exclusion.",
 "The incoming E hypotheses fix E_previous=3+9epsilon and current Elow=epsilon on the SAME E row.",
 "Combining actual E growth with its current column equation yields E_k+nu+3=U_k+10ell; the common epsilon cancels.",
 "For U2, explicit quotient cases E<=8, E=9 and E>=10 force E=9, nu=0, ell=1, epsilon=1 and delta=0.",
 "The first six-row tuple supplies the actual next U-low0, U-back0 and T-back0, without an additional next-Q cover.",
 "The SAME E growth at the successor gives U_next>=9. Actual U-back0 forces U_next=9 and its inner bit0.",
 "The actual nongrowing U emission then gives T_next=18, contradicting its actual reflected back0. This excludes only U2.",
 "The next-column E and U/T interior hypotheses follow from the explicit k+1<E room and L=E+1; no selected-history assumption is hidden.",
 "All five surviving supplied rows remain. The proof does not identify different Q10/Q11 rows or change their carry correlations.",
 "For U3, E0/back0/nextlow0 and E9/back1/inner1/nextlow1/previousbit1 both remain.",
 "For U4, E1/back0/nextlow0 and E10/back1/nextlow1 both remain.",
 "Each full imported example has exactly the public declaration's complete binders and conclusion. The expanded audit contains no opaque row predicate.",
 "No previous-Q5 theorem is applied. The independently accepted nine-row result has a nonmatching previous-Q5 premise and supplies no shortcut here.",
 "This is independent source/API/mathematical review only. Strict native compile, same-object replay and complete imported audits remain required.",
 "The historical argument note predates formal source construction; current packet and this review correctly keep the entire result uncompiled and conditional. No original196 entry or recurrence is established."
 ];
 return{schema:"p196-root-independent-mirrored-four-small-source-review-v1",status:"PASS_INDEPENDENT_SOURCE_API_FULL3_NATIVE_PENDING",reviewer:"/root",source_author:"/root/direct196_frontier",packet:pin(rawPacket),module:moduleName,source:pin(source),audit:pin(audit),endpoints:full,complete_public_types:meta.type_examples,accepted_precursor:JSON.parse(get("context/ACCEPTED_PRECURSOR.json")),checks_passed:checks.length,checks,mathematical_findings:findings.length,findings:findings.map((finding,i)=>({id:i+1,finding})),source_corrections_requested:[],native_executions:0,old_native_executions:0,original_provider_acquisitions:0,ref_mutations:0,P196:"UNRESOLVED"};
}
if(typeof module!=="undefined")module.exports={reviewMirroredFourSmall};
