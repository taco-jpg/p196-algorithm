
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



function reviewGuardedSevenFive(packetRaw,modesRaw,modesReviewRaw){
 const P=JSON.parse(packetRaw),checks=[];
 const ck=(name,ok)=>{if(!ok)throw Error(name);checks.push({name,passed:true});};
 const ident=t=>({bytes:utf8(t).length,sha256:sha256(utf8(t)),git_blob:gitBlob(utf8(t))});
 const exact=(t,p)=>{const a=ident(t);return a.bytes===p.bytes&&a.sha256===p.sha256&&a.git_blob===p.git_blob;};
 ck("Exact immutable full2 packet",exact(packetRaw,{bytes:229537,sha256:"ce58a9f4abbf5042eff69cd8087e24afd98283ce75416600b07e04bc3fbb3440",git_blob:"81c78fae3855c40cbd141819b39a0d65237beb1e"}));
 ck("All22 complete files",Object.keys(P.files).length===22);
 for(const [path,f]of Object.entries(P.files))ck("Complete file "+path,exact(f.content,f));
 const C=JSON.parse(P.files["CONSTRUCTION.json"].content),E=JSON.parse(P.files["ENDPOINTS.json"].content),V=JSON.parse(P.files["PROVENANCE.json"].content),A=JSON.parse(P.files["AUTHOR_CHECKS.json"].content);
 const S=P.files["ElevenFiveFourMirroredSevenFiveReturn.lean.txt"].content,U=P.files["ImportedAudit.lean.txt"].content;
 ck("Literal source",exact(S,{bytes:18440,sha256:"b0cfc3c7589385d5ddefdd7d0be7fbe9b3f7045eb14f85562eddcf0e1bde648e",git_blob:"de9c5c49eab9ae5a2abe3aaa1ea304584db088d8"}));
 ck("Literal full2 audit",exact(U,{bytes:5733,sha256:"3bb424a02227ab0038d2d4a26462a055316304f6aa05f33d45d302bddb850493",git_blob:"533ba4fa35835c4da2434c465d64d1fc2ccbebc4"}));
 const source=C.header+Object.values(C.copied_helpers).join("")+C.small_helpers+C.e_helper+C.a_helper+C.names.map((n,i)=>"theorem "+n+"\n"+C.arguments[i]+" :\n"+C.goals[i]+" := by\n"+C.proofs[i]+"\n").join("")+C.prints+"\nend "+C.module+"\n";
 ck("Entire source exact",source===S);
 ck("Two exact public declarations",JSON.stringify([...S.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]))===JSON.stringify(["physical_eight_seventeen_nine_pair","physical_seven_five_nine_pair"]));
 ck("15 private helpers",(S.match(/^private theorem /gm)||[]).length===15);
 ck("Only exact inlet import",S.split("\n")[0]==="import P196.Direct196Nongrowth.ElevenFiveFourMirroredFourNineInlet");

 for(let i=0;i<2;i++){
  const names=(C.arguments[i].match(/\([A-Za-z][^():]*:/g)||[]).flatMap(x=>x.slice(1,x.lastIndexOf(":")).trim().split(/\s+/));
  ck("Full public binder order "+i,names.join(" ")===C.call_arguments[i]&&names.length===[23,33][i]);
  ck("Actual U9 guard public "+i,C.arguments[i].endsWith("(hUNine : u (k+1)=9)"));
  ck("Actual functions instead of free carry bits "+i,!/\((?:alpha|beta|gamma|delta|back|low|bit)\b/.test(C.arguments[i]));
  ck("Three nongrowth premises "+i,["(hU0 : carry u L=0)","(hT0 : carry (nextColumns u L) L=0)","(hR0 : carry (nextColumns (nextColumns u L) L) L=0)"].every(x=>C.arguments[i].includes(x)));
  ck("No broad-context omega public "+i,!/\bomega\b/.test(C.proofs[i]));
  ck("Complete full imported example "+i,E.type_examples[i]==="example\n"+C.arguments[i]+" :\n"+C.goals[i]+" := by\n  exact "+C.module+"."+C.names[i]+" "+C.call_arguments[i]+"\n");
 }
 ck("Complete batched audit",U===E.audit_header+E.type_examples.join("\n")+"\n"+C.prints);
 ck("All imported axiom queries",JSON.stringify([...U.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]))===JSON.stringify(E.endpoints));
 const code=S.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"").replace(/^#print axioms .*$/gm,"");
 for(const t of["sorry","admit","axiom","unsafe","native_decide","implemented_by","extern"])ck("No forbidden code "+t,!new RegExp("\\b"+t+"\\b").test(code));
 ck("No executable evaluation",!/^#eval\b/m.test(code));
 ck("autoImplicit false",code.includes("set_option autoImplicit false"));
 ck("Exact reviewed Modes packet",exact(modesRaw,{bytes:219090,sha256:"802033d167bd7618a16a8441465a167b5206a54fc46d707940964cbd19f2db2b",git_blob:"05cf7cb287a752ba134a84b113a0b6e4687b1524"}));
 ck("Exact prior independent review",exact(modesReviewRaw,{bytes:47317,sha256:"af7cfd697bfaa5de1ef459917cabe0b909a1db639045c6b8fc034290b780128e",git_blob:"e05b62ec00d0594752491f575ea24a1c4228a4a0"}));
 const modes=P.files["context/IncomingModes.lean.txt"].content;
 ck("Exact copied-helper owner",exact(modes,V.helper_copy_owner.source));
 function decl(src,name){const at=src.search(new RegExp("^(?:private )?theorem "+name+"\\b","m"));if(at<0)throw Error(name);const tail=src.slice(at),m=/\n(?=(?:private )?theorem |#print |end )/.exec(tail);return(m?tail.slice(0,m.index):tail).trimEnd();}
 for(const[name,body]of Object.entries(C.copied_helpers)){
  ck("Helper file "+name,P.files["copied/"+name+".lean.txt"].content===body);
  ck("Helper matches reviewed owner "+name,decl(modes,name)===body.trimEnd());
  ck("Inserted helper exact "+name,decl(S,name)===body.trimEnd());
 }
 const inlet=P.files["context/UpperElevenInlet.lean.txt"].content;
 ck("Exact source-only inlet",exact(inlet,V.imports[0].source));
 ck("No native promotion of dependency",V.imports[0].native_acceptance.includes("Not asserted"));

 const normalize=s=>s.replace(/\s+/g,"");
 function goal(src,name){const h=decl(src,name).split(" := by")[0];return h.slice(h.lastIndexOf(" :\n")+3);}
 ck("Complete first inlet result",normalize(C.goals[0]).includes(normalize(goal(inlet,"actual_reflected_one_upper_eleven").replace(/\bi\b/g,"p"))));
 ck("Complete second inlet result",normalize(C.goals[0]).includes(normalize(goal(inlet,"physical_one_ten_incoming_nine").replace(/\bi\b/g,"q"))));
 ck("Entire first endpoint retained",C.goals[1].includes(C.goals[0]));
 ck("First interval room",C.arguments[0].includes("(hRoom : k+2<E)"));
 ck("Second incoming room",C.arguments[1].includes("(hRoom : k+2<A)"));
 ck("Base5/7 only",C.arguments[1].includes("(hBase : base=5 ∨ base=7)"));
 ck("Exact first15 arguments",C.proofs[0].includes("u L p hu hpL hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hUpper"));
 ck("U9 derives upper11",C.proofs[0].includes("have hValue : u p=9 := hUNine\n    rw [hValue]\n    decide"));
 ck("Exact second23 arguments",C.proofs[0].includes("e u E L q he hu hLE heg heu (Nat.zero_lt_succ p) hqE\n      hPreviousQ hLowQ hU0 hT0 hR0\n      hULNext hUBNext hTLNext hTBNext hRLNext hRBNext"));
 ck("Previous index derived",C.proofs[0].includes("have hPreviousIndex : q-1=p := Nat.add_sub_cancel p 1"));
 ck("Actual E balance",C.e_helper.includes("e p+carry e (E-p)=1+10*carry e (p+1)"));
 ck("Actual E division equations",C.e_helper.includes("back_equation e E p he hpE")&&C.e_helper.includes("carry e (p+1)=(e p+carry e (E-k))/10"));
 ck("A balances twice",(C.proofs[1].match(/incoming_column_balance a e A E/g)||[]).length===2);
 ck("A profile data twice",(C.proofs[1].match(/regular_incoming_data a e A E/g)||[]).length===2);
 ck("Scalar E1 exclusion",C.small_helpers.includes("(hOffset : 3≤offset)")&&C.small_helpers.includes("have hSmall : a≤8 := by omega")&&C.small_helpers.includes("Nat.div_eq_of_lt (by omega)"));
 ck("Scalar E17 exclusion range",C.copied_helpers.terminal_bounded_offset.includes("(hBase : 2≤base)")&&C.copied_helpers.terminal_bounded_offset.includes("large_base_impossible"));
 ck("First A coefficient",C.goals[1].includes("a p=(10-base)+9*carry a (A-p)"));
 ck("Second A coefficient",C.goals[1].includes("a q=(base-2)+9*carry a (A-q)"));
 ck("No orbit or unbounded claim",!/\borbit196\b|\bIterate\b/.test(C.arguments.join("")+C.goals.join(""))&&V.public_contract.closed_recurrence===false);
 ck("Author108 source-only",A.checks_passed===108&&A.checks_total===108&&V.execution.native===false);

 const findings=["The complete source, full2 audit, literal dependency APIs and seven copied helper bodies are preserved. This review performs no Lean execution.","Both public interfaces retain actual row functions and their complete growth, admissibility and carry hypotheses; no free-bit model replaces the supplied history.","The first23-argument interface keeps U_(k+1)=9 explicit. Its k+2<E room covers both interior columns.","The first15-argument supplier uses the original low010/back101 cuts at p=k+1. Actual U_p=9 gives upper11 directly.","The SAME E growth and decimal column equations give E_p+Eback_p=1+10*Elow_(p+1), retaining both actual division equations.","The E1/10 profile preserves all four bit bounds and the low/reflected correlation.","At q=p+1, q-1=p is derived. The second23-argument supplier uses returned cuts and SAME E history to force U/T/R/Q9 and E8/17 without an added U_q premise.","The second33-argument interface retains the entire first result and adds actual A history with k+2<A room.","Only bases5 and7 occur. The small base lemma bounds Nat subtraction, giving the intended coefficients10-base and base-2.","At the first A step, offset>=3 and E_p=1 force A_p<=8, hence low carry0, contradicting the exact balance. E1 is excluded under these added A hypotheses.","The first profile is E_p10 and A_p=(10-base)+9*Aback_p, with E bits1 and A next-low=Aback_p.","At the second A step, E_q17 would give A_q+Aback_q=(base-2)+9+10*Alow, with base at least11; the copied scalar impossibility applies.","The second profile is E_q8 and A_q=(base-2)+9*Aback_q, with E bits0 and A next-low=Aback_q.","Thus base7 gives successive A3/A5 and base5 gives A5/A3, each with its exact reflected carry multiple.","Both original A growth balances and all four actual A carry bounds remain explicit.","Seven helper bodies match the prior Modes source review. Its first three trace to accepted FourteenAdvance; the other four remain source-reviewed without a new native claim.","Public proofs use exact suppliers and small helpers, with no broad-context omega. No sorry, admit, unjustified axiom or executable evaluation appears.","The imported audit repeats both complete public types and queries both axiom sets in the existing batched layout.","The imported Inlet remains explicitly source-only here. Whole-parent composition, original196 entry, indefinite propagation and the later room boundary are not established by this review."];

 return{schema:"p196-independent-guarded-seven-five-source-review-v1",status:"PASS_SOURCE_API_AND_LOCAL_MATHEMATICS_NATIVE_PENDING",reviewer:"Root/Serotine129",packet:ident(packetRaw),source:ident(S),audit:ident(U),module:C.module,endpoints:E.endpoints,full_type_examples:E.type_examples,public_argument_counts:[23,33],dependency:V.imports[0],prior_modes_review:ident(modesReviewRaw),checks_passed:checks.length,checks,findings_count:findings.length,findings,correction_requested:null,execution:{pure_javascript_checks:true,author_program_executed:false,native_processes:0,assignment_enumeration:0,provider_original_acquisitions:0},global_P196_status:"UNDECIDED"};
}
