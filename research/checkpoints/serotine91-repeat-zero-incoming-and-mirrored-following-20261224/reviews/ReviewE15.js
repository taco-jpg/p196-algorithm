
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


function reviewE15(input) {
 const P=t=>{const b=utf8(t);return{bytes:b.length,sha256:sha256(b),git_blob:gitBlob(b)};};
 const checks=[],ck=(name,ok,evidence)=>{if(!ok)throw Error(name);checks.push({name,status:"PASS",...(evidence===undefined?{}:{evidence})});};
 const same=(a,b)=>canon(a)===canon(b);
 const packet=JSON.parse(input.packetRaw),get=n=>typeof packet.files[n]==="string"?packet.files[n]:packet.files[n].content;
 const source=get("ElevenFiveFourMirroredFifteenTwelveExclusion.lean.txt"),audit=get("ImportedAudit.lean.txt");
 const c=JSON.parse(get("CONSTRUCTION.json")),m=JSON.parse(get("ENDPOINTS.json")),pr=JSON.parse(get("PROVENANCE.json"));
 const old=get("context/ElevenFiveFourMirroredTwelveExclusion.lean.txt"),upper=get("context/ElevenFiveFourMirroredUpperSixteen.lean.txt");
 const oldReview=JSON.parse(get("context/TwelveExclusion.independent_review.json"));
 ck("immutable complete E15 packet",same(P(input.packetRaw),{bytes:105591,sha256:"0c1be9cc5f4f140ead981ce0208f55104653f009ac25ed782023c3758f0d52c3",git_blob:"f88454caa4b2520b1a2e6ffa4bb030f7e708d8f1"}),P(input.packetRaw));
 ck("twenty complete raw files",Object.keys(packet.files).length===20);
 for(const [path,f] of Object.entries(packet.files))ck("file identity "+path,same(P(f.content),{bytes:f.bytes,sha256:f.sha256,git_blob:f.git_blob}),P(f.content));
 ck("source current authoritative pin",same(P(source),{bytes:10607,sha256:"67703dfa69fb1b0ae4d66c58e460a00ce78996460ccc50ece4e93da01e653d04",git_blob:"18e2c74265d43b95a36351711fe14dfa68f5dc51"}),P(source));
 ck("full1 audit current pin",same(P(audit),{bytes:1509,sha256:"14d681ac46fb3deb36079f4314608a43e9ea61bd65f17654c8f63317a83dea8f",git_blob:"9cfec50216f60c741e266b6d25777b087f619d87"}),P(audit));
 ck("exact original E6 context",same(P(old),c.original_source)&&same(P(old),pr.original.source),P(old));
 ck("exact embedded original independent review",same(P(get("context/TwelveExclusion.independent_review.json")),pr.original.review.pin)&&oldReview.check_count===96&&oldReview.mathematical_findings.length===18,P(get("context/TwelveExclusion.independent_review.json")));
 ck("prior E6 review binds the supplied source",same(oldReview.source,P(old)));
 ck("exact public UpperSixteen context",same(P(upper),pr.reused_public.source),P(upper));
 const decl=(s,name)=>{const re=new RegExp("^(?:private )?theorem "+name+"\\b","m"),mt=re.exec(s);if(!mt)throw Error("Missing declaration "+name);const tail=s.slice(mt.index+1);const next=/^(?:private )?theorem |^#print axioms /m.exec(tail);return s.slice(mt.index,next?mt.index+1+next.index:s.length);};
 const head=s=>{let d=0;for(let i=0;i<s.length;i++){if("([{".includes(s[i]))d++;else if(")]}".includes(s[i]))d--;if(d<0)throw Error("Unbalanced statement");if(d===0&&s.startsWith(" := by\n",i))return s.slice(0,i+7);}throw Error("No top-level proof boundary");};
 ck("original complete public declaration",decl(old,"physical_six_incoming_twelve_exit_impossible")===c.original_public+"\n");
 ck("current complete public declaration",decl(source,c.name)===c.public_declaration+"\n");
 ck("current public header independently extracted",head(c.public_declaration)===c.head);
 ck("single public theorem",same([...source.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]),[c.name]));
 ck("module and full endpoint exact",m.module===c.module&&same(m.endpoints,[c.module+"."+c.name]));
 ck("literal UpperSixteen import only",same([...source.matchAll(/^import ([^\n]+)/gm)].map(x=>x[1]),["P196.Direct196Nongrowth.ElevenFiveFourMirroredUpperSixteen"]));
 ck("no imported private-name escape",!source.includes("_private.")&&!source.includes("ElevenFiveFourMirroredTwelveExclusion.physical_twelve_nine_ports"));
 const upperHead=head(decl(upper,"physical_all_back_one_upper_sixteen"));
 ck("public UpperSixteen header exact",upperHead.trimEnd()===get("context/UpperSixteen.PUBLIC.lean.txt").trimEnd());
 ck("Q zero is UpperSixteen second field",upperHead.includes("R i=9 ∧ Q i=0 ∧")&&c.public_declaration.includes("have hQZero : Q r=0 := hZero.2.1"));
 ck("UpperSixteen uses actual low101/back111 and upper16",upperHead.includes("(hULow : carry u i=1)")&&upperHead.includes("(hTLow : carry (nextColumns u L) i=0)")&&upperHead.includes("(hRLow : carry (nextColumns (nextColumns u L) L) i=1)")&&upperHead.includes("(hUpper : u i≤16)"));


 ck("five copied private helpers exactly identified",same(c.copied_names,["back_equation","growth_identity","div_one_of_bounds","twelve_scalar","physical_twelve_nine_ports"]));
 for(const name of c.copied_names){const text=decl(old,name);ck("private helper original/current/copy identical "+name,text===c.copied_helpers[name]&&text===get("copied/"+name+".lean.txt")&&source.includes(text),P(text));}
 ck("ports declaration originally private",old.includes("private theorem physical_twelve_nine_ports"));
 const correction=JSON.parse(get("API_VISIBILITY_CORRECTION.json"));
 ck("API correction retained without a mathematical change",correction.mathematical_changes===0&&correction.native_runs===0&&correction.correction.includes("private theorem"));
 let forward=c.original_public;
 ck("six exact public proof substitutions",c.public_recipe.length===6);
 for(const [index,e] of c.public_recipe.entries()){ck("forward delta "+index,forward.indexOf(e.before)===e.offset_utf16&&forward.indexOf(e.before,e.offset_utf16+1)<0);forward=forward.slice(0,e.offset_utf16)+e.after+forward.slice(e.offset_utf16+e.before.length);}
 ck("whole new public declaration reconstructed",forward===c.public_declaration);
 let reverse=forward;
 for(const [index,e] of [...c.public_recipe].reverse().entries()){ck("inverse delta "+index,reverse.slice(e.offset_utf16,e.offset_utf16+e.after.length)===e.after);reverse=reverse.slice(0,e.offset_utf16)+e.before+reverse.slice(e.offset_utf16+e.after.length);}
 ck("whole old public declaration recovered",reverse===c.original_public);
 const h=c.copied_helpers,rebuilt=c.prefix+h.back_equation+h.growth_identity+h.div_one_of_bounds+h.twelve_scalar+c.new_scalar+h.physical_twelve_nine_ports+c.public_declaration+"\n#print axioms "+c.module+"."+c.name+"\n\nend "+c.module+"\n";
 ck("complete source independently reconstructed",source===rebuilt);
 ck("only two new private scalar helpers",same([...c.new_scalar.matchAll(/^private theorem (\w+)/gm)].map(x=>x[1]),["incoming_one_six_profile","incoming_one_six_upper"]));
 const example=head(c.public_declaration).replace("theorem "+c.name,"example")+"  exact "+c.module+"."+c.name+" "+c.arguments+"\n";
 ck("complete explicit full1 type",m.type_examples.length===1&&m.type_examples[0]===example);
 const prints=m.endpoints.map(x=>"#print axioms "+x+"\n").join("");
 ck("native audit rendering exact",audit===m.audit_header+m.type_examples.join("\n")+"\n"+prints);
 ck("canonical batched audit rendering exact",audit===m.audit_header+m.type_examples.map(x=>x.trimEnd()).join("\n\n")+"\n\n"+prints);
 ck("metadata source/audit descriptors exact",m.source.bytes===P(source).bytes&&m.source.sha256===P(source).sha256&&m.source.git_blob===P(source).git_blob&&m.audit.bytes===P(audit).bytes&&m.audit.sha256===P(audit).sha256&&m.audit.git_blob===P(audit).git_blob);
 ck("full source namespace closure",source.endsWith("end "+c.module+"\n"));
 const strip=s=>s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
 ck("source guard no admissions or unsafe commands",!/\b(sorry|admit|axiom|unsafe|native_decide|by_contra|elab|macro)\b|#eval|set_option\s+linter\./.test(strip(source)));
 ck("no additional public free carry inputs",c.head.includes("(e u : Nat → Nat) (E L p t : Nat)")&&!/\(eta|\(theta|\(phi/.test(c.head));
 ck("room and selected certificate unchanged",c.head.includes("(hRoom : p+2<E)")&&c.head.includes("(hBefore : p<t)")&&c.head.includes("(hRun : ∀ j, p+1≤j → j<t →"));
 ck("no added assumed q<t or Qq9",!/\(hqLt|\(hQNine|\(hQNext/.test(c.head));
 ck("source-only status and zero declared native work",packet.status==="SOURCE_ONLY_NATIVE_PENDING"&&packet.native_runs===0&&packet.assignment_searches===0);
 const authorCode=get("verify_source.mjs"),start=authorCode.indexOf("function verify(d,hash)"),end=authorCode.indexOf("\nconst metadata",start);
 ck("bounded pure author verifier extraction",start>=0&&end>start&&!authorCode.slice(start,end).includes("readFileSync"));
 const author=new Function(authorCode.slice(start,end)+"\nreturn verify;")()({construction:c,metadata:m,source,audit,oldSource:old},P);
 ck("author59 result independently reproduced",same(author,JSON.parse(get("AUTHOR_CHECKS.json")))&&author.check_count===59,{status:author.status,check_count:author.check_count});
 const foundation=input.foundation;
 ck("exact Foundation source context",same(P(foundation),{bytes:218799,sha256:"ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57",git_blob:"8a865176625283648a8a20dd2411ed77670eb0a2"}),P(foundation));
 for(const name of ["folded_carry_transition","next_column_overflow_interior","column_equation","carry_bounded","output_bounded","folded_emission_no_overflow","admissible_next"])ck("actual Foundation declaration present "+name,new RegExp("(?:theorem|def|lemma) "+name+"\\b").test(foundation));
 ck("actual E low-one balance retained",c.public_declaration.includes("have hEBalance : e q+carry e (E-q)=6+10*carry e (q+1)")&&c.public_declaration.includes("carry e (q+1)=(e q+1)/10"));
 ck("actual low-one and reflected recurrences retained",c.new_scalar.includes("(hLow : low=(e+1)/10)")&&c.new_scalar.includes("(hBack : back=(e+epsilon)/10)"));
 ck("coefficient9 boundary explicitly eliminated",c.new_scalar.includes("by_cases hNine : e=9")&&c.new_scalar.includes("have hBackSeven : back=7")&&c.new_scalar.includes("have hBad : (7 : Nat)≤1"));
 ck("both resulting incoming profiles retained",c.new_scalar.includes("(e=6 ∧ low=0 ∧ back=0) ∨ (e=15 ∧ low=1 ∧ back=1)"));
 ck("same actual next-column growth bounds U",c.public_declaration.includes("have hESecond := growth_identity e E r")&&c.new_scalar.includes("(hGrowth : u+10*back=out+e+next) : u≤16"));
 ck("derived Qq9 from selected prefix",c.public_declaration.includes("have hqLt : q<t := by")&&c.public_declaration.includes("have hQNine : Q q=9 := hRunAt q"));
 ck("all actual next six cuts passed in order",c.public_declaration.includes("hULNext hUBNext hTLNext hTBNext hRLNext hRBNext hUpper"));
 ck("both possible locations of r retained",c.public_declaration.includes("by_cases hEq : r=t")&&c.public_declaration.includes("have hrLt : r<t := by omega"));


 const findings=[
 {id:"F01",claim:"E15/back1/low1 uses the same rows, widths, physical room and selected t as the E6 obstruction.",evidence:"The six reversible edits are exhaustive; original E6 bytes remain exact context."},
 {id:"F02",claim:"The original point and scalar are private and are copied locally with exact provenance.",evidence:"Five helper checks bind original source, construction, copied files and current source; no imported private symbol is addressed."},
 {id:"F03",claim:"q=p+1 and r=q+1 are positive and strictly inside E and L.",evidence:"p+2<E and L=E+1 supply both interior bounds; predecessor subtractions are Nat.add_sub_cancel."},
 {id:"F04",claim:"Uq12 at actual low110 gives Qq≤9, and Qq9 gives Tq6,Rq14,next low101/back111.",evidence:"The unchanged actual point derives all inner bits from genuine carry locations."},
 {id:"F05",claim:"The SAME selected certificate forces q<t and Qq9.",evidence:"p<t implies q≤t. Equality contradicts the exit10/11/14; otherwise the original prefix applies."},
 {id:"F06",claim:"The first actual E growth gives output(E,q)+Eback_q=7.",evidence:"Uq12+10*Eback_p1=output(E,q)+Ep15+Eback_q."},
 {id:"F07",claim:"The low-one column equation gives Eq+Eback_q=6+10*Elow_(q+1).",evidence:"Combine output(E,q)+10*Elow_(q+1)=Eq+1 with the first growth balance."},
 {id:"F08",claim:"Eq≤8 forces both quotient carries zero and Eq6.",evidence:"Eq+1<10 and Eq+epsilon≤9 for actual epsilon≤1."},
 {id:"F09",claim:"Eq9 is explicitly excluded as a carry contradiction.",evidence:"Next low1 would force reflected carry7, whereas (9+epsilon)/10≤1."},
 {id:"F10",claim:"10≤Eq≤18 forces both quotient carries1 and Eq15.",evidence:"Eq+1 and Eq+epsilon both lie in [10,19]."},
 {id:"F11",claim:"Both resulting incoming families survive.",evidence:"The returned disjunction is Eq6/nextlow0/back0 or Eq15/nextlow1/back1; no replacement witness is introduced."},
 {id:"F12",claim:"The second actual growth gives Ur≤16 in both families.",evidence:"Ur+10*back_q=output(E,r)+Eq+Eback_r with output≤9 and Eback_r≤1; upper bounds are16 and15."},
 {id:"F13",claim:"UpperSixteen receives exactly r low101/back111 and derived upper16.",evidence:"The six actual next cuts are passed in the independently checked public-header order."},
 {id:"F14",claim:"hZero.2.1 is exactly Qr0.",evidence:"The public result starts Rr9 ∧ Qr0 ∧ the remaining actual fields."},
 {id:"F15",claim:"Both r locations contradict the same selected certificate.",evidence:"r≤t; equality contradicts exit10/11/14, and strictness gives Qr9 from the original prefix."},
 {id:"F16",claim:"No extra next-Q, q<t, free-carry or replacement-history public premise appears.",evidence:"All are derived; explicit p+2<E remains the physical interface and must later be derived by the actual wrapper."},
 {id:"F17",claim:"The complete imported full1 type retains all premises.",evidence:"Top-level statement extraction and both audit renderers reproduce all1509 audit bytes."},
 {id:"F18",claim:"This is source/API/math review only.",evidence:"No native execution, original-provider acquisition, assignment search, occurrence or global-closure claim was made."}
 ];
 return {schema:"p196-independent-e15-twelve-exclusion-review-v1",status:"PASS_SOURCE_API_FULL1_NO_NATIVE",reviewer:"support_witness_lean",source_author:"direct196_frontier",packet:P(input.packetRaw),module:m.module,endpoints:m.endpoints,source:P(source),audit:P(audit),check_count:checks.length,checks,mathematical_finding_count:findings.length,mathematical_findings:findings,reviewed_public_type:c.head,full_imported_type:m.type_examples[0],references:{original_e6_packet:c.original_packet,original_e6_review:pr.original.review,public_upper_sixteen:pr.reused_public,foundation:P(foundation)},author_reproduction:{status:author.status,check_count:author.check_count},execution:{method:"Independent in-memory byte/API/source review and pure JavaScript checks; no host calls.",native_runs:0,provider_original_acquisitions:0,ref_mutations:0,assignment_searches:0},limitations:["No Lean compile, checker replay or native imported-audit execution.","Dependency source/API identity is checked without a new canonical-acceptance claim.","Explicit physical room p+2<E must be derived by the later actual wrapper."],review_program_history:["A preliminary reviewer-code raw-string typo occurred before execution and produced no verdict.","The first executed reviewer check exposed an additional declaration-separator LF in the original source; exact comparison now includes that LF, without changing source or construction.","Exact inputs were recovered from immutable Git after runtime replacement; no lost transient verdict is claimed."]};
}
return reviewE15(input);
