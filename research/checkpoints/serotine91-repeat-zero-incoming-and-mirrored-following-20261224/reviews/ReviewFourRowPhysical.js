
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

function reviewTenFollowing(packetText, foundationText, priorText, priorReviewText) {
 const checks=[]; const ck=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass)throw Error(name);};
 const pin=s=>{const b=utf8(s);return {bytes:b.length,sha256:sha256(b),git_blob:gitBlob(b)};};
 const samePin=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
 const packet=JSON.parse(packetText),files=packet.files;
 const file=n=>typeof files[n]==="string"?files[n]:files[n].content;
 const packetPin=pin(packetText);
 ck("immutable packet identity",samePin(packetPin,{bytes:120503,sha256:"75951d18e945dadc31e82c52f13d65b56b14d12e1f4bee188444013b4b9f10b1",git_blob:"c73090aa58c993dc09b22ca2ab0e5f4c54ea2af9"}));
 ck("complete nineteen-file inventory",Object.keys(files).length===19);
 for(const [name,f]of Object.entries(files))ck("complete raw file identity: "+name,typeof f==="string"||samePin(pin(f.content),f));
 const source=file("ElevenFiveFourMirroredTenFollowing.lean.txt"),audit=file("ImportedAudit.lean.txt");
 const m=JSON.parse(file("ENDPOINTS.json")),c=JSON.parse(file("CONSTRUCTION.json")),prov=JSON.parse(file("PROVENANCE.json"));
 const module="P196.Direct196Nongrowth.ElevenFiveFourMirroredTenFollowing";
 const name="physical_low_one_zero_zero_back_one_one_zero",fq=module+"."+name;
 ck("complete source identity",samePin(pin(source),{bytes:9232,sha256:"c1f2c47abcc8b134879cdc5762f45a9bdcc6496dcfcc781f0c04c8055ea79084",git_blob:"0c2370e39465cf9f0252f6b40efa7d142c655ded"}));
 ck("complete audit identity",samePin(pin(audit),{bytes:2092,sha256:"fb48aab46022a590c7a07bf9981f2cf47133ce9da9c76cb14c251429f989ec90",git_blob:"266e718f2782d657e3787e040e1c590fe1743955"}));
 ck("metadata source and audit identities",samePin(pin(source),m.source)&&samePin(pin(audit),m.audit));
 ck("construction and provenance identities",samePin(pin(source),c.source)&&samePin(pin(audit),c.audit)&&samePin(pin(source),prov.source)&&samePin(pin(audit),prov.audit));
 ck("exact source reconstruction",Object.values(c.parts).join("")===source);
 ck("separately retained public header",file("PUBLIC_ENDPOINT.lean.txt")===c.parts.head&&c.public_header===c.parts.head);
 ck("separately retained scalar declarations",file("SCALARS.lean.txt")+"\n"===c.parts.scalars);
 ck("metadata module and endpoint",m.module===module&&m.endpoints.length===1&&m.endpoints[0]===fq&&c.module===module&&c.name===name);
 ck("Foundation sole import",JSON.stringify(source.split("\n").filter(x=>x.startsWith("import ")))===JSON.stringify(["import P196.Foundations.LychrelDigitSums"]));
 ck("seven private helpers and one public endpoint",(source.match(/^private theorem /gm)||[]).length===7&&(source.match(/^theorem /gm)||[]).length===1);
 ck("literal elaboration limits",["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"].every(s=>source.includes(s)));
 const code=source.replace(/\/\*[\s\S]*?\*\//g,"").replace(/--[^\n]*/g,"").replace(/^#print axioms .*$/gm,"");
 ck("lexical source policy",!/\b(?:sorry|admit|native_decide|unsafe|run_tac|elab|macro|axiom)\b/.test(code)&&!source.includes("linter.unusedVariables")&&!source.includes("by_contra "));
 const header=c.parts.head;
 ck("three actual nongrowth premises",["(hU0 : carry u L=0)","(hT0 : carry (nextColumns u L) L=0)","(hR0 : carry (nextColumns (nextColumns u L) L) L=0)"].every(s=>header.includes(s)));
 ck("six current actual cuts",["(hULow : carry u i=1)","(hUBack : carry u (L-i)=1)","(hTLow : carry (nextColumns u L) i=0)","(hTBack : carry (nextColumns u L) (L-i)=1)","(hRLow : carry (nextColumns (nextColumns u L) L) i=0)","(hRBack : carry (nextColumns (nextColumns u L) L) (L-i)=0)"].every(s=>header.includes(s)));
 ck("explicit actual room and Q cover",header.includes("(hu : Admissible L u) (hi : i<L)")&&["i=9 ∨","i=10 ∨","i=11 ∨","i=14) :"].every(s=>header.includes(s)));
 ck("no public replacement coefficient or carry variables",!header.includes("(eta")&&!header.includes("(theta")&&!header.includes("(phi")&&!header.includes("hXBound")&&!header.includes("hYBound")&&!header.includes("selected"));

 ck("existing reviewed helper-source identity",pin(priorText).sha256==="24d60839c6896b33855dd2187c75b5d5a01d7e187ff9d4523f5bbca9d9e06d25"&&file("context/ElevenFiveFourMirroredThirteenAdvance.lean.txt")===priorText);
 ck("existing helper review exact raw bytes",pin(priorReviewText).git_blob==="81bcba404a6998b9a26768c93a21e5c47d77f3ee"&&file("context/helper_source_review.json")===priorReviewText);
 const decl=(s,n)=>{const st=s.indexOf("private theorem "+n+" ");if(st<0)throw Error("missing declaration "+n);const rest=s.slice(st);const m=rest.slice(1).search(/\n(?:private theorem|theorem|#print|end )/);return (m<0?rest:rest.slice(0,m+1)).trimEnd();};
 for(const n of ["back_equation","zero_cut_upper","one_cut_lower","one_cut_nine_bit"])ck("exact inherited declaration and copied file: "+n,decl(source,n)===decl(priorText,n)&&file("context/copied/"+n+".lean.txt").trimEnd()===decl(priorText,n)&&c.copied_helpers[n].trimEnd()===decl(priorText,n));
 ck("exact inherited declarations joined with documented separators",c.parts.copied===c.copied_order.map(n=>decl(priorText,n)+"\n\n").join(""));
 ck("original Foundation exact context",pin(foundationText).bytes===218799&&pin(foundationText).sha256==="ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57");
 for(const n of ["folded_carry_transition","carry_bounded","folded_emission_no_overflow","admissible_next"])ck("actual Foundation API present: "+n,foundationText.includes("theorem "+n+" "));
 ck("admissibility and terminal aliases explicit",source.includes("have hTNG : carry T L=0 := hT0")&&source.includes("have hRNG : carry R L=0 := hR0")&&source.includes("simpa [nextWidth,hU0] using NormalizationBridge.admissible_next u L hu")&&source.includes("simpa [nextWidth,hTNG] using NormalizationBridge.admissible_next T L hTAdm"));
 ck("all three actual inner bits bounded",["carry_bounded u L hu.2.2.1","carry_bounded T L hTAdm.2.2.1","carry_bounded R L hRAdm.2.2.1"].every(s=>source.includes(s)));
 ck("reflected indices explicitly normalized",source.includes("have hind : L-1-i=L-(i+1) := by omega")&&source.includes("rw [hind] at hTF hRF hQF"));
 ck("actual back recurrences and emission aliases",["change 1=(u i+eta)/10 at hUB","change 1=(T i+theta)/10 at hTBq","change 0=(R i+phi)/10 at hRBq","change T i=(u i+carry u i)%10+(u i+eta)%10 at hTF","change R i=(T i+carry T i)%10+(T i+theta)%10 at hRF","change Q i=(R i+carry R i)%10+(R i+phi)%10 at hQF"].every(s=>source.includes(s)));
 ck("R zero cut normalized before linear classification",source.includes("have hZBMod : (z+phi)%10=z+phi := Nat.mod_eq_of_lt (by omega)")&&source.includes("rw [hZMod,hZBMod] at hQ")&&source.includes("have hQLinear : q=2*z+phi := by omega"));
 ck("both coefficient-nine wrap cases excluded explicitly",source.includes("rw [hNine,hThetaOne] at hZ")&&source.includes("rw [hNine,hEtaOne] at hY"));
 ck("both quotient-remainder transports explicit",["Nat.mod_add_div y 10","Nat.mod_add_div (y+theta) 10","Nat.mod_add_div (x+1) 10","Nat.mod_add_div (x+eta) 10","rw [←hYBack] at hYBRem","rw [←hXBack] at hXBRem"].every(s=>source.includes(s)));
 ck("linear classifier receives only required balances",source.includes("exact four_rows_linear x y z q eta theta phi hEta hTheta hPhi\n    hYLinear hZLinear hQLinear hCover"));
 const rows=[[15,12,4,9,1,0,1],[15,12,5,10,1,1,0],[15,12,5,11,1,1,1],[16,13,7,14,0,1,0]];
 ck("literal supplied four rows",JSON.stringify(c.rows)===JSON.stringify(rows)&&JSON.stringify(JSON.parse(file("context/SUPPLIED_ROWS.json")).rows)===JSON.stringify(rows));
 const rowResults=rows.map(([u,t,r,q,a,b,c],i)=>{
  const eqs=[Math.floor((u+a)/10)===1,Math.floor((t+b)/10)===1,Math.floor((r+c)/10)===0,(u+1)%10+(u+a)%10===t,t%10+(t+b)%10===r,r%10+(r+c)%10===q,t+20===2*u+1+a,r+20===2*t+b,q===2*r+c,Math.floor((u+1)/10)===1,Math.floor(t/10)===1,Math.floor(r/10)===0];
  ck("supplied row "+i+": all actual equations, linear balances and next lows",eqs.every(Boolean));
  const fragment="(u i="+u+" ∧ T i="+t+" ∧ R i="+r+" ∧ Q i="+q+" ∧ carry u (L-(i+1))="+a+" ∧ carry T (L-(i+1))="+b+" ∧ carry R (L-(i+1))="+c+" ∧ carry u (i+1)=1 ∧ carry T (i+1)=1 ∧ carry R (i+1)=0)";
  ck("full actual correlated output row "+i+" in type",header.includes(fragment));
  return {row:i,tuple:[u,t,r,q,a,b,c],equations:12,pass:true};
 });
 const publicStatement=header.slice(("theorem "+name).length).slice(0,-" := by\n".length);
 const example="example"+publicStatement+" := by\n  exact "+fq+" "+c.arguments+"\n";
 ck("full expanded example exact",m.type_examples.length===1&&m.type_examples[0]===example);
 ck("all public call arguments exact",c.arguments==="u L i hu hi hU0 hT0 hR0 hULow hUBack hTLow hTBack hRLow hRBack hCover");
 const print="#print axioms "+fq+"\n";
 ck("batched metadata audit renderer exact",audit===m.audit_header+m.type_examples.join("\n")+"\n"+print);
 ck("canonical explicit audit renderer exact",audit===m.audit_header+example.trimEnd()+"\n\n"+print);
 ck("one source and audit axiom query",source.split(print).length===2&&audit.split(print).length===2);
 ck("pure text generator source and audit formulas",file("build_source.mjs").includes('Object.values(c.parts).join("")')&&file("build_source.mjs").includes('m.type_examples.join("\\n")'));
 ck("source-only author status",packet.native_runs===0&&packet.assignment_searches===0&&prov.native_runs===0&&prov.host_execution===false);

 const findings=[
  {id:"F1",result:"The theorem uses one supplied admissible U row and its actual consecutive T/R/Q rows. The six current carry cuts and three terminal-zero conditions are explicit; no replacement carries or coefficients enter the public API."},
  {id:"F2",result:"The R reflected zero quotient yields R+phi<10, so the two last output remainders are linear and Q=2R+phi. The displayed Q cover bounds R by7."},
  {id:"F3",result:"The T reflected one quotient gives T>=9. T=9 forces theta=1 and R=9, contradicting R<=7. Thus T>=10."},
  {id:"F4",result:"T<=18 comes from actual admissibility. T/10=1 and (T+theta)/10=1 together with Nat.mod_add_div give R+20=2T+theta, retaining the same theta."},
  {id:"F5",result:"The U reflected one quotient gives U>=9. U=9 forces eta=1 and T=0, contradicting T>=10. Therefore U>=10."},
  {id:"F6",result:"Actual U<=18 normalizes (U+1)/10=1; the actual reflected quotient normalizes (U+eta)/10=1. The next balance is T+20=2U+1+eta."},
  {id:"F7",result:"For Q9,10,11,14, the parity of Q=2R+phi fixes (R,phi) as (4,1),(5,0),(5,1),(7,0). Substitution into the two prior linear balances fixes exactly the four retained tuples. This completeness assessment is symbolic, without assignment search."},
  {id:"F8",result:"Every retained tuple satisfies all three quotient identities and all three emission equations. Direct carry successors give next lows110 in all four cases; the differing reflected triples remain attached to their rows."},
  {id:"F9",result:"The original Foundation admissible_next theorem supplies the actual T/R admissibility after width normalization with explicit local clock aliases. No Q admissibility is needed by this endpoint."},
  {id:"F10",result:"folded_carry_transition and folded_emission_no_overflow use L-1-i; the proof explicitly rewrites this to L-(i+1), valid for Nat subtraction, before normalizing all local row aliases."},
  {id:"F11",result:"The four copied private declarations match the reviewed ThirteenAdvance source exactly apart from documented inter-declaration separators. Their provenance remains source review rather than a new native result."},
  {id:"F12",result:"The whole public full1 type, ordered call arguments, all four ten-field output rows, and both audit renderers are byte-exact. No selected-exit or incoming-history claim is added by this one-column theorem."},
  {id:"F13",result:"The pure-text construction reproduces the entire source and audit. This independent review executed JavaScript byte/type/equation checks only; no Lean elaboration, performance, or canonical acceptance is claimed."}
 ];
 return {schema:"p196-independent-source-api-review-v1",status:"PASS_SOURCE_API_ONLY_NATIVE_PENDING",agent:"/root/support_witness_lean",packet:{blob:packetPin.git_blob,...packetPin},module,endpoints:[fq],source:{path:m.source.path,...pin(source)},audit:{path:m.audit.path,...pin(audit)},scope:{full_types:1,source_edits:0,native_runs:0,host_calls:0,provider_acquisitions:0,assignment_searches:0,ref_mutations:0},references:{foundation:pin(foundationText),helper_source:pin(priorText),helper_review:pin(priorReviewText)},public_statement:publicStatement,checks,check_count:checks.length,supplied_rows:rowResults,mathematical_findings:findings,mathematical_finding_count:findings.length,limitations:["Static source/API review only; native compile/replay/audit remain pending.","No original provider log or archive was acquired.","The Q cover is an explicit physical premise; its selected actual consumer must derive it from the unchanged certificate."]};
}
