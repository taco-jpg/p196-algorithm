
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

function reviewUpperElevenInlet(packetRaw, foundationRaw) {
  const cache=new Map(), P=s=>{if(cache.has(s))return cache.get(s);const b=utf8(s),p={bytes:b.length,sha256:sha256(b),git_blob:gitBlob(b)};cache.set(s,p);return p;};
  const checks=[],ck=(id,pass,detail)=>{if(!pass)throw Error(id);checks.push({id,pass:true,...(detail?{detail}: {})});};
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pinOnly=o=>({bytes:o.bytes,sha256:o.sha256,git_blob:o.git_blob});
  const pkt=JSON.parse(packetRaw),F=Object.fromEntries(Object.entries(pkt.files).map(([k,v])=>[k,typeof v==="string"?v:v.content]));
  const srcName="ElevenFiveFourMirroredFourNineInlet.lean.txt",src=F[srcName],audit=F["ImportedAudit.lean.txt"];
  const C=JSON.parse(F["CONSTRUCTION.json"]),E=JSON.parse(F["ENDPOINTS.json"]),PV=JSON.parse(F["PROVENANCE.json"]);
  const mod="P196.Direct196Nongrowth.ElevenFiveFourMirroredFourNineInlet",names=["actual_reflected_one_upper_eleven","physical_one_ten_incoming_nine"];
  ck("packet identity",eq(P(packetRaw),{bytes:118695,sha256:"14ab0d4142f9e8f5ccb55c80a575f65ef771e0c09ddc2090c3bc76e19c5ca1fa",git_blob:"e0f77eca73c5d33cfdebcc4681ab9ff5239d1314"}));
  ck("source identity",eq(P(src),{bytes:8861,sha256:"4ef81c75d26a2e8b31dc2387660dbb22f9f7280b398ba5006042e01e0e6ac614",git_blob:"fef41f62922c68ed036fb0c0283112c7a27aa85d"}));
  ck("full2 audit identity",eq(P(audit),{bytes:2956,sha256:"83fdd1bc535c82b5c0c2d4f8c7152b08edb4a243c349256063e11abf8011389d",git_blob:"b7670c1a4893e294231d067258ec98ec9140c98e"}));
  ck("Foundation source identity",eq(P(foundationRaw),{bytes:218799,sha256:"ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57",git_blob:"8a865176625283648a8a20dd2411ed77670eb0a2"}));
  ck("complete17 raw files",Object.keys(F).length===17);
  for(const [path,d] of Object.entries(pkt.files))ck("file:"+path,eq(P(F[path]),pinOnly(d)));
  const ctx=F["context/InletCore.r1.lean.txt"],fourteen=F["context/FourteenAdvance.lean.txt"],priorReview=JSON.parse(F["context/InletCore.R1_REVIEW.json"]);
  ck("reviewed Inlet R1 source",eq(P(ctx),{bytes:11180,sha256:"db1c5a164ecd1182a227663e01001e26d5844847ba1fc7e149358e6374a58a86",git_blob:"cc005dd39c77f5125414b83696db5bd679b9b9ee"}));
  ck("Fourteen source context",eq(P(fourteen),{bytes:17644,sha256:"2f6b748ed942f15f3b685702280cc3f6456c0bf3a51a0656f4bfdc888287a3bc",git_blob:"d1675dc3e4ebb25c33a0801a6cc9fb9573f465e7"}));
  ck("independent Inlet repair report identity",eq(P(F["context/InletCore.R1_REVIEW.json"]),{bytes:17808,sha256:"01f6a8154c6058c1af1470f44a0c7376c7400a80b099e618dfa9e4b93fc094ef",git_blob:"7f52d3624c9c85e3f84ca5c0182809b433afc97d"}));
  ck("repair report binds actual current inlet",eq(pinOnly(priorReview.current_source),P(ctx))&&priorReview.check_count===86&&priorReview.mathematical_finding_count===10);
  ck("original190 review remains historical",priorReview.original_full2_review.blob==="79f6547a1afedbc90712d5259e5ef2b164220027"&&priorReview.original_source.sha256==="e75ea3bd0b50f4c2b7288a70851c04de2269adb3da4dbb82b805cc64ccdf900b");
  const declaration=(s,n)=>{const ms=[...s.matchAll(/^(?:private )?theorem ([A-Za-z0-9_]+)/gm)],m=ms.find(m=>m[1]===n);if(!m)throw Error("missing declaration "+n);let end=s.length;const re=/^(?:private )?(?:theorem|def|structure|inductive)\s|^#print|^end\s/gm;re.lastIndex=m.index+1;const e=re.exec(s);if(e)end=e.index;return s.slice(m.index,end).trimEnd()+"\n";};
  const head=d=>d.slice(0,d.indexOf(" := by")),ws=s=>s.replace(/\s+/g,"");
  const boundNames=arg=>{const arr=[];for(let i=0;i<arg.length;i++){if(arg[i]!=="(")continue;let depth=1,j=i+1;for(;j<arg.length&&depth;j++){if(arg[j]==="(")depth++;else if(arg[j]===")")depth--;}if(depth)throw Error("unbalanced binder");const body=arg.slice(i+1,j-1),colon=body.indexOf(":");if(colon<0)throw Error("missing colon");arr.push(...body.slice(0,colon).trim().split(/\s+/));i=j-1;}return arr;};
  ck("two exact endpoint names",eq(C.names,names)&&eq(E.endpoints,names.map(n=>mod+"."+n)));
  ck("one literal inlet import",eq([...src.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.Direct196Nongrowth.ElevenFiveFourMirroredInletCore"]));
  ck("module metadata",pkt.module===mod&&C.module===mod&&E.module===mod&&PV.module===mod);
  ck("source metadata pin",E.source.path===srcName&&eq(pinOnly(E.source),P(src)));
  ck("audit metadata pin",E.audit.path==="ImportedAudit.lean.txt"&&eq(pinOnly(E.audit),P(audit)));
  ck("four private declarations",eq([...src.matchAll(/^private theorem (\w+)/gm)].map(m=>m[1]),["back_equation","growth_identity","incoming_a_base","eleven_input_impossible"]));
  ck("only two public declarations",eq([...src.matchAll(/^theorem (\w+)/gm)].map(m=>m[1]),names));
  for(const n of ["back_equation","growth_identity","incoming_a_base"]){
    const d=F["copied/"+n+".lean.txt"],base=declaration(n==="incoming_a_base"?fourteen:ctx,n);
    ck("literal copied helper "+n,d===base&&declaration(src,n)===d);
  }
  ck("isolated new scalar preserved",declaration(src,"eleven_input_impossible")===F["new/eleven_input_impossible.lean.txt"]);

  const decls=names.map((n,i)=>"theorem "+n+"\n"+C.argument_blocks[i]+" :\n"+C.goals[i]+" := by\n"+C.proofs[i]);
  const reproduced=C.header+C.private_parts.join("\n")+"\n"+decls.join("\n")+"\n"+C.prints+"\nend "+mod+"\n";
  ck("complete source reproduction",reproduced===src&&C.source===src);
  for(let i=0;i<2;i++){
    ck("literal public header "+names[i],head(declaration(src,names[i]))==="theorem "+names[i]+"\n"+C.argument_blocks[i]+" :\n"+C.goals[i]);
    ck("public actual argument order "+names[i],boundNames(C.argument_blocks[i]).join(" ")===C.arguments[i]);
    const ex="example\n"+C.argument_blocks[i]+" :\n"+C.goals[i]+" := by\n  exact "+mod+"."+names[i]+" "+C.arguments[i]+"\n";
    ck("expanded full example "+names[i],E.type_examples[i]===ex);
    ck("public proof source block "+names[i],declaration(src,names[i])===decls[i].trimEnd()+"\n");
  }
  ck("native batched audit reproduction",E.audit_header+E.type_examples.join("\n")+"\n"+C.prints===audit);
  ck("canonical audit reproduction",E.audit_header+E.type_examples.map(s=>s.trimEnd()).join("\n\n")+"\n\n"+E.endpoints.map(n=>"#print axioms "+n+"\n").join("")===audit);
  ck("both full axiom print names",C.prints===E.endpoints.map(n=>"#print axioms "+n+"\n").join(""));
  ck("construction audit exact",C.audit===audit);
  const publicInlet=head(declaration(ctx,"actual_reflected_one_small_inlet"));
  const inletNew=head(declaration(src,names[0])).replace("theorem "+names[0],"theorem actual_reflected_one_small_inlet").replace("u i≤11","u i≤10");
  ck("first endpoint weakens only bound10 to11",ws(publicInlet)===ws(inletNew));
  ck("second endpoint retains full point conclusion",C.goals[1].startsWith("    ("+C.goals[0]+") ∧\n"));
  const withoutComments=s=>{let out="",depth=0;for(let i=0;i<s.length;i++){if(s.slice(i,i+2)==="/-"){depth++;i++;continue;}if(depth&&s.slice(i,i+2)==="-/"){depth--;i++;continue;}if(depth)continue;if(s.slice(i,i+2)==="--"){while(i<s.length&&s[i]!=="\n")i++;out+="\n";continue;}out+=s[i];}if(depth)throw Error("unbalanced comment");return out;};
  const clean=withoutComments(src);
  ck("lexical guard",!/\b(?:sorry|admit|axiom|unsafe|native_decide|elab|macro|syntax|opaque|implemented_by)\b/.test(clean));
  ck("no custom proof options",eq([...src.matchAll(/^set_option (.+)$/gm)].map(m=>m[1]),["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"]));
  ck("no protected private invocation",!/_private\.|sorryAx|\baxiom\s/.test(clean));
  ck("public statements use actual row carries",!/\(eta|\(theta|\(phi|\(alpha|\(epsilon/.test(C.argument_blocks.join("\n")));
  ck("no A history or selected exit added",!/\bselected\b|\bqCover\b|\(a :/.test(C.argument_blocks.join("\n")));
  const has=(id,text,fragment)=>ck(id,text.includes(fragment),{fragment:fragment.length<550?fragment:P(fragment)});
  const scalar=declaration(src,"eleven_input_impossible"),p1=C.proofs[0],p2=C.proofs[1];
  for(const [id,fragment] of [
    ["three actual successor bits","(hEta : eta≤1) (hTheta : theta≤1) (hPhi : phi≤1)"],
    ["U11 first folded equation","(hT : t=11%10+(11+eta)%10)"],
    ["T low1 next folded equation","(hR : r=(t+1)%10+(t+theta)%10)"],
    ["R reflected quotient1","(hBack : 1=(r+phi)/10)"],
    ["explicit U quotient normalization","have hQuotient : (11+eta)/10=1 := by omega"],
    ["explicit U remainder normalization","have hRemainder := Nat.mod_add_div (11+eta) 10\n  rw [hQuotient] at hRemainder"],
    ["T upper3","have hTUpper : t≤3 := by omega"],
    ["both T remainders normalized","rw [Nat.mod_eq_of_lt hFirst,Nat.mod_eq_of_lt hSecond] at hR"],
    ["R upper8","have hRUpper : r≤8 := by omega"],
    ["R quotient0 contradiction","have hFinal : (r+phi)/10=0 := Nat.div_eq_of_lt (by omega)\n  rw [hFinal] at hBack\n  omega"]
  ])has(id,scalar,fragment);
  has("T nongrowth alias normalized",p1,"have hTNG : carry T L=0 := hT0");
  has("T and R port aliases normalized",p1,"have hTL : carry T i=1 := hTLow\n  have hRB : carry R (L-i)=1 := hRBack");
  has("T actual admissibility",p1,"simpa [nextWidth,hU0] using NormalizationBridge.admissible_next u L hu");
  has("R actual admissibility",p1,"simpa [nextWidth,hTNG] using NormalizationBridge.admissible_next T L hTAdm");
  for(const [n,q,adm]of[["Eta","u","hu"],["Theta","T","hTAdm"],["Phi","R","hRAdm"]])
    has("actual inner bound "+n,p1,"have h"+n+" : "+n.toLowerCase()+"≤1 := carry_bounded "+q+" L "+adm+".2.2.1\n      (L-(i+1)) (Nat.sub_le L (i+1))");
  has("Nat reflected-index identity",p1,"have hind : L-1-i=L-(i+1) := by omega");
  has("actual folded U emission",p1,"have hTF := folded_emission_no_overflow u L i hi hu.2.2.2.1 hU0");
  has("actual folded T emission",p1,"have hRF := folded_emission_no_overflow T L i hi hTAdm.2.2.2.1 hTNG");
  has("aliases changed before rewrites",p1,"change T i=(u i+carry u i)%10+(u i+eta)%10 at hTF\n    change R i=(T i+carry T i)%10+(T i+theta)%10 at hRF");
  has("actual R backward equality",p1,"have hRBEquation := back_equation R L i hRAdm hi\n    rw [hRB] at hRBEquation\n    change 1=(R i+phi)/10 at hRBEquation");
  has("scalar exact argument order",p1,"exact eleven_input_impossible (T i) (R i) eta theta phi\n      hEta hTheta hPhi hTF hRF hRBEquation");
  has("bound reduced without extra assumption",p1,"have hUpperTen : u i≤10 := by omega");
  has("existing public point called once with exact15 arguments",p1,"exact ElevenFiveFourMirroredInletCore.actual_reflected_one_small_inlet\n    u L i hu hi hU0 hT0 hR0 hULow hUBack hTLow hTBack hRLow hRBack hUpperTen");
  ck("no copy of existing point body",p1.split("actual_reflected_one_small_inlet").length===2);

  has("same supplied E-U agreement",p2,"have hEAt : nextColumns e E i=u i := heu i hiL");
  has("room derived from original widths",p2,"have hiL : i<L := by omega");
  for(const term of ["E-(i-1)","E-i","E-(i+1)"])has("actual E bit "+term,p2,"carry_bounded e E he.2.2.1 ("+term+") (Nat.sub_le E "+(term==="E-(i-1)"?"(i-1)":term==="E-i"?"i":"(i+1)")+")");
  has("next E low bounded inside E",p2,"carry_bounded e E he.2.2.1 (i+1) (by omega)");
  has("growth uses actual positive interior",p2,"have hGrowth := growth_identity e E i he heg hi0 hiE\n  rw [hEAt,hEPrevious] at hGrowth");
  has("cancel previous9 carry",p2,"u i+carry e (E-(i-1))=output e i+1+carry e (E-i) := by omega");
  has("incoming derives upper11",p2,"have hUpper : u i≤11 := by omega");
  has("new inlet applied with unchanged actual ports",p2,"have hPoint := actual_reflected_one_upper_eleven u L i hu hiL\n    hU0 hT0 hR0 hULow hUBack hTLow hTBack hRLow hRBack hUpper");
  has("point U9 projection",p2,"have hUNine : u i=9 := hPoint.1");
  has("E balance uses actual column and low identity",p2,"have hColumn := column_equation e i\n  rw [hELow] at hColumn\n  have hBalance : e i+carry e (E-i)=8+10*carry e (i+1) := by omega");
  has("E reflected recurrence",p2,"have hBack := back_equation e E i he hiE");
  has("E successor low definitionally normalized",p2,"change (e i+carry e i)/10=(e i+carry e (E-(i-1)))/10\n    rw [hELow]");
  has("base8 applied to same E actual bits",p2,"have hRefinement := incoming_a_base (e i) (carry e (E-(i-1)))\n    (carry e (E-(i+1))) (carry e (E-i)) (carry e (i+1)) 8");
  has("base8 uses actual admissible bound and recurrence arguments",p2,"(he.2.2.1 i hiE) hPreviousBound hInnerBound (by omega) (by omega)\n    hBack hLow hBalance");
  has("both E cases retained",C.goals[1],"(e i=8 ∧ carry e (E-i)=0 ∧ carry e (i+1)=0) ∨\n      (e i=17 ∧ carry e (E-i)=1 ∧ carry e (i+1)=1)");
  has("all second-endpoint fields packed in order",p2,"exact ⟨hPoint,hPreviousBound,hBackBound,hInnerBound,hLowBound,hUIdentity,\n    hBalance,hRefinement.1,hRefinement.2,hCases⟩");
  const foundationRequirements=[
    ["carry_bounded","(hq : ∀ i, i < L → q i ≤ 18) :\n    ∀ i, i ≤ L → carry q i ≤ 1"],
    ["column_equation","output q i + 10 * carry q (i + 1) = q i + carry q i"],
    ["folded_carry_transition","carry q (L - i) = (q i + carry q (L - 1 - i)) / 10"],
    ["folded_emission_no_overflow","(q i + carry q i) % 10 + (q i + carry q (L - 1 - i)) % 10"],
    ["next_column_overflow_interior","nextColumns q L i + 10 * (carry q (i + 1) + carry q (L - i + 1)) ="],
    ["admissible_next","Admissible (nextWidth q L) (nextColumns q L)"]
  ];
  for(const[n,fragment]of foundationRequirements)has("Foundation API "+n,head(declaration(foundationRaw,n)),fragment);
  has("actual carry successor definition",foundationRaw,"| i + 1 => (q i + carry q i) / 10");
  ck("symbolic first-emission upper",11%10===1&&11+1<20&&2+1===3);
  ck("symbolic second-emission upper",3+1<10&&3+1<10&&2*3+1+1===8);
  ck("symbolic reflected contradiction upper",8+1<10&&Math.floor((8+1)/10)===0);
  ck("symbolic incoming upper11",9+1+1===11);
  const g=[0,1,-1,0,-1,8],col=[-1,-1,1,10,0,0],target=[1,0,0,-10,1,-8];
  ck("linear balance certificate",g.map((v,i)=>v+col[i]+target[i]).every(v=>v===0),{coordinates:["e","previous_back","output","next_low","current_back","constant"],growth_U9:g,column:col,target});
  ck("base8 two resulting values",8+9*0===8&&8+9*1===17&&8<=18&&17<=18);
  ck("reported scope is source-only",PV.status==="SOURCE_ONLY_NATIVE_PENDING"&&PV.native_execution===false&&PV.assignment_search===false);
  ck("no native or acceptance inferred by context",PV.inlet_public_reuse.acceptance_note.includes("does not acquire or infer a native receipt"));
  const findings=[
    {id:"M1",finding:"The first endpoint retains the exact supplied u/L/i and three actual nongrowth clocks. Its six boundary ports are low010/back101; no freely chosen carry variables occur in its public statement."},
    {id:"M2",finding:"Under the temporary U_i=11 assumption, eta<=1 yields quotient1 for11+eta, so the first folded emission isT_i=2+eta<=3."},
    {id:"M3",finding:"T-low_i1 and theta<=1 make both T remainders less than10. HenceR_i=2*T_i+1+theta<=8."},
    {id:"M4",finding:"The actual reflected R recurrence gives1=(R_i+phi)/10, whileR_i<=8 andphi<=1 give quotient0. This excludes only the boundary11 before reducing the supplied upper11 to upper10."},
    {id:"M5",finding:"T and R admissibility are obtained from the actual nongrowth clocks; the local T alias is normalized before the R admissibility simplification."},
    {id:"M6",finding:"The reflected index identity L-1-i=L-(i+1) is valid over natural subtraction. All three inner carry bounds use actual positions at mostL."},
    {id:"M7",finding:"The existing reviewed public actual_reflected_one_small_inlet is called once with its complete15-argument API. Its exact ten-field all9/inner101/nextlow010 conclusion is retained, without reproducing its proof."},
    {id:"M8",finding:"The second endpoint uses the SAME supplied E row and agreement nextColumns e E=u withinL. Positive i andi<E provide the exact growth identity;L=E+1 givesi<L internally."},
    {id:"M9",finding:"Writing alpha=E-back_previous andepsilon=E-back_current, the given previousE=1+9alpha cancels the actual growth balance toU_i+alpha=output(E_i)+1+epsilon. Output<=9 andepsilon<=1 implyU_i<=11."},
    {id:"M10",finding:"The returnedU_i9 and the actual E column withE-low_i=alpha yieldE_i+epsilon=8+10*E-low_next. A stored linear coefficient certificate checks this combination without search."},
    {id:"M11",finding:"The existing private incoming_a_base is instantiated onE withbase8, not on an invented A history. Admissibility suppliesE_i<=18, actual inner/previous carries supply bit bounds, and both quotient equations are the actual E recurrences."},
    {id:"M12",finding:"The scalar base lemma's small branch has both quotients0; its coefficient9 branch cannot meet1<=base<=8; the remaining10..18 branch has both quotients1. The copied source is byte-identical modulo declaration-separator whitespace."},
    {id:"M13",finding:"The refinementE_i=8+9epsilon andE-low_next=epsilon preserves bothE8/back0/low0 andE17/back1/low1. Neither alias is discarded."},
    {id:"M14",finding:"The second endpoint retains the complete point conclusion followed by four actual bounds, the growth identity, column balance, coefficient/low identities and the full two-case disjunction in the audited order."},
    {id:"M15",finding:"No selected-exit assumption, next-Q cover, A-row history, orbit occurrence or closed recurrence is added or inferred. The physical roomi<E is explicit here; the separate actual consumer must derive it from its retained parent."},
    {id:"M16",finding:"The three reused private declarations are exact source copies from the pinned InletR1 and Fourteen contexts. The original Inlet190+18 review and its distinct86+10 repair review retain their original scopes."},
    {id:"M17",finding:"Both full public types are reconstructed as imported examples from the literal argument blocks and goals, with balanced binders and both audit renderers producing the exact2956-byte audit."},
    {id:"M18",finding:"This is independent source/API/math review only. No host, native/checker execution, provider acquisition, dependency rebuild, ref mutation, performance claim or canonical acceptance is made."}
  ];
  return {schema:"serotine91-independent-upper-eleven-inlet-source-review-v1",status:"PASS_SOURCE_API_MATH_NATIVE_PENDING",reviewer:"support_witness_lean",
    review_method:"Complete frozen source and proof inspection, independent raw-byte/API/audit reproduction, exact copied-body comparisons and executed pure JavaScript checks.",
    packet:P(packetRaw),module:mod,endpoints:E.endpoints,current_source:{path:srcName,...P(src)},source:{path:srcName,...P(src)},audit:{path:"ImportedAudit.lean.txt",...P(audit)},
    public_full_types:C.argument_blocks.map((a,i)=>a+" :\n"+C.goals[i]),
    prior_contexts:{inlet_source:P(ctx),inlet_delta_review:P(F["context/InletCore.R1_REVIEW.json"]),inlet_original_full2_review:priorReview.original_full2_review,fourteen_source:P(fourteen),Foundation:P(foundationRaw)},
    checks,check_count:checks.length,mathematical_findings:findings,mathematical_finding_count:findings.length,requested_source_corrections:[],
    execution:{functions_js:true,host_calls:0,new_native_runs:0,old_native_runs:0,provider_original_calls:0,ref_mutations:0,assignment_searches:0},
    limitation:"Static source review does not establish elaboration, replay, native performance or canonical acceptance."};
}
