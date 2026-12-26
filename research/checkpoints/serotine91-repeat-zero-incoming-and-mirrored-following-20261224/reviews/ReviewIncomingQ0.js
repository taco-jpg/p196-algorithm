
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


function reviewRepeatZeroIncoming(packetText, foundationText) {
  const packet=JSON.parse(packetText), checks=[], findings=[];
  const content=x=>typeof x==="string"?x:x.content;
  const identity=text=>{const b=utf8(text);return {bytes:b.length,sha256:sha256(b),git_blob:gitBlob(b)};};
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const check=(name,ok,details)=>{if(!ok)throw Error("Independent review failed: "+name);checks.push({name,status:"PASS",...(details===undefined?{}:{details})});};
  const has=(name,text,spans)=>check(name,spans.every(x=>text.includes(x)));
  const expectedPacket={bytes:350409,sha256:"7697678d7eb499c342bd945b3479cdd471734befb73d51b0fe93b49aa09836fa",git_blob:"a3d785682db57fa2aa6fd33311d7f2e4b5e90de2"};
  check("immutable full source packet",same(identity(packetText),expectedPacket));
  const files=packet.files;
  check("ten complete source/context/author files",Object.keys(files).length===10);
  for(const [path,file] of Object.entries(files)){
    const p=identity(content(file));
    check("exact file bytes "+path,p.bytes===file.bytes);
    check("exact file SHA256 "+path,p.sha256===file.sha256);
    check("exact file Git identity "+path,p.git_blob===file.git_blob);
  }
  const source=content(files["ElevenFiveFourFiveRepeatZeroIncoming.lean.txt"]);
  const audit=content(files["ImportedAudit.lean.txt"]), metadata=JSON.parse(content(files["ENDPOINTS.json"]));
  const inputs=JSON.parse(content(files["AUTHOR_INPUTS.json"])), prior=content(files["context/RepeatZero.lean.txt"]);
  const custody=JSON.parse(content(files["context/RepeatZeroOriginalCustodyRecord.json"]));
  const module="P196.Direct196Nongrowth.ElevenFiveFourFiveRepeatZeroIncoming";
  const names=["actual_reflected_one_zero_following_rows","physical_eight_incoming_following"];
  const endpoints=names.map(n=>module+"."+n);
  const expectedSource={bytes:16252,sha256:"40a78086405f3f0d80e7c087516952581d2e48245968023e38bbe524c7efab86",git_blob:"3e01f1fd7cb5d71150385b7d5a8d64ba5dfe2c87"};
  const expectedAudit={bytes:4598,sha256:"c6b7530d7f57e9b02233f9c18b96b95d3534cd8e385b5acdaa34a2c8bc995423",git_blob:"13bd89202917c050b11127810dea99386421af04"};
  check("current source authority",same(identity(source),expectedSource)&&same(packet.source,expectedSource));
  check("current full2 audit authority",same(identity(audit),expectedAudit)&&same(packet.audit,expectedAudit));
  check("current module and two endpoints",packet.module===module&&same(packet.endpoints,endpoints)&&metadata.module===module&&same(metadata.endpoints,endpoints));
  check("literal import is existing narrow module",same(source.match(/^import .+$/gm),["import P196.Direct196Nongrowth.ElevenFiveFourFiveRepeatZero"]));
  check("public endpoint count and ordering",same([...source.matchAll(/^theorem ([A-Za-z0-9_]+)/gm)].map(m=>m[1]),names));
  check("no source escape or added axioms",!/\b(?:sorry|admit|axiom|unsafe|implemented_by|native_decide|run_tac|elab|macro|syntax)\b|#eval/.test(source));
  check("supported tactic surface",!/\b(?:by_contra|norm_num|interval_cases|aesop)\b/.test(source));
  check("fixed options, no limit or linter bypass",source.includes("set_option autoImplicit false")&&source.includes("set_option Elab.async false")&&source.includes("set_option maxRecDepth 100000")&&source.includes("set_option maxHeartbeats 4000000")&&!/set_option (?:linter\.|maxHeartbeats 0|maxRecDepth 0)/.test(source));
  const topDecl=(text,name)=>{
    const m=new RegExp("^(?:private )?(?:theorem|def) "+name+"\\b","m").exec(text);
    if(!m)throw Error("Missing declaration "+name);
    const rest=text.slice(m.index), n=rest.slice(1).search(/\n(?:(?:private )?(?:theorem|def) |#print|end )/);
    return (n<0?rest:rest.slice(0,n+1)).trimEnd();
  };
  const header=(text,name)=>{const d=topDecl(text,name),i=d.indexOf(" := by\n");if(i<0)throw Error("Missing proof boundary "+name);return d.slice(0,i);};
  const headers=names.map(n=>header(source,n));
  const rowsDef=topDecl(source,"FollowingRows"),rowsBody=rowsDef.slice(rowsDef.indexOf(":=\n")+3);
  check("FollowingRows exact seven actual-parameter predicate",rowsDef.startsWith("def FollowingRows (x t r q eta theta phi : Nat) : Prop :=\n"));
  check("five disjunctive parametric families",rowsBody.split(" ∨\n").length===5);
  check("author source inputs bind independently parsed headers",inputs.repeatZeroIncomingSource===source&&inputs.repeatZeroIncomingAudit===audit&&inputs.repeatZeroIncomingRowsHeader===headers[0]&&inputs.repeatZeroIncomingPhysicalHeader===headers[1]);
  check("author definition equals actual declaration body",inputs.repeatZeroIncomingRowsExpandedDefinition===rowsBody);
  const applications=[
    "FollowingRows (u i) (T i) (R i) (Q i)\n      (carry u (L-(i+1))) (carry T (L-(i+1))) (carry R (L-(i+1)))",
    "FollowingRows (u k) (T k) (R k) (Q k)\n        (carry u (L-(k+1))) (carry T (L-(k+1))) (carry R (L-(k+1)))"
  ];
  const args=[
    "u L i hu hi hU0 hT0 hR0 hULow hUBack hTLow hTBack hRLow hRBack",
    "a e u A E L m ha he hu hAE hEL hag heg hae heu hU0 hT0 hR0 hRoom hEPrevious hEPreviousBack hELow hAPrevious hALow hUL hUB hTL hTB hRL hRB"
  ];
  const examples=headers.map((h,index)=>{
    const indexName=index===0?"i":"k", map={x:"u "+indexName,t:"T "+indexName,r:"R "+indexName,q:"Q "+indexName,eta:"carry u (L-("+indexName+"+1))",theta:"carry T (L-("+indexName+"+1))",phi:"carry R (L-("+indexName+"+1))"};
    const expanded="(\n"+rowsBody.replace(/\b(x|t|r|q|eta|theta|phi)\b/g,t=>"("+map[t]+")")+")";
    check("single exact predicate use in endpoint "+index,h.split(applications[index]).length===2);
    return h.replace(/^theorem [A-Za-z0-9_]+/,"example").replace(applications[index],expanded)+" := by\n  exact "+endpoints[index]+" "+args[index]+"\n";
  });
  const auditHeader="import "+module+"\nopen DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n";
  check("full audit header",packet.audit_header===auditHeader&&inputs.repeatZeroIncomingAuditHeader===auditHeader);
  check("first independent expanded public type",examples[0]===packet.type_examples[0]&&examples[0]===metadata.full_examples[0]);
  check("second independent expanded public type",examples[1]===packet.type_examples[1]&&examples[1]===metadata.full_examples[1]);
  check("full2 expanded examples only",metadata.full_examples.length===2&&!audit.includes("FollowingRows")&&(audit.match(/^example/gm)||[]).length===2);
  const prints=endpoints.map(n=>"#print axioms "+n).join("\n");
  const rendered=auditHeader+"\n"+examples.join("\n")+"\n"+prints+"\n";
  const normalized=auditHeader.trimEnd()+"\n\n"+examples.map(x=>x.trimEnd()).join("\n\n")+"\n\n"+prints+"\n";
  check("literal full audit renderer",rendered===audit);
  check("canonical separated audit renderer",normalized===audit);
  check("source axiom print coverage",same(source.match(/^#print axioms .+$/gm),endpoints.map(n=>"#print axioms "+n)));
  check("author example inputs unchanged",same(inputs.repeatZeroIncomingExamples,examples)&&same(inputs.repeatZeroIncomingEndpoints,endpoints));
  for(const [name,text] of [["source",source],["audit",audit]]){
    for(const [open,close] of [["(",")"],["[","]"],["{","}"],["⟨","⟩"]]){
      let depth=0,valid=true;for(const ch of text){if(ch===open)depth++;else if(ch===close){depth--;if(depth<0)valid=false;}}
      check("balanced "+name+" "+open+close,valid&&depth===0);
    }
    check("single terminal LF "+name,text.endsWith("\n")&&!text.endsWith("\n\n"));
  }


  const foundationPin={bytes:218799,sha256:"ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57",git_blob:"8a865176625283648a8a20dd2411ed77670eb0a2"};
  check("exact accepted Foundation source context",same(identity(foundationText),foundationPin)&&inputs.foundationSourceCurrent===foundationText);
  check("exact preserved narrow RepeatZero source",same(identity(prior),{bytes:10983,sha256:"a70374f4cdeb3b224a1569ebf39c87d82b6271201f4790b6537e1235cddb38db",git_blob:"a807c9a9a3a98a78ab2a65cb772f3b5a66dcf40c"})&&same(identity(prior),packet.dependencies.repeat_zero.source));
  check("author old-source context is the same raw body",content(inputs.genericFiveProposal.files["sources/ElevenFiveFourFiveRepeatZero.lean.txt"])===prior);
  check("preserved parent full audit descriptor",same(identity(content(files["context/RepeatZeroImportedAudit.lean.txt"])),packet.dependencies.repeat_zero.audit));
  for(const name of ["back_equation","growth_identity"]){
    check("exact copied declaration "+name,topDecl(source,name)===topDecl(prior,name));
  }
  const api={
    folded_carry_transition:["(hi : i < L)","carry q (L - i) = (q i + carry q (L - 1 - i)) / 10"],
    next_column_overflow_interior:["(hi0 : 0 < i) (hi : i < L)","(hc : carry q L = 1)","nextColumns q L i + 10 * (carry q (i + 1) + carry q (L - i + 1)) ="],
    column_equation:["output q i + 10 * carry q (i + 1) = q i + carry q i"],
    folded_emission_no_overflow:["(hc : carry q L = 0)","(q i + carry q i) % 10 + (q i + carry q (L - 1 - i)) % 10"],
    carry_bounded:["(hq : ∀ i, i < L → q i ≤ 18)","∀ i, i ≤ L → carry q i ≤ 1"],
    output_bounded:["output q i ≤ 9"],
    admissible_next:["Admissible (nextWidth q L) (nextColumns q L)"],
    Admissible:["(∀ i, i < L → q i ≤ 18)","(∀ i, i < L → q i = q (L - 1 - i))"],
    nextWidth:["if carry q L = 0 then L else L + 1"],
    output:["(q i + carry q i) % 10"]
  };
  for(const [name,fragments] of Object.entries(api))has("Foundation API contract "+name,topDecl(foundationText,name),fragments);
  const narrow=header(prior,"actual_reflected_one_zero_following");
  has("public narrow API keeps same actual cuts and terminal clocks",narrow,["(hUpper : u i ≤ 10)","(hU0 : carry u L = 0)","(hT0 : carry (nextColumns u L) L = 0)","(hR0 : carry (nextColumns (nextColumns u L) L) L = 0)","(hRLow : carry (nextColumns (nextColumns u L) L) i = 1)","u i=9 ∧ T i=9 ∧ R i=9 ∧ Q i=0","carry u (L-(i+1))=1 ∧ carry T (L-(i+1))=1 ∧ carry R (L-(i+1)))=1".replace("L-(i+1)))","L-(i+1))")]);
  const first=topDecl(source,names[0]),second=topDecl(source,names[1]);
  has("same narrow theorem used once under internally split upper bound",first,["by_cases hUpper : u i≤10","ElevenFiveFourFiveRepeatZero.actual_reflected_one_zero_following\n        u L i hu hi hU0 hT0 hR0 hULow hUBack hTLow hTBack hRLow hRBack hUpper","obtain ⟨hX,hT,hR,hQ,hEtaOne,hThetaOne,hPhiOne,_hUL,_hTL,_hRL⟩ := hNarrow"]);
  check("narrow public endpoint called only once",(first.match(/ElevenFiveFourFiveRepeatZero\.actual_reflected_one_zero_following\b/g)||[]).length===1);
  has("actual same-width admissibility and typed clocks",first,["have hTNG : carry T L=0 := hT0","have hRNG : carry R L=0 := hR0","simpa [nextWidth,hU0] using NormalizationBridge.admissible_next u L hu","simpa [nextWidth,hTNG] using NormalizationBridge.admissible_next T L hTAdm"]);
  has("three actual inner carry bounds",first,["carry_bounded u L hu.2.2.1 (L-(i+1))","carry_bounded T L hTAdm.2.2.1 (L-(i+1))","carry_bounded R L hRAdm.2.2.1 (L-(i+1))"]);
  has("reflected and emission alias normalization before scalar call",first,["change 1=(T i+theta)/10 at hTB","change 1=(R i+phi)/10 at hRB","rw [hind] at hT hR hQ","change T i=(u i+carry u i)%10+(u i+eta)%10 at hT","change R i=(T i+carry T i)%10+(T i+theta)%10 at hR","change Q i=(R i+carry R i)%10+(R i+phi)%10 at hQ","hXLo hXHi hEta hTheta hPhi hTB hRB hT hR hQ"]);
  has("zero-emission exact quotient-remainder normalization",topDecl(source,"zero_emission_balance"),["have hDiv : x/10=1 := by omega","have hBackDiv : (x+b)/10=1 := by omega","Nat.mod_add_div x 10","Nat.mod_add_div (x+b) 10","rw [hDiv] at hLowRemainder","rw [hBackDiv] at hBackRemainder"]);
  has("one-emission exact quotient-remainder normalization",topDecl(source,"one_emission_balance"),["have hDiv : (x+1)/10=1 := by omega","have hBackDiv : (x+b)/10=1 := by omega","Nat.mod_add_div (x+1) 10","Nat.mod_add_div (x+b) 10"]);
  has("large scalar splits actual T9 then R9 then U17/18",topDecl(source,"large_zero_profile"),["by_cases hTNine : t=9","by_cases hRNine : r=9","have hXCases : x=17 ∨ x=18 := by omega","clear hT hR hQ hTB hRB\n  have hXCases"]);
  has("large scalar retains both free actual inner bits in parametric arms",topDecl(source,"large_zero_profile"),["have hRValue : r=10+theta := by omega","have hQValue : q=1+2*theta+phi := by omega","have hTValue : t=16+eta := by omega","have hQValue : q=5+4*eta+2*theta+phi := by omega"]);
  has("A affine lemma retains separate actual forward/reflected bits",topDecl(source,"incoming_a_affine"),["(hBack : back=(a+alpha)/10)","(hLow : lowNext=(a+delta)/10)","(hBalance : a+back=c+10*lowNext)","by_cases hSmall : a≤8","by_cases hWrap : a=9"]);
  has("E split handles low/wrap/high without replacement carries",topDecl(source,"incoming_e_profiles"),["by_cases hSmall : e≤8","Nat.mod_eq_of_lt","by_cases hNine : e=9","have hBackEps : back=eps := by omega","have hMod := Nat.mod_add_div e 10","rw [hDiv] at hMod"]);
  has("physical old row parameters and exact two supplied transitions",headers[1],["(a e u : Nat → Nat) (A E L m : Nat)","(hAE : E=A+1) (hEL : L=E+1)","(hae : ∀ p, p<E → nextColumns a A p=e p)","(heu : ∀ p, p<L → nextColumns e E p=u p)","(hRoom : m+1<A)"]);
  check("no new public U-bound, Q-cover, W-small, phase or selected-exit premise",!/\(h(?:Upper|QCover|Small|Phase|Selected|Occurs|Orbit|Recurrence)\b/.test(headers[1]));
  has("same positive k and original predecessor index internally derived",second,["let k := m+1","have hk0 : 0<k := Nat.zero_lt_succ m","have hkA : k<A := hRoom","have hkE : k<E := by dsimp [k]; omega","have hkL : k<L := by dsimp [k]; omega","have hPrevious : k-1=m := Nat.add_sub_cancel m 1"]);
  has("exact A growth and column cancellation",second,["rw [hPrevious,hAAt,hAPrevious] at hAGrowth","e k+carry a (A-m)=output a k+3+carry a (A-k)","have hAColumn := column_equation a k","rw [hALowAt] at hAColumn","e k+10*carry a (k+1)=a k+3+carry a (A-k)"]);
  has("exact E growth plus actual zero low carry",second,["rw [hPrevious,hEAt,hEPrevious,hEPreviousBack] at hEGrowth","u k=output e k+8+carry e (E-k)","change u k=(e k+carry e k)%10+8+carry e (E-k) at hUIdentity","rw [hELowAt,Nat.add_zero] at hUIdentity"]);
  has("actual incoming recurrence arguments",second,["hELower hEUpper hEInner hEBack hELowNext hUIdentity hUCases","(ha.2.2.1 k hkA) hADelta hAInner hc hABack hALowRecurrence hBalance"]);
  has("all four correlated incoming arms retained with the entire outgoing profile",second,["refine ⟨hFollowing,hELower,hEUpper,?_⟩","hAProfile 7 (by decide)","hAProfile 3 (by decide)","hAProfile 6 (by decide)","⟨hU,hE,hBack,hNext,hInner,hA.1⟩"]);
  check("four incoming proof branches and no witness reselection",(second.match(/have hA := hAProfile/g)||[]).length===4&&!/\b(?:choose|Classical\.choose|obtain ⟨[a-z]+,[a-z]+,.*exists)\b/.test(second));
  check("custody is explicitly original record with acceptance pending",custody.status==="ORIGINAL_FULLY_VALIDATED_ROOT_ACCEPTANCE_PENDING"&&packet.dependencies.repeat_zero.root_acceptance_pending===true&&custody.run===51901177548&&custody.job===160464767267);
  check("custody source and audit match supplied exact context",same(custody.source,identity(prior))&&same(custody.audit,identity(content(files["context/RepeatZeroImportedAudit.lean.txt"]))));
  check("new packet honestly records zero proof/provider/ref execution",packet.status.includes("SOURCE")&&packet.executions.lean===0&&packet.executions.checker===0&&packet.executions.provider_requests===0&&packet.executions.ref_mutations===0&&packet.executions.new_assignment_searches===0);
  const authorProgram=content(files["AUTHOR_CHECKS.js"]),authorResult=new Function(authorProgram+"\nreturn reviewRepeatZeroIncoming;")()(inputs);
  check("inspected portable author check reproduces its record",same(authorResult,JSON.parse(content(files["AUTHOR_CHECKS.json"])))&&authorResult.check_count===51);
  const samples=authorResult.fixed_displayed_samples;
  check("only the seven already supplied examples are substituted",same(samples,[[9,9,9,0,1,1,1],[14,9,9,0,1,1,1],[17,14,9,0,0,1,1],[17,15,10,1,1,0,0],[17,15,11,4,1,1,1],[18,16,12,5,0,0,0],[18,17,15,12,1,1,1]]));
  for(const [x,t,r,q,eta,theta,phi] of samples){
    check("literal supplied-row NG/carry equations "+[x,t,r,q,eta,theta,phi].join(","),t===x%10+(x+eta)%10&&r===t%10+(t+theta)%10&&q===(r+1)%10+(r+phi)%10&&Math.floor((x+eta)/10)===1&&Math.floor((t+theta)/10)===1&&Math.floor((r+phi)/10)===1);
  }


  findings.push(
    {id:"M01",topic:"Narrow and large partition",finding:"The current U coefficient is split at10. The <=10 arm calls the existing public narrow theorem on the same u/L/i and six actual cuts. Only its seven value/reflected fields are selected for FollowingRows; its three next-low fields are not falsely advertised by the new endpoint."},
    {id:"M02",topic:"Actual bit authority",finding:"eta, theta and phi are the actual carries at L-(i+1), with bounds from admissibility and carry_bounded. The public theorem has no free bit or replacement-row hypotheses."},
    {id:"M03",topic:"Same-width successor authority",finding:"The three original nongrowth clocks are retained. Typed T and R terminal hypotheses give Admissible L T and Admissible L R, so all reflected and emission APIs use the same L."},
    {id:"M04",topic:"Large U normalization",finding:"For11<=U<=18 and eta<=1, both U and U+eta have quotient1 by10. Nat.mod_add_div therefore gives T+20=2U+eta without losing a wrap case."},
    {id:"M05",topic:"T9 case",finding:"The actual reflected T carry1 forces theta=1 at T9. The next emission gives R9; its reflected carry forces phi=1, hence Q0. T+20=2U+eta then gives U14 and eta1."},
    {id:"M06",topic:"R9 case",finding:"Outside T9,10<=T<=17 and R+20=2T+theta. If R9, the balance gives T14/theta1, then U17/eta0. The actual reflected R equation gives phi1 and Q0."},
    {id:"M07",topic:"Remaining parametric cases",finding:"Outside R9,10<=R<=15 and Q+20=2R+1+phi. The two linear balances force U17 or18. At U17, eta1/T15/R=10+theta/Q=1+2theta+phi. At U18, T=16+eta/R=12+2eta+theta/Q=5+4eta+2theta+phi. No Q upper cover is silently imposed."},
    {id:"M08",topic:"Actual reflected normalization",finding:"The identity L-1-i=L-(i+1) is applied to all three actual emissions. The T/R backward equations and low001 substitutions are explicitly normalized before the scalar call."},
    {id:"M09",topic:"Same incoming histories and room",finding:"The second endpoint keeps the supplied a/e/u functions and agreements. k=m+1, k<A, k<E, k<L and k-1=m are derived from the existing room and width hypotheses. It does not select a new incoming history."},
    {id:"M10",topic:"A growth balance",finding:"The actual growth equation with a_m=3+9delta and delta=carry a(A-m) reduces to e_k+delta=output a k+3+AB_k. The same actual bit bounds and output<=9 yield2<=e_k<=13."},
    {id:"M11",topic:"E growth balance",finding:"The actual prior E8, E-back0 and lowE_k0 yield U_k=e_k%10+8+EB_k. EB_k=(e_k+epsilon)/10 and EL_(k+1)=e_k/10 remain the actual reflected and forward equations."},
    {id:"M12",topic:"Small E branch",finding:"For2<=e<=8, both E quotients vanish, so U=e+8 lies10..16. The derived U cover9/14/17/18 selects only U14/E6."},
    {id:"M13",topic:"E9 wrap branches",finding:"At E9 the backward carry equals epsilon while the next low carry is0. U=17+epsilon retains both U17/EB0/epsilon0 and U18/EB1/epsilon1. Neither alias is discarded."},
    {id:"M14",topic:"High E branch",finding:"For10<=E<=13, the forward and backward quotients are1. Nat.mod_add_div gives U=E-1 in9..12; the same U cover selects U9/E10 with both current reflected and next-low carries1."},
    {id:"M15",topic:"A affine cancellation",finding:"The actual A column equation and the A growth balance cancel the same delta, giving a_k+AB_k=(e_k-3)+10*AL_(k+1). The proof uses c+3=e_k and an addition-only balance, so no unsafe Nat subtraction cancellation is required."},
    {id:"M16",topic:"A quotient wrap is retained",finding:"The affine helper handles a<=8, a=9 and a>=10 separately. At a=9 the equations can force c0 and both carries1; the conclusion still holds. This branch is not incorrectly declared impossible. At small/high a the two quotients are respectively0/1."},
    {id:"M17",topic:"All A aliases and correlations",finding:"The four actual E cases use c7,3,6,6 and preserve a=c+9AB_k, AL_(k+1)=AB_k and AB_k<=1. This keeps A7/16, A3/12 and A6/15 alternatives with their actual carries."},
    {id:"M18",topic:"Exact public imports and audit",finding:"Both public source headers are independently parsed and expanded from the literal FollowingRows body. The literal and canonical separated renderers reproduce every audit byte and both endpoint calls. No hidden predicate or omitted incoming family remains in the imported full types."},
    {id:"M19",topic:"API and helper provenance",finding:"The two reused helper declarations match the preserved RepeatZero source exactly. The actual Foundation signatures for reflected recurrence, growth, nongrowth emission, column balance, bounds and successor admissibility match their uses. Constant Nat reductions after simpa only are definitional, not new imported arithmetic lemmas."},
    {id:"M20",topic:"Scope and native limits",finding:"The new source is a conditional two-endpoint classification. It makes no orbit occurrence, recurrence, global exclusion, center or canonical-acceptance claim. The supplied old custody record explicitly keeps Root acceptance pending; this source review neither reacquires originals nor executes any old object."}
  );
  return {
    schema:"p196-support-repeat-zero-incoming-independent-source-review-v1",
    status:"PASS_SOURCE_API_MATH_ONLY_NATIVE_PENDING",
    reviewer:"/root/support_witness_lean",source_author:"/root",
    packet:{...expectedPacket,locator:"https://api.github.com/repos/taco-jpg/p196-algorithm/git/blobs/"+expectedPacket.git_blob},
    module,endpoints,source:expectedSource,audit:expectedAudit,
    check_count:checks.length,mathematical_finding_count:findings.length,checks,findings,
    full_public_headers:headers,expanded_full_type_examples:examples,
    parent:{module:packet.dependencies.repeat_zero.module,source:identity(prior),audit:identity(content(files["context/RepeatZeroImportedAudit.lean.txt"])),custody_record:identity(content(files["context/RepeatZeroOriginalCustodyRecord.json"])),custody_status:custody.status,root_acceptance_pending:true,source_context_verified:true,original_object_reexecuted:false,original_provider_reacquired:false},
    foundation_source:foundationPin,
    reproduction:{author_check_count:authorResult.check_count,author_program:identity(authorProgram),author_record_reproduced:true,independent_audit_renderers:2,supplied_rows_checked:samples.length,new_assignment_searches:0},
    changes_requested:[],source_modified:false,
    methods:["Exact UTF-8 SHA256 and Git blob validation of complete packet and all10 files.","Read-only full source/API review against preserved exact parent and Foundation source.","Independent literal predicate expansion and two full-audit renderers.","Symbolic arithmetic/carry review plus literal substitution of the seven already supplied examples.","Inspected data-only author JavaScript reproduced in functions runtime; no Lean or Python execution."],
    executions:{independent_javascript:1,author_javascript_reproduction:1,lean:0,checker:0,old_native:0,host:0,provider_original_acquisitions:0,ref_mutations:0},
    limitations:["This is source/API/math review, not Lean elaboration, same-object replay, full audit execution, performance evidence or canonical acceptance.","The earlier native custody descriptor is preserved as supplied; no independent original intake or final Root acceptance is claimed here.","The fixed displayed substitutions are not an assignment enumeration or a completeness proof; the classifications were reviewed symbolically."]
  };
}
