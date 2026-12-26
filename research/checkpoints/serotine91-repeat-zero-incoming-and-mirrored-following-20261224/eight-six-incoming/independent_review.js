// Pure JavaScript source/API review. Entry: reviewEightSixIncoming(JSON.parse(inputsText)).
// No host, native compiler, provider acquisition or repository-ref action.

function utf8(s){const a=[];for(const c of s){const n=c.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>6),128|(n&63));else if(n<65536)a.push(224|(n>>12),128|((n>>6)&63),128|(n&63));else a.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return a;}
function b64decode(s){const tab="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",a=[];let n=0,b=0;for(const c of s){const v=tab.indexOf(c);if(v<0)continue;n=(n<<6)|v;b+=6;if(b>=8){b-=8;a.push((n>>b)&255);}}return a;}
function padded(a){const z=a.slice(),n=z.length;z.push(128);while(z.length%64!==56)z.push(0);const h=Math.floor(n/536870912),l=(n*8)>>>0;for(let i=3;i>=0;i--)z.push((h>>>(i*8))&255);for(let i=3;i>=0;i--)z.push((l>>>(i*8))&255);return z;}
const hex32=n=>(n>>>0).toString(16).padStart(8,"0"),rotr=(n,k)=>(n>>>k)|(n<<(32-k));
function sha256(a){const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];let H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];const z=padded(a);for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+4*i]<<24)|(z[o+4*i+1]<<16)|(z[o+4*i+2]<<8)|z[o+4*i+3];for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(rotr(x,7)^rotr(x,18)^(x>>>3))+w[i-7]+(rotr(y,17)^rotr(y,19)^(y>>>10)))|0;}let [a,b,c,d,e,f,g,h]=H;for(let i=0;i<64;i++){const t1=(h+(rotr(e,6)^rotr(e,11)^rotr(e,25))+((e&f)^(~e&g))+K[i]+w[i])|0,t2=((rotr(a,2)^rotr(a,13)^rotr(a,22))+((a&b)^(a&c)^(b&c)))|0;h=g;g=f;f=e;e=(d+t1)|0;d=c;c=b;b=a;a=(t1+t2)|0;}H=H.map((v,i)=>(v+[a,b,c,d,e,f,g,h][i])|0);}return H.map(hex32).join("");}
function sha1(a){let H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];const z=padded(a),rol=(x,n)=>(x<<n)|(x>>>(32-n));for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+i*4]<<24)|(z[o+i*4+1]<<16)|(z[o+i*4+2]<<8)|z[o+i*4+3];for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[a,b,c,d,e]=H;for(let i=0;i<80;i++){const f=i<20?((b&c)|(~b&d)):i<40?(b^c^d):i<60?((b&c)|(b&d)|(c&d)):(b^c^d),k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6,t=(rol(a,5)+f+e+k+w[i])|0;e=d;d=c;c=rol(b,30);b=a;a=t;}H=H.map((x,i)=>(x+[a,b,c,d,e][i])|0);}return H.map(hex32).join("");}
function gitBlob(a){return sha1([...utf8("blob "+a.length+"\0"),...a]);}

function reviewEightSixIncoming(I) {
  const checks=[];
  const H={utf8,sha256,sha1,gitBlob};
  const pin=s=>{const b=H.utf8(s);return {bytes:b.length,sha256:H.sha256(b),git_blob:H.gitBlob(b)};};
  const chk=(name,ok,evidence)=>{if(!ok)throw Error(name);checks.push({name,passed:true,...(evidence===undefined?{}:{evidence})});};
  const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const body=x=>typeof x==="string"?x:x.content;
  const p=JSON.parse(I.packet_raw),files=p.files;
  const src=body(files["ElevenFiveFourEightSixIncoming.lean.txt"]);
  const audit=body(files["ImportedAudit.lean.txt"]),meta=JSON.parse(body(files["ENDPOINTS.json"]));
  const parent=body(files["context/AcceptedIncomingSource.lean.txt"]);
  const core=body(files["context/AcceptedIncomingCoreSource.lean.txt"]);
  const approvalRaw=body(files["context/AcceptedIncomingRootApproval.json"]),approval=JSON.parse(approvalRaw);
  const authorInputs=JSON.parse(body(files["AUTHOR_INPUTS.json"]));
  const authorSaved=JSON.parse(body(files["AUTHOR_CHECKS.json"]));
  const mod="P196.Direct196Nongrowth.ElevenFiveFourEightSixIncoming";
  const name="physical_eight_six_incoming_following",full=mod+"."+name;
  const parentMod="P196.Direct196Nongrowth.ElevenFiveFourFiveRepeatZeroIncoming";
  const decl=(s,n)=>{const st=s.search(new RegExp("^(?:private )?(?:theorem|def) "+n+"\\b","m"));if(st<0)return null;const next=s.slice(st+1).search(/^(?:private )?(?:theorem|def) |^end /m);return s.slice(st,next<0?undefined:st+1+next).trimEnd();};
  const balanced=s=>{const stack=[],pairs={")":"(","]":"[","}":"{"};for(const c of s){if("([{".includes(c))stack.push(c);if(")]}".includes(c)&&stack.pop()!==pairs[c])return false;}return stack.length===0;};
  chk("Exact current immutable packet",equal(pin(I.packet_raw),{bytes:169829,sha256:"58dce60682bc5a804d11e52f6a401e264fbb9d48e281a0cefb325bf52dcdb95c",git_blob:"93b9111c2226b5a393c1866e725d1266208388b9"}));
  chk("Ten complete supplied files",Object.keys(files).length===10);
  for(const [path,f] of Object.entries(files)){
    const actual=pin(body(f));
    for(const k of ["bytes","sha256","git_blob"])chk(path+" "+k,actual[k]===f[k]);
  }
  chk("Current source exact public pin",equal(pin(src),{bytes:11560,sha256:"5dafe36ab745a33e236b48a2279ae9a85263322876e3e77dcb40fb5dbae11b54",git_blob:"8236345c980a1e210ab8285ae005ebac7cae9d34"}));
  chk("Full1 audit exact pin",equal(pin(audit),{bytes:3243,sha256:"2b8c6b29108b52ff03ec2ebdcee9a1a3c4c5f16fa11063125fe5f45f2ed029a7",git_blob:"2411dd3c5bd11780644ac6927cd4336aa583f95c"}));
  chk("Source author distinct from reviewer",p.source_author==="/root"&&I.reviewer==="/root/verification_route");
  chk("Source-only execution record preserved",p.executions.native===0&&p.executions.old_native===0&&p.executions.provider_original_acquisitions===0);
  chk("Exactly one literal accepted import",equal([...src.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[parentMod]));
  chk("Exactly one public theorem",equal([...src.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]),[name]));
  chk("Exactly six private declarations",equal([...src.matchAll(/^private theorem (\w+)/gm)].map(x=>x[1]),["back_equation","growth_identity","incoming_a_affine","incoming_e_six_profiles","incoming_a_zero_boundary","incoming_a_nine_boundary"]));
  chk("No new opaque predicates or structures",! /^(?:def|abbrev|opaque|inductive|structure|class) /m.test(src));
  chk("No proof bypass or unsupported contradiction tactic",!/\b(sorry|admit|axiom|native_decide|implemented_by|unsafe|by_contra)\b/.test(src));
  chk("No source metaprogram or runtime evaluation",!/#eval|run_tac|elab |macro |initialize /.test(src));
  chk("Source delimiter balance",balanced(src));
  chk("Audit delimiter balance",balanced(audit));
  chk("One exact namespace",src.includes("namespace "+mod+"\n")&&src.endsWith("end "+mod+"\n"));
  for(const op of ["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"]){
    chk("Source option "+op,src.split("set_option "+op+"\n").length===2);
    chk("Audit option "+op,audit.split("set_option "+op+"\n").length===2);
  }
  chk("Parent source equals already-held accepted original",parent===I.accepted_parent_source);
  chk("Approval equals already-held Root original approval",approvalRaw===I.accepted_parent_approval);
  chk("Approval immutable identity",pin(approvalRaw).git_blob==="0a40b5f7847186e5184d78b9165679d085c8363b");
  chk("Actual accepted original identity",approval.run===51917488653&&approval.job===160516686019&&approval.original_log_acquisitions===1&&approval.original_archive_acquisitions===0);
  chk("Original approval carries successful Root bindings",approval.status==="PASS_ROOT_ORIGINAL_NINE_STAGES_FULL4_SOURCE_TYPES_OBJECTS_AND_RUNTIME"&&approval.checks.every(x=>x.passed===true));
  const accepted=approval.modules.find(x=>x.module===parentMod);
  chk("Accepted parent exact source binding",!!accepted&&equal(accepted.source,pin(parent)));
  chk("Accepted parent actual object identified",accepted.object.git_blob==="bb98768f61e780f184d91aee4ee35113ebfc369e"&&accepted.object.bytes===2093992&&accepted.object.sha256==="9f522fbafcfa3ea445bba997222497adc872d30c41eeb35401131b29afbcb22c");
  chk("Accepted parent point endpoint explicit",accepted.endpoints.includes(parentMod+".actual_reflected_one_zero_following_rows"));
  chk("Packet dependency exact approval/source",p.dependencies.length===1&&p.dependencies[0].module===parentMod&&p.dependencies[0].source_sha256===pin(parent).sha256&&p.dependencies[0].root_approval_blob===pin(approvalRaw).git_blob);
  for(const n of ["back_equation","growth_identity","incoming_a_affine"]){
    chk("Copied helper "+n+" exact accepted declaration bytes",decl(src,n)===decl(parent,n));
    chk("Author copied helper "+n+" same exact declaration",authorInputs.copied[n].trimEnd()===decl(src,n));
  }
  for(const n of ["back_equation","growth_identity"])chk("Copied "+n+" exact core context",decl(src,n)===decl(core,n));
  chk("Core context exact known source",pin(core).sha256==="536dc24c17608cabc9e6f9c4fa78c8928421436be7dd0b99910f14a69d9e0d2d");
  const completeDecl=decl(src,name),cut=completeDecl.indexOf(" := by");
  chk("Public theorem has explicit proof delimiter",cut>0);
  const header=completeDecl.slice(0,cut),proof=completeDecl.slice(cut+" := by".length);
  chk("Metadata literal public declaration",meta.declarations.length===1&&meta.declarations[0].trimEnd()===header);
  chk("Author public declaration exact",authorInputs.declaration.trimEnd()===header);
  chk("Author public proof exact",authorInputs.proof.trimEnd()===proof);
  chk("Author contexts exact",authorInputs.acceptedIncoming===parent&&authorInputs.acceptedCore===core);
  const expectedArgs="a e u A E L m ha he hu hAE hEL hag heg hae heu hU0 hT0 hR0 hRoom hEPrevious hEPreviousBack hELow hAPrevious hALow hUL hUB hTL hTB hRL hRB";
  const binderNames=[...header.matchAll(/\(([A-Za-z]\w*(?: [A-Za-z]\w*)*)\s*:/g)].flatMap(x=>x[1].split(" "));
  chk("All public binders preserve exact order",binderNames.join(" ")===expectedArgs);
  chk("Metadata explicit endpoint/name/arguments",meta.module===mod&&equal(meta.endpoints,[full])&&equal(meta.public_arguments,[expectedArgs]));
  const premise=header.slice(0,header.indexOf(" :\n    let k"));
  const premiseSnippets=[
    "(a e u : Nat → Nat) (A E L m : Nat)",
    "(ha : Admissible A a) (he : Admissible E e) (hu : Admissible L u)",
    "(hAE : E=A+1) (hEL : L=E+1)",
    "(hag : carry a A=1) (heg : carry e E=1)",
    "(hae : ∀ p, p<E → nextColumns a A p=e p)",
    "(heu : ∀ p, p<L → nextColumns e E p=u p)",
    "(hU0 : carry u L=0)","(hT0 : carry (nextColumns u L) L=0)",
    "(hR0 : carry (nextColumns (nextColumns u L) L) L=0)",
    "(hRoom : m+1<A)","(hEPrevious : e m=8) (hEPreviousBack : carry e (E-m)=0)",
    "(hELow : carry e (m+1)=0)","(hAPrevious : a m=6+9*carry a (A-m))",
    "(hALow : carry a (m+1)=carry a (A-m))",
    "(hUL : carry u (m+1)=0) (hUB : carry u (L-(m+1))=1)",
    "(hTL : carry (nextColumns u L) (m+1)=0)",
    "(hTB : carry (nextColumns u L) (L-(m+1))=1)",
    "(hRL : carry (nextColumns (nextColumns u L) L) (m+1)=1)",
    "(hRB : carry (nextColumns (nextColumns u L) L) (L-(m+1))=1)"
  ];
  for(const t of premiseSnippets)chk("Exact public premise "+t,premise.includes(t));
  chk("No added half-width or scalar witness premise",!/\b(?:delta|alpha|beta|eps|eta|theta|phi)\s*:|A\/2|L\/2|E\/2/.test(premise));
  chk("Single unchanged same k definition",header.includes("let k := m+1\n    let T := nextColumns u L\n    let R := nextColumns T L\n    let Q := nextColumns R L"));
  const rowsDecl=decl(parent,"FollowingRows"),rowsBody=rowsDecl.slice(rowsDecl.indexOf(":=")+2).trim();
  const rowsTokens={x:"(u k)",t:"(T k)",r:"(R k)",q:"(Q k)",eta:"(carry u (L-(k+1)))",theta:"(carry T (L-(k+1)))",phi:"(carry R (L-(k+1)))"};
  const expandedRows=rowsBody.replace(/\b(x|t|r|q|eta|theta|phi)\b/g,t=>rowsTokens[t]);
  const call="FollowingRows (u k) (T k) (R k) (Q k)\n        (carry u (L-(k+1))) (carry T (L-(k+1))) (carry R (L-(k+1)))";
  chk("Exactly one accepted row predicate occurrence",header.split(call).length===2);
  const expandedHeader=header.replace(call,"(\n"+expandedRows+"\n      )");
  const example=expandedHeader.replace("theorem "+name,"example")+" := by\n  exact "+full+" "+expectedArgs+"\n";
  chk("Exact full literal expanded example",meta.type_examples.length===1&&meta.type_examples[0]===example);
  chk("Expanded full example contains no opaque row predicate",!/\bFollowingRows\b/.test(example));
  const headerPrelude=src.slice(0,src.indexOf("namespace ")).replace("import "+parentMod+"\n","import "+mod+"\n");
  chk("Actual source-derived audit header",headerPrelude===meta.audit_header&&p.audit_header===meta.audit_header);
  const auditRendererA=headerPrelude+"#print axioms "+full+"\n\n"+example;
  chk("Independent query-first full1 audit renderer",auditRendererA===audit);
  const auditRendererB=meta.audit_header+meta.endpoints.map(x=>"#print axioms "+x).join("\n")+"\n\n"+meta.type_examples.map(x=>x.trimEnd()).join("\n\n")+"\n";
  chk("Independent metadata batched renderer",auditRendererB===audit);
  chk("Exactly one full example and one axiom query",(audit.match(/^example$/gm)||[]).length===1&&(audit.match(/^#print axioms /gm)||[]).length===1);
  chk("All five FollowingRows arms retained",(rowsBody.match(/ ∨\n/g)||[]).length===4&&expandedRows.includes("(R k)=10+(carry T (L-(k+1)))")&&expandedRows.includes("(Q k)=5+4*(carry u (L-(k+1)))+2*(carry T (L-(k+1)))+(carry R (L-(k+1)))"));
  const fragments=[
    "have hk0 : 0<k := Nat.zero_lt_succ m","have hkA : k<A := hRoom",
    "have hkE : k<E := by dsimp [k]; omega","have hkL : k<L := by dsimp [k]; omega",
    "have hPrevious : k-1=m := Nat.add_sub_cancel m 1",
    "u L k hu hkL hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB",
    "have hRows := hFollowing.2.2.2","refine ⟨hFollowing,?_⟩\n  clear hFollowing",
    "e k+carry a (A-m)=output a k+6+carry a (A-k)",
    "u k=output e k+8+carry e (E-k)",
    "have hELowAt : carry e k=0 := hELow",
    "have hELowNext : carry e (k+1)=e k/10",
    "have hALowAt : carry a k=carry a (A-m) := hALow",
    "e k+10*carry a (k+1)=a k+6+carry a (A-k)",
    "carry a (k+1)=(a k+carry a (A-m))/10",
    "have hAProfile : ∀ c : Nat, c≤8 → e k=c+6 →",
    "hAProfile 4 (by decide) (by omega)",
    "a k+carry a (A-k)=10*carry a (k+1)",
    "a k+carry a (A-k)=9+10*carry a (k+1)"
  ];
  for(const t of fragments)chk("Actual transport proof "+t,proof.includes(t));
  chk("Parent point used once at actual k",proof.split("actual_reflected_one_zero_following_rows").length===2);
  chk("No reuse of incompatible A3 physical theorem",!proof.includes("physical_eight_incoming_following"));
  chk("No assumed E range or U cases",!premise.includes("5≤")&&!premise.includes("≤16")&&!premise.includes("u k="));
  chk("Both U14/E6 and U14/E15 results retained",header.includes("u k=14 ∧ e k=6")&&header.includes("u k=14 ∧ e k=15"));
  chk("Exact zero-base A9 correlation",header.includes("(a k=9 → carry a (A-m)=1 ∧ carry a (A-(k+1))=1)"));
  chk("Exact nine-base A9 correlation",header.includes("(a k=9 → carry a (A-m)=0 ∧ carry a (A-(k+1))=0)"));
  chk("Both E9 actual inner cuts retained",header.includes("carry e (E-(k+1))=0 ∧ a k=3+")&&header.includes("carry e (E-(k+1))=1 ∧ a k=3+"));
  chk("Two exact typed nonboundary c3 applications",(proof.match(/hAProfile 3 \(by decide\) \(by omega\)/g)||[]).length===2);
  chk("Final A conclusions use typed helper projections",proof.split("hA.1").length===6);
  const Erows=[];
  for(let e=5;e<=16;e++)for(let eps=0;eps<=1;eps++){
    const b=Math.floor((e+eps)/10),low=Math.floor(e/10),u=e%10+8+b;
    const allowed=[9,14,17,18].includes(u);
    const pred=(u===9&&e===10&&b===1&&low===1)||(u===14&&e===6&&b===0&&low===0)||(u===14&&e===15&&b===1&&low===1)||(u===17&&e===9&&b===0&&low===0&&eps===0)||(u===18&&e===9&&b===1&&low===0&&eps===1);
    chk("Independent E helper scalar equation "+e+"/"+eps,allowed===pred);
    if(allowed)Erows.push({e,eps,u,back:b,low});
  }
  chk("Exact eight supplied E solutions reproduced",equal(Erows,p.construction.E_rows)&&Erows.length===8);
  const Arows=[];let affineCount=0;
  for(let a=0;a<=18;a++)for(let d=0;d<=1;d++)for(let al=0;al<=1;al++)for(let c=0;c<=9;c++){
    const b=Math.floor((a+al)/10),l=Math.floor((a+d)/10);
    if(a+b!==c+10*l)continue;
    if(c<=8){if(!(a===c+9*b&&l===b&&b<=1))throw Error("affine scalar counterexample");affineCount++;}
    if(c===0||c===9){Arows.push({c,a,delta:d,alpha:al,back:b,low:l});if(!(a===c+9*b&&l===b&&b<=1&&(a!==9||(c===0?(d===1&&al===1):(d===0&&al===0)))))throw Error("boundary scalar counterexample");}
  }
  const ordered=Arows.sort((a,b)=>a.c-b.c||a.a-b.a||a.delta-b.delta||a.alpha-b.alpha);
  chk("Exact ten zero/nine boundary solutions independently reproduced",equal(ordered,p.construction.A_boundary_rows)&&ordered.length===10);
  chk("Inherited affine lemma local arithmetic verified on full finite domain",affineCount>0,{compatible_assignments:affineCount,scope:"Bounded scalar equations only; no whole-word realization."});
  let boundCases=0,combined=0;const familySeen=new Set();
  for(let a=0;a<=18;a++)for(let d=0;d<=1;d++)for(let al=0;al<=1;al++){
    const b=Math.floor((a+al)/10),l=Math.floor((a+d)/10),out=(a+d)%10,e=out+6+b-d;
    if(!(e>=5&&e<=16&&e+10*l===a+6+b))throw Error("growth bound/balance");
    boundCases++;
    for(let eps=0;eps<=1;eps++){
      const eb=Math.floor((e+eps)/10),el=Math.floor(e/10),u=e%10+8+eb;
      if(![9,14,17,18].includes(u))continue;
      const fam=u===9?0:e===6?1:e===15?2:u===17?3:4;
      const ok=(fam===0&&a===4+9*b)||(fam===1&&a===9*b&&(a!==9||(d===1&&al===1)))||(fam===2&&a===9+9*b&&(a!==9||(d===0&&al===0)))||((fam===3||fam===4)&&a===3+9*b);
      if(!(ok&&l===b&&b<=1))throw Error("combined actual scalar profile");
      combined++;familySeen.add(fam);
    }
  }
  chk("Growth A implies exact E5..16 and A balance for every scalar assignment",boundCases===76);
  chk("Combined incoming equations preserve all five necessary profiles",familySeen.size===5&&combined>0,{compatible_assignments:combined,families:[...familySeen].sort(),scope:"Necessary local equations; not a realization claim."});
  const reproduced=new Function(body(files["AUTHOR_CHECKS.js"])+"; return buildEightSixIncoming;")()(authorInputs);
  chk("Author pure JS source reproduction",reproduced.source===src);
  chk("Author pure JS audit reproduction",reproduced.audit===audit);
  chk("Author pure JS exact43 checks reproduced",reproduced.check_count===43&&equal(reproduced.checks,authorSaved.checks)&&authorSaved.count===43);
  chk("Author scalar lists match independent lists",equal(reproduced.derivation.E_rows,Erows)&&equal(reproduced.derivation.A_boundary_rows,ordered));
  const findings=[
    "The new theorem imports only the already accepted Incoming module; the accepted source, point endpoint, and Root approval are exact-bound without redoing old native stages.",
    "The two reflected recurrence/growth helper declarations and the affine helper are literal copies of accepted declarations; the three new lemmas are source-only local arithmetic.",
    "The same actual A/E/U functions, two growth clocks, U/T/R nongrowth clocks, m and k=m+1, and all six actual U/T/R cuts remain public premises.",
    "The original room premise m+1<A derives k<A<E<L and k>0 internally. No half-width assumption or replacement witness is added.",
    "The actual A growth identity with a_m=6+9 delta cancels the actual carry term to e_k+delta=out_a(k)+6+beta, yielding E range5..16.",
    "The E growth identity uses e_m=8 and its actual previous reflected cut0; actual low E carry0 yields u_k=e_k mod10+8+E-back_k.",
    "The accepted point theorem supplies complete FollowingRows and all three bounded next reflected carries. Every row is retained as the first result conjunct.",
    "Only the U-coordinate cover is projected for incoming arithmetic. Both U17 rows and the full U18 polynomial row remain available to the caller.",
    "The E classifier preserves five incoming alternatives, including the new E15/U14 branch that would be lost by using the older A3 upper bound.",
    "For E9 the actual inner E bit separates U17 with bit0 from U18 with bit1; no independent free bit is introduced.",
    "The actual A column and growth equations combine to e_k+10 A-low-next=a_k+6+A-back; actual division recurrences provide both A carries.",
    "The E10 and two E9 arms use the inherited affine helper with c4 and c3, retaining the actual common A low/back carry.",
    "The E6 arm uses the zero-base helper: a_k=9 A-back. At a_k9 both actual delta and inner-alpha are1.",
    "The E15 arm uses a separate nine-base helper: a_k=9+9 A-back. At a_k9 both actual delta and inner-alpha are0.",
    "The nine-base branch is not passed to the c<=8 affine helper; its boundary is proved separately.",
    "The five final constructor paths use typed helper equality projections, including both A9 carry correlations.",
    "The full1 audit preserves every public binder and expands the complete accepted FollowingRows body with exact same-row indices.",
    "Both independent audit renderers reproduce all3243 bytes; the audit contains one explicit full-type example and one axiom query.",
    "The author's source/audit builder and43 checks reproduce exactly. Independent finite arithmetic checks concern only stated bounded scalar equations.",
    "No Lean/compiler/object replay, provider acquisition, native run, branch/ref action, or whole-word occurrence assertion was performed.",
    "The new source has no known static correction from this review. Lean elaboration, warning-as-error behavior, resource performance and actual axioms remain pending native verification."
  ];
  return {
    schema:"p196-independent-eight-six-incoming-full1-review-v1",
    status:"PASS_INDEPENDENT_FULL1_SOURCE_API_AND_LOCAL_MATHEMATICS_NATIVE_PENDING",
    reviewer:I.reviewer,source_author:p.source_author,module:mod,endpoints:[full],
    reviewed_packet:pin(I.packet_raw),source:pin(src),audit:pin(audit),metadata:pin(body(files["ENDPOINTS.json"])),
    accepted_parent:{module:parentMod,source:pin(parent),approval:pin(approvalRaw),object:accepted.object,point_endpoint:parentMod+".actual_reflected_one_zero_following_rows",original_run:approval.run,original_job:approval.job,scope:"Bind existing accepted source/API only; no original intake or old proof repetition."},
    static_check_count:checks.length,checks,mathematical_finding_count:findings.length,mathematical_findings:findings,
    public_declaration:header+"\n",expanded_full_type_example:example,audit_header:headerPrelude,full_audit:audit,
    copied_declarations:["back_equation","growth_identity","incoming_a_affine"].map(n=>({name:n,pin:pin(decl(src,n)),matching_parent:pin(parent),separator_policy:"Compare declaration bytes with surrounding trailing whitespace excluded."})),
    local_scalar_checks:{E_rows:Erows,A_boundary_rows:ordered,growth_assignments:boundCases,combined_assignments:combined,affine_assignments:affineCount,whole_word_enumeration:false},
    author_checks_reproduced:43,native_execution:false,provider_original_acquisitions:0,branch_ref_actions:0,requested_correction:null,
    limitations:["Source/API and bounded scalar-equation review only.","No assertion of native success or absence of future warning/elaboration/resource errors.","No complete decimal-word occurrence, original196 entry, global recurrence, or contradiction is asserted."]
  };
}
