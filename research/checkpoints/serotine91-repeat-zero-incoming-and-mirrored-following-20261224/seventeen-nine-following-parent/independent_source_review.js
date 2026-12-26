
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

function reviewSeventeenFollowingActual(input){
 const cache=new Map(),P=s=>{if(cache.has(s))return cache.get(s);const b=utf8(s),p={bytes:b.length,sha256:sha256(b),git_blob:gitBlob(b)};cache.set(s,p);return p;};
 const checks=[],ck=(id,ok,evidence)=>{if(!ok)throw Error(id);checks.push({id,pass:true,...(evidence?{evidence}: {})});};
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pinOnly=d=>({bytes:d.bytes,sha256:d.sha256,git_blob:d.git_blob});
 const eq=(id,a,b)=>ck(id,a===b,{actual:typeof a==="string"?P(a):a,expected:typeof b==="string"?P(b):b});
 const files=p=>Object.fromEntries(Object.entries(p.files).map(([k,v])=>[k,typeof v==="string"?v:v.content]));
 const pkt=JSON.parse(input.targetRaw),parent=JSON.parse(input.parentRaw),physical=JSON.parse(input.physicalRaw);
 const F=files(pkt),PF=files(parent),GF=files(physical),I=JSON.parse(F["AUTHOR_INPUTS.json"]),M=JSON.parse(F["ENDPOINTS.json"]);
 const mod="P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroSeventeenNineFollowing";
 const name="same_rows_five_four_five_repeat_zero_seventeen_nine_following",endpoint=mod+"."+name;
 const parentName="same_rows_five_four_five_repeat_zero_seventeen_nine";
 const sn="ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroSeventeenNineFollowing.lean.txt",source=F[sn],audit=F["ImportedAudit.lean.txt"];
 const parentSource=PF["ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroSeventeenNine.lean.txt"],generic=GF["ElevenFiveFourSeventeenNineFollowing.lean.txt"];
 const pinExpect=[
 [input.targetRaw,173225,"101b18d171db24a6b96db5da2911520fe36d219f2077a5b1d9602ff6eeb5ba2e","b308dbedea689a90d9ebe0a796db77bbfc134631"],
 [input.parentRaw,149678,"e9752e4f485ce68c458a10be41a30f557f8552414f75aac34073479761f6bce4","4e19d47630b4777e5952f551fe132d3ba68e8870"],
 [input.parentReviewRaw,60795,"59c1be49705fdc82053f6a7cce22ca7a315cda6014b2b1396b1b1b462f01c74a","d7785de36c32ab9a21f639ae9d567ebe5fbfebab"],
 [input.physicalRaw,283382,"e3371cfd30fe1077ac628af3a37dd3b186ad8f7f0d63abc0fe3a03ee746681a8","f6d315763d3733661602f1663a1805250c1cd525"],
 [input.physicalReviewRaw,57829,"b8c9f417c676f26b8a862076eeb1d3391510b631ff7bce313c70a423ca2c59dc","4c37a21113ef04dd5eb74117ed143561df9da024"],
 [input.physicalDeltaReviewRaw,29466,"75d5f9bc9edda820abce193f350dda7568f0ad0d055c0950cc493d9c9b9ab1a3","953c9c005ce9b0b9214b660941b39c3ca5621bd7"]];
 pinExpect.forEach(([s,bytes,sha,g],i)=>ck("independent immutable input "+i,same(P(s),{bytes,sha256:sha,git_blob:g}),P(s)));
 ck("ten current raw files",Object.keys(F).length===10);
 for(const[k,d]of Object.entries(pkt.files))ck("raw file identity "+k,same(P(F[k]),pinOnly(d)));
 ck("current source exact",same(P(source),{bytes:11882,sha256:"e0f7a47e7bf5ae794c56ee7d6d8bd16236367e2b2eb609e84f9c15a3aebf3b92",git_blob:"003e2bcb1eb470053c392424a278c3c52ee75929"}));
 ck("current expanded audit exact",same(P(audit),{bytes:18001,sha256:"8c01e5409fe020e72fef1bcafb1383b5ea09a2a2384f9b41d039876d71c57daf",git_blob:"9e73c6acbf264ad3def4a2ea6bf71fb5fb5c3c5e"}));
 ck("top source/audit descriptors",same(pkt.source,P(source))&&same(pkt.audit,P(audit)));
 ck("module and full endpoint binding",pkt.module===mod&&M.module===mod&&same(pkt.endpoints,[endpoint])&&same(M.endpoints,[endpoint]));
 eq("exact held parent source",I.parent_source,parentSource);
 eq("exact held parent full audit",I.parent_audit,PF["ImportedAudit.lean.txt"]);
 eq("exact held parent example",I.parent_example,parent.type_examples[0]);
 eq("exact held parent audit header",I.parent_audit_header,parent.audit_header);
 eq("exact independently read generic source",I.physical_source,generic);
 eq("exact independently read generic full audit",I.physical_audit,GF["ImportedAudit.lean.txt"]);
 ck("all three generic imported examples exact",same(I.physical_examples,physical.type_examples));
 const parentReview=JSON.parse(input.parentReviewRaw),origReview=JSON.parse(input.physicalReviewRaw),deltaReview=JSON.parse(input.physicalDeltaReviewRaw);
 ck("original complete generic review retains original source",origReview.source.sha256==="03ff5850802840bdebd8dd9eb321316abaa55860f53b827c863634eb47c91041"&&origReview.static_check_count===272&&origReview.mathematical_finding_count===26);
 ck("separate generic delta binds current source",same(pinOnly(deltaReview.source),P(generic))&&deltaReview.static_check_count===130&&deltaReview.mathematical_finding_count===7);
 ck("generic full audit unchanged across review layers",same(pinOnly(deltaReview.audit),P(GF["ImportedAudit.lean.txt"]))&&same(pinOnly(origReview.audit),P(GF["ImportedAudit.lean.txt"])));
 ck("parent independent source review binds immediate parent",parentReview.packet.git_blob===P(input.parentRaw).git_blob&&parentReview.source.sha256===P(parentSource).sha256);
 const split=(s,marker)=>{const at=s.indexOf(marker);if(at<0||s.indexOf(marker,at+marker.length)>=0)throw Error("nonunique marker "+marker);const start=at+marker.length;let depth=0,col=-1;for(let i=start;i<s.length;i++){const c=s[i];if("([{".includes(c))depth++;else if(")]}".includes(c))depth--;if(depth<0)throw Error("delimiter underflow");if(depth===0&&col<0&&c===":"&&s[i+1]!=="=")col=i;if(depth===0&&col>=0&&s.startsWith(":= by",i))return{binders:s.slice(start,col),result:s.slice(col+1,i).trim(),proofStart:i+5,head:s.slice(at,i)};}throw Error("missing declaration proof boundary");};
 const outer=s=>{s=s.trim();if(s[0]!=="(")return s;let depth=0;for(let i=0;i<s.length;i++){if(s[i]==="(")depth++;else if(s[i]===")")depth--;if(depth===0)return i===s.length-1?s.slice(1,-1).trim():s;}throw Error("unclosed outer group");};
 const peel=s=>{s=s.trim();let t;while((t=outer(s))!==s)s=t;return s;};
 const splitAnd=s=>{s=peel(s);let d=0;for(let i=0;i<s.length;i++){if("([{".includes(s[i]))d++;else if(")]}".includes(s[i]))d--;else if(d===0&&s[i]==="∧")return[s.slice(0,i).trim(),s.slice(i+1).trim()];}throw Error("no conjunction");};
 const project=(s,path)=>{for(const v of path)s=splitAnd(s)[v-1];return peel(s);};
 const d=split(source,"theorem "+name),pd=split(parentSource,"theorem "+parentName),ad=split(M.type_examples[0],"example"),pa=split(parent.type_examples[0],"example");
 const[k,a]=splitAnd(d.result),[kf,af]=splitAnd(ad.result);
 eq("all original public binders literal",d.binders,pd.binders);
 eq("all original expanded binders literal",ad.binders,pa.binders);
 eq("whole parent conclusion retained",outer(k),pd.result);
 eq("whole expanded parent conclusion retained",outer(kf),pa.result);
 ck("no public room or branch premise added",!/\(hRoom|\(hESeventeen|\(hURNine/.test(d.binders));
 ck("one public theorem no private proof",[...source.matchAll(/^theorem /gm)].length===1&&!/^private theorem /m.test(source));

 const one=split(generic,"theorem physical_one_eleven_following"),six=split(generic,"theorem physical_six_sixteen_following");
 const oneFull=split(physical.type_examples[1],"example"),sixFull=split(physical.type_examples[2],"example");
 const shift=s=>{ck("generic conclusion leading actual successor "+P(s).sha256.slice(0,8),s.startsWith("let k := m+1\n"),P(s));return s.slice("let k := m+1\n".length).trimStart().replace(/\bk\b/g,"d").replace(/\bm\b/g,"c");};
 const condition="    let Q := nextColumns (nextColumns (nextColumns u L) L) L\n    let j := (i+1)+1\n    let m := j+1\n    let k := m+1\n    Q j=4 → Q m=5 → Q k=5 →\n    let p := k+1\n    let r := p+1\n    u r=9 →\n    let b := r+1\n    e b=17 →\n    let c := b+1\n    let d := c+1\n";
 const join=(oneResult,sixResult)=>condition+"    ((u c=9 ∧ e c=1 ∧ a c=11 ∧\n      (\n"+shift(oneResult)+"\n      )) ∨\n     (u c=14 ∧ e c=6 ∧ a c=16 ∧\n      (\n"+shift(sixResult)+"\n      )))";
 const added=join(one.result,six.result),addedFull=join(oneFull.result,sixFull.result);
 eq("both entire physical results in source",outer(a),added.trim());
 eq("both entire physical results in expanded audit",outer(af),addedFull.trim());
 eq("added result artifact",F["ADDED_RESULT.lean.txt"],added+"\n");
 eq("expanded added result artifact",F["FULL_ADDED_RESULT.lean.txt"],addedFull+"\n");
 eq("generic conclusions already fully expanded",added,addedFull);
 const opens=parentSource.slice(parentSource.indexOf("open DecimalDigits "),parentSource.indexOf("theorem "+parentName));
 eq("same literal parent namespace scope",source.slice(source.indexOf("open DecimalDigits "),source.indexOf("theorem "+name)),opens);
 ck("two direct imports",same(source.match(/^import .+$/gm),["import "+parent.module,"import "+physical.module]));
 const comment="/-! Preserve the full SAME E17 parent and attach both actual next-column descendants.\nThe original center inequality supplies the next interior room without a new premise. -/";
 const rebuilt="import "+parent.module+"\nimport "+physical.module+"\n\n"+comment+"\nnamespace "+mod+"\n"+opens+"theorem "+name+pd.binders+":\n    (\n"+pd.result+"\n    ) ∧\n    (\n"+added+"\n    ) := by\n"+I.proof+"\nend "+mod+"\n\n#print axioms "+endpoint+"\n";
 eq("complete independently reconstructed source",source,rebuilt);
 eq("exact public proof artifact",F["PROOF.lean.txt"],I.proof);
 const args="a e u A E L i ha he hu hAE hEL hag heg hae heu\n    hU0 hT0 hR0 hQg hS0 hZ0 hSmall hBefore hProfile";
 const example="example"+pa.binders+":\n    (\n"+pa.result+"\n    ) ∧\n    (\n"+addedFull+"\n    ) := by\n  exact "+endpoint+" "+args+"\n";
 eq("complete literal full imported example",M.type_examples[0],example);
 eq("exact parent audit header module substitution",M.audit_header,parent.audit_header.replace(parent.module,mod));
 ck("full1 metadata and top examples",same(M.type_examples,pkt.type_examples)&&M.type_examples.length===1&&M.audit_layout==="batched");
 const prints=M.endpoints.map(n=>"#print axioms "+n+"\n").join("");
 eq("native full audit renderer",M.audit_header+M.type_examples.join("\n")+"\n"+prints,audit);
 eq("canonical full audit renderer",M.audit_header+M.type_examples.map(e=>e.trimEnd()).join("\n\n")+"\n\n"+prints,audit);
 ck("full audit does not retain named predicates",!/\b(?:FiveFollowingProfile|FiveNineReturnProfile|FiveFourNextProfile|NineRows|FollowingRows)\b/.test(audit));
 const expectedCenter="let Q := nextColumns (nextColumns (nextColumns u L) L) L\n    let j := (i+1)+1\n    let m := j+1\n    let k := m+1\n    Q j=4 → Q m=5 → Q k=5 → k+1<A/2";
 eq("actual center projection11112",project(pd.result,[1,1,1,1,2]),expectedCenter);
 eq("actual incoming projection2",project(pd.result,[2]),PF["ADDED_RESULT.lean.txt"].trim());
 const body=I.proof;
 const has=(id,frag)=>ck(id,body.includes(frag),frag.length>500?P(frag):frag);
 has("same full parent call","ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroSeventeenNine."+parentName+"\n      a e u A E L i ha he hu hAE hEL hag heg hae heu\n      hU0 hT0 hR0 hQg hS0 hZ0 hSmall hBefore hProfile");
 has("whole parent preserved before refinement","refine ⟨hParent,?_⟩");
 has("same five conditional guards","change Q j=4 → Q m=5 → Q k=5 → u r=9 → e b=17 → _\n  intro hQFour hQFive hQRepeat hURNine hESeventeen");
 has("exact center projection and normalization","have hCenter := hParent.1.1.1.1.2 hQFour hQFive hQRepeat\n  change p<A/2 at hCenter");
 has("incoming same guards","have hIncoming := hParent.2 hQFour hQFive hQRepeat hURNine hESeventeen\n  clear hParent");
 has("exact actual tuple projection order","obtain ⟨_hTC,_hRC,_hQC,hUBackD,hTBackD,hRBackD,\n    hTLowD,hRLowD,hEBackC,hELowD,hABackC,hALowD,hCases⟩ := hIncoming");
 has("internal fixed offset lower bound","have hPBound : 3≤p := by dsimp [p,k,m,j]; omega");
 has("internal successor room","have hRoom : c+1<A := by dsimp [c,b,r]; omega");
 has("correlated old branch split","rcases hCases with ⟨hU,hE,hA,hULowD⟩ | ⟨hU,hE,hA,hULowD⟩");
 has("old U9 E1 A11 kept","refine Or.inl ⟨hU,hE,hA,?_⟩");
 has("old U14 E6 A16 kept","refine Or.inr ⟨hU,hE,hA,?_⟩");
 const genericArgs="a e u A E L c ha he hu hAE hEL hag heg hae heu hU0 hT0 hR0 hRoom\n      hE hEBackC hELowD hA hABackC hALowD\n      hULowD hUBackD hTLowD hTBackD hRLowD hRBackD";
 for(const n of ["physical_one_eleven_following","physical_six_sixteen_following"]){
  has("exact same row call "+n,"exact ElevenFiveFourSeventeenNineFollowing."+n+"\n      "+genericArgs);
  ck("one physical call "+n,body.split("."+n).length===2);
 }
 const binderNames=s=>{const out=[];for(let i=0;i<s.length;i++){if(s[i]!=="(")continue;let level=1,j=i+1;for(;j<s.length&&level;j++){if(s[j]==="(")level++;if(s[j]===")")level--;}if(level)throw Error("binder imbalance");const a=s.slice(i+1,j-1);out.push(...a.slice(0,a.indexOf(":")).trim().split(/\s+/));i=j-1;}return out;};
 ck("original25 caller arguments unchanged",binderNames(pd.binders).join(" ")===args.replace(/\s+/g," ").trim());
 const expectedGenericNames="a e u A E L m ha he hu hAE hEL hag heg hae heu hU0 hT0 hR0 hRoom hEPrevious hEPreviousBack hELow hAPrevious hAPreviousBack hALow hUL hUB hTL hTB hRL hRB";
 ck("both32 argument physical interfaces",binderNames(one.binders).join(" ")===expectedGenericNames&&binderNames(six.binders).join(" ")===expectedGenericNames);
 ck("physical call has32 actual arguments",genericArgs.trim().split(/\s+/).length===32);

 const incoming=project(pd.result,[2]);
 const coreStart=incoming.indexOf("T c=9"),fields=incoming.slice(coreStart).split("∧").map(s=>s.trim());
 const fieldPrefix=["T c=9","R c=9","Q c=0","carry u (L-(c+1))=1","carry T (L-(c+1))=1","carry R (L-(c+1))=1","carry T (c+1)=0","carry R (c+1)=1","carry e (E-c)=0","carry e (c+1)=0","carry a (A-c)=1","carry a (c+1)=1"];
 ck("all12 actual predecessor fields mapped in order",same(fields.slice(0,12),fieldPrefix),fieldPrefix);
 ck("joint old branches retain their distinct U low",incoming.includes("(u c=9 ∧ e c=1 ∧ a c=11 ∧ carry u (c+1)=0)")&&incoming.includes("(u c=14 ∧ e c=6 ∧ a c=16 ∧ carry u (c+1)=1)"));
 const branchPremises=[
 ["physical_one_eleven_following",one.binders,"e m=1","a m=11","carry u (m+1)=0"],
 ["physical_six_sixteen_following",six.binders,"e m=6","a m=16","carry u (m+1)=1"]];
 for(const[n,h,ev,av,ul]of branchPremises){
  ck("branch-specific physical interface "+n,h.includes(ev)&&h.includes(av)&&h.includes(ul)&&h.includes("(hRoom : m+1<A)"));
  for(const cut of ["carry e (E-m)=0","carry e (m+1)=0","carry a (A-m)=1","carry a (m+1)=1","carry u (L-(m+1))=1","carry (nextColumns u L) (m+1)=0","carry (nextColumns u L) (L-(m+1))=1","carry (nextColumns (nextColumns u L) L) (m+1)=1","carry (nextColumns (nextColumns u L) L) (L-(m+1))=1"])
    ck("actual cut argument "+n+":"+cut,h.includes(cut));
 }
 ck("offset relation c equals p+3",body.includes("let r := p+1\n  let b := r+1\n  let c := b+1"));
 ck("symbolic strict room slack",2*3+2-(3+4)===1,{certificate:"A>=2*p+2 from p<A/2; A-(p+4)>=p-2>=1 when p>=3."});
 ck("all E6 descendants retained",added.includes("u d=14 ∧ T d=9 ∧ e d=8")&&added.includes("u d=16 ∧ T d=14 ∧ e d=9")&&added.includes("carry e (E-(d+1))=1 ∧ carry e (d+1)=0"));
 ck("no stronger global claim",pkt.global_P196_claim===false&&pkt.native_executions===0);
 ck("no witness reselection or replacement history",!/\b(?:Classical\.choose|choose|obtain\s+⟨[a-zA-Z]+\s*,\s*h[a-zA-Z]+⟩\s*:=.*exists)\b/.test(body));
 const clean=source.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
 ck("lexical no-bypass guard",!/\b(?:sorry|admit|axiom|unsafe|native_decide|elab|macro|syntax|opaque|implemented_by|by_contra)\b/.test(clean));
 ck("unchanged options",same(source.match(/^set_option .+$/gm),["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"]));
 ck("limited explicit arithmetic only",body.split("omega").length===3&&!/\b(?:induction|decide)\b/.test(body));
 const findings=[
 {id:"M1",finding:"The entire immediate4e19 conclusion remains the first conjunct, byte-for-byte, and the expanded imported parent type and all original public binders remain exact."},
 {id:"M2",finding:"The added conclusion is guarded only by the existing SAME Q_j4/Q_m5/Q_k5/U_r9/E_b17 conditions. None is promoted to a public premise."},
 {id:"M3",finding:"The original fixed indices j=i+2,m=j+1,k=m+1,p=k+1,r=p+1,b=r+1,c=b+1 are preserved. The new physical successor isd=c+1; no row or witness is reselected."},
 {id:"M4",finding:"Independent conjunction parsing confirms hParent.1.1.1.1.2 is precisely the guarded k+1<A/2 center result, hencep<A/2. The separate hParent.2 is the complete previous E17 incoming profile."},
 {id:"M5",finding:"The offset definitions implyp>=3 andc=p+3. Sincep<floor(A/2), A>=2p+2, and thereforeA-(c+1)>=p-2>=1. The next roomc+1<A follows internally without a new age or width assumption."},
 {id:"M6",finding:"The12 common incoming fields are mapped in order: T_c9,R_c9,Q_c0; U/T/R inner cuts atc+1 all1; T-low_next0,R-low_next1; E-back_c0,E-low_next0; A-back_c1,A-low_next1."},
 {id:"M7",finding:"The old alternatives retain their correlations: U_c9/E_c1/A_c11 givesU-low_next0; U_c14/E_c6/A_c16 givesU-low_next1. The proof splits only this supplied disjunction."},
 {id:"M8",finding:"Each branch calls its matching public physical endpoint exactly once with all32 actual arguments. Both share the same supplied a/e/u, widths, growth agreements and three nongrowth clocks; the sole branch-dependent low carry is passed from that same branch."},
 {id:"M9",finding:"The U9/E1/A11 branch retains its previous three values and the complete next all9/Q0, inner111/nextlow001, E8/back0/low0 andA6+9*Aback profile."},
 {id:"M10",finding:"The U14/E6/A16 branch retains both complete descendants: U14/T9/E8/A1+9*Aback andU16/T14/E9/A2+9*Aback. The E9 inner1/nextlow0 mismatch is preserved, as are their distinct U-inner and T-low cuts."},
 {id:"M11",finding:"Full generic conclusions are substituted capture-free fromm tok=c+1=d, and both source and expanded audit results match those exact substitutions. No field of either generic conclusion is omitted."},
 {id:"M12",finding:"The full1 audit is independently reconstructed from the whole expanded parent and both complete physical conclusions. Both batched and canonical renderers reproduce exactly18,001 bytes."},
 {id:"M13",finding:"Dependency authority remains separated: the immediate-parent78+16 report, original generic272+26 report, and separate generic typed-alias130+7 repair report bind their own exact bytes. This attachment does not relabel those reviews or duplicate their scalar proofs."},
 {id:"M14",finding:"No native/checker execution, provider-original acquisition, old proof execution, ref mutation, recurrence, orbit occurrence or all-branch exclusion is claimed. The source/API composition remains canonical-native pending."}
 ];
 return {schema:"serotine91-independent-seventeen-nine-following-actual-source-review-v1",status:"PASS_SOURCE_API_MATH_NATIVE_PENDING",reviewer:"support_witness_lean",
  packet:P(input.targetRaw),module:mod,endpoints:[endpoint],source:{path:sn,...P(source)},current_source:{path:sn,...P(source)},audit:{path:"ImportedAudit.lean.txt",...P(audit)},
  full_public_type:d.head,full_imported_example:M.type_examples[0],
  prior_reviews:{parent:P(input.parentReviewRaw),physical_original:P(input.physicalReviewRaw),physical_delta:P(input.physicalDeltaReviewRaw)},
  dependencies:[{packet:P(input.parentRaw),source:P(parentSource)},{packet:P(input.physicalRaw),source:P(generic)}],
  checks,check_count:checks.length,mathematical_findings:findings,mathematical_finding_count:findings.length,requested_source_corrections:[],
  execution:{functions_js:true,host_calls:0,new_native_runs:0,old_native_runs:0,provider_original_calls:0,ref_mutations:0,assignment_searches:0},
  limitation:"Static source/API review; no native elaboration, checker replay, runtime-performance or canonical-acceptance claim."};
}
