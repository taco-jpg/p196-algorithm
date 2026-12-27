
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


const FINDINGS=[
  "The generic endpoint has exactly11 public arguments and uses actual carries of the supplied admissible G and F rows.",
  "The actual endpoint preserves all16 stronger-parent arguments. A(v)=11 remains a conclusion-side guard.",
  "Foundation folded_carry_transition and next_column_no_overflow are applied at the SAME physical index v-1.",
  "The assumptions0<v and v<L justify v-1+1=v and L-1-(v-1)=L-v; the outer reflected index is L-(v-1).",
  "The F carry at v is bounded from F admissibility and is never identified with a G carry.",
  "For x<=8 both quotient carries are0; for10<=x<=18 both are1. At x=9 outputs18,9,0 exclude4 and13.",
  "Equal quotient carries give output4: low=inner and x+inner=2+10*next.",
  "Equal quotient carries give output13: low+inner=1 and x=6+10*next.",
  "Executable arithmetic checks use eight algebraically specified4/13 cases and four x=9 bit pairs. No classifier search is performed.",
  "All six inherited G profiles and every one of their eight carries retain their literal order in parent, source and full audit.",
  "The added implication is inside the existing existential G witness. The proof returns the same g,G and makes no new canonical choice.",
  "The complete F frame, old previous-F carry, all old spatial bounds and conditional lower bound remain in the conclusion.",
  "F admissibility is transported only along the retained width equality G=F. G admissibility, nongrowth and the exact G-to-F map come from the same witness.",
  "The actual caller derives0<v and v<G internally from its retained6<=v and v+2<G; no room or carry premise is added.",
  "The complete11-argument application consumes the retained F(v-1) balance under A(v)=11.",
  "The final backCarry conversion unfolds its existing definition and does not change a spatial coordinate or carry.",
  "Both complete literal audits reproduce their public types and exact applications, with one axiom query each.",
  "The actual source and audit both explicitly open DecimalZeroGap for backCarry.",
  "The original generic source had two trailing decide tactics after reflexive numeric rewrites. R1 deletes exactly16 bytes at those two sites, with types/audits/actual proof unchanged.",
  "The parent's independent116+19 source review and the earlier G370+22 review remain separate. No native acceptance of the parent or classifier is inferred.",
  "All12 eta/profile joins preserve their inherited current carry bits and satisfy the new local preceding equations. These are local compatibility checks.",
  "No marked-frame transport to an older width-minus-one ancestor, selected-Q certificate, descent theorem or contradiction is proved."
];

function pin(s){const b=utf8(s);return {bytes:b.length,sha256:sha256(b),git_blob:gitBlob(b)};}
function eq(a,b){return JSON.stringify(a)===JSON.stringify(b);}
function decl(s,n){
 const m=new RegExp("^(?:private\\s+)?theorem\\s+"+n+"\\b","m").exec(s);
 if(!m)throw Error("Missing "+n);
 const at=s.indexOf(":= by",m.index),rest=s.slice(at+5);
 if(at<0)throw Error("Missing proof "+n);
 const e=/\n(?:(?:private\s+)?theorem\s|end\s)/.exec(rest);
 return {header:s.slice(m.index,at).trimEnd(),proof:rest.slice(0,e?e.index:rest.length).trim()};
}
function type(h,n){
 const start=h.startsWith("example")?7:h.indexOf(n)+n.length;let i=start;const args=[],groups=[];
 while(i<h.length){
  while(i<h.length&&/\s/.test(h[i]))i++;
  if(h[i]===":")return {arguments:args,groups,domain:h.slice(start,i),conclusion:h.slice(i+1).trim()};
  if(!"({[".includes(h[i]))throw Error("Bad binder "+i);
  const b=i,stack=[],close={")":"(","}":"{","]":"["};
  do{const c=h[i++];if("({[".includes(c))stack.push(c);else if(")}]".includes(c)&&stack.pop()!==close[c])throw Error("Imbalance");}while(stack.length&&i<h.length);
  const g=h.slice(b,i),c=g.indexOf(":");if(c<0)throw Error("Untyped binder");groups.push(g);args.push(...g.slice(1,c).trim().split(/\s+/));
 }throw Error("No result");
}
function auditType(s){const m=/^example\b/m.exec(s),i=m&&s.indexOf(":= by",m.index);if(!m||i<0)throw Error("No audit");return s.slice(m.index,i).trimEnd();}
function imports(s){return [...s.matchAll(/^import ([^\n]+)$/gm)].map(m=>m[1]);}
function rows(s){return [...s.matchAll(/=\s*\[([0-9,]+)\]/g)].map(m=>m[1].split(",").map(Number)).filter(a=>a.length===3||a.length===4);}
function clean(s){return s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");}
function reviewPreviousG(I){
 const checks=[],ck=(name,ok,evidence=null)=>checks.push({name,passed:!!ok,evidence});
 const C=JSON.parse(I.current_packet_text),ot=C.files["history/OriginalSourcePacket.json"].content,P=JSON.parse(ot);
 const of=n=>P.files[n].content,cf=n=>C.files[n].content;
 const paths={generic:"generic/NongrowingConditionalPreviousColumn.lean.txt",ga:"generic/ImportedAudit.lean.txt",gm:"generic/ENDPOINTS.json",actual:"actual/ElevenSixFourteenActualNongrowingConditionalPrevious.lean.txt",aa:"actual/ImportedAudit.lean.txt",am:"actual/ENDPOINTS.json"};
 const names={generic:"nongrowing_previous_column_of_four_nine_balance",actual:"actual196_eleven_six_nongrowing_conditional_previous",parent:"actual196_eleven_six_nongrowing_seven_nine_ten_room"};
 const mods={generic:"P196.Direct196Nongrowth.NongrowingConditionalPreviousColumn",actual:"P196.Direct196Nongrowth.ElevenSixFourteenActualNongrowingConditionalPrevious"};
 const s=cf(paths.generic),a=cf(paths.actual),ga=cf(paths.ga),aa=cf(paths.aa),parent=of("context/StrongerParent.lean.txt");
 const gd=decl(s,names.generic),ad=decl(a,names.actual),pd=decl(parent,names.parent),gt=type(gd.header,names.generic),at=type(ad.header,names.actual),pt=type(pd.header,names.parent);
 ck("input/schema",I.schema==="p196-conditional-previous-g-review-input-v1");
 ck("current/packet",eq(pin(I.current_packet_text),{bytes:975378,sha256:"b03ebb1c19c3ac20ae0fad191f081d0611a5997763cfb853be643b1b85105c33",git_blob:"a658adce87ab3b74571c82a967f4f4661589ad15"}));
 ck("original/packet",eq(pin(ot),{bytes:849898,sha256:"0f7f00fc9e48c4fcba9df6d3405809dc00c200fc67716c3ca1564fe527c4703e",git_blob:"7e19b709c0222e3640fcd01dbd7c58d4acd3db85"}));
 ck("original/transfer",pin(I.original_transfer_text).git_blob==="77ab7eea024283f154f035d20f27784d6ebbe759");
 ck("current/transfer",pin(I.current_transfer_text).git_blob==="8925402173bdf9400fe200bffada59c756ac562b");
 ck("file-counts",Object.keys(C.files).length===9&&Object.keys(P.files).length===26);
 for(const [label,packet] of [["original",P],["current",C]])for(const [name,f]of Object.entries(packet.files)){
  const p=pin(f.content);for(const k of ["bytes","sha256","git_blob"])ck(label+"/"+name+"/"+k,p[k]===f[k]);
 }
 const args={generic:["g","f","L","v","hg","hf","hv0","hv","hNG","hNext","hPrevious"],actual:["t","d","L","hd","hL","hp","f","a","F","A","hf","ha","v","hRoom","hSeventeen","hZero"]};
 for(const label of ["generic","actual"]){
  const src=label==="generic"?s:a,au=label==="generic"?ga:aa,d=label==="generic"?gd:ad,t=label==="generic"?gt:at,m=JSON.parse(cf(label==="generic"?paths.gm:paths.am));
  ck(label+"/one-public",[...src.matchAll(/^theorem \S+/gm)].length===1);
  ck(label+"/one-audit",[...au.matchAll(/^example\b/gm)].length===1);
  ck(label+"/args",eq(t.arguments,args[label]),t.arguments);
  ck(label+"/meta-args",eq(m.public_arguments,args[label])&&m.public_argument_count===args[label].length);
  ck(label+"/complete-header",m.complete_public_header===d.header);
  ck(label+"/complete-audit",auditType(au)===d.header.replace("theorem "+names[label],"example"));
  ck(label+"/meta-audit",m.literal_audit_type===auditType(au));
  ck(label+"/fqname",m.fully_qualified_name===mods[label]+"."+names[label]);
  ck(label+"/source-pin",eq(m.source,pin(src)));ck(label+"/audit-pin",eq(m.audit,pin(au)));
  ck(label+"/audit-call",au.includes("exact "+mods[label]+"."+names[label]+" "+args[label].join(" ")));
  ck(label+"/axiom-query",eq([...au.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]),[mods[label]+"."+names[label]]));
  ck(label+"/namespace",src.includes("namespace "+mods[label])&&src.trimEnd().endsWith("end "+mods[label]));
  for(const [key,val]of [["autoImplicit","false"],["Elab.async","false"],["maxRecDepth","100000"],["maxHeartbeats","4000000"]]){
   for(const [kind,body]of [["source",src],["audit",au]])ck(label+"/"+kind+"/option/"+key,[...body.matchAll(new RegExp("^set_option "+key.replace(".","\\.")+" (\\S+)$","gm"))].map(m=>m[1]).join(",")===val);
  }
  const text=clean(src+"\n"+au);
  ck(label+"/no-holes",!/\b(?:sorry|admit|sorryAx|native_decide)\b/.test(text));
  ck(label+"/no-custom-axioms",!/^axiom\b/m.test(text));
  ck(label+"/no-native-code",!/#eval|\bunsafe\b|run_tac|@\[\s*extern/.test(text));
  ck(label+"/no-linter-disable",!/set_option (?:linter\.|warningAsError).*false/.test(text));
  ck(label+"/audit-import",eq(imports(au),[mods[label]]));
  ck(label+"/meta-imports",eq(imports(src),m.imports));
 }
 ck("generic/Foundation-only",eq(imports(s),["P196.Foundations.LychrelDigitSums"]));
 ck("actual/imports",eq(imports(a),["P196.Direct196Nongrowth.ElevenSixFourteenActualNongrowingSevenNineTenRoom",mods.generic]));
 ck("actual/backCarry-scope",/^open DecimalZeroGap$/m.test(a)&&/^open DecimalZeroGap$/m.test(aa));
 ck("actual/domain-retained",at.domain===pt.domain);
 ck("actual/no-A11-domain",!at.domain.includes("columnSum a A v=11"));

 const inv=JSON.parse(of("PARENT_HEADER_INVERSE.json"));
 ck("parent/old-header",inv.old_header===pd.header);
 ck("parent/new-header",inv.current_header===ad.header);
 ck("parent/old-witness-once",pd.header.split(inv.old_body).length===2);
 ck("parent/new-witness-once",ad.header.split(inv.new_body).length===2);
 ck("parent/full-inverse",ad.header.replace(names.actual,names.parent).replace(inv.new_body,inv.old_body)===pd.header);
 ck("parent/same-existentials",eq([...ad.header.matchAll(/∃[^\n]+/g)].map(m=>m[0]),[...pd.header.matchAll(/∃[^\n]+/g)].map(m=>m[0])));
 const expectedProof=[
 ["full-parent-call","."+names.parent+"\n      "+args.actual.join(" ")],
 ["outer-fields","rcases hParent with ⟨hGParent,hSix,hFar,hConditionalRoom⟩"],
 ["same-witness","rcases hGParent with ⟨hFrame,g,G,hWitness⟩"],
 ["same-return","refine ⟨⟨hFrame,g,G,hWitness,?_⟩,hSix,hFar,hConditionalRoom⟩"],
 ["conditional","intro hEleven"],
 ["frame-copy","have hFrameCopy := hFrame"],
 ["witness-copy","have hWitnessCopy := hWitness"],
 ["frame-projection","rcases hFrameCopy with ⟨_hSeven,_hNine,_hTen,_hLow1,_hLow2,_hLow3,\n    _hBack0,_hBack1,_hBack2,_hFRoom,_hV5,_hFarOld,hIfEleven⟩"],
 ["witness-projection","rcases hWitnessCopy with ⟨_hCanonical,_hWidth,hGF,_hOuter,hNG,\n    _hTop,hgAdm,hNext,hGRoom,_hRows⟩"],
 ["same-previous-F","obtain ⟨_hOldSix,hPrevious,_hMatchedPrevious⟩ := hIfEleven hEleven"],
 ["F-admissible","NormalizationBridge.canonical_admissible (orbit 196 (t-3)) f F hf"],
 ["F-width-transport","have hfAtG : Admissible G (columnSum f F) := by\n    rw [hGF]\n    exact hfAdm"],
 ["generic-call",names.generic+"\n      (columnSum g G) (columnSum f F) G v hgAdm hfAtG\n      (by omega) (by omega) hNG hNext hPrevious"],
 ["final-definition","simpa only [backCarry] using hPreviousG"]
 ];
 expectedProof.forEach(([name,span])=>ck("actual/proof/"+name,ad.proof.includes(span)));
 ck("actual/no-fresh-canonical",!/\bcanonical_exists\b|\bClassical\.choose\b/.test(ad.proof));
 ck("actual/no-row-discard",!/\brcases\s+_?hRows\b|\bobtain.*_?hRows/.test(ad.proof));
 ck("actual/no-eta-witness",!/\b(?:let|have)\s+eta\b|∃.*eta/.test(a));
 ck("actual/room-tail",ad.header.endsWith(") ∧ 6≤v ∧ v+8<F ∧\n    (columnSum a A v=11 → 7≤v)"));
 const profiles=[
  {q:[3,9,15],low:[0,0,0,1],back:[0,1,1,0]},
  {q:[3,14,14],low:[0,0,1,1],back:[0,1,1,1]},
  {q:[13,14,4],low:[0,1,1,0],back:[1,1,0,1]},
  {q:[3,4,15],low:[1,0,0,1],back:[0,0,1,0]},
  {q:[13,4,5],low:[1,1,0,0],back:[1,0,0,0]},
  {q:[13,9,4],low:[1,1,1,0],back:[1,0,0,1]}
 ];
 const expectedRows=profiles.flatMap(p=>[p.q,p.low,p.back]);
 ck("profiles/all-source-lists",eq(rows(ad.header),expectedRows));
 ck("profiles/all-parent-lists",eq(rows(pd.header),expectedRows));
 ck("profiles/all-audit-lists",eq(rows(auditType(aa)),expectedRows));
 profiles.forEach((p,i)=>{
  ck("profile/"+i+"/eight-bits",p.low.length===4&&p.back.length===4&&p.low.concat(p.back).every(x=>x===0||x===1));
  for(let j=0;j<3;j++){
   const x=p.q[j],l=p.low[j],r=p.back[j+1],out=[7,9,10][j];
   ck("profile/"+i+"/"+j+"/forward",p.low[j+1]===Math.floor((x+l)/10));
   ck("profile/"+i+"/"+j+"/back",p.back[j]===Math.floor((x+r)/10));
   ck("profile/"+i+"/"+j+"/balance",out+10*(p.low[j+1]+p.back[j])===2*x+l+r);
  }
 });
 const F=of("context/held_00_8a865176625283648a8a20dd2411ed77670eb0a2.lean.txt");
 ck("Foundation/pin",eq(pin(F),{bytes:218799,sha256:"ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57",git_blob:"8a865176625283648a8a20dd2411ed77670eb0a2"}));
 const API={
 carry_bounded:"theorem carry_bounded (q : Nat → Nat) (L : Nat)\n    (hq : ∀ i, i < L → q i ≤ 18) :\n    ∀ i, i ≤ L → carry q i ≤ 1",
 folded_carry_transition:"theorem folded_carry_transition (q : Nat → Nat) (L i : Nat)\n    (hi : i < L) (hs : ∀ j, j < L → q j = q (L - 1 - j)) :\n    carry q (i + 1) = (q i + carry q i) / 10 ∧\n    carry q (L - i) = (q i + carry q (L - 1 - i)) / 10",
 next_column_no_overflow:"theorem next_column_no_overflow (q : Nat → Nat) (L i : Nat)\n    (hi : i < L) (hs : ∀ j, j < L → q j = q (L - 1 - j))\n    (hc : carry q L = 0) :\n    nextColumns q L i + 10 * (carry q (i + 1) + carry q (L - i)) =\n      2 * q i + carry q i + carry q (L - 1 - i)",
 canonical_admissible:"theorem canonical_admissible (n : Nat) (d : Nat → Nat) (L : Nat)\n    (hc : Canonical n d L) : Admissible L (columnSum d L)"
 };
 Object.entries(API).forEach(([n,h])=>ck("Foundation/API/"+n,decl(F,n).header===h));
 ck("Foundation/Admissible",F.includes("0 < L ∧ 0 < q 0 ∧ (∀ i, i < L → q i ≤ 18) ∧\n  (∀ i, i < L → q i = q (L - 1 - i))"));
 ck("Foundation/backCarry",/def backCarry[^=]*:=\s*carry q \(L\s*-\s*i\)/.test(F));

 const helper=decl(s,"four_thirteen_column");
 const helperSpans=[
 ["small-interval","by_cases hSmall : x ≤ 8"],
 ["nine-boundary","by_cases hNine : x = 9"],
 ["large-interval","have hLarge : 10 ≤ x"],
 ["small-low","have hLowZero : (x + low) / 10 = 0 := Nat.div_eq_of_lt (by omega)"],
 ["small-back","have hBackZero : (x + inner) / 10 = 0 := Nat.div_eq_of_lt (by omega)"],
 ["nine-low","have hLowAt : lowNext = low := by omega"],
 ["nine-back","have hBackAt : back = inner := by omega"],
 ["nine-exclusion","rcases hOutput with hFour | hThirteen <;> omega"],
 ["large-low","have hLowOne : (x + low) / 10 = 1 := by omega"],
 ["large-back","have hBackOne : (x + inner) / 10 = 1 := by omega"],
 ["four-parity","have hSame : low = inner := by omega"]
 ];
 helperSpans.forEach(([n,span])=>ck("helper/"+n,helper.proof.includes(span)));
 ck("helper/private",s.includes("private theorem four_thirteen_column"));
 ck("helper/equal-carries",helper.header.includes("lowNext = back ∧"));
 ck("helper/four-conclusion",helper.header.includes("low = inner ∧ x + inner = 2 + 10 * lowNext"));
 ck("helper/thirteen-conclusion",helper.header.includes("low + inner = 1 ∧ x = 6 + 10 * lowNext"));
 const genericSpans=[
 ["eta-bound","have hEta : carry f v ≤ 1 := hfCarry v (by omega)"],
 ["previous-room","have hPrevRoom : v - 1 < L := by omega"],
 ["forward-index","have hPrevIndex : v - 1 + 1 = v := by omega"],
 ["inner-index","have hReflectedIndex : L - 1 - (v - 1) = L - v := by omega"],
 ["low-bound","have hLowBound : carry g (v - 1) ≤ 1 := hgCarry (v - 1) (by omega)"],
 ["inner-bound","have hInnerBound : carry g (L - v) ≤ 1 := hgCarry (L - v) (by omega)"],
 ["transition","folded_carry_transition g L (v - 1) hPrevRoom hg.2.2.2.1"],
 ["balance","next_column_no_overflow g L (v - 1)\n    hPrevRoom hg.2.2.2.1 hNG"],
 ["indices","rw [hPrevIndex, hReflectedIndex] at hDiv hBalance"],
 ["output","rw [hNext (v - 1) hPrevRoom, hPrevious] at hBalance"],
 ["scalar-values","(g (v - 1)) (carry g (v - 1)) (carry g (L - v))\n    (carry g v) (carry g (L - (v - 1))) (4 + 9 * carry f v)"],
 ["scalar-premises","(hg.2.2.1 (v - 1) hPrevRoom) hLowBound hInnerBound\n    hDiv.1 hDiv.2 hBalance hOutput"],
 ["back-orientation","refine ⟨hPoint.1.symm, ?_, ?_⟩"],
 ["four-projections","exact ⟨hFour.2, hFour.1⟩"],
 ["thirteen-projections","exact ⟨hThirteen.2, hThirteen.1⟩"]
 ];
 genericSpans.forEach(([n,span])=>ck("generic/proof/"+n,gd.proof.includes(span)));
 const old=of(paths.generic),oldSites=["(by rw [hEtaZero]; decide)","(by rw [hEtaOne]; decide)"],newSites=["(by rw [hEtaZero])","(by rw [hEtaOne])"];
 let repaired=old;
 oldSites.forEach((site,i)=>{ck("repair/original/"+i,old.split(site).length===2);repaired=repaired.replace(site,newSites[i]);ck("repair/current/"+i,s.split(newSites[i]).length===2&&!s.includes(site));});
 ck("repair/exact-two-edits",s===repaired);
 ck("repair/16-bytes",pin(old).bytes-pin(s).bytes===16);
 ck("repair/whole-public-type",gd.header===decl(old,names.generic).header);
 ck("repair/private-helper",eq(helper,decl(old,"four_thirteen_column")));
 ck("repair/generic-audit",ga===of(paths.ga));
 ck("repair/actual-source",a===of(paths.actual));
 ck("repair/actual-audit",aa===of(paths.aa));
 const om=JSON.parse(of(paths.gm)),nm=JSON.parse(cf(paths.gm));om.source=pin(s);
 ck("repair/generic-metadata",eq(om,nm));
 ck("repair/actual-metadata",cf(paths.am)===of(paths.am));
 const delta=JSON.parse(cf("SOURCE_REPAIR.json"));
 ck("repair/record-16",delta.removed_bytes===16);
 ck("repair/record-classification",delta.classification==="PRE_NATIVE_STATIC_REPAIR_NO_NATIVE_FAILURE_CLAIM");
 ck("repair/record-old-pin",eq(delta.original_source,pin(old)));
 ck("repair/record-new-pin",eq(delta.current_source,pin(s)));
 ck("repair/reflexive-goals",4+9*0===4&&4+9*1===13);
 const algebra=[];
 for(const output of [4,13])for(const next of [0,1])for(const inner of [0,1]){
  const low=output===4?inner:1-inner,x=output===4?2+10*next-inner:6+10*next;
  algebra.push({output,x,low,inner,lowNext:next,back:next});const tag="analytic/"+output+"/"+next+"/"+inner;
  ck(tag+"/range",x>=0&&x<=18&&low>=0&&low<=1);
  ck(tag+"/forward",Math.floor((x+low)/10)===next);
  ck(tag+"/back",Math.floor((x+inner)/10)===next);
  ck(tag+"/balance",output+20*next===2*x+low+inner);
  ck(tag+"/emission",(x+low)%10+(x+inner)%10===output);
  ck(tag+"/conclusion",output===4?(low===inner&&x+inner===2+10*next):(low+inner===1&&x===6+10*next));
 }
 const nine=[];
 for(const low of [0,1])for(const inner of [0,1]){
  const out=(9+low)%10+(9+inner)%10;nine.push({low,inner,output:out});
  ck("nine/"+low+"/"+inner+"/quotients",Math.floor((9+low)/10)===low&&Math.floor((9+inner)/10)===inner);
  ck("nine/"+low+"/"+inner+"/exclusion",out!==4&&out!==13);
 }
 const joins=[];
 profiles.forEach((p,i)=>[0,1].forEach(eta=>{
  const next=p.low[0],inner=p.back[0],low=eta===0?inner:1-inner,x=eta===0?2+10*next-inner:6+10*next,out=4+9*eta;
  joins.push({profile:i+1,eta,G_previous:x,G_low_previous:low,G_low_v:next,G_back_previous:next,G_back_v:inner,F_previous:out});
  const tag="same-profile/"+i+"/eta"+eta;
  ck(tag+"/same-bits",next===p.low[0]&&inner===p.back[0]);
  ck(tag+"/forward",Math.floor((x+low)/10)===next);
  ck(tag+"/back",Math.floor((x+inner)/10)===next);
  ck(tag+"/balance",out+20*next===2*x+low+inner);
 }));

 const pr=JSON.parse(of("context/StrongerParentReview.json")),gr=JSON.parse(of("context/GParentSourceReview.json"));
 ck("parent/review-pin",pin(of("context/StrongerParentReview.json")).git_blob==="4731127c4345bee7b20583d7080e6753ac49b98b");
 ck("parent/review-result",pr.passed===116&&pr.failed===0&&pr.findings_count===19);
 ck("parent/review-source",eq(pr.source,pin(parent)));
 ck("parent/review-audit",eq(pr.audit,pin(of("context/StrongerParentAudit.lean.txt"))));
 ck("parent/review-packet",pr.source_packet.git_blob==="eb64414b841ef9f05dc8720599c9f019290a3e7d");
 ck("parent/source-only",pr.status==="PASS_SOURCE_API_MATHEMATICS_NATIVE_PENDING");
 ck("G/review-pin",pin(of("context/GParentSourceReview.json")).git_blob==="09f3f2411a5d4907ddacc1ed37b768425956bd79");
 ck("G/review-result",gr.passed===370&&gr.failed===0&&gr.findings_count===22);
 for(const [name,body]of [["generic",s],["actual",a],["generic-audit",ga],["actual-audit",aa]])ck("custody/"+name,I.source_readbacks.some(r=>r.git_blob===pin(body).git_blob&&r.full_readback));
 ck("scope/source-only",I.status==="SOURCE_ONLY_REVIEW");
 ck("scope/no-native-or-search",I.execution.Lean_native===0&&I.execution.provider_originals===0&&I.execution.refs===0&&I.execution.model_search===0);
 const passed=checks.filter(c=>c.passed).length,failed=checks.length-passed;
 return {
  schema:"p196-conditional-previous-g-independent-source-review-v1",
  status:failed?"BLOCKED_SOURCE_REVIEW":"PASS_SOURCE_API_MATHEMATICS_NATIVE_PENDING",
  reviewer:"/root/direct196_frontier",source_author:"/root/verification_route",
  passed,failed,findings_count:FINDINGS.length,findings:FINDINGS,
  current_packet:pin(I.current_packet_text),original_packet:pin(ot),
  sources:{generic:pin(s),actual:pin(a)},audits:{generic:pin(ga),actual:pin(aa)},
  full_endpoint_count:2,argument_counts:[11,16],
  full_public_types:{generic:gd.header,actual:ad.header},
  full_audit_types:{generic:auditType(ga),actual:auditType(aa)},
  complete_public_proofs:{generic:gd.proof,actual:ad.proof},
  parent_inverse:{old_header:pd.header,old_witness:inv.old_body,new_witness:inv.new_body,domain_identical:at.domain===pt.domain},
  Foundation_APIs:API,helper,
  analytic_cases:{four_thirteen:algebra,nine_boundary:nine},
  retained_profiles:profiles,conditional_profile_joins:joins,
  original_static_blocker:{source:pin(old),sites:oldSites,replacements:newSites,classification:"Static proof-script issue only; no current target native failure is claimed."},
  parent_review:{git_blob:"4731127c4345bee7b20583d7080e6753ac49b98b",passed:116,findings:19},
  checks,
  reviewer_history:I.reviewer_history,
  qualification:"Full source/API/mathematical review. No Lean/compiler/checker execution, provider-original acquisition, model search, ref mutation, actual196 occurrence or recurrence theorem is claimed.",
  execution:I.execution
 };
}
if(typeof module!=="undefined"&&module.exports){
 module.exports={reviewPreviousG};
 if(typeof require!=="undefined"&&require.main===module){
  const fs=require("fs");
  if(process.argv.length!==4)throw Error("Usage: node review_previous_g.cjs INPUTS.json REVIEW.json");
  const r=reviewPreviousG(JSON.parse(fs.readFileSync(process.argv[2],"utf8")));
  fs.writeFileSync(process.argv[3],JSON.stringify(r,null,2)+"\n");
  if(r.failed)process.exitCode=1;
 }
}
