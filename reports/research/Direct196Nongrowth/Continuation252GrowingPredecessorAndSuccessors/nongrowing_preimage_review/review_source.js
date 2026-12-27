const H=(()=>{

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

function textPin(s){const a=utf8(s);return {bytes:a.length,sha256:sha256(a),git_blob:gitBlob(a)};}

return {textPin,b64decode,sha256,gitBlob,utf8,sha1};})();
const U=(()=>{
function p196TwelveTools(H) {
  const json = x => JSON.stringify(x, null, 2) + "\n";
  const esc = x => x.replace(/[.*+?^${}()|[\]\\]/g, "\\$&");
  const count = (s,x) => s.split(x).length-1;
  function one(s,oldText,newText,label) {
    if (count(s,oldText)!==1) throw Error(label+": expected one occurrence");
    return s.replace(oldText,newText);
  }
  function balanced(s) {
    const stack=[], close={")":"(","]":"[","}":"{"};
    for (let i=0;i<s.length;i++) {
      const c=s[i];
      if ("([{".includes(c)) stack.push(c);
      else if (")]}".includes(c)) {
        if(stack.pop()!==close[c]) throw Error("unbalanced delimiters at "+i);
      }
    }
    if(stack.length) throw Error("unclosed delimiters");
    return true;
  }
  function signature(s, name, kind="theorem") {
    const re = kind==="example" ? /^example\b/gm : new RegExp("^(?:private )?"+kind+" "+esc(name)+"\\b","gm");
    const m=re.exec(s); if(!m) throw Error("declaration absent "+name);
    const start=m.index, after=start+m[0].length;
    const stack=[], close={")":"(","]":"[","}":"{"};
    let colon=-1, end=-1;
    for(let i=after;i<s.length;i++) {
      const c=s[i];
      if(!stack.length && colon<0 && c===":" && s[i+1]!=="=") colon=i;
      if(!stack.length && s.slice(i,i+5)===":= by") { end=i; break; }
      if("([{".includes(c)) stack.push(c);
      else if(")]}".includes(c)) {
        if(stack.pop()!==close[c]) throw Error("header mismatch "+name+" at "+i);
      }
    }
    if(colon<0||end<0) throw Error("header boundary "+name);
    const binderText=s.slice(after,colon), names=[], groups=[];
    for(let i=0;i<binderText.length;) {
      if(/\s/.test(binderText[i])) {i++;continue;}
      if(!"([{".includes(binderText[i])) throw Error("unexpected binder token "+name);
      const b=i, st=[binderText[i++]];
      while(st.length && i<binderText.length) {
        const c=binderText[i++];
        if("([{".includes(c)) st.push(c);
        else if(")]}".includes(c) && st.pop()!==close[c]) throw Error("binder mismatch");
      }
      const g=binderText.slice(b,i), j=g.indexOf(":");
      if(j<0) throw Error("untyped binder "+g);
      const ns=g.slice(1,j).trim().split(/\s+/);
      names.push(...ns);groups.push(g);
    }
    return {start,after,colon,end,header:s.slice(start,end),binderText,groups,names,
      source_type:s.slice(after,end).trim(),returnType:s.slice(colon+1,end).trim()};
  }
  function decl(s,name) {
    const re=new RegExp("^(?:private )?(?:theorem|def) "+esc(name)+"\\b","gm");
    const m=re.exec(s);if(!m) throw Error("missing helper "+name);
    const n=/^(?:(?:private )?(?:theorem|def)\b|#print\b|end\b)/gm;
    n.lastIndex=m.index+m[0].length;
    const next=n.exec(s),end=next?next.index:s.length;
    return s.slice(m.index,end).trimEnd()+"\n";
  }
  function replaceNames(s,map) {
    return s.replace(/\b[A-Za-z_][A-Za-z0-9_']*\b/g,x=>Object.prototype.hasOwnProperty.call(map,x)?map[x]:x);
  }
  function exactPin(text,pin,label) {
    const a=H.textPin(text);
    for(const k of ["bytes","sha256","git_blob"]) if(pin[k]!==undefined&&a[k]!==pin[k]) throw Error(label+" "+k);
    return a;
  }
  return {json,esc,count,one,balanced,signature,decl,replaceNames,exactPin};
}

return p196TwelveTools;})()(H);
return function review(I) {
 const checks=[];
 function need(ok,name,evidence){if(!ok)throw Error(name);const x={name,passed:true};if(evidence!==undefined)x.evidence=evidence;checks.push(x);}
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const samePin=(s,p)=>{const x=H.textPin(s);return ["bytes","sha256","git_blob"].every(k=>x[k]===p[k]);};
 const ws=s=>s.replace(/\s+/g," ").trim();
 const P={bytes:283843,sha256:"9b5269d3df3b4f3d4951e6d829855862144fb470dc7fcfc02bed9dde4034edb3",git_blob:"98dc6167e3f1e757d6b9b36fa8b88550f330dfba"};
 const S={bytes:9118,sha256:"c104b4532156c97b38053638b43b05f6f34227df4f6c0e0a60e9fdf795a0669b",git_blob:"16e3f8085ab69721ce82af089fa87f31c7fc8fd4"};
 const A={bytes:2623,sha256:"ed8cf5dd7b4cba34384b091aa1732f8efc37cbe5a023c6f008f61213c3e27d3b",git_blob:"aa8f382eef7e652feaa048a7db787de5e392cc09"};
 const FP={bytes:218799,sha256:"ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57",git_blob:"8a865176625283648a8a20dd2411ed77670eb0a2"};
 const module="P196.Direct196Nongrowth.ElevenFiveFourNongrowingSevenNineTenPreimage";
 const name="nongrowing_seven_nine_ten_preimage",qname=module+"."+name;
 need(I.schema==="p196-independent-nongrowing-seven-nine-ten-review-inputs-v1","Exact independent whole-input schema");
 need(samePin(I.packet_raw,P),"Full frozen packet pin matches requested target",P);
 need(eq(I.packet_pin,P),"Recorded packet identity matches full raw bytes");
 need(I.collection.whole_local_remote_bytes_equal===true&&I.collection.remote_blob===P.git_blob,"Input collection retained whole local/remote exact equality");
 const p=JSON.parse(I.packet_raw),f=Object.fromEntries(Object.entries(p.files).map(([n,x])=>[n,x.content]));
 need(Object.keys(p.files).length===12,"All twelve complete packet members retained");
 for(const[n,x]of Object.entries(p.files))need(samePin(x.content,x),"Whole frozen member exact: "+n,H.textPin(x.content));
 const src=f[p.source_path],audit=f[p.audit_path],foundation=f["context/Foundation.lean.txt"],meta=JSON.parse(f["ENDPOINTS.json"]),api=JSON.parse(f["FOUNDATION_APIS.json"]);
 need(samePin(src,S)&&eq(p.source,S),"Complete reviewed source has exact current pin",S);
 need(samePin(audit,A)&&eq(p.audit,A),"Complete reviewed imported audit has exact current pin",A);
 need(samePin(foundation,FP)&&eq(api.source,FP),"Literal Foundation source is exact",FP);
 need(p.module===module&&meta.module===module,"Module and namespace target are exact");
 need(eq(meta.source,S)&&eq(meta.audit,A),"Complete endpoint metadata binds source and audit");
 need(p.full_endpoint_count===1&&meta.full_endpoint_count===1&&meta.endpoints.length===1,"Exactly one full public endpoint");
 need(eq(p.endpoint_argument_counts,[11]),"Public endpoint argument inventory is full1/11");
 need((src.match(/^import .+$/gm)||[]).join("\n")==="import P196.Foundations.LychrelDigitSums","Sole literal import is Foundation");
 need((src.match(/^theorem \w+/gm)||[]).length===1,"Exactly one new public theorem");
 need(eq((src.match(/^private theorem \w+/gm)||[]).map(x=>x.replace("private theorem ","")),["seven_column","nine_column","ten_column","families_to_rows"]),"Only four isolated private lemmas");
 need(eq((src.match(/^def \w+/gm)||[]).map(x=>x.replace("def ","")),["SevenNineTenFamilies","SevenNineTenRows"]),"Both complete result predicates are explicit");
 need(!/\b(sorry|admit|axiom|unsafe|partial|native_decide|implemented_by|extern)\b/.test(src),"No proof hole, added axiom or unsafe/native shortcut");
 for(const line of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"])
  need(src.includes(line)&&audit.includes(line),"Exact source and audit option: "+line);
 need(src.includes("open DecimalDigits FoldedDecimal")&&audit.includes("open DecimalDigits FoldedDecimal"),"Exact Foundation namespaces opened");
 const expectedHeader="theorem "+name+"\n"+
"    (g f : Nat → Nat) (G v : Nat)\n"+
"    (hg : Admissible G g)\n"+
"    (hNG : carry g G=0)\n"+
"    (hgf : ∀ j, j<G → nextColumns g G j=f j)\n"+
"    (hRoom : v+2<G)\n"+
"    (hSeven : f v=7) (hNine : f (v+1)=9) (hTen : f (v+2)=10) :\n"+
"    SevenNineTenFamilies g G v ∧ SevenNineTenRows g G v";
 const signature=U.signature(src,name),ep=meta.endpoints[0];
 need(signature.header.trimEnd()===expectedHeader,"Entire public statement equals the independently specified nongrowing domain");
 need(ep.complete_public_header===expectedHeader,"Metadata carries the same complete public statement");
 need(eq(signature.names,["g","f","G","v","hg","hNG","hgf","hRoom","hSeven","hNine","hTen"]),"Exact eleven public arguments and order");
 need(eq(ep.arguments,signature.names)&&ep.argument_count===11,"Full metadata argument names and count agree");
 need(ep.name===name&&ep.fully_qualified_name===qname,"Short and fully qualified endpoint names bind exactly");
 need(signature.groups.length===9,"Only the displayed typed binder groups");
 need(!signature.binderText.includes("0<v")&&!signature.binderText.includes("0 < v"),"No added positive-index premise");
 need(!signature.binderText.includes("v+3<G")&&!signature.binderText.includes("v + 3 < G"),"No stronger right-room premise");
 need(!signature.binderText.includes("Admissible G f")&&!signature.binderText.includes("carry f"),"No hidden f-admissibility or extra f-carry premise");
 need(!/\b(selected|orbit|Canonical|beta|alpha|inner|lowNext|back)\b/.test(signature.binderText),"No selected/orbit/free-carry witness or growing premise in public domain");
 need(signature.returnType==="SevenNineTenFamilies g G v ∧ SevenNineTenRows g G v","Both correlated families and full literal rows are returned");
 for(const n of ["Families.lean.inc","Rows.lean.inc","PrivateLemmas.lean.inc","PublicProof.lean.inc"])
  need(src.includes(f[n]),"Complete source contains exact supplied fragment: "+n);
 need(f["PublicProof.lean.inc"].trimEnd()===U.decl(src,name).trimEnd(),"Full public proof is retained without fragment truncation");
 need(foundation.includes("def Admissible (L : Nat) (q : Nat → Nat) : Prop :=\n  0 < L ∧ 0 < q 0 ∧ (∀ i, i < L → q i ≤ 18) ∧\n  (∀ i, i < L → q i = q (L - 1 - i)) ∧\n  (∀ i, i < L → i = L - 1 - i → q i % 2 = 0)"),"Actual admissibility fields supply coefficient bounds and reflection");
 need(foundation.includes("def carry (q : Nat → Nat) : Nat → Nat\n  | 0 => 0\n  | i + 1 => (q i + carry q i) / 10"),"Actual low carries are recursively defined, including zero endpoint");
 need(foundation.includes("def nextColumns (q : Nat → Nat) (L : Nat) (i : Nat) : Nat :=\n  if carry q L = 0 then columnSum (output q) L i\n  else columnSum (extended q L) (L + 1) i"),"Nongrowing versus growing nextColumns branches are distinct");
 const apiTable=[];
 for(const [n,arity,qualified] of [["carry_bounded",3,"DecimalDigits.carry_bounded"],["folded_carry_transition",5,"FoldedDecimal.folded_carry_transition"],["next_column_no_overflow",6,"FoldedDecimal.next_column_no_overflow"]]){
  const x=api.direct_apis[n],s=U.signature(foundation,n);
  need(samePin(x.content,x),"Exact public Foundation API content pin: "+n);
  need(foundation.includes(x.content),"Recorded Foundation API is literal in the imported source: "+n);
  need(s.header.trimEnd()===x.complete_public_header,"Complete public API header matches source: "+n);
  need(s.names.length===arity,"Exact public API explicit argument count: "+n,s.names);
  need(!s.header.startsWith("private"),"Called Foundation API is publicly visible: "+n);
  apiTable.push({name:qualified,argument_names:s.names,argument_count:arity,used_application_argument_count:n==="carry_bounded"?5:arity,returned_quantified_arguments:n==="carry_bounded"?["i","i ≤ L"]:[],complete_public_header:x.complete_public_header,body:H.textPin(x.content)});
 }
 const publicProof=f["PublicProof.lean.inc"];
 const exactIndexSpans=[
 "have hv12 : v+1+1=v+2 := by omega","have hv23 : v+2+1=v+3 := by omega",
 "have hI0 : G-1-v=G-(v+1) := by omega","have hI1 : G-1-(v+1)=G-(v+2) := by omega","have hI2 : G-1-(v+2)=G-(v+3) := by omega",
 "rw [hI0] at hC0","rw [hv12,hI1] at hC1","rw [hv23,hI2] at hC2",
 "rw [hgf v hv,hSeven,hI0] at hE0","rw [hgf (v+1) hv1,hNine,hv12,hI1] at hE1","rw [hgf (v+2) hRoom,hTen,hv23,hI2] at hE2"
 ];
 for(const s of exactIndexSpans)need(publicProof.includes(s),"Explicit index normalization retained: "+s);
 for(const [index,room,label]of [["v","hv","0"],["(v+1)","hv1","1"],["(v+2)","hRoom","2"]]){
  need(publicProof.includes("folded_carry_transition g G "+index+" "+room+" hg.2.2.2.1"),"Actual reflected carry transition at column "+label);
  need(publicProof.includes("next_column_no_overflow g G "+index+" "+room+" hg.2.2.2.1 hNG"),"Actual nongrowth emission at column "+label);
 }
 for(const s of [
 "carry_bounded g G hg.2.2.1 v (by omega)","carry_bounded g G hg.2.2.1 (v+1) (by omega)","carry_bounded g G hg.2.2.1 (v+2) (by omega)",
 "carry_bounded g G hg.2.2.1 (G-v) (Nat.sub_le G v)","carry_bounded g G hg.2.2.1 (G-(v+1)) (Nat.sub_le G (v+1))",
 "carry_bounded g G hg.2.2.1 (G-(v+2)) (Nat.sub_le G (v+2))","carry_bounded g G hg.2.2.1 (G-(v+3)) (Nat.sub_le G (v+3))"
 ])need(publicProof.includes(s),"Carry bound derives from actual admissibility: "+s);
 const scalarDecls=Object.fromEntries(["seven_column","nine_column","ten_column","families_to_rows"].map(n=>[n,U.decl(src,n)]));
 for(const n of ["seven_column","nine_column"]){
  const d=scalarDecls[n];
  need(d.includes("have hOpposite : low+inner=1 := by omega"),n+": isolated odd parity deduction");
  need(d.includes("by_cases hSmall : x≤8")&&d.includes("have hCases : x=9 ∨ 10≤x := by omega"),n+": complete small/middle/large thresholds");
  need(d.includes("Nat.div_eq_of_lt (by omega)"),n+": small quotients explicitly vanish");
  need(d.includes("have hLowOne : (x+low)/10=1 := by omega")&&d.includes("have hBackOne : (x+inner)/10=1 := by omega"),n+": large quotients explicitly equal one");
 }
 need(scalarDecls.seven_column.includes("hOutput : 7+10*(lowNext+back)=2*x+low+inner"),"Seven scalar uses the actual nongrowing emission");
 need(scalarDecls.seven_column.includes("have hLowAt : lowNext=low := by omega")&&scalarDecls.seven_column.includes("have hBackAt : back=inner := by omega"),"Seven middle-nine quotient normalization is explicit before contradiction");
 need(scalarDecls.nine_column.includes("(x=9 ∧ lowNext=low ∧ back=inner)"),"Nine scalar explicitly retains the middle-nine wrap alternative");
 need(scalarDecls.nine_column.includes("exact Or.inr ⟨hNine,by omega,by omega⟩"),"Middle-nine branch is constructed, not discarded");
 need(scalarDecls.ten_column.includes("have hEqual : inner=low := by omega"),"Even-output parity gives equal incoming carries");
 need(scalarDecls.ten_column.includes("rw [hEqual] at hBackDiv\n    exact hLowDiv.trans hBackDiv.symm"),"Ten scalar identifies the two actual quotient expressions directly");
 need(scalarDecls.ten_column.includes("x+low=5+10*back"),"Ten scalar retains the subtraction-free final balance");
 need(!U.signature(src,"ten_column").binderText.includes("hx"),"Ten scalar does not smuggle in an extra coefficient bound");
 need(publicProof.includes("clear hC0 hC1 hC2 hE0 hE1 hE2"),"Final family arithmetic is separated from normalized quotient/emission context");
 const applications=[
"have hAtSeven := seven_column (g v) (carry g v) (carry g (G-(v+1)))\n    (carry g (v+1)) (carry g (G-v)) (hg.2.2.1 v hv)\n    hL0 hB1 hC0.1 hC0.2 hE0",
"have hAtNine := nine_column (g (v+1)) (carry g (v+1)) (carry g (G-(v+2)))\n    (carry g (v+2)) (carry g (G-(v+1))) (hg.2.2.1 (v+1) hv1)\n    hL1 hB2 hC1.1 hC1.2 hE1",
"have hAtTen := ten_column (g (v+2)) (carry g (v+2)) (carry g (G-(v+3)))\n    (carry g (v+3)) (carry g (G-(v+2)))\n    hL2 hB3 hC2.1 hC2.2 hE2"
 ];
 applications.forEach((s,i)=>need(publicProof.includes(s),"Exact scalar application uses correlated actual column "+i,s));
 need(publicProof.includes("refine Or.inl ⟨carry g (G-v),carry g (G-(v+1)),"),"Normal family witnesses are exactly the two retained reflected carries");
 need(publicProof.includes("refine Or.inr ⟨carry g (G-v),hB0,hSevenValue,hNineValue,"),"Wrap family witness is exactly the first retained reflected carry");
 need(publicProof.includes("exact ⟨hFamily,families_to_rows g G v hFamily⟩"),"Both public conclusions derive from the same actual family certificate");
 const expectedFamily=`(∃ m n : Nat, m≤1 ∧ n≤1 ∧
 g v=3+10*m ∧ g (v+1)=4+10*n ∧ g (v+2)=15-n-10*m ∧
 carry g v=1-n ∧ carry g (v+1)=m ∧ carry g (v+2)=n ∧ carry g (v+3)=1-m ∧
 carry g (G-v)=m ∧ carry g (G-(v+1))=n ∧ carry g (G-(v+2))=1-m ∧ carry g (G-(v+3))=n) ∨
 (∃ m : Nat, m≤1 ∧
 g v=3+10*m ∧ g (v+1)=9 ∧ g (v+2)=15-11*m ∧
 carry g v=m ∧ carry g (v+1)=m ∧ carry g (v+2)=m ∧ carry g (v+3)=1-m ∧
 carry g (G-v)=m ∧ carry g (G-(v+1))=1-m ∧ carry g (G-(v+2))=1-m ∧ carry g (G-(v+3))=m)`;
 const familyBody=f["Families.lean.inc"].slice(f["Families.lean.inc"].indexOf(":=")+2).trim();
 const rowsBody=f["Rows.lean.inc"].slice(f["Rows.lean.inc"].indexOf(":=")+2).trim();
 need(ws(familyBody)===ws(expectedFamily),"Entire parametric family formula matches the independently derived correlated form");
 const rows=[
 {g:[3,4,15],a:[1,0,0,1],b:[0,0,1,0],kind:"normal",m:0,n:0},
 {g:[3,14,14],a:[0,0,1,1],b:[0,1,1,1],kind:"normal",m:0,n:1},
 {g:[13,4,5],a:[1,1,0,0],b:[1,0,0,0],kind:"normal",m:1,n:0},
 {g:[13,14,4],a:[0,1,1,0],b:[1,1,0,1],kind:"normal",m:1,n:1},
 {g:[3,9,15],a:[0,0,0,1],b:[0,1,1,0],kind:"wrap",m:0},
 {g:[13,9,4],a:[1,1,1,0],b:[1,0,0,1],kind:"wrap",m:1}
 ];
 const fieldExpr=["g v","g (v+1)","g (v+2)","carry g v","carry g (v+1)","carry g (v+2)","carry g (v+3)","carry g (G-v)","carry g (G-(v+1))","carry g (G-(v+2))","carry g (G-(v+3))"];
 const literalRows=rows.map(r=>"("+fieldExpr.map((s,i)=>s+"="+[...r.g,...r.a,...r.b][i]).join(" ∧ ")+")").join(" ∨ ");
 need(ws(rowsBody)===ws(literalRows),"All six literal rows retain the exact three coefficients and eight correlated carries");
 const table=JSON.parse(f["ROW_TABLE.json"]);
 need(eq(table.alpha_indices,["v","v+1","v+2","v+3"])&&eq(table.beta_indices,["G-v","G-(v+1)","G-(v+2)","G-(v+3)"]),"Actual low/reflected index tables are complete");
 need(eq(table.rows,rows.map(({g,a,b})=>({g,a,b}))),"Author row table agrees with the independent literal row transcription");
 const rowEvidence=[];
 rows.forEach((r,i)=>{
  const label="Declared row "+(i+1),m=r.m,n=r.n;
  need(r.g.every(x=>x>=0&&x<=18),label+": admissible coefficient bounds");
  need([...r.a,...r.b].every(x=>x===0||x===1),label+": all eight actual carry values are bits");
  const want=r.kind==="normal"?{g:[3+10*m,4+10*n,15-n-10*m],a:[1-n,m,n,1-m],b:[m,n,1-m,n]}:{g:[3+10*m,9,15-11*m],a:[m,m,m,1-m],b:[m,1-m,1-m,m]};
  need(eq({g:r.g,a:r.a,b:r.b},want),label+": exact declared parametric-family substitution");
  const numer=r.kind==="normal"?15-n-10*m:15-11*m;
  need(numer>=0,label+": natural subtraction has no truncation");
  const cols=[];
  for(let j=0;j<3;j++){
   const lowNumer=r.g[j]+r.a[j],backNumer=r.g[j]+r.b[j+1],left=[7,9,10][j]+10*(r.a[j+1]+r.b[j]),right=2*r.g[j]+r.a[j]+r.b[j+1];
   need(r.a[j+1]===Math.floor(lowNumer/10),label+" column "+j+": actual forward carry recurrence");
   need(r.b[j]===Math.floor(backNumer/10),label+" column "+j+": actual reflected carry recurrence");
   need(left===right,label+" column "+j+": exact nongrowing emission");
   cols.push({column:j,output:[7,9,10][j],forward_numerator:lowNumer,forward_quotient:r.a[j+1],reflected_numerator:backNumer,reflected_quotient:r.b[j],emission_left:left,emission_right:right});
  }
  rowEvidence.push({...r,equations:cols});
 });
 const add=(...xs)=>xs.reduce((a,x)=>a.map((v,i)=>v+x[i]),[0,0,0]);
 const scale=(k,x)=>x.map(v=>v*k),constant=n=>[n,0,0];
 const affineFamilies=[
 {name:"normal",x:[[3,10,0],[4,0,10],[15,-10,-1]],a:[[1,0,-1],[0,1,0],[0,0,1],[1,-1,0]],b:[[0,1,0],[0,0,1],[1,-1,0],[0,0,1]]},
 {name:"wrap",x:[[3,10,0],[9,0,0],[15,-11,0]],a:[[0,1,0],[0,1,0],[0,1,0],[1,-1,0]],b:[[0,1,0],[1,-1,0],[1,-1,0],[0,1,0]]}
 ];
 const affineEvidence=[];
 for(const r of affineFamilies){
  const constraints=[
   ["seven_opposite",add(r.a[0],r.b[1]),constant(1)],["seven_carry",r.a[1],r.b[0]],["seven_value",r.x[0],add(constant(3),scale(10,r.b[0]))],
   ["nine_opposite",add(r.a[1],r.b[2]),constant(1)],["ten_equal",r.b[3],r.a[2]],["ten_carry",r.a[3],r.b[2]],["ten_balance",add(r.x[2],r.a[2]),add(constant(5),scale(10,r.b[2]))]
  ];
  if(r.name==="normal")constraints.push(["nine_value",r.x[1],add(constant(4),scale(10,r.b[1]))],["nine_carry",r.a[2],r.b[1]]);
  else constraints.push(["nine_wrap_value",r.x[1],constant(9)],["nine_wrap_low",r.a[2],r.a[1]],["nine_wrap_back",r.b[1],r.b[2]]);
  for(const [n,l,rr]of constraints)need(eq(l,rr),"Symbolic "+r.name+" family relation: "+n,{left:l,right:rr});
  affineEvidence.push({family:r.name,coefficient_order:["constant","m","n"],forms:r,relations:constraints.map(([n,l,rr])=>({name:n,left:l,right:rr}))});
 }
 const rowProof=scalarDecls.families_to_rows;
 need(rowProof.includes("unfold SevenNineTenFamilies at h\n  unfold SevenNineTenRows"),"Literal conversion unfolds only the two result predicates");
 need(rowProof.includes("rcases h with ⟨m,n,hm,hn,hData⟩ | ⟨m,hm,hData⟩"),"Literal conversion preserves separate normal and middle-nine families");
 need((rowProof.match(/by simpa using hData/g)||[]).length===6,"Exactly six literal row constructors");
 for(const n of ["m=0 ∨ m=1","n=0 ∨ n=1"])need(rowProof.includes(n),"Only proved carry bounds are split in literal conversion: "+n);
 need(ep.complete_literal_example.length>2000&&audit.includes(ep.complete_literal_example),"Metadata preserves complete full-type audit example");
 const parserAudit=ep.complete_literal_example.replace(" :=\n  "+qname," := by\n  "+qname);
 need(parserAudit!==ep.complete_literal_example,"Audit parser copy changes only proof-boundary syntax");
 const auditSig=U.signature(parserAudit,"","example");
 need(auditSig.binderText===signature.binderText,"Complete audit uses exactly the same eleven public hypotheses");
 need(auditSig.returnType.replace(/\s+/g,"")===("("+familyBody+") ∧ ("+rowsBody+")").replace(/\s+/g,""),"Complete audit literally expands both entire result predicates");
 need(!auditSig.returnType.includes("SevenNineTenFamilies")&&!auditSig.returnType.includes("SevenNineTenRows"),"Audit conclusion leaves no result-predicate abbreviations");
 need(ep.complete_literal_example.endsWith(qname+"\n    "+signature.names.join(" ")),"Complete audit invokes all eleven arguments in order");
 need((audit.match(/^#print axioms /gm)||[]).length===1&&audit.includes("#print axioms "+qname),"Exactly one same-endpoint axiom query");
 need((audit.match(/^example\b/gm)||[]).length===1,"Exactly one complete imported example");
 need(audit.startsWith("import "+module+"\n"),"Audit imports this exact new module");
 need(U.balanced(src)&&U.balanced(audit),"Source and entire audit delimiter structures are balanced");
 const findings=[
 {id:"public_domain",conclusion:"The exact public domain is nongrowing G→F with g admissible, carry g G=0, the actual update on every j<G, v+2<G, and f(v),f(v+1),f(v+2)=(7,9,10). There are eleven arguments and no additional domain premise."},
 {id:"left_endpoint",conclusion:"No 0<v premise is added. If v=0, the displayed carry g v is the actual zero initial carry; the necessary family conclusion remains conditional on the actual full hypotheses."},
 {id:"right_endpoint",conclusion:"The strict interior requirement covers exactly v,v+1,v+2. The equality v+3=G is retained, so the last low carry is the actual terminal carry and the last reflected carry may be carry g 0. No hidden v+3<G assumption is used."},
 {id:"actual_carries",conclusion:"All eight low/reflected fields are carry g at the specified indices. Existential m,n in the normal family are instantiated by carry g(G-v), carry g(G-(v+1)); the wrap m is the first of those actual carries."},
 {id:"foundation_api",conclusion:"All three called identities are public in the literal imported Foundation: DecimalDigits.carry_bounded, FoldedDecimal.folded_carry_transition, and FoldedDecimal.next_column_no_overflow. Their complete headers and argument order are bound in this report."},
 {id:"normalization",conclusion:"Explicit equalities v+1+1=v+2 and v+2+1=v+3 are proved before rw changes the actual carry expressions. Three reflected-index equalities are likewise rewritten. The proof does not rely on omega to identify different opaque function applications."},
 {id:"seven_scalar",conclusion:"For output7, low+inner=1 follows from odd parity and the two bit bounds. The x≤8 and 10≤x≤18 regions give both quotients0 and1 respectively, hence x3 or13. At x9 the quotients equal the incoming bits and contradict the output7 balance."},
 {id:"nine_scalar",conclusion:"For output9 the same parity argument gives opposite incoming bits. The small/large cases give x4 or14 with equal outgoing quotients. The x9 case is retained separately with lowNext=low and back=inner."},
 {id:"ten_scalar",conclusion:"For output10, bit bounds and even parity force inner=low. The two literal quotient expressions are then equal, giving lowNext=back and x+low=5+10*back. No extra x-bound is assumed by this scalar helper."},
 {id:"normal_family",conclusion:"Combining the three actual columns yields x=(3+10m,4+10n,15-n-10m), low=(1-n,m,n,1-m), reflected=(m,n,1-m,n). The nine displayed affine relations check identically."},
 {id:"wrap_family",conclusion:"The middle-nine case yields x=(3+10m,9,15-11m), low=(m,m,m,1-m), reflected=(m,1-m,1-m,m). This preserves the two wrap rows rather than merging them with the x4/14 cases."},
 {id:"nat_subtraction",conclusion:"For m,n≤1 the normal last coefficient is at least4; the wrap last coefficient is at least4. The expressions with Nat subtraction therefore represent the same nonnegative integer solutions without truncation."},
 {id:"literal_rows",conclusion:"The six rows are exactly (3,4,15), (3,14,14), (13,4,5), (13,14,4), (3,9,15), (13,9,4), with their complete eight carry fields. All54 displayed recurrence/emission equations were checked directly."},
 {id:"completeness_scope",conclusion:"Completeness follows from the isolated parity/threshold deductions and the two actual family witnesses. The numerical checks evaluate only the six declared rows; no word census or search over carry assignments was performed."},
 {id:"necessity_only",conclusion:"The endpoint is a necessary local classification. It does not assert global realization of every row, rule out the incoming branch globally, or prove an orbit occurrence or recurrence."},
 {id:"same_certificate",conclusion:"The public proof returns the same hFamily together with its literal conversion, so the two conjuncts cannot use unrelated or reselected carry witnesses."},
 {id:"full_audit",conclusion:"The imported audit retains exactly the public hypotheses and expands both complete result predicates, including the middle-nine disjuncts and every endpoint carry. Its one exact call supplies all eleven arguments and queries the same endpoint's axioms."},
 {id:"private_context",conclusion:"Four private lemmas isolate column arithmetic and literal conversion. Normalized quotient/emission hypotheses are cleared before the final family arithmetic; no copied private source or inaccessible external helper is invoked."},
 {id:"review_result",conclusion:"No mathematical, specification, index-normalization or public-API source correction was identified in this independent review. Source and audit remain unchanged."},
 {id:"verification_limit",conclusion:"This is source/API/mathematics and reproducible DATA review. No Lean process, kernel replay, runtime/provider original acquisition, target object read, ref mutation or theorem admission is performed by the reviewer."}
 ];
 return {
  schema:"p196-independent-nongrowing-seven-nine-ten-source-review-v1",status:"PASS_SOURCE_API_MATHEMATICS_STATIC_ONLY",
  reviewer:"/root/support_witness_lean",source_author:"/root/verification_route",
  packet:P,module,source:S,audit:A,full_endpoint_count:1,argument_counts:[11],
  check_count:checks.length,checks,finding_count:findings.length,findings,source_correction_required:false,
  full_endpoint_table:[{name:qname,short_name:name,argument_count:11,argument_names:signature.names,complete_public_header:expectedHeader,complete_source_type:signature.source_type,complete_expanded_type:auditSig.returnType,complete_literal_audit:audit,complete_literal_example:ep.complete_literal_example}],
  complete_reviewed_public_proof:publicProof,private_lemmas:Object.fromEntries(Object.entries(scalarDecls).map(([n,s])=>[n,{pin:H.textPin(s),body:s}])),
  foundation:{source:FP,import:"P196.Foundations.LychrelDigitSums",api_table:apiTable},
  declared_rows_only:rowEvidence,affine_family_relations:affineEvidence,
  boundary_and_domain:{v_zero_allowed:true,v_plus_three_eq_G_allowed:true,nongrowing_required:true,f_admissibility_required:false,free_carry_premises:false,growing_assumption:false,global_realizability_claim:false},
  execution:{data_only:true,author_checker_executed:false,source_edited:false,audit_edited:false,native:0,provider_original_acquisitions:0,accepted_object_body_reads:0,ref_mutations:0},
  reviewer_history:I.reviewer_history
 };
};
