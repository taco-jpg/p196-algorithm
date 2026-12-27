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
;return {textPin,b64decode,sha256,gitBlob};})();
const U=(()=>{function p196TwelveTools(H) {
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
;return p196TwelveTools;})()(H);

return function review(X,inputRaw){
 const checks=[],same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pin=s=>H.textPin(s),p=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob}),sp=(a,b)=>!!a&&!!b&&same(p(a),p(b));
 const ck=(name,ok,evidence)=>{if(!ok)throw Error(name);const item={name,passed:true};if(evidence!==undefined)item.evidence=evidence;checks.push(item);};
 ck("Exact complete independent input identity",pin(inputRaw).git_blob==="bc70d23696f8ca8099431517a2b0465b22ed3fb8",pin(inputRaw));
 for(const[k,v]of Object.entries(X).filter(([,v])=>v&&typeof v==="object"&&typeof v.content==="string"))ck("Exact complete input body: "+k,sp(pin(v.content),v),p(v));
 const P=JSON.parse(X.source_packet.content),models=JSON.parse(X.models.content),R=JSON.parse(X.numerical_report.content),foundation=X.foundation.content,S=P.source_body,A=P.audit_body;
 const M="P196.Direct196Nongrowth.TwoNongrowingConditionalElevenFiniteHistories",N="conditional_eleven_complete_numerical_histories";
 ck("Exact genuine source packet",X.source_packet.git_blob==="1acb475ae8e3f3c9a6a95f8dff976f2942f342c3");
 ck("Exact source/audit/file identities",pin(S).git_blob==="8c785e23ada62c018a640db91a3854457d26605c"&&pin(A).git_blob==="d04b4174a9e221c70868ce1ad3ea1f79688106b5"&&sp(pin(S),P.source)&&sp(pin(A),P.audit)&&sp(P.files["SOURCE.lean.txt"],P.source)&&sp(P.files["ImportedAudit.lean.txt"],P.audit));
 ck("Exact separately published model JSON",X.models.git_blob==="3f4d699f5117a9e5f9456819a880df9187c47c5c"&&sp(X.models,P.files["MODELS.json"]));
 ck("Numerical source report identity is bound",X.numerical_report.git_blob==="b1f5d17f0afd938c487603aaf0e247a989be6f25"&&P.data.report===X.numerical_report.git_blob);
 ck("Model grid is exactly three prefixes by six profiles",models.length===18&&R.results.length===3&&R.results.every(r=>r.targets.length===6));
 const prefixes=R.results.map(r=>r.prefix);
 const profiles=[
 {coefficients:[3,4,15],low:[1,0,0,1],reflected:[0,0,1,0]},
 {coefficients:[3,14,14],low:[0,0,1,1],reflected:[0,1,1,1]},
 {coefficients:[13,4,5],low:[1,1,0,0],reflected:[1,0,0,0]},
 {coefficients:[13,14,4],low:[0,1,1,0],reflected:[1,1,0,1]},
 {coefficients:[3,9,15],low:[0,0,0,1],reflected:[0,1,1,0]},
 {coefficients:[13,9,4],low:[1,1,1,0],reflected:[1,0,0,1]}];
 const expectedPrefixes=[
 {A:[9,16,11,9,13],F:[18,7,4,5,8],G:[9,3,12,2,4],H:[4,11,15,10,11]},
 {A:[9,16,11,9,13],F:[18,16,13,5,8],G:[9,8,6,12,13],H:[4,14,2,16,6]},
 {A:[9,16,11,9,13],F:[18,16,13,5,17],G:[9,8,6,12,18],H:[4,14,2,16,8]}];
 ck("All three exact fixed prefix records",same(prefixes,expectedPrefixes));
 const modelsBlock="def models : List Model := [\n  "+models.map(m=>"⟨"+[m.v,m.H,m.G,m.F,m.A,m.E,m.D].map(x=>Array.isArray(x)?JSON.stringify(x):String(x)).join(",")+"⟩").join(",\n  ")+"]";
 const prefixesBlock="def prefixes : List Prefix := [\n  "+prefixes.map(r=>"⟨"+["A","F","G","H"].map(x=>JSON.stringify(r[x])).join(",")+"⟩").join(",\n  ")+"]";
 const profilesBlock="def profiles : List Profile := [\n  "+profiles.map(r=>"⟨"+["coefficients","low","reflected"].map(x=>JSON.stringify(r[x])).join(",")+"⟩").join(",\n  ")+"]";
 ck("Every Lean model literal exactly matches MODELS.json",S.slice(S.indexOf("def models :"),S.indexOf("\ndef model ("))===modelsBlock,pin(modelsBlock));
 ck("Every Lean prefix literal exactly matches the supplied numerical report",S.slice(S.indexOf("def prefixes :"),S.indexOf("\ndef profiles :"))===prefixesBlock,pin(prefixesBlock));
 ck("All six Lean profile literals and all actual cuts exact",S.slice(S.indexOf("def profiles :"),S.indexOf("\ndef models :"))===profilesBlock,pin(profilesBlock));
 ck("Data structures have exactly the intended ordered fields",S.includes("structure Prefix where\n  a : List Nat\n  f : List Nat\n  g : List Nat\n  h : List Nat\nderiving Inhabited")&&S.includes("structure Profile where\n  coefficients : List Nat\n  low : List Nat\n  reflected : List Nat\nderiving Inhabited")&&S.includes("structure Model where\n  v : Nat\n  h : List Nat\n  g : List Nat\n  f : List Nat\n  a : List Nat\n  e : List Nat\n  d : List Nat\nderiving Inhabited"));
 ck("Finite columns are literal zero extension",S.includes("def columns (w : List Nat) (i : Nat) : Nat := w.getD i 0"));
 ck("Model selection is exact indexed lookup",S.includes("def model (k : Nat) : Model := models.getD k default"));
 function defbody(name,next){const begin=S.indexOf("def "+name+" "),end=S.indexOf(next,begin),at=S.indexOf(":=",begin);if(begin<0||end<0||at<0||at>end)throw Error("Definition boundary: "+name);return S.slice(at+2,end).trim();}
 const word=defbody("WordCertificate","\ninstance "),step=defbody("StepCertificate","\ninstance "),history=defbody("HistoryCertificate","\ninstance "),rep=defbody("Represents","\n\nprivate theorem ");
 const expectedWord="0 < w.length ∧ 0 < columns w 0 ∧\n  (∀ i : Fin w.length, columns w i.val ≤ 18) ∧\n  (∀ i : Fin w.length, columns w i.val = columns w (w.length-1-i.val)) ∧\n  (∀ i : Fin w.length, i.val=w.length-1-i.val → columns w i.val % 2=0)";
 const expectedStep="nextWidth (columns x) x.length = y.length ∧\n  (∀ i : Fin y.length, nextColumns (columns x) x.length i.val = columns y i.val)";
 const expectedRep="∃ d : Nat → Nat, Canonical n d w.length ∧\n    ∀ i, i<w.length → columnSum d w.length i = columns w i";
 ck("WordCertificate includes positive length, positive outer, all bounds, symmetry, center parity",word===expectedWord);
 ck("StepCertificate binds exact new width and every new column",step===expectedStep);
 ck("Represents is actual canonical numeric realization, not merely admissibility",rep===expectedRep);
 const historyClauses=[
 "WordCertificate m.h ∧ WordCertificate m.g ∧ WordCertificate m.f ∧",
 "WordCertificate m.a ∧ WordCertificate m.e ∧ WordCertificate m.d ∧",
 "StepCertificate m.h m.g ∧ StepCertificate m.g m.f ∧",
 "StepCertificate m.f m.a ∧ StepCertificate m.a m.e ∧ StepCertificate m.e m.d ∧",
 "carry (columns m.e) m.e.length] = [0,0,1,1,1] ∧",
 "m.h.length=m.g.length ∧ m.g.length=m.f.length ∧",
 "[m.a.take 5,m.f.take 5,m.g.take 5,m.h.take 5]",
 "(prefixes.getD (k/6) default)",
 "m.d.take 6 = [1,7,15,11,6,14] ∧",
 "m.v=8 ∧ (m.f.length=22 ∨ m.f.length=24) ∧",
 "m.v+2<m.a.length ∧ m.v+8<m.f.length ∧",
 "[columns m.f m.v,columns m.f (m.v+1),columns m.f (m.v+2)] = [7,9,10] ∧",
 "[columns m.a m.v,columns m.a (m.v+1),columns m.a (m.v+2)] = [11,17,0] ∧",
 "carry (columns m.f) (m.v+3)] = [0,0,1] ∧",
 "carry (columns m.f) (m.f.length-m.v-2)] = [0,1,1] ∧",
 "(profiles.getD (k%6) default).coefficients",
 "(profiles.getD (k%6) default).low",
 "(profiles.getD (k%6) default).reflected"
 ];
 for(const clause of historyClauses)ck("Exact retained HistoryCertificate clause: "+clause,history.includes(clause));
 ck("All six WordCertificate and all five StepCertificate premises present",(history.match(/WordCertificate m\./g)||[]).length===6&&(history.match(/StepCertificate m\./g)||[]).length===5);
 ck("Three explicit finite decidability instances",(S.match(/^instance /gm)||[]).length===3&&S.includes("instance (w : List Nat) : Decidable (WordCertificate w) := by\n  unfold WordCertificate\n  infer_instance")&&S.includes("instance (x y : List Nat) : Decidable (StepCertificate x y) := by\n  unfold StepCertificate\n  infer_instance")&&S.includes("instance (k : Nat) (m : Model) : Decidable (HistoryCertificate k m) := by\n  unfold HistoryCertificate\n  infer_instance"));
 ck("Finite decision proof does not attempt deciding an unbounded representation existential",!history.includes("Represents")&&!history.includes("∃ n")&&U.decl(S,"all_certificates")==="private theorem all_certificates :\n    ∀ k : Fin 18, HistoryCertificate k.val (model k.val) := by\n  decide\n");
 const apiHeaders={
 valid_word_realizable:"theorem valid_word_realizable (q : Nat → Nat) (L : Nat)\n    (hL : 0 < L) (houter : 0 < q 0)\n    (hq : ∀ i, i < L → q i ≤ 18)\n    (hs : ∀ i, i < L → q i = q (L - 1 - i))\n    (hcenter : ∀ i, i < L → i = L - 1 - i → q i % 2 = 0) :\n    ∃ n d, 0 < n ∧ Canonical n d L ∧\n      ∀ i, i < L → columnSum d L i = q i ",
 representation_next:"theorem representation_next (n : Nat) (d q : Nat → Nat) (L : Nat)\n    (hcan : Canonical n d L)\n    (hrep : ∀ i, i < L → columnSum d L i = q i) :\n    ∃ e, Canonical (Lychrel196.step n) e (nextWidth q L) ∧\n      ∀ i, i < nextWidth q L → columnSum e (nextWidth q L) i = nextColumns q L i "
 };
 ck("Exact accepted Foundation source pin and sole source import",X.foundation.git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2"&&P.foundation.source===X.foundation.git_blob&&same([...S.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.Foundations.LychrelDigitSums"]));
 const api=[];
 for(const[n,h]of Object.entries(apiHeaders)){const sig=U.signature(foundation,n);ck("Complete exact Foundation API: "+n,sig.header===h);api.push({name:n,complete_header:sig.header,arguments:sig.names,complete_declaration:U.decl(foundation,n)});}
 const requiredFoundation={
 carry:"def carry (q : Nat → Nat) : Nat → Nat\n  | 0 => 0\n  | i + 1 => (q i + carry q i) / 10",
 output:"def output (q : Nat → Nat) (i : Nat) : Nat :=\n  (q i + carry q i) % 10",
 nextWidth:"def nextWidth (q : Nat → Nat) (L : Nat) : Nat :=\n  if carry q L = 0 then L else L + 1",
 extended:"def extended (q : Nat → Nat) (L i : Nat) : Nat :=\n  if i < L then output q i else carry q L",
 nextColumns:"def nextColumns (q : Nat → Nat) (L : Nat) (i : Nat) : Nat :=\n  if carry q L = 0 then columnSum (output q) L i\n  else columnSum (extended q L) (L + 1) i",
 realizingDigit:"def realizingDigit (q : Nat → Nat) (L i : Nat) : Nat :=\n  if i < L - 1 - i then q i - 9\n  else if L - 1 - i < i then min (q i) 9\n  else q i / 2",
 orbit:"def orbit (n : Nat) : Nat → Nat\n  | 0 => n\n  | k + 1 => step (orbit n k)",
 Canonical:"def Canonical (n : Nat) (d : Nat → Nat) (L : Nat) : Prop :=\n  0 < L ∧ (∀ i, i < L → d i ≤ 9) ∧ 0 < d (L - 1) ∧ value d L = n",
 Admissible:"def Admissible (L : Nat) (q : Nat → Nat) : Prop :=\n  0 < L ∧ 0 < q 0 ∧ (∀ i, i < L → q i ≤ 18) ∧\n  (∀ i, i < L → q i = q (L - 1 - i)) ∧\n  (∀ i, i < L → i = L - 1 - i → q i % 2 = 0)"
 };
 for(const[n,text]of Object.entries(requiredFoundation))ck("Exact Foundation definition used by semantic evaluator: "+n,foundation.includes(text));
 function inspectWord(w){
  const carry=[0],digits=[];
  for(let i=0;i<w.length;i++){const z=w[i]+carry[i];digits.push(z%10);carry.push(Math.floor(z/10));}
  const nextDigits=carry[w.length]===0?digits:[...digits,carry[w.length]];
  return {carry,digits,nextWidth:nextDigits.length,next:nextDigits.map((d,i)=>d+nextDigits[nextDigits.length-1-i])};
 }
 const summaries=[];
 for(let k=0;k<18;k++){
  const m=models[k],pi=Math.floor(k/6),ri=k%6,wit=R.results[pi].targets[ri].witness;
  ck("Model"+k+" exact prefix/profile coordinate without default fallback",m.prefix_index===pi&&m.profile_index===ri&&pi<3&&ri<6&&k<models.length);
  const core={...m};delete core.prefix_index;delete core.profile_index;
  ck("Model"+k+" is exactly the supplied report witness",same(core,wit)&&same(R.results[pi].targets[ri].G_columns,profiles[ri].coefficients));
  const names=["H","G","F","A","E","D"],ws={};
  for(const key of names){
   const w=m[key];ws[key]=inspectWord(w);
   ck("Model"+k+" "+key+" complete WordCertificate",w.length>0&&w[0]>0&&w.every((x,i)=>Number.isInteger(x)&&x>=0&&x<=18&&x===w[w.length-1-i]&&(i!==w.length-1-i||x%2===0)),{length:w.length,outer:w[0],all_positions:w.length});
  }
  for(let j=0;j<5;j++)ck("Model"+k+" exact whole step "+names[j]+"→"+names[j+1],ws[names[j]].nextWidth===m[names[j+1]].length&&same(ws[names[j]].next,m[names[j+1]]),{width:ws[names[j]].nextWidth,outer_carry:ws[names[j]].carry[m[names[j]].length]});
  ck("Model"+k+" exact five clocks and H/G/F widths",same(names.slice(0,5).map(x=>ws[x].carry[m[x].length]),[0,0,1,1,1])&&m.H.length===m.G.length&&m.G.length===m.F.length&&same(m.clocks,[0,0,1,1,1]));
  ck("Model"+k+" all four literal five-column prefixes",["A","F","G","H"].every(x=>same(m[x].slice(0,5),prefixes[pi][x])));
  ck("Model"+k+" full current six-column target",same(m.D.slice(0,6),[1,7,15,11,6,14])&&same(m.current_prefix,m.D.slice(0,6)));
  ck("Model"+k+" exact v/width and strict room",m.v===8&&[22,24].includes(m.F.length)&&m.width===m.F.length&&m.v+2<m.A.length&&m.v+8<m.F.length);
  ck("Model"+k+" F7/9/10 and conditional A11/17/0",same(m.F.slice(m.v,m.v+3),[7,9,10])&&same(m.A.slice(m.v,m.v+3),[11,17,0]));
  ck("Model"+k+" actual F low and reflected cuts",same(ws.F.carry.slice(m.v+1,m.v+4),[0,0,1])&&same([0,1,2].map(j=>ws.F.carry[Math.max(m.F.length-m.v-j,0)]),[0,1,1]));
  ck("Model"+k+" full G profile and four low/four reflected carries",same(m.G.slice(m.v,m.v+3),profiles[ri].coefficients)&&same(ws.G.carry.slice(m.v,m.v+4),profiles[ri].low)&&same([0,1,2,3].map(j=>ws.G.carry[Math.max(m.G.length-m.v-j,0)]),profiles[ri].reflected));
  const L=m.H.length,d=m.H.map((x,i)=>i<L-1-i?Math.max(x-9,0):L-1-i<i?Math.min(x,9):Math.floor(x/2));
  const n=d.reduce((sum,digit,i)=>sum+BigInt(digit)*10n**BigInt(i),0n);
  ck("Model"+k+" constructive canonical positive start from Foundation realizer",n>0n&&d.every(x=>x>=0&&x<=9)&&d[L-1]>0&&same(d.map((x,i)=>x+d[L-1-i]),m.H));
  let cur=n;const trajectory=[];
  for(let j=0;j<names.length;j++){
   const ds=cur.toString().split("").reverse().map(Number),cols=ds.map((x,i)=>x+ds[ds.length-1-i]);
   ck("Model"+k+" same positive numerical orbit stage"+j,ds.length===m[names[j]].length&&same(cols,m[names[j]]));
   trajectory.push({stage:j,row:names[j],value:cur.toString(),width:ds.length});
   cur+=BigInt(cur.toString().split("").reverse().join(""));
  }
  summaries.push({index:k,prefix_index:pi,profile_index:ri,v:m.v,width:L,clock:[0,0,1,1,1],G_profile:profiles[ri],numerical_start:n.toString(),trajectory});
 }
 ck("Complete18 combination coverage with both silent-nine profiles",new Set(summaries.map(x=>x.prefix_index+":"+x.profile_index)).size===18&&summaries.filter(x=>x.profile_index>=4).length===6);
 const admissible=U.decl(S,"admissible_of_certificate"),next=U.decl(S,"represents_next"),proof=U.decl(S,N),sig=U.signature(S,N);
 const expectedAdmissible="private theorem admissible_of_certificate (w : List Nat)\n    (h : WordCertificate w) : Admissible w.length (columns w) := by\n  rcases h with ⟨hL,h0,hb,hs,hc⟩\n  refine ⟨hL,h0,?_,?_,?_⟩\n  · intro i hi\n    exact hb ⟨i,hi⟩\n  · intro i hi\n    exact hs ⟨i,hi⟩\n  · intro i hi hcenter\n    exact hc ⟨i,hi⟩ hcenter\n";
 ck("WordCertificate to Admissible proves every natural-index field by Fin coercion",admissible===expectedAdmissible);
 const expectedNext="private theorem represents_next (x y : List Nat) (n : Nat)\n    (hxy : StepCertificate x y) (hx : Represents n x) :\n    Represents (step n) y := by\n  rcases hx with ⟨d,hd,hrep⟩\n  obtain ⟨e,he,hout⟩ := representation_next n d (columns x) x.length hd hrep\n  rcases hxy with ⟨hw,hcols⟩\n  rw [hw] at he hout\n  refine ⟨e,he,?_⟩\n  intro i hi\n  exact (hout i hi).trans (hcols ⟨i,hi⟩)\n";
 ck("Representation-next bridge uses exact public API and correct equality orientation",next===expectedNext);
 ck("Width rewrite updates both canonical witness and every output-column hypothesis",next.includes("rw [hw] at he hout")&&next.includes("(hout i hi).trans (hcols ⟨i,hi⟩)"));
 ck("Public endpoint has only one Fin18 argument",P.module===M&&P.endpoint===M+"."+N&&P.argument_count===1&&same(sig.names,["k"])&&sig.binderText===" (k : Fin 18) ");
 const expectedGoal="let m := model k.val\n    HistoryCertificate k.val m ∧\n      ∃ n : Nat, 0<n ∧\n        Represents n m.h ∧ Represents (orbit n 1) m.g ∧\n        Represents (orbit n 2) m.f ∧ Represents (orbit n 3) m.a ∧\n        Represents (orbit n 4) m.e ∧ Represents (orbit n 5) m.d";
 ck("Complete existential trajectory statement retains the SAME start",sig.returnType===expectedGoal);
 ck("Full certificate is retained before tuple projections",proof.includes("have hcert : HistoryCertificate k.val m := all_certificates k")&&proof.includes("have hparts := hcert")&&proof.includes("⟨hh,_hg,_hf,_ha,_he,_hd,hHG,hGF,hFA,hAE,hED,_rest⟩"));
 ck("Valid-word realizability receives exactly the five admissibility fields",proof.includes("valid_word_realizable (columns m.h) m.h.length\n    hAdmissible.1 hAdmissible.2.1 hAdmissible.2.2.1\n    hAdmissible.2.2.2.1 hAdmissible.2.2.2.2"));
 ck("Initial canonical representation uses the returned SAME n/d/h row",proof.includes("have h0 : Represents n m.h := ⟨d,hd,hrep⟩"));
 for(const[j,a,b,h]of [[1,"h","g","hHG"],[2,"g","f","hGF"],[3,"f","a","hFA"],[4,"a","e","hAE"],[5,"e","d","hED"]]){
  const n=j===1?"n":"(orbit n "+(j-1)+")",literal="represents_next m."+a+" m."+b+" "+n+" "+h+" h"+(j-1);
  ck("Exact numerical chain application at orbit step"+j,proof.includes(literal));
 }
 ck("All six representations and original certificate returned together",proof.includes("exact ⟨hcert,n,hn,h0,h1,h2,h3,h4,h5⟩"));
 ck("Orbit numeral normalization is definitional recursion",foundation.includes(requiredFoundation.orbit)&&proof.includes("Represents (orbit n 1)")&&proof.includes("Represents (orbit n 5)"));
 const expectedAudit="import "+M+"\nopen DecimalDigits FoldedDecimal Lychrel196\nopen "+M+"\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n\n"+sig.header.trimEnd().replace("theorem "+N,"example")+" :=\n  "+M+"."+N+" k\n#print axioms "+M+"."+N+"\n";
 ck("Complete exported header and axiom audit reconstruct byte-exact",A===expectedAudit);
 ck("One universally indexed full public example and one fully qualified query",(A.match(/^example /gm)||[]).length===1&&(A.match(/^#print axioms /gm)||[]).length===1);
 const replace=(s,map)=>s.replace(/\b[A-Za-z_][A-Za-z0-9_']*\b/g,t=>Object.hasOwn(map,t)?map[t]:t);
 let expandedHistory=replace(history,{k:"k.val"});
 for(const field of ["h","g","f","a","e","d"])expandedHistory=expandedHistory.replace("WordCertificate m."+field,"(\n"+replace(word,{w:"(m."+field+")"})+"\n)");
 for(const[a,b]of [["h","g"],["g","f"],["f","a"],["a","e"],["e","d"]])expandedHistory=expandedHistory.replace("StepCertificate m."+a+" m."+b,"(\n"+replace(step,{x:"(m."+a+")",y:"(m."+b+")"})+"\n)");
 const reps=["h","g","f","a","e","d"].map((f,i)=>"(\n"+replace(rep,{n:i===0?"n":"(orbit n "+i+")",w:"(m."+f+")"})+"\n)");
 const expanded="(k : Fin 18) :\n  let m := model k.val\n  (\n"+expandedHistory+"\n  ) ∧\n  ∃ n : Nat, 0<n ∧\n  "+reps.join(" ∧\n  ");
 ck("Independent semantic expansion includes all newly defined predicates",!["WordCertificate","StepCertificate","HistoryCertificate","Represents"].some(n=>expanded.includes(n))&&pin(expanded).git_blob==="4b74e2e2353ac0c482975bbdfbbb3a4c6f4ef062",pin(expanded));
 ck("Existing audit uses named reviewed predicates rather than pretending to be definition-expanded",A.includes("HistoryCertificate")&&A.includes("Represents")&&!A.includes("WordCertificate"));
 ck("Exactly one public theorem and three private proof bridges",(S.match(/^theorem /gm)||[]).length===1&&(S.match(/^private theorem /gm)||[]).length===3);
 const stripped=S.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
 ck("No fixed orbit196 or selected-Q bridge is asserted",!/\borbit\s+196\b/.test(stripped)&&!/\bselected\b/.test(stripped)&&!/\bCanonical\s+196\b/.test(stripped));
 ck("No proof bypass, noncomputable decision shortcut, or unavailable bare tactic",!/\bsorry\b|\badmit\b|\baxiom\b|\bunsafe\b|\bnative_decide\b|\bby_contra\b|\bnoncomputable\b/.test(stripped));
 ck("Source remains explicitly uncompiled with original limits",P.status==="SOURCE_ONLY_UNCOMPILED_PENDING_INDEPENDENT_REVIEW"&&P.native===0&&S.includes("set_option maxHeartbeats 4000000")&&S.includes("set_option maxRecDepth 100000"));
 ck("Separate numerical report remains computational-only scope",R.status==="COMPUTATIONAL_EVIDENCE_CONDITIONAL_ELEVEN_LEAN_PENDING"&&R.native===0&&R.provider_originals===0&&R.refs===0);
 const findings=[
 "The single public theorem is universally indexed by Fin18, covering exactly three supplied prefix choices times six supplied correlated G profiles.",
 "All18 Lean Model literals are reconstructed byte-for-byte from the genuine MODELS.json. Prefix/profile literals and their order are independently matched to the supplied numerical witness report.",
 "Finite getD defaults cannot affect the intended18 cases: model indices0..17, prefix indices0..2, and profile indices0..5 are all present.",
 "WordCertificate is precisely finite-word admissibility: positive width, positive outer coefficient, coefficient bound18, reflected symmetry, and even middle coefficient.",
 "The admissible_of_certificate proof correctly transports Fin-indexed bounds, symmetry, and parity to the natural-index hypotheses required by Foundation.",
 "StepCertificate checks both nextWidth and every output column below that exact new width. It includes the leading carry column in growing cases.",
 "HistoryCertificate contains all six word certificates, all five exact transitions, the clock pattern0/0/1/1/1, equal H/G/F widths, all four five-column prefixes, the current six-column target, both room bounds, F/A triples, and complete F/G carry correlations.",
 "A direct evaluator of the exact Foundation carry/output/width/nextColumns definitions confirms every certificate field for each supplied model. This is validation of18 declared examples, not a new carry census or graph reachability search.",
 "The construction preserves all six G profiles, including both middle-nine alternatives under the additional A(v)=11 condition.",
 "The private all_certificates theorem uses ordinary decide only for a closed finite proposition. The unbounded positive numerical start and canonical representations are derived separately by public mathematical APIs.",
 "valid_word_realizable is instantiated with the exact five admissibility fields for H, yielding one positive n and one canonical digit representation of the entire H word.",
 "represents_next uses the actual canonical step theorem. Its width rewrite updates both Canonical and the full column equality before chaining the StepCertificate equation in the correct direction.",
 "All five transition calls preserve the SAME numerical start n. Their targets orbit n1 through orbit n5 follow the exact recursive orbit definition, not independently chosen numerical witnesses.",
 "Independent direct BigInt evaluation of Foundation's realizingDigit construction provides positive numerical starts and verifies the same five reverse-and-add steps against all six complete words for each case.",
 "The exported statement establishes existence of some positive numerical start for every listed history. It neither asserts occurrence on the orbit of196 nor transports a selected-Q witness.",
 "The existing881-byte imported audit restates the complete exported header and queries its fully qualified axiom set. It uses the reviewed named HistoryCertificate and Represents predicates; it is not itself a definition-expanded audit.",
 "This review includes an independent5003-byte semantic type expansion removing all four new certificate/representation predicate names, so their full content remains inspectable without weakening the original audit.",
 "No concrete API, index, tuple-projection, or definitional-orbit elaboration error was identified. This is static source readiness, not a compilation result.",
 "The single decide proof has not been measured under the unchanged4,000,000-heartbeat and existing resource limits. Successful evaluation by this data checker does not establish Lean elaboration cost or native success.",
 "Foundation source8a865 is checked in full for the relevant APIs/definitions. The declared object63f80 is metadata only in this source review; no new binary acquisition or native import credit is asserted.",
 "Direct owns the separate numerical-report review. This lane binds its18 supplied witnesses and independently verifies the Lean certificate meaning without rerunning the64-state/1216-edge search.",
 "No source or audit correction was required. All executed checks are pure cloud JavaScript; no host, Lean/native, provider-original, candidate, or ref action occurred."
 ];
 return {schema:"p196-independent-conditional-eighteen-lean-source-review-v1",status:"PASS_SOURCE_CERTIFICATE_API_MATHEMATICS_NATIVE_PENDING",reviewer:"support_witness_lean",source_author:"Root",passed:checks.length,failed:0,findings_count:findings.length,checks,findings,source_correction_required:false,source_ready_for_root_native:true,module:M,source_packet:p(X.source_packet),source:pin(S),audit:pin(A),models:p(X.models),numerical_report:p(X.numerical_report),foundation:{source:p(X.foundation),declared_object:P.foundation.object,object_body_not_read:true,api},full_endpoint_count:1,argument_count:1,full_endpoint:{name:N,fully_qualified_name:M+"."+N,argument_names:sig.names,complete_public_header:sig.header.trimEnd(),complete_literal_audit:A,full_definition_expanded_semantic_type:expanded,expanded_type_pin:pin(expanded),existing_audit_definition_expanded:false},certificate_definitions:{WordCertificate:word,StepCertificate:step,HistoryCertificate:history,Represents:rep},complete_reviewed_public_proof:proof,private_bridge_proofs:{admissible_of_certificate:admissible,represents_next:next,all_certificates:U.decl(S,"all_certificates")},fixed_prefixes:prefixes,six_profiles:profiles,model_certificates:summaries,qualification:"Existence of a positive numerical start for each of18 complete histories only. No orbit196 occurrence, selected-Q transport, native acceptance, or resource-success claim. Original audit is header-complete with named reviewed predicates; the full semantic expansion is supplied in this report.",execution:{pure_js:true,host:0,native:0,provider_original_acquisitions:0,ref_mutations:0,graph_searches:0}};
};
