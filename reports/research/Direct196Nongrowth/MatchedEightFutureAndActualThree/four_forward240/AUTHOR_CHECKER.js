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






function groups(sig){return sig.groups.map(g=>{const z=g.slice(1,-1),c=z.indexOf(":");return {names:z.slice(0,c).trim().split(/\s+/),type:z.slice(c+1).trim()};});}
function tokenize(s){const out=[],re=/\s*(≤|≥|≠|∧|∨|=|<|>|\+|\*|-|\(|\)|[A-Za-z_][A-Za-z0-9_']*|[0-9]+)/y;let p=0;while(p<s.length){if(/^\s*$/.test(s.slice(p)))break;re.lastIndex=p;const m=re.exec(s);if(!m)throw Error("expression token "+s.slice(p));out.push(m[1]);p=re.lastIndex;}return out;}
const bp={"∨":1,"∧":2,"=":3,"≤":3,"≥":3,"<":3,">":3,"≠":3,"+":4,"-":4,"*":5};
function expr(s){const t=tokenize(s);let p=0;function go(min=0){let x;if(t[p]==="("){p++;x=go();if(t[p++]!==")")throw Error("close "+s);}else{const z=t[p++];if(z===undefined)throw Error("empty "+s);x=/^[0-9]+$/.test(z)?{n:Number(z)}:{v:z};}while(p<t.length&&bp[t[p]]>=min){const op=t[p++],r=go(bp[op]+((op==="∧"||op==="∨")?0:1));x={op,l:x,r};}return x;}const r=go();if(p!==t.length)throw Error("trailing "+s);return r;}
function ev(a,v){if(a.n!==undefined)return a.n;if(a.v!==undefined){if(a.v==="False")return false;if(!(a.v in v))throw Error("variable "+a.v);return v[a.v];}const l=ev(a.l,v),r=ev(a.r,v);switch(a.op){case"+":return l+r;case"-":return Math.max(0,l-r);case"*":return l*r;case"=":return l===r;case"≤":return l<=r;case"≥":return l>=r;case"<":return l<r;case">":return l>r;case"≠":return l!==r;case"∧":return l&&r;case"∨":return l||r;default:throw Error(a.op);}}
function affine(a){if(a.n!==undefined)return {$:a.n};if(a.v!==undefined)return {[a.v]:1};if(a.op==="+")return add(affine(a.l),affine(a.r));if(a.op==="*"){if(a.l.n!==undefined)return scale(affine(a.r),a.l.n);if(a.r.n!==undefined)return scale(affine(a.l),a.r.n);}throw Error("nonaffine");}
function add(a,b){const c={...a};for(const[k,v]of Object.entries(b))c[k]=(c[k]||0)+v;return clean(c);}
function scale(a,s){return clean(Object.fromEntries(Object.entries(a).map(([k,v])=>[k,s*v])));}
function clean(a){return Object.fromEntries(Object.entries(a).filter(([,v])=>v!==0).sort(([a],[b])=>a.localeCompare(b)));}
function diff(eq){if(eq.op!=="=")throw Error("not equality");return add(affine(eq.l),scale(affine(eq.r),-1));}
function parseTerms(s,limit=Infinity){const out=[];let i=0;while(i<s.length&&out.length<limit){while(i<s.length&&/\s/.test(s[i]))i++;if(i>=s.length)break;const start=i;if("([{⟨".includes(s[i])){const st=[s[i++]];const close={")":"(","]":"[","}":"{","⟩":"⟨"};while(st.length&&i<s.length){const c=s[i++];if("([{⟨".includes(c))st.push(c);else if(")]}⟩".includes(c)&&st.pop()!==close[c])throw Error("term delimiters");}}else{while(i<s.length&&!/\s/.test(s[i]))i++;}out.push(s.slice(start,i));}return out;}
function stripParens(s){s=s.trim();while(s[0]==="("&&s[s.length-1]===")"){let d=0,whole=true;for(let i=0;i<s.length-1;i++){if(s[i]==="(")d++;if(s[i]===")")d--;if(d===0){whole=false;break;}}if(!whole)break;s=s.slice(1,-1).trim();}return s;}
function tree(s){s=stripParens(s);for(const[op,key]of [["∨","or"],["∧","and"]]){let d=0;for(let i=0;i<s.length;i++){if(s[i]==="(")d++;else if(s[i]===")")d--;else if(d===0&&s[i]===op)return{op:key,l:tree(s.slice(0,i)),r:tree(s.slice(i+1)),raw:s};}}return{raw:s};}




const I=typeof input==="string"?JSON.parse(input):input,checks=[],findings=[];
function ok(name,value,detail){if(!value)throw Error("240 author "+name);checks.push({name,status:"PASS",...(detail===undefined?{}:{detail})});}
const S=I.raws.source,A=I.raws.audit,M=JSON.parse(I.raws.metadata),BI=JSON.parse(I.raws.build_input),compact=s=>s.replace(/\s/g,"");
for(const[k,v]of Object.entries(I.raws))ok("whole input "+k,U.json(H.textPin(v))===U.json(I.pins[k]));
ok("Foundation-only import",JSON.stringify([...S.matchAll(/^import (.+)$/gm)].map(x=>x[1]))===JSON.stringify(["P196.Foundations.LychrelDigitSums"]));
ok("accepted Foundation source pin",BI.foundation.source.git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2");
ok("complete metadata source/audit",U.json(M.source)===U.json(I.pins.source)&&U.json(M.audit)===U.json(I.pins.audit));
ok("all three public names",JSON.stringify([...S.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]))===JSON.stringify(I.expected.names));
ok("correct global scopes",S.includes("open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization")&&!/open P196\.(DecimalDigits|DecimalZeroGap|FoldedDecimal)/.test(S+A));
ok("source only and no hole",M.status==="SOURCE_ONLY_UNCOMPILED"&&M.native_calls===0&&!/\bsorry\b|\badmit\b|\bnative_decide\b|\bby_contra\b|^\s*axiom\b/m.test(S+A));
ok("implicit and async disabled",S.includes("set_option autoImplicit false")&&S.includes("set_option Elab.async false"));
const starts=[...A.matchAll(/^example\b/gm)].map(x=>x.index),sigs=[];
ok("three complete audit examples",starts.length===3);
for(let p=0;p<I.expected.names.length;p++){
 const n=I.expected.names[p],sg=U.signature(S,n),aud=A.slice(starts[p],starts[p+1]??A.length),ag=U.signature(aud,"","example");
 sigs.push(sg);
 ok(n+" full arity",sg.names.length===I.expected.arities[p]&&M.publics[p].arity===sg.names.length);
 ok(n+" exact metadata header",M.publics[p].header===sg.header&&JSON.stringify(M.publics[p].arguments)===JSON.stringify(sg.names));
 ok(n+" full literal imported type",compact(ag.source_type)===compact(sg.source_type));
 ok(n+" full argument application",aud.includes("exact "+M.module+"."+n+" "+sg.names.join(" ")));
}
ok("full55",sigs.reduce((a,s)=>a+s.names.length,0)===55);
ok("source3 queries",JSON.stringify([...S.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]))===JSON.stringify(I.expected.names));
ok("audit3 qualified queries",JSON.stringify([...A.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]))===JSON.stringify(I.expected.names.map(n=>M.module+"."+n)));
for(const n of I.expected.literal_copies)ok("literal upstream54 declaration "+n,U.decl(S,n)===U.decl(BI.parent_source,n));
ok("upstream source identity",H.textPin(BI.parent_source).git_blob==="a33e0885ad2f20c63360039cbe437ea8dc246bcf");
ok("independent245 reused only",BI.parent_review.checks===245&&BI.parent_review.findings===18&&BI.parent_review.replay===false&&I.activity.prior_peer_replay===0);
function inf(n){const s=U.signature(S,n),g=groups(s);return{s,names:g.filter(x=>x.type==="Nat").flatMap(x=>x.names),hyps:Object.fromEntries(g.filter(x=>x.type!=="Nat").map(x=>[x.names[0],{type:x.type,ast:expr(x.type)}])),result:expr(s.returnType)};}
function upper(a,v){if(a.op==="∧")return Math.min(upper(a.l,v),upper(a.r,v));if(a.op==="∨")return Math.max(upper(a.l,v),upper(a.r,v));if(a.op==="≤"&&a.l.v===v&&a.r.n!==undefined)return a.r.n;if(a.op==="="&&a.l.v===v&&a.r.n!==undefined)return a.r.n;if(a.op==="="&&a.r.v===v&&a.l.n!==undefined)return a.l.n;return Infinity;}
function form(a){if(a.op==="=")return diff(a);if(a.op==="≤")return add(affine(a.r),scale(affine(a.l),-1));throw Error("nonlinear bound premise");}
function combination(z,terms){
 let f={};
 for(const[h,w]of Object.entries(terms)){
  if(h.startsWith("Nat:")){const v=h.slice(4);if(w<0||!z.names.includes(v))throw Error("Nat certificate");f=add(f,{[v]:w});}
  else if(h.startsWith("Upper:")){const[,p,v]=h.split(":"),u=upper(z.hyps[p].ast,v);if(w<0||!Number.isFinite(u))throw Error("upper certificate");f=add(f,scale({$:u,[v]:-1},w));}
  else{const a=z.hyps[h]?.ast;if(!a||(a.op!=="="&&w<0))throw Error("invalid certificate premise");f=add(f,scale(form(a),w));}
 }return clean(f);
}
const scalars=[];
for(const d of I.domains){
 const z=inf(d.name),bounds={};
 ok(d.name+" exact variables",JSON.stringify(z.names)===JSON.stringify(Object.keys(d.bounds)));
 for(const[v,c]of Object.entries(d.bounds)){
  const f=combination(z,c.terms),target=clean({$:c.numerator,[v]:-c.denominator});
  ok(d.name+" complete domain "+v,U.json(f)===U.json(target)&&c.denominator>0&&Math.floor(c.numerator/c.denominator)===c.upper,{certificate:c,derived:f});
  bounds[v]=c.upper;
 }
 let tested=0;const rows=[];
 function walk(p,r){if(p===z.names.length){tested++;if(Object.values(z.hyps).every(h=>ev(h.ast,r))){if(!ev(z.result,r))throw Error("counterexample "+d.name+" "+JSON.stringify(r));rows.push({...r});}return;}const n=z.names[p];for(let x=0;x<=bounds[n];x++)walk(p+1,{...r,[n]:x});}
 walk(0,{});
 ok(d.name+" complete new implication",rows.length>0,{tested,satisfying:rows.length});
 scalars.push({name:d.name,source_type:z.s.source_type,bounds,certificates:d.bounds,tested,satisfying_rows:rows});
}
ok("six new scalar contracts only",scalars.length===6&&!scalars.some(s=>/^zero_back_/.test(s.name)));
const firstRows=scalars.find(s=>s.name==="two_four_kj_inverse").satisfying_rows;
ok("two exact K/J alternatives",U.json(firstRows)===U.json([{k:2,j:4,jn:0,kb:0},{k:4,j:9,jn:1,kb:1}]));
const fs=scalars.find(x=>x.name==="nine_previous_four").satisfying_rows,as=scalars.find(x=>x.name==="thirteen_fourteen_previous_five").satisfying_rows,es=scalars.find(x=>x.name==="nine_ten_previous_thirteen").satisfying_rows,joined=[];
for(const f of fs)for(const a of as)for(const e of es)if(f.a===a.a&&a.e===e.e)joined.push({f:f.f,a:f.a,e:a.e,d:e.d,nextlow:[f.fn,a.an,e.en],back:[f.fb,a.ab,e.eb],after:[f.fbn,a.abn,e.ebn]});
ok("eight exact correlated new growing states",joined.length===8);
ok("three projected F/A/E/D rows",JSON.stringify([...new Set(joined.map(r=>[r.f,r.a,r.e,r.d].join(",")))])===JSON.stringify(["9,13,9,3","9,13,9,4","9,14,10,5"]));
ok("following A bit remains free",joined.every(r=>joined.some(t=>t.f===r.f&&t.a===r.a&&t.e===r.e&&t.d===r.d&&t.after[0]===r.after[0]&&t.after[2]===r.after[2]&&t.after[1]===1-r.after[1])));
ok("following E bit remains free in E10",new Set(joined.filter(r=>r.e===10).map(r=>r.after[2])).size===2);
ok("output2 exact actual matched phase",U.json(scalars.find(s=>s.name==="matched_three_two_inverse").satisfying_rows)===U.json([{m:9,h:1,mn:1,mb:0,mbn:0}]));


const contracts={};for(const m of S.matchAll(/^private theorem (\w+)/gm))contracts[m[1]]=U.signature(S,m[1]);
const calls=[],projections=[],argumentTypes=[],simpaRecords=[],finalFields=[];
function flatten(t,op="and"){const a=[];while(t.op===op){a.push(t.l.raw);t=t.r;}a.push(t.raw);return a;}
const frames=[
 {functions:{k:"N",j:"N",c:"N",b:"N",f:"N"},frame:{L_k:0,L_j:1,L_c:1,L_b:0,B_k:0,B_j:0,B_c:0,B_b:1,Out_k:"Val_j",Out_j:"Val_c",Out_c:"Val_b",Out_b:"Val_f"}},
 {functions:{f:"N",a:"(N+1)",e:"(N+2)",d:"(N+3)"},frame:{L_f:0,L_a:0,L_e:1,Prev_f:4,Prev_a:5,Prev_e:13,BPrev_f:0,BPrev_a:0,BPrev_e:1,Out_f:"Val_a",Out_a:"Val_e",Out_e:"Val_d"}},
 {functions:{q:"L",w:"L"},frame:{L_q:"h",Prev_q:"3+9*h",BPrev_q:"h",Out_q:2,Val_w:2}}
];
for(let p=0;p<sigs.length;p++){
 const sig=sigs[p],name=I.expected.names[p],decl=U.decl(S,name),ds=U.signature(decl,name),body=decl.slice(ds.end+5),main=p===1?body.slice(0,body.indexOf("  have hCases :")):body,ctx={},local=[];
 for(const g of groups(sig))for(const n of g.names)ctx[n]=g.type;
 for(const m of main.matchAll(/rcases\s+([A-Za-z0-9_']+)\s+with\s+⟨([^⟩]+)⟩/g)){
  const names=m[2].split(",").map(x=>x.trim()),fields=flatten(tree(ctx[m[1]]));ok(name+" rcases "+m[1],names.length===fields.length);names.forEach((n,i)=>ctx[n]=fields[i]);
 }
 for(const[n,c]of Object.entries(contracts)){
  const re=new RegExp("\\b"+n+"\\b","g");let m;
  while((m=re.exec(main))){
   const args=parseTerms(main.slice(m.index+n.length),c.names.length);
   ok(name+" full call "+n+" @"+m.index,args.length===c.names.length&&!args.some(x=>/^(have|exact|rcases|refine|end)$/.test(x)));
   const r={public:name,callee:n,position:m.index,arguments:args};calls.push(r);local.push(r);
   const head=/have\s+([A-Za-z0-9_']+)\s*:=\s*$/.exec(main.slice(0,m.index));
   if(head)ctx[head[1]]=U.replaceNames(c.returnType,Object.fromEntries(c.names.map((n,j)=>[n,args[j]])));
  }
 }
 for(const m of body.matchAll(/have\s+([A-Za-z0-9_']+)\s*:(?!=)\s*((?:(?!:=)[\s\S])*?)\s*:=/g))ctx[m[1]]=m[2].trim();
 function project(t,context=ctx){const m=/^([A-Za-z0-9_']+)((?:\.[12])*)$/.exec(t);if(!m||!(m[1]in context))throw Error("proof context "+name+" "+t);let q=tree(context[m[1]]);for(const x of m[2].split(".").filter(Boolean)){if(q.op!=="and")throw Error("projection "+t);q=x==="1"?q.l:q.r;}return q.raw;}
 for(const m of main.matchAll(/\b([A-Za-z0-9_']+)((?:\.[12])+)/g))projections.push({public:name,expression:m[0],type:project(m[0])});
 function atomize(t){
  t=compact(t);const list=[];for(const[q,w]of Object.entries(frames[p].functions))list.push(
   ["backCarry"+q+w+"(i+1)","BNext_"+q],["backCarry"+q+w+"(i-1)","BPrev_"+q],["backCarry"+q+w+"i","B_"+q],
   ["carry"+q+"(i+1)","LNext_"+q],["carry"+q+"i","L_"+q],["nextColumns"+q+w+"i","Out_"+q],[q+"(i-1)","Prev_"+q],[q+"i","Val_"+q]);
  list.sort((a,b)=>b[0].length-a[0].length);for(const[a,b]of list)t=t.split(a).join(b);return t;
 }
 function canon(t,extra={}){
  const frame=Object.fromEntries(Object.entries({...frames[p].frame,...extra}).map(([k,v])=>[k,typeof v==="number"?{n:v}:expr(v)]));
  function norm(a){if(a.n!==undefined)return a;if(a.v!==undefined)return frame[a.v]||a;const l=norm(a.l),r=norm(a.r);if(l.n!==undefined&&r.n!==undefined&&["+","*","-"].includes(a.op))return{n:ev({...a,l,r},{})};if(a.op==="+"&&l.n===0)return r;if(a.op==="+"&&r.n===0)return l;if(a.op==="*"&&(l.n===0||r.n===0))return{n:0};if(a.op==="*"&&l.n===1)return r;if(a.op==="*"&&r.n===1)return l;return{op:a.op,l,r};}
  return U.json(norm(expr(atomize(t))));
 }
 for(const c of local.filter(x=>!["column_constraints","growing_balance","nongrowing_balance","back_bit"].includes(x.callee))){
  const sg=contracts[c.callee],map=Object.fromEntries(sg.names.map((n,j)=>[n,c.arguments[j]]));
  for(const g of groups(sg).filter(g=>g.type!=="Nat"))for(const n of g.names){
   const expected=U.replaceNames(g.type,map),actual=project(map[n]);ok(name+" scalar premise "+c.callee+"."+n,canon(expected)===canon(actual));
   argumentTypes.push({public:name,callee:c.callee,binder:n,argument:map[n],expected,actual});
  }
 }
 for(const m of main.matchAll(/have\s+([A-Za-z0-9_']+)\s*:(?!=)\s*((?:(?!:=)[\s\S])*?)\s*:= by\s*\n\s*simpa only \[([^\]]*)\] using ([A-Za-z0-9_'.]+)/g)){
  const expected=m[2].trim(),actual=project(m[4]),extra=m[3].includes("kRow.1")?{LNext_k:0}:{};
  if(m[3].includes("kRow.1"))ok("kEq exact derived zero carry",canon(project("kRow.1"))===canon("carry k (i+1)=0"));
  ok(name+" typed simp "+m[1],canon(expected,extra)===canon(actual,extra));simpaRecords.push({public:name,name:m[1],target:expected,source:m[4],source_type:actual,simp:m[3]});
 }
 ok(name+" no broad public omega",!/\bomega\b/.test(body));


 if(p===1){
  const cases=flatten(tree(project("eRow.2")),"or"),returnCases=flatten(tree(ctx.hCases),"or"),region=body.slice(body.indexOf("    rcases eRow.2 with")),blocks=region.split("\n    · have hA :").slice(1);
  ok("three explicit E branches",cases.length===3&&returnCases.length===3&&blocks.length===3);
  for(let n=0;n<3;n++){
   const q={...ctx,hCase:cases[n],hA:"a i="+(n===2?14:13),hFB:"backCarry f N i="+(n===2?1:0)},block="    · have hA :"+blocks[n];
   ok("branch"+n+" A declaration",block.includes("a i="+(n===2?14:13)+" := by"));
   ok("branch"+n+" same shift simp",block.includes("simpa only [hCase.1] using aRow.2.2.1.symm"));
   ok("branch"+n+" backF cancellation",block.includes("13+backCarry f N i=13+"+(n===2?1:0))&&block.includes("simpa only [hA] using fRow.2.2.symm")&&block.includes("exact Nat.add_left_cancel hEq"));
   const tm=/exact Or\.in(?:l|r)[\s\S]*?⟨([^⟩]+)⟩/.exec(block);if(!tm)throw Error("branch tuple");
   const args=tm[1].split(",").map(x=>x.trim()),fields=flatten(tree(returnCases[n]));
   ok("branch"+n+" entire row tuple",args.length===fields.length);
   for(let j=0;j<args.length;j++){const actual=project(args[j],q);ok("branch"+n+" result "+j,canon(actual)===canon(fields[j]));finalFields.push({public:name,branch:n,argument:args[j],expected:fields[j],actual});}
   for(const m of block.matchAll(/\b(hCase)((?:\.[12])+)/g))projections.push({public:name,branch:n,expression:m[0],type:project(m[0],q)});
  }
  ok("A bounds only actual bit",body.includes("rw [fRow.2.2]")&&body.includes("Nat.add_le_add_left (Nat.zero_le _) 13")&&body.includes("Nat.add_le_add_left hFCol.2.2.2.1 13"));
 }
 if(p<2){
  const fin=/exact\s+⟨([^⟩]+)⟩\s*$/.exec(body);if(!fin)throw Error("final tuple");
  const args=fin[1].split(",").map(x=>x.trim()),fields=flatten(tree(sig.returnType));ok(name+" all final fields",args.length===fields.length);
  for(let j=0;j<args.length;j++){const actual=project(args[j]);ok(name+" final field "+j,canon(actual)===canon(fields[j]));finalFields.push({public:name,argument:args[j],expected:fields[j],actual});}
 }else{
  const c=local.find(x=>x.callee==="matched_three_two_inverse"),sg=contracts[c.callee],rt=U.replaceNames(sg.returnType,Object.fromEntries(sg.names.map((n,j)=>[n,c.arguments[j]])));
  ok(name+" complete inverse result",canon(rt)===canon(sig.returnType));finalFields.push({public:name,argument:c.callee,actual:rt,expected:sig.returnType});
 }
}
ok("25 complete private applications",calls.length===25);
ok("60 exact scalar proof arguments",argumentTypes.length===60);
ok("full23 explicit current frame",sigs[0].source_type.includes("carry k i=0 ∧ carry j i=1 ∧ carry c i=1 ∧ carry b i=0")&&sigs[0].source_type.includes("backCarry b N i=1"));
ok("full23 no positivity or F admissibility added",!sigs[0].source_type.includes("0<i")&&!sigs[0].source_type.includes("Admissible N f"));
ok("full21 previous4/5/13",sigs[1].source_type.includes("f (i-1)=4 ∧ a (i-1)=5 ∧ e (i-1)=13"));
ok("full21 only three admissibilities",groups(sigs[1]).filter(g=>g.type.startsWith("Admissible")).length===3);
ok("full11 derives phase",sigs[2].names.length===11&&!sigs[2].names.includes("hH")&&sigs[2].returnType.startsWith("h=1"));
ok("no palindrome or actual orbit caller",sigs.every(s=>!/Palindrome|orbit196|Canonical|DoubleLowGuard/.test(s.source_type)));
ok("no new after-carry hypothesis",sigs.every(s=>!groups(s).some(g=>/backCarry[\s\S]*\(i\+1\)/.test(g.type))));
ok("no old mathematics replay",I.activity.old_math_replay===0&&I.activity.prior_peer_replay===0&&I.activity.old_census===0);
findings.push(
"Full23/21/11 preserve every explicit width, SAME map and current carry field; no actual caller or global occurrence is introduced.",
"Seven private declarations are literal reviewed upstream54 copies. Its three nongrowing scalar proofs are reused, not reclassified or executed.",
"Six new small Nat scalar statements are parsed from the generated source and checked over complete domains certified by their exact hypotheses.",
"Every domain has a nonnegative affine bound certificate, including natural nonnegativity and source-derived logical upper bounds.",
"The reflected-B=1 balance forces B-after=1 and F=9 while retaining the old C=B=9 chain.",
"K/J ports are exactly(2,4,nextJ0,afterK0) or(4,9,nextJ1,afterK1), with all stated common outgoing carries.",
"Three growers after previous4/5/13 give A13/14,E9/10,D3/4/5 with exact carry correlations.",
"All eight necessary local growing states remain; following A is free and following E remains free in the E10/D5 row.",
"The output2 inverse derives phaseh1 and M9/nextlow1/back0/after0 from the SAME matched map, without redoing output4 transport.",
"All25 private calls and60 scalar proof arguments preserve the full exact interfaces.",
"Collected conjunction projections and typed simp bridges are checked against instantiated source types.",
"All three case tuples are checked separately, including A and the Nat.add_left_cancel proof of the F reflected bit.",
"Public proofs contain no broad omega step; new arithmetic is isolated in four- or five-natural private lemmas.",
"Three complete imported examples apply all55 arguments and contain all three qualified axiom queries; source has three queries.",
"Current i<N room and0<i remain explicit where needed; no following room or tail hypothesis is invented.",
"Necessary local states do not establish finite-word realization or actual196 ancestry; independent/native approval remains pending.",
"Root retains column20 computation and Direct386 sole actual24 ownership. No actual24 source is edited.",
"Code/input are saved before the new author executions; runtime-reset and rejected transport history do not change candidate bytes."
);
return U.json({schema:"p196-support240-author-review-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",source:I.pins.source,audit:I.pins.audit,checks:checks.length,findings:findings.length,check_results:checks,findings_detail:findings,arities:I.expected.arities,source_queries:3,audit_queries:3,new_scalar_contracts:scalars,growing_necessary_rows:joined,call_records:calls,projection_records:projections,scalar_argument_types:argumentTypes,typed_simp_records:simpaRecords,final_fields:finalFields,literal_reuse:{source:BI.parent_pin,peer:BI.parent_review,replayed:false},source_corrections:0,audit_corrections:0,author_checker_corrections:I.author_checker_history.entries,activity:I.activity,recovery:I.recovery});
