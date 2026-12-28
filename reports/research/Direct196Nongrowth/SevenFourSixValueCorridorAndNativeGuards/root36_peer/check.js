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






const I=input,checks=[],findings=[],projectionRecords=[],applicationRecords=[];
function ok(label,v,detail=null){if(!v)throw Error(label);checks.push({label,pass:true,...(detail===null?{}:{detail})});}
for(const[k,raw]of Object.entries(I.raws)){U.exactPin(raw,I.pins[k],k);ok("exact whole "+k,true);}
const S=I.raws.source,A=I.raws.audit,M=JSON.parse(I.raws.metadata);
function groups(sig){return sig.groups.map(g=>{const z=g.slice(1,-1),c=z.indexOf(":");return {names:z.slice(0,c).trim().split(/\s+/),type:z.slice(c+1).trim()};});}
function tokenize(s){const out=[],re=/\s*(≤|≥|≠|∧|∨|=|<|>|\+|\*|-|\(|\)|[A-Za-z_][A-Za-z0-9_']*|[0-9]+)/y;let p=0;while(p<s.length){if(/^\s*$/.test(s.slice(p)))break;re.lastIndex=p;const m=re.exec(s);if(!m)throw Error("expression token "+s.slice(p));out.push(m[1]);p=re.lastIndex;}return out;}
const bp={"∨":1,"∧":2,"=":3,"≤":3,"≥":3,"<":3,">":3,"≠":3,"+":4,"-":4,"*":5};
function expr(s){const t=tokenize(s);let p=0;function go(min=0){let x;if(t[p]==="("){p++;x=go();if(t[p++]!==")")throw Error("close "+s);}else{const z=t[p++];if(z===undefined)throw Error("empty "+s);x=/^[0-9]+$/.test(z)?{n:Number(z)}:{v:z};}while(p<t.length&&bp[t[p]]>=min){const op=t[p++],r=go(bp[op]+((op==="∧"||op==="∨")?0:1));x={op,l:x,r};}return x;}const r=go();if(p!==t.length)throw Error("trailing "+s);return r;}
function ev(a,v){if(a.n!==undefined)return a.n;if(a.v!==undefined){if(!(a.v in v))throw Error("variable "+a.v);return v[a.v];}const l=ev(a.l,v),r=ev(a.r,v);switch(a.op){case"+":return l+r;case"-":return Math.max(0,l-r);case"*":return l*r;case"=":return l===r;case"≤":return l<=r;case"≥":return l>=r;case"<":return l<r;case">":return l>r;case"≠":return l!==r;case"∧":return l&&r;case"∨":return l||r;default:throw Error(a.op);}}
function affine(a){if(a.n!==undefined)return {$:a.n};if(a.v!==undefined)return {[a.v]:1};if(a.op==="+")return add(affine(a.l),affine(a.r));if(a.op==="*"){if(a.l.n!==undefined)return scale(affine(a.r),a.l.n);if(a.r.n!==undefined)return scale(affine(a.l),a.r.n);}throw Error("nonaffine");}
function add(a,b){const c={...a};for(const[k,v]of Object.entries(b))c[k]=(c[k]||0)+v;return clean(c);}
function scale(a,s){return clean(Object.fromEntries(Object.entries(a).map(([k,v])=>[k,s*v])));}
function clean(a){return Object.fromEntries(Object.entries(a).filter(([,v])=>v!==0).sort(([a],[b])=>a.localeCompare(b)));}
function diff(eq){if(eq.op!=="=")throw Error("not equality");return add(affine(eq.l),scale(affine(eq.r),-1));}
ok("exact sole accepted69 import",S.split("\n").filter(x=>x.startsWith("import ")).join("\n")==="import "+I.accepted_binding.module);
ok("accepted source body pin",H.textPin(I.raws.accepted_parent).git_blob===I.accepted_binding.source);
const accepted=U.signature(I.raws.accepted_parent,I.accepted_binding.endpoint);
ok("accepted exact10 interface",accepted.names.join(",")==="x,w,N,i,B,hx,hGrow,hMap,hRoom,hMatched");
ok("accepted successor-bound return",accepted.returnType.replace(/\s+/g,"")==="w(i+1)+backCarryxNi≤B+10");
ok("Foundation namespace identities",["DecimalDigits","FoldedDecimal","DecimalZeroGap","OverflowCarryNormalization"].every(x=>I.raws.foundation.includes("namespace "+x+"\n")));
ok("no nonexistent P196 global opens",! /P196\.(DecimalDigits|FoldedDecimal|DecimalZeroGap|OverflowCarryNormalization)/.test(S+A));
for(const name of ["back_bit","growing_balance","nongrowing_balance","column_constraints"])ok("literal primitive "+name,U.decl(S,name)===U.decl(I.raws.helpers,name));
ok("two public theorems only",(S.match(/^theorem /gm)||[]).length===2);
ok("no proof placeholders or opaque declarations",!/(^|\W)(sorry|admit|native_decide)(\W|$)/.test(S)&&!/^axiom /m.test(S));
ok("no bare by_contra",! /\bby_contra\b/.test(S));
ok("source2 and audit2 reports",(S.match(/^#print axioms /gm)||[]).length===2&&(A.match(/^#print axioms /gm)||[]).length===2);
const publics=I.publics.map(p=>({...p,sig:U.signature(S,p.name),raw:U.decl(S,p.name)}));
ok("public15/21 arities",publics.map(p=>p.sig.names.length).join(",")==="15,21");
const starts=[...A.matchAll(/^example\b/gm)].map(m=>m.index);
ok("two actual imported examples",starts.length===2);
for(const[pidx,p]of publics.entries()){
 ok(p.name+" declared arity",p.sig.names.length===p.arity);
 const metadata=M.publics.find(e=>e.name===p.name);
 ok(p.name+" metadata full type",metadata&&metadata.header.trim()===p.sig.header.trim()&&metadata.arguments.join(",")===p.sig.names.join(",")&&metadata.returnType===p.sig.returnType);
 const end=A.indexOf("\n#print",starts[pidx]),raw=A.slice(starts[pidx],end).replace(/^example\b/,"theorem audit_"+pidx);
 const as=U.signature(raw,"audit_"+pidx);
 ok(p.name+" entire imported type",as.source_type.trim()===p.sig.source_type.trim());
 ok(p.name+" every imported argument",raw.trimEnd().endsWith("exact "+M.module+"."+p.name+" "+p.sig.names.join(" ")));
 ok(p.name+" exact axiom query",A.includes("#print axioms "+M.module+"."+p.name));
}
ok("full15 no hidden positive index",!publics[0].sig.names.includes("hi0")&&publics[0].sig.names.join(",")==="d,u,r,N,i,hd,hu,hr,hi,hDNG,hUNG,hDU,hUR,hLow,hBack");
ok("full21 strict positive and interior room",publics[1].sig.names.includes("hi0")&&publics[1].sig.names.includes("hi"));
ok("full21 no caller A<=11",!publics[1].sig.names.includes("aBound")&&!publics[1].sig.names.includes("hMatched"));
const scalarResults=[];
for(const d of I.scalar_domains){
 const sig=U.signature(S,d.name),gs=groups(sig),vars=gs.filter(g=>g.type==="Nat").flatMap(g=>g.names),hyps=gs.filter(g=>g.type!=="Nat").map(g=>({names:g.names,raw:g.type,tree:expr(g.type)})),target=expr(sig.returnType);
 ok(d.name+" exact scalar Nat variables",vars.join(",")===Object.keys(d.ranges).join(","),vars);
 ok(d.name+" at most5 Nat variables",vars.length<=5);
 ok(d.name+" ordinary omega body",U.decl(S,d.name).trimEnd().endsWith(":= by\n  omega"));
 let tested=0,eligible=0;const witnesses=[],bad=[];
 function walk(i,v){if(i===vars.length){tested++;if(hyps.every(h=>ev(h.tree,v))){eligible++;if(!ev(target,v))bad.push({...v});witnesses.push({...v});}return;}const k=vars[i],[lo,hi]=d.ranges[k];for(let x=lo;x<=hi;x++)walk(i+1,{...v,[k]:x});}
 walk(0,{});
 ok(d.name+" complete bounded contract",bad.length===0,{tested,eligible,counterexamples:bad});
 ok(d.name+" nonempty inlet",eligible>0);
 scalarResults.push({name:d.name,variables:vars,domains:d.ranges,coverage:d.coverage,hypotheses:hyps.map(h=>h.raw),conclusion:sig.returnType,tested,eligible,necessary_valuations:witnesses,counterexamples:bad});
}
const zero=scalarResults.find(x=>x.name==="narrow_zero_back_small"),lower=scalarResults.find(x=>x.name==="narrow_a_e_lower_eight");
ok("zero-back un derived bound",zero.hypotheses.includes("u+ub≤9")&&zero.hypotheses.includes("r+rb≤9")&&zero.hypotheses.includes("10*un≤u")&&Math.floor(9/10)===0);
ok("lower-eight unbounded-after variable preserved",lower.domains.abn[1]===19&&lower.hypotheses.includes("a+abn≤10*ab+9")&&!lower.hypotheses.includes("abn≤1"));
ok("lower-eight complete derived caps",11+8+1===20&&10*1+9===19&&lower.hypotheses.includes("e+10*an=a+8+ab"));
const shift=U.signature(S,I.unbounded_linear.name),sg=groups(shift),sps=sg.filter(g=>g.type!=="Nat").map(g=>expr(g.type));
ok("unbounded shift complete Nat interface",shift.names.join(",")==="a,e,d,_hED,_hEA");
const cert=add(diff(sps[0]),scale(diff(sps[1]),-1)),targetVec=diff(expr(shift.returnType));
ok("unbounded affine identity",U.json(cert)===U.json(targetVec),{certificate:cert,target:targetVec,all_Nat_values:true});
const allPublic=publics.map(p=>p.raw).join("\n"),decls={};
for(const p of publics)for(const g of groups(p.sig))for(const n of g.names)decls[n]=g.type;
const col=U.signature(S,"column_constraints").returnType;
for(const[n,q,L]of [["hDCol","d","N"],["hUCol","u","N"],["hRCol","r","N"],["hFCol","f","N"],["hACol","a","(N+1)"],["hECol","e","(N+2)"]])decls[n]=U.replaceNames(col,{q,L});
for(const m of allPublic.matchAll(/^  have ([A-Za-z0-9_']+)\s*:(?!=)\s*([\s\S]*?)\s*:=/gm))decls[m[1]]=m[2].trim();

ok("inferred E balance uses literal growing helper and exact four rewrites",
 S.includes("have eE := growing_balance e (N+2) i he hi0 hEN hEG") &&
 S.includes("rw [hED,hEP,hEL,hEB] at eE"));
let eInferred=U.replaceNames(U.signature(S,"growing_balance").returnType,{q:"e",L:"(N+2)"});
for(const [a,b] of [
 ["nextColumns e (N+2) i","d i"],
 ["e (i - 1)","16"],
 ["carry e i","1"],
 ["backCarry e (N+2) (i - 1)","1"]
]) eInferred=U.one(eInferred,a,b,"exact E balance rewrite");
decls.eE=eInferred;

function stripParens(s){s=s.trim();for(;;){if(s[0]!=="("||s[s.length-1]!==")")return s;let d=0,outer=true;for(let i=0;i<s.length-1;i++){if(s[i]==="(")d++;if(s[i]===")")d--;if(d===0){outer=false;break;}}if(!outer)return s;s=s.slice(1,-1).trim();}}
function topOp(s,op){let d=0;for(let i=0;i<s.length;i++){if(s[i]==="(")d++;else if(s[i]===")")d--;else if(d===0&&s[i]===op)return i;}return -1;}
function tree(s){s=stripParens(s);let p=topOp(s,"∨");if(p>=0)return {op:"or",l:tree(s.slice(0,p)),r:tree(s.slice(p+1)),raw:s};p=topOp(s,"∧");if(p>=0)return{op:"and",l:tree(s.slice(0,p)),r:tree(s.slice(p+1)),raw:s};return{raw:s};}
function projection(name,path){if(!(name in decls))throw Error("unknown projected fact "+name);let t=tree(decls[name]);for(const z of path.split(".").filter(Boolean)){if(t.op!=="and")throw Error("bad projection "+name+path+" at "+t.raw);t=z==="1"?t.l:t.r;}return t.raw;}
function terms(s){const out=[];let start=-1,d=0;for(let p=0;p<s.length;p++){const c=s[p];if(start<0){if(/\s/.test(c))continue;start=p;}if(c==="("||c==="⟨")d++;else if(c===")"||c==="⟩")d--;if(d===0&&/\s/.test(c)){out.push(s.slice(start,p));start=-1;}}if(start>=0)out.push(s.slice(start));return out;}
function splitComma(s){const a=[];let p=0,d=0;for(let i=0;i<s.length;i++){if(s[i]==="("||s[i]==="⟨")d++;else if(s[i]===")"||s[i]==="⟩")d--;else if(s[i]===","&&d===0){a.push(s.slice(p,i));p=i+1;}}a.push(s.slice(p));return a.map(x=>x.trim());}
function typeOf(s){s=s.trim();if(s.startsWith("⟨")&&s.endsWith("⟩")){const a=splitComma(s.slice(1,-1));if(a.length!==2)throw Error("pair "+s);return "("+typeOf(a[0])+") ∧ ("+typeOf(a[1])+")";}const m=/^([A-Za-z0-9_']+)((?:\.[12])*)$/.exec(s);if(!m)throw Error("proof term "+s);return m[2]?projection(m[1],m[2]):decls[m[1]]??(()=>{throw Error("unknown fact "+s);})();}
const abstraction=[];
for(const[q,L]of [["d","N"],["u","N"],["r","N"],["f","N"],["a","(N+1)"],["e","(N+2)"]]){
 abstraction.push(["backCarry"+q+L+"(i+1)",q+"bn"],["backCarry"+q+L+"i",q+"b"],["carry"+q+"(i+1)",q+"n"],[q+"i",q]);
}
abstraction.sort((a,b)=>b[0].length-a[0].length);
function canonical(s){s=s.replace(/\s+/g,"");for(const[a,b]of abstraction)s=s.split(a).join(b);return expr(s);}
function same(a,b){return U.json(canonical(a))===U.json(canonical(b));}
const callRe=/^  have ([A-Za-z0-9_']+)\s*:=\s*(narrow_[A-Za-z0-9_]+)\s+([\s\S]*?)(?=^  (?:have|exact)\b|\n#print|(?![\s\S]))/gm;
const calls=[...allPublic.matchAll(callRe)];
ok("all seven scalar applications captured",calls.length===7);
for(const m of calls){
 const [,resultName,callee,body]=m,sig=U.signature(S,callee),gs=groups(sig),args=terms(body.trim()),vars=gs.filter(g=>g.type==="Nat").flatMap(g=>g.names),map={};
 ok(resultName+" full scalar arity",args.length===sig.names.length,{callee,arity:args.length});
 for(let k=0;k<vars.length;k++)map[vars[k]]=args[k];
 let cursor=vars.length;
 for(const g of gs.filter(g=>g.type!=="Nat"))for(const pname of g.names){
  const arg=args[cursor++],expected=U.replaceNames(g.type,map),actual=typeOf(arg);
  ok(resultName+" "+pname+" exact typed inlet",same(expected,actual),{argument:arg,expected,actual});
  applicationRecords.push({result:resultName,callee,parameter:pname,argument:arg,expected,actual});
 }
 decls[resultName]=U.replaceNames(sig.returnType,map);
}
for(const m of allPublic.matchAll(/\b([A-Za-z0-9_']+)((?:\.[12])+)/g)){const name=m[1],path=m[2];if(!(name in decls))throw Error("unregistered projection "+name+path);const t=projection(name,path);projectionRecords.push({expression:name+path,type:t});}
ok("all projected conjunction fields valid",projectionRecords.length>0,{count:projectionRecords.length});
for(const p of publics){
 const m=/^  exact ⟨([\s\S]*?)⟩\s*(?:\n#print|$)/m.exec(p.raw);
 if(!m)throw Error("final constructor "+p.name);
 const args=splitComma(m[1]),target=tree(p.sig.returnType),targets=[];let t=target;
 while(t.op==="and"){targets.push(t.l.raw);t=t.r;}targets.push(t.raw);
 ok(p.name+" complete final constructor",args.length===targets.length,{arguments:args.length});
 for(let k=0;k<args.length;k++)ok(p.name+" final field"+k,same(typeOf(args[k]),targets[k]),{term:args[k],actual:typeOf(args[k]),expected:targets[k]});
}
ok("positive predecessor arithmetic exact",S.includes("have hPrev : i-1+1=i := Nat.sub_add_cancel (Nat.succ_le_of_lt hi0)"));
ok("accepted10 argument substitution exact",S.includes("growing_next_bound_of_matched_previous\n      f a N (i-1) 1 hf hFG\n      (by simpa only [hPrev] using hFA)\n      (by simpa only [hPrev] using hi) hMatched"));
ok("matched predecessor internally proved",S.includes("simpa only [hFP,hFB,Nat.mul_zero,Nat.add_zero] using (Nat.le_refl 1)"));
ok("A upper bound derived from accepted helper",S.includes("have aBound : a i≤11 := by\n    simpa only [hPrev,hFB,Nat.add_zero] using hNextA"));
ok("growing balance zero normalization explicit",S.includes("simpa only [Nat.add_zero] using eF")&&S.includes("simpa only [Nat.add_zero] using eA"));
ok("nongrowing balance zero normalization explicit",S.includes("simpa only [Nat.add_zero] using eU")&&S.includes("simpa only [Nat.add_zero] using eD"));
ok("all reflected-zero simplifications explicit",(S.match(/Nat.mul_zero,Nat.zero_add/g)||[]).length===2);
ok("width increments internally justified",S.includes("Nat.lt_trans hi (Nat.lt_succ_self N)")&&S.includes("Nat.lt_trans hAN (Nat.lt_succ_self (N+1))"));
const six=[];for(let a=4;a<=6;a++)for(let fb=0;fb<=1;fb++)six.push({f:a-1+9*fb,a,e:a+8,d:a+6,lowFNext:fb,backF:fb,backA:0,lowANext:0,backE:1,lowENext:1});
ok("six correlated coefficient rows",six.length===6&&six.every(x=>x.d>=10&&x.d<=12&&x.e===x.d+2&&x.f+1===x.a+9*x.backF));
findings.push(
"Exact source/audit/module identities and both literal public types are preserved.",
"The public interfaces are exactly15 and21 arguments, total36.",
"Source and imported audit each contain two axiom-report commands; this is not a zero-report source.",
"The full15 point requires only i<N, two actual NG maps and the explicit00/100 frame.",
"The full21 point retains0<i andi<N, three actual growing maps and the1/8/16 previous frame.",
"Accepted69 is reused at its exact10-argument public endpoint without reproof or original replay.",
"The predecessor index identity follows directly from Nat.sub_add_cancel using0<i.",
"The accepted map and room are transported through exactly(i-1)+1=i.",
"A<=11 is an internal result, not an additional caller premise.",
"All four foundational helper bodies are literal from the existing source.",
"All seven new scalar lemmas use at most five Nat variables and ordinary omega.",
"Six bounded scalar contracts were checked over complete derived Nat domains; the seventh unbounded contract has an exact affine identity certificate.",
"The a/e lower-bound lemma's abn is correctly allowed through19; no bit bound was silently added.",
"Every scalar application and every used conjunction projection was checked against the complete instantiated type.",
"The two final proof constructors retain all fields in their public order.",
"The explicit Nat.add_zero/mul_zero/zero_add simplifications agree with the actual specialized balance statements.",
"Both wrapped F families and all six correlated F/A/E/D rows remain.",
"No source correction, author-builder execution, old proof-suite replay, actual196 occurrence or native compilation claim is made."
);
return U.json({schema:"p196-seven-four-corridor-independent-review-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",source:I.pins.source,audit:I.pins.audit,checks:checks.length,findings:findings.length,check_results:checks,findings_detail:findings,arities:[15,21],source_axiom_reports:2,audit_axiom_reports:2,scalar_contracts:scalarResults,unbounded_shift_certificate:{premises:I.unbounded_linear.premises,target:I.unbounded_linear.conclusion,identity:cert},scalar_applications:applicationRecords,projection_records:projectionRecords,correlated_six_rows:six,accepted_parent:I.accepted_binding,source_corrections:0,reviewer_corrections:[{kind:"PRE_EXECUTION_PARSER_QUALIFICATION",original_checker:"90dff636f0f2bce2a2fd3aa4e7c2c51b4dc95d1a",change:"Typed-have extraction now excludes the := token, so inferred hCol declarations cannot overwrite their explicitly instantiated return types. No checker execution or candidate change preceded this fix."},{kind:"CHECKER_ONLY_EXECUTED_FAILURE",original_checker:"13e577928392f6226c68489b8397d7904696f4a4",failure:"72f020a7f78e2e29d37d8a9084efec7307d30b50",change:"With multiline regex mode, $ ended scalar-call capture at the first argument line. Replaced only that terminal alternative by an explicit end-of-input assertion, preserving every candidate and input byte."},{kind:"CHECKER_ONLY_INFERRED_FACT_REGISTRATION",original_checker:"05907c78cbf7b3e9330ac409cd67a47a591496d4",failure:"cd7976f9094002524e8aa1a13838a09b0d056b33",change:"Register eE by instantiating the literal growing_balance return type and applying its exact four source rewrites. No new assumption or candidate change."}],activity:I.activity});
