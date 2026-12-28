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
      if(!stack.length && s.slice(i,i+2)===":=") { end=i; break; }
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







function gs(sig){return sig.groups.map(g=>{const z=g.slice(1,-1),i=z.indexOf(":");return{names:z.slice(0,i).trim().split(/\s+/),type:z.slice(i+1).trim()};});}
function terms(s,n=Infinity){const out=[];let i=0;while(i<s.length&&out.length<n){while(/\s/.test(s[i]||"")&&i<s.length)i++;if(i>=s.length)break;const start=i;if("([{⟨".includes(s[i])){const st=[s[i++]];const close={")":"(","]":"[","}":"{","⟩":"⟨"};while(st.length&&i<s.length){const c=s[i++];if("([{⟨".includes(c))st.push(c);else if(")]}⟩".includes(c)&&st.pop()!==close[c])throw Error("term delimiter");}}else while(i<s.length&&!/\s/.test(s[i]))i++;out.push(s.slice(start,i));}return out;}
function strip(s){s=s.trim();while(s[0]==="("&&s.at(-1)===")"){let d=0,whole=true;for(let i=0;i<s.length-1;i++){if(s[i]==="(")d++;if(s[i]===")")d--;if(d===0){whole=false;break;}}if(!whole)break;s=s.slice(1,-1).trim();}return s;}
function tree(s){s=strip(s);for(const[op,key]of[["→","implies"],["∨","or"],["∧","and"]]){let d=0;for(let i=0;i<s.length;i++){if(s[i]==="(")d++;else if(s[i]===")")d--;else if(d===0&&s[i]===op)return{op:key,l:tree(s.slice(0,i)),r:tree(s.slice(i+1)),raw:s};}}return{raw:s};}
function flatten(t,op="and"){const a=[];while(t.op===op){a.push(t.l.raw);t=t.r;}a.push(t.raw);return a;}
function tokens(s){const out=[],re=/\s*(→|∧|∨|≤|≥|≠|=|<|>|\+|-|\*|\(|\)|[A-Za-z_][A-Za-z0-9_'.]*|[0-9]+)/y;let i=0;while(i<s.length){if(!s.slice(i).trim())break;re.lastIndex=i;const m=re.exec(s);if(!m)throw Error("token "+s.slice(i));out.push(m[1]);i=re.lastIndex;}return out;}
const bp={"→":0,"∨":1,"∧":2,"=":3,"≤":3,"≥":3,"≠":3,"<":3,">":3,"+":4,"-":4,"*":5};
function ast(s){const a=tokens(s);let i=0;const atom=t=>t==="("||/^(?:[A-Za-z_]|[0-9])/.test(t||"");function go(min=0){let x;if(a[i]==="("){i++;x=go();if(a[i++]!==")")throw Error("close "+s);}else{const t=a[i++];if(t===undefined)throw Error("empty "+s);x=/^[0-9]+$/.test(t)?{n:Number(t)}:{v:t};}while(i<a.length){if(atom(a[i])&&6>=min){const r=go(7);x={op:"app",l:x,r};continue;}const p=bp[a[i]];if(p===undefined||p<min)break;const op=a[i++],r=go(p+(["→","∧","∨"].includes(op)?0:1));x={op,l:x,r};}return x;}const r=go();if(i!==a.length)throw Error("trailing "+s);return r;}


function norm(a,sub={},fuel=30){
 if(fuel<0)throw Error("substitution cycle");
 let x;
 if(a.n!==undefined||a.v!==undefined)x=a;
 else{
  const l=norm(a.l,sub,fuel),r=norm(a.r,sub,fuel);
  if(a.op==="+"){
   const parts=[],take=t=>{if(t.op==="+"){take(t.l);take(t.r);}else parts.push(t);};take(l);take(r);
   const n=parts.filter(t=>t.n!==undefined).reduce((z,t)=>z+t.n,0),rest=parts.filter(t=>t.n===undefined).sort((a,b)=>JSON.stringify(a).localeCompare(JSON.stringify(b)));
   if(n||!rest.length)rest.push({n});
   x=rest.reduce((a,b)=>a?{op:"+",l:a,r:b}:b,null);
  }else if(a.op==="*"&&l.n!==undefined&&r.n!==undefined)x={n:l.n*r.n};
  else if(a.op==="*"&&(l.n===0||r.n===0))x={n:0};
  else if(a.op==="*"&&l.n===1)x=r;
  else if(a.op==="*"&&r.n===1)x=l;
  else if(a.op==="-"&&l.n!==undefined&&r.n!==undefined)x={n:Math.max(0,l.n-r.n)};
  else if(a.op==="-"&&r.n===0)x=l;
  else if(a.op==="-"&&r.n!==undefined&&l.op==="+"&&l.r.n!==undefined&&l.r.n>=r.n)x=norm({op:"+",l:l.l,r:{n:l.r.n-r.n}},sub,fuel);
  else x={op:a.op,l,r};
 }
 const replacement=sub[JSON.stringify(x)];
 return replacement?norm(replacement,sub,fuel-1):x;
}
function canon(s,eqs=[]){const sub={};for(const e of eqs){const a=ast(e);if(a.op!=="=")throw Error("rewrite not equality "+e);sub[JSON.stringify(norm(a.l))]=a.r;}return JSON.stringify(norm(ast(s),sub));}
function value(a,v){if(a.n!==undefined)return a.n;if(a.v!==undefined){if(!(a.v in v))throw Error("unknown scalar "+a.v);return v[a.v];}const l=value(a.l,v),r=value(a.r,v);switch(a.op){case"+":return l+r;case"*":return l*r;case"-":return Math.max(0,l-r);case"=":return l===r;case"≤":return l<=r;case"≥":return l>=r;case"<":return l<r;case">":return l>r;case"≠":return l!==r;case"∧":return l&&r;case"∨":return l||r;case"→":return!l||r;default:throw Error("scalar op "+a.op);}}
function affine(a){if(a.n!==undefined)return{$:a.n};if(a.v!==undefined)return{[a.v]:1};if(a.op==="+")return plus(affine(a.l),affine(a.r));if(a.op==="*"&&a.l.n!==undefined)return scale(affine(a.r),a.l.n);if(a.op==="*"&&a.r.n!==undefined)return scale(affine(a.l),a.r.n);throw Error("not affine");}
function clean(a){return Object.fromEntries(Object.entries(a).filter(([,v])=>v!==0).sort(([a],[b])=>a.localeCompare(b)));}
function plus(a,b){const c={...a};for(const[k,v]of Object.entries(b))c[k]=(c[k]||0)+v;return clean(c);}
function scale(a,n){return clean(Object.fromEntries(Object.entries(a).map(([k,v])=>[k,v*n])));}
function form(a){if(a.op==="≤")return plus(affine(a.r),scale(affine(a.l),-1));if(a.op==="=")return plus(affine(a.l),scale(affine(a.r),-1));throw Error("bound premise");}
function bareDecl(source,name){let s=U.decl(source,name).trim();while(s.endsWith("-/")){const p=s.lastIndexOf("/--");if(p<0)break;s=s.slice(0,p).trim();}return s;}


const I=typeof input==="string"?JSON.parse(input):input,R=I.records;
const checks=[],findings=[],calls=[],projections=[],rewrites=[],linear_steps=[],certificate_records=[];
function ok(label,v,detail=null){if(!v)throw Error(label+" :: "+JSON.stringify(detail));checks.push({label,pass:true,...(detail===null?{}:{detail})});}
function raw(k){if(!R[k])throw Error("missing record "+k);return R[k].raw;}
function same(a,b){return JSON.stringify(a)===JSON.stringify(b);}
function compact(s){return s.replace(/\s+/g,"");}
function typeCanon(s){const t=strip(s),m=/^∀\s*([A-Za-z_][A-Za-z0-9_']*)\s*,([\s\S]*)$/.exec(t);return m?"forall:"+canon(m[2].replace(new RegExp("\\b"+m[1]+"\\b","g"),"bound_index")):canon(t);}
function eq(a,b){return typeCanon(a)===typeCanon(b);}
function inst(s,m){return s.replace(/\b[A-Za-z_][A-Za-z0-9_']*\b/g,x=>Object.hasOwn(m,x)?"("+m[x]+")":x);}
function environment(sig){return Object.fromEntries(gs(sig).flatMap(g=>g.names.map(n=>[n,g.type])));}
function bodyOf(s,n){const x=U.signature(s,n),d=U.decl(s,n);return d.slice(d.indexOf(":=",x.header.length-(x.start||0))).replace(/^:=\s*/,"");}
function mainBody(s,sig){return s.slice(sig.end+2,s.indexOf("\n#print axioms ",sig.end)).trim();}
function typed(src,n){const re=new RegExp("\\bhave "+U.esc(n)+"\\s*:\\s*"),m=re.exec(src);if(!m)throw Error("typed local "+n);return src.slice(m.index+m[0].length,src.indexOf(":=",m.index+m[0].length)).trim();}
function project(term,env){
 const [name,...steps]=term.split(".");if(!env[name])throw Error("projection base "+term);
 let x=tree(env[name]);for(const d of steps){if(x.op!=="and")throw Error("projection "+term);x=d==="1"?x.l:x.r;}
 projections.push({term,type:x.raw});return x.raw;
}
function infer(t,env){
 if(/^\w+(?:\.[12])+$/.test(t))return project(t,env);
 if(env[t])return env[t];
 const typ={carry:"(Nat → Nat) → Nat → Nat",backCarry:"(Nat → Nat) → Nat → Nat → Nat",nextColumns:"(Nat → Nat) → Nat → Nat → Nat",output:"(Nat → Nat) → Nat → Nat",backOutput:"(Nat → Nat) → Nat → Nat → Nat"};
 function go(x){if(x.n!==undefined)return"Nat";if(x.v!==undefined){if(env[x.v])return env[x.v];if(typ[x.v])return typ[x.v];if(/^\w+(?:\.[12])+$/.test(x.v))return project(x.v,env);throw Error("untyped "+x.v);}
 if(["+","-","*"].includes(x.op)){ok("Nat term "+JSON.stringify(x),eq(go(x.l),"Nat")&&eq(go(x.r),"Nat"));return"Nat";}
 if(x.op==="app"){const f=tree(go(x.l));if(f.op!=="implies"||!eq(go(x.r),f.l.raw))throw Error("application type "+t);return f.r.raw;}
 throw Error("infer "+JSON.stringify(x));}
 return go(ast(strip(t)));
}
function extractArgs(body,marker,callee,arity){
 const pos=body.indexOf(marker);ok("unique marker "+marker,pos>=0&&body.indexOf(marker,pos+marker.length)<0);
 const cp=body.indexOf(callee,pos);ok("callee "+marker,cp>=pos);
 return terms(body.slice(cp+callee.length),arity).map(t=>"([{⟨".includes(t[0])?t:t.replace(/\)+$/,""));
}
function typedCall(label,body,marker,callee,sig,expected,env,special={}){
 const got=extractArgs(body,marker,callee,sig.names.length);ok(label+" ordered full"+sig.names.length,same(got.map(compact),expected.map(compact)));
 const groups=gs(sig).flatMap(g=>g.names.map(n=>({n,t:g.type}))),sub={};
 for(let i=0;i<groups.length;i++){const g=groups[i],want=inst(g.t,sub),term=got[i];
  const actual=special[g.n]?special[g.n](term,want):infer(term,env);
  ok(label+" arg "+g.n,eq(actual,want),{term,expected:want,actual});sub[g.n]=strip(term);
 }
 const result=inst(sig.returnType,sub);calls.push({label,callee,arity:sig.names.length,args:got,result});return result;
}
function splitFacts(env,name,names){const xs=flatten(tree(env[name]));ok("destructure "+name,xs.length===names.length);names.forEach((n,i)=>env[n]=xs[i]);}
function constantBoundProof(expected,known){
 const x=norm(ast(expected)),k=norm(ast(known));
 if(x.op!=="≤")throw Error("bound expected");
 if(k.op==="="){
  if(same(x.l,k.l)&&x.r.n!==undefined&&k.r.n!==undefined)ok("closed upper proof",k.r.n<=x.r.n);
  else if(same(x.r,k.l)&&x.l.n!==undefined&&k.r.n!==undefined)ok("closed lower proof",x.l.n<=k.r.n);
  else throw Error("constant bound alignment");
 }else if(k.op==="≤"){
  if(same(x.l,k.l)&&x.r.n!==undefined&&k.r.n!==undefined)ok("weaker upper bound",k.r.n<=x.r.n);
  else if(same(x.r,k.r)&&x.l.n!==undefined&&k.l.n!==undefined)ok("weaker lower bound",x.l.n<=k.l.n);
  else if(!same(x,k))throw Error("bound alignment");
 }else throw Error("bound kind");
 return expected;
}
function atomLin(x){x=norm(x);if(x.n!==undefined)return x.n?{$:x.n}:{};if(x.v!==undefined||x.op==="app")return{[JSON.stringify(x)]:1};if(x.op==="+")return plus(atomLin(x.l),atomLin(x.r));if(x.op==="*"&&x.l.n!==undefined)return scale(atomLin(x.r),x.l.n);if(x.op==="*"&&x.r.n!==undefined)return scale(atomLin(x.l),x.r.n);throw Error("nonlinear source equation");}
function eqLinear(s,rs=[]){const a=JSON.parse(canon(s,rs));if(a.op!=="=")throw Error("equation required");return plus(atomLin(a.l),scale(atomLin(a.r),-1));}
function normalizedLocal(label,body,name,from,rs,env){
 const to=typed(body,name);ok(label,canon(from,rs)===canon(to),{from,rewrites:rs,to});env[name]=to;rewrites.push({label,from,to,rewrites:rs});return to;
}
function equationLocal(label,body,name,from,rs,env){
 const to=typed(body,name),a=eqLinear(from,rs),b=eqLinear(to);
 ok(label,same(a,b)||same(a,scale(b,-1)),{from,rewrites:rs,to});env[name]=to;linear_steps.push({label,from,rewrites:rs,to});return to;
}
function verifyCertificate(c){
 const rows={};for(const n of c.vars)rows["nat_"+n]={[n]:1};
 c.premises.forEach((p,i)=>{const a=ast(p);if(a.op==="="){rows["p"+i+"+"]=form(a);rows["p"+i+"-"]=scale(form(a),-1);}else rows["p"+i]=form(a);});
 for(const s of c.steps){
  if(s.sum){let x={};for(const [id,m]of s.sum){ok(c.name+" nonnegative multiplier "+s.id,Number.isInteger(m)&&m>=0&&!!rows[id]);x=plus(x,scale(rows[id],m));}rows[s.id]=x;}
  else if(s.round){const x=rows[s.round],d=s.divisor;ok(c.name+" rounding divisor "+s.id,Number.isInteger(d)&&d>0&&!!x);
   for(const[k,v]of Object.entries(x))if(k!=="$")ok(c.name+" integral coefficient "+s.id+" "+k,v%d===0);
   rows[s.id]=clean(Object.fromEntries(Object.entries(x).map(([k,v])=>[k,k==="$"?Math.floor(v/d):v/d])));
  }else throw Error("certificate operation");
 }
 for(const g of c.goals){const a=ast(g.text),f=form(a);
  if(g.bound)ok(c.name+" universal "+g.text,same(rows[g.bound],f),{certificate:rows[g.bound]});
  else{ok(c.name+" universal positive "+g.text,same(rows[g.positive],f));ok(c.name+" universal negative "+g.text,same(rows[g.negative],scale(f,-1)));}
 }
 certificate_records.push({name:c.name,variables:c.vars,premises:c.premises,goals:c.goals,derived_rows:rows,coverage:"All Nat valuations; exact affine combinations and integer rounding. No enumeration or solver search."});
}


for(const[k,v]of Object.entries(R)){const pin=H.textPin(v.raw);for(const z of["bytes","sha256","git_blob"])ok("whole "+k+" "+z,pin[z]===v.pin[z]);}
const source=raw("source"),audit=raw("audit"),meta=JSON.parse(raw("metadata")),old=raw("raw35_source"),foundation=raw("foundation");
const name="nongrowing_maximum_one_back_nine_impossible",fq="P196.Direct196Nongrowth.GrowingNineMaximumOutputObstruction."+name;
const sig=U.signature(source,name),oldSig=U.signature(old,"sixteen_fourteen_one_back_nine_impossible"),as=U.signature(audit,"audit_"+name),b=mainBody(source,sig),oldBody=mainBody(old,oldSig),env=environment(sig);
const names=["q","s","v","N","i","hq","hs","hNext","hQGrow","hQS","hQNine","hQBack","hQLowNext","hSNG","hSV","hMaximum"];
ok("exact full16 order",same(sig.names,names));
ok("one public and three private",(source.match(/^theorem \w+/gm)||[]).length===1&&(source.match(/^private theorem /gm)||[]).length===3);
ok("minimal stronger28 import",same(source.match(/^import .+$/gm),["import P196.Direct196Nongrowth.GrowingPreviousNineOneBackInlet"]));
ok("audit exact imported module",audit.startsWith("import P196.Direct196Nongrowth.GrowingNineMaximumOutputObstruction\n"));
ok("whole audit domain literal",as.binderText===sig.binderText);
ok("whole audit return False",compact(as.returnType)==="False"&&compact(sig.returnType)==="False");
ok("fully applied audit16",audit.includes("exact "+fq+" "+names.join(" ")));
ok("source qualified axiom query",source.includes("#print axioms "+fq)&&(source.match(/^#print axioms /gm)||[]).length===1);
ok("audit qualified axiom query",audit.includes("#print axioms "+fq)&&(audit.match(/^#print axioms /gm)||[]).length===1);
ok("metadata full16",meta.full_arity===16&&same(meta.arguments,names)&&compact(meta.complete_type)===compact(sig.source_type));
ok("metadata pins exact",meta.source.git_blob===R.source.pin.git_blob&&meta.audit.git_blob===R.audit.pin.git_blob);
ok("no holes or native bypass",!/\b(sorry|admit|axiom|native_decide)\b/.test(source+audit));
ok("old first fifteen callers retained",same(sig.names.slice(0,15),oldSig.names.slice(0,15)));
const newGs=gs(sig).flatMap(g=>g.names.map(n=>({n,t:g.type}))),oldGs=gs(oldSig).flatMap(g=>g.names.map(n=>({n,t:g.type})));
for(let i=0;i<15;i++)ok("unchanged inherited caller "+newGs[i].n,newGs[i].n===oldGs[i].n&&eq(newGs[i].t,oldGs[i].t));
ok("sole maximum-output replacement",eq(newGs[15].t,"v i+18=2*s i")&&oldGs.length===17&&eq(oldGs[15].t,"s i=16")&&eq(oldGs[16].t,"v i=14"));
ok("old fixed inlet implies new maximum",14+18===2*16);
for(const n of["back_bit","nongrowing_balance"]){
 const a=U.decl(source,n),o=U.decl(old,n);ok("unchanged physical helper "+n,a===o);
 const saved=meta.copied_helpers.find(h=>h.name===n);ok("literal helper parent "+n,saved.parent===R.raw35_source.pin.git_blob);
 ok("literal helper pin "+n,H.textPin(a.trim()).git_blob===saved.pin.git_blob);
}
const point=U.signature(source,"maximum_output_ports_one"),cert=I.certificates[0],pg=gs(point);
ok("new scalar full9",point.names.length===9);
ok("five unbounded Nat scalar variables",same(pg.filter(g=>g.type==="Nat").flatMap(g=>g.names),cert.vars));
ok("all four scalar premises",same(pg.filter(g=>g.type!=="Nat").map(g=>canon(g.type)),cert.premises.map(x=>canon(x))));
ok("two scalar output fields",same(flatten(tree(point.returnType)).map(x=>canon(x)),cert.goals.slice(1).map(g=>canon(g.text))));
ok("intermediate w2 is derived",U.decl(source,"maximum_output_ports_one").includes("have hw : w=2 := by omega"));
I.certificates.forEach(verifyCertificate);
ok("no upper w premise added",!pg.filter(g=>g.type!=="Nat").some(g=>/\bw\s*≤/.test(g.type)));
ok("no guard or fixed output remains",!sig.binderText.includes("Guard")&&!sig.binderText.includes("Palindrome")&&!sig.binderText.includes("s i=16")&&!sig.binderText.includes("v i=14"));
ok("original room only next interior",eq(env.hNext,"i+1<N")&&!sig.binderText.includes("0<i"));
ok("same whole q-to-s map",typeCanon(env.hQS)===typeCanon("∀ r, r<N → nextColumns q N r=s r"));
ok("same q9/back1/nextlow0",eq(env.hQNine,"q i=9")&&eq(env.hQBack,"backCarry q N i=1")&&eq(env.hQLowNext,"carry q (i+1)=0"));
ok("S nongrowth and current map",eq(env.hSNG,"carry s (N+1)=0")&&eq(env.hSV,"nextColumns s (N+1) i=v i"));
for(const[n,t]of[["hiN","i<N"],["hiS","i<N+1"]]){env[n]=typed(b,n);ok("derived room "+n,eq(env[n],t));}
ok("i<N follows exact transitive proof",b.includes("Nat.lt_trans (Nat.lt_succ_self i) hNext"));
ok("S width extension exact",b.includes("Nat.lt_trans hiN (Nat.lt_succ_self N)"));


const ng=U.signature(source,"nongrowing_balance"),bit=U.signature(source,"back_bit");
env.hEquation=typedCall("nongrowing actual S balance",b,"have hEquation :=","nongrowing_balance",ng,["s","(N+1)","i","hs","hiS","hSNG"],env);
const cb0=U.signature(foundation,"carry_bounded");
ok("Foundation carry_bounded literal curried range",cb0.names.length===3&&typeCanon(cb0.returnType)===typeCanon("∀ i, i≤L → carry q i≤1"));
const cb={...cb0,names:[...cb0.names,"j","hj"],groups:[...cb0.groups,"(j : Nat)","(hj : j≤L)"],returnType:"carry q j≤1"};
const current=typedCall("current S carry bound",b,"have hCurrentLow","carry_bounded",cb,["s","(N+1)","hs.2.2.1","i","(Nat.le_of_lt hiS)"],env,{
 hq:(term,want)=>{ok("exact admissibility coefficient projection",term==="hs.2.2.1"&&eq(env.hs,"Admissible (N+1) s"));const t="∀ j, j<N+1 → s j≤18";ok("Foundation Admissible has coefficient field",foundation.includes("q i ≤ 18"));return t;},
 hj:(term,want)=>{ok("carry bound strict-to-weak inlet",term==="(Nat.le_of_lt hiS)"&&eq(env.hiS,"i<N+1")&&eq(want,"i≤N+1"));return want;}
});
env.hCurrentLow=typed(b,"hCurrentLow");ok("explicit current S bound matches applied theorem",eq(env.hCurrentLow,current));
env.hNextBack=typedCall("next reflected S carry bound",b,"have hNextBack :=","back_bit",bit,["s","(N+1)","(i+1)","hs"],env);
normalizedLocal("S-to-V current map only",b,"hGeneralEquation",env.hEquation,[env.hSV],env);
ok("equation rewrite uses only exact current map",b.includes("simpa only [hSV] using hEquation"));
const ports=typedCall("maximum-output scalar",b,"have hPorts","maximum_output_ports_one",point,["(s i)","(v i)","(carry s (i+1)+backCarry s (N+1) i)","(carry s i)","(backCarry s (N+1) (i+1))","hCurrentLow","hNextBack","hGeneralEquation","hMaximum"],env);
env.hPorts=typed(b,"hPorts");ok("typed port pair exactly scalar result",eq(env.hPorts,ports));
normalizedLocal("same previous q coefficient",b,"hPrevious",env.hQNine,[],env);
normalizedLocal("same previous q reflected carry",b,"hBackPrevious",env.hQBack,[],env);
ok("both predecessor rewrites use Nat.add_sub_cancel",(b.match(/simpa only \[Nat\.add_sub_cancel\]/g)||[]).length===2);
const strongName="previous_nine_zero_low_one_back_impossible",strongFq="P196.Direct196Nongrowth.GrowingPreviousNineOneBackInlet."+strongName,strongSig=U.signature(raw("strong_source"),strongName);
ok("selected stronger source pin bound",meta.stronger14_source===R.strong_source.pin.git_blob);
const result=typedCall("unchanged stronger14 at successor index",b,"exact "+strongFq,strongFq,strongSig,["q","s","N","(i+1)","hq","hs","(Nat.zero_lt_succ i)","hNext","hQGrow","hQS","hPrevious","hBackPrevious","hQLowNext","hPorts.2"],env,{
 hi0:(term,want)=>{ok("successor strictly positive without i-positive premise",term==="(Nat.zero_lt_succ i)"&&eq(want,"0<i+1"));return want;}
});
ok("stronger14 returns exact False",compact(result)==="False");
const suffix=b.slice(b.indexOf("have hPrevious")),oldSuffix=oldBody.slice(oldBody.indexOf("have hPrevious"));
ok("complete shifted stronger14 suffix literal",suffix===oldSuffix);
const rawPeer=JSON.parse(raw("raw35_peer")),strongPeer=JSON.parse(raw("strong_peer")),author=JSON.parse(raw("author_report")),authorRepro=JSON.parse(raw("author_repro")),build=JSON.parse(raw("build_execution"));
ok("raw35 existing independent242/12",rawPeer.checks===242&&rawPeer.findings===12);
ok("strong28 existing independent258/16",strongPeer.checks===258&&strongPeer.findings===16);
ok("author85/9 retained without execution",author.checks.length===85&&author.findings.length===9&&author.check_count===85&&author.finding_count===9);
ok("author reproduction exact source and audit",authorRepro.source.git_blob===R.source.pin.git_blob&&authorRepro.audit.git_blob===R.audit.pin.git_blob);
ok("one original construction only",build.invocations===1&&build.native===0&&build.builder.git_blob===R.builder.pin.git_blob&&build.input.git_blob===R.build_input.pin.git_blob);
ok("build input original whole raw35",JSON.parse(raw("build_input")).original===old);
ok("five supplier applications /38 arguments",calls.length===5&&calls.reduce((n,c)=>n+c.arity,0)===38);
ok("activity excludes old replay and native",Object.values(I.activity).every(x=>x===0));
findings.push(
"One public full16 theorem and its full applied audit retain the exact complete type; both qualified axiom queries are present.",
"The first fifteen callers of raw17 are unchanged. The two literal coefficient premises are replaced only by v(i)+18=2*s(i).",
"Both private physical helpers are byte-identical to raw35 and bound to their existing independent review; their proofs were not replayed.",
"The new scalar has five unbounded natural variables and exactly four premises. No upper bound on w is an extra assumption.",
"An independent exact affine certificate derives w=2, then a=c=1, over all natural valuations. It uses integer rounding and no enumeration or solver search.",
"Every scalar input is the stated SAME coefficient, actual carry sum, current carry, or reflected following carry; all nine arguments are type-bound.",
"The current and following S carry bounds are obtained from the SAME admissible S row at width N+1.",
"The sole strict room assumption is i+1<N. Both required current-index bounds follow, and i=0 is permitted.",
"Both predecessor equalities at (i+1)-1 use Nat.add_sub_cancel; no different index or row is introduced.",
"The selected stronger14 receives the original q, s, N, the successor index i+1, the unchanged whole q-to-s map, and precisely the derived next reflected S carry.",
"The complete final proof suffix is literal from raw17, including every stronger14 argument.",
"The old s(i)=16 and v(i)=14 inlet implies the new maximum relation. No future guard, digit realization or extra following bit is assumed.",
"Existing independent raw35 242/12 and stronger28 258/16 results are retained without rerunning either source suite or proof.",
"Root author85/9, its original single construction, and complete14 reproduction remain separate provenance; no author checker was executed.",
"Source and audit bytes are unchanged. No Lean, native compiler, native replay, queue action, object generation or activation was performed.",
"All current source/artifact checks are source-only. Pending stronger28 native status is preserved and no global impossibility or actual orbit occurrence is asserted."
);
return U.json({schema:"p196-maximum-output16-independent-review-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",reviewer:"support_witness_lean/388",checks:checks.length,findings:findings.length,public_arities:[16],source:R.source.pin,audit:R.audit.pin,supplier_calls:calls.length,supplier_arguments:calls.reduce((n,c)=>n+c.arity,0),projection_reads:projections.length,check_records:checks,finding_records:findings,call_records:calls,projection_records:projections,rewrite_records:rewrites,certificate_records,reused:{raw35:{pin:R.raw35_peer.pin,checks:242,findings:12},strong28:{pin:R.strong_peer.pin,checks:258,findings:16}},source_corrections:0,audit_corrections:0,reviewer_history:I.reviewer_history,activity:I.activity});
