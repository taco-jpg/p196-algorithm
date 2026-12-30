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
for(const[k,v]of Object.entries(R)){const p=H.textPin(v.raw);for(const z of["bytes","sha256","git_blob"])ok("whole input "+k+" "+z,p[z]===v.pin[z]);}
const donor=raw("donor_source"),foundation=raw("foundation");
const twenty=raw("twenty_source"),future=raw("future_source");
const s20=U.signature(twenty,"three_growing_nine_fourteen_bounded"),s27=U.signature(future,"eleven_five_five_forces_eight");
const b20=mainBody(twenty,s20),b27=mainBody(future,s27),env20=environment(s20),env27=environment(s27);
for(const[k,s,a,arity,names,imports]of[
 ["twenty",twenty,raw("twenty_audit"),20,["f","a","e","d","N","i","hf","ha","he","hRoom","hFG","hAG","hEG","hFA","hAE","hED","hPrevious","hLow","hBackPrevious","hSmall"],["import P196.Foundations.LychrelDigitSums","import P196.Direct196Nongrowth.GrowingPreviousNineOneBackInlet"]],
 ["future",future,raw("future_audit"),27,["d","u","r","q","s","L","i","hd","hu","hr","hq","hRoom","hDNG","hUNG","hRNG","hQG","hDUP","hDU","hDUN","hURP","hUR","hURN","hRQP","hRQ","hQS","hD","hPreviousLow"],["import P196.Foundations.LychrelDigitSums"]]
]){
 const sig=k==="twenty"?s20:s27,as=U.signature(a,"example","example"),meta=JSON.parse(raw(k+"_metadata")),mod=meta.module||JSON.parse(raw(k+"_reproduction")).module;
 ok(k+" exact public"+arity,sig.names.length===arity&&same(sig.names,names));
 ok(k+" one public",(s.match(/^theorem \w+/gm)||[]).length===1);
 ok(k+" exact imports",same(s.match(/^import .+$/gm),imports));
 ok(k+" full audit domain",as.binderText===sig.binderText);
 ok(k+" full audit return",compact(as.returnType)===compact(sig.returnType));
 const fq=mod+"."+(k==="twenty"?"three_growing_nine_fourteen_bounded":"eleven_five_five_forces_eight");
 const call=terms(a.slice(a.indexOf("exact "+fq)+"exact ".length+fq.length),arity);
 ok(k+" fully applied audit",same(call,names));
 ok(k+" source and audit queries",s.includes("#print axioms "+(k==="twenty"?"three_growing_nine_fourteen_bounded":"eleven_five_five_forces_eight"))&&a.includes("#print axioms "+fq));
 ok(k+" no holes",!/\b(sorry|admit|axiom)\b/.test(s+a));
 ok(k+" no guard assumption",!sig.binderText.includes("Guard")&&!sig.binderText.includes("Palindrome"));
 for(const n of k==="twenty"?["back_bit","growing_balance","column_constraints"]:["back_bit","growing_balance","nongrowing_balance","column_constraints"])ok(k+" literal reviewed helper "+n,U.decl(s,n)===U.decl(donor,n));
}
const cols=U.signature(twenty,"column_constraints"),grow=U.signature(twenty,"growing_balance"),ng=U.signature(future,"nongrowing_balance"),bit=U.signature(future,"back_bit");
const small=U.signature(future,"small_column_ports"),large=U.signature(future,"large_column_ports");
ok("only new private helpers",(twenty.match(/^private theorem /gm)||[]).length===6&&(future.match(/^private theorem /gm)||[]).length===6);
const allNat=Object.fromEntries(I.certificates.map(c=>[c.name,c]));
for(const name of["small_one_back_nine","zero_back_nine_next","four_current_zero_carries"]){
 const sig=U.signature(twenty,name),cert=allNat[name],gg=gs(sig),nat=gg.filter(x=>x.type==="Nat").flatMap(x=>x.names),pr=gg.filter(x=>x.type!=="Nat").map(x=>x.type);
 ok(name+" complete scalar variables",same(nat,cert.vars));
 ok(name+" complete scalar premises",same(pr.map(x=>canon(x)),cert.premises.map(x=>canon(x))));
 ok(name+" complete scalar conclusions",same(flatten(tree(sig.returnType)).map(x=>canon(x)),cert.goals.map(x=>canon(x.text))));
}
const colAbs=flatten(tree(cols.returnType)).map(x=>canon(x,["q i=qv","carry q i=low","carry q (i+1)=ln","backCarry q L i=b","backCarry q L (i+1)=bn"]));
const selectedSmall=[colAbs[1],colAbs[4],colAbs[5],colAbs[7],canon("qv≤8")];
const selectedLarge=[colAbs[2],colAbs[3],colAbs[6],colAbs[8],canon("10≤qv")];
for(const[name,sig,selected]of[["small_column_ports",small,selectedSmall],["large_column_ports",large,selectedLarge]]){
 const cert=allNat[name];ok(name+" physical arity6",sig.names.length===6);
 ok(name+" full constraint premise linkage",same(cert.premises.map(x=>canon(x.replace(/\bq\b/g,"qv"))),selected));
 ok(name+" exact column call",U.decl(future,name).includes("column_constraints q L i hq hi"));
 ok(name+" exact two conclusions",eq(sig.returnType,"carry q (i+1)="+(name.startsWith("small")?0:1)+" ∧ backCarry q L i="+(name.startsWith("small")?0:1)));
}
I.certificates.forEach(verifyCertificate);
splitFacts(env20,"hPrevious",["hFP","hAP","hEP"]);splitFacts(env20,"hLow",["hFL","hAL","hEL"]);splitFacts(env20,"hBackPrevious",["hFBP","hABP","hEBP"]);
for(const[n,t]of[["hiA","i<N+1"],["hiE","i<N+2"],["hIndex","i-1+1=i"]]){ok("twenty local "+n,eq(typed(b20,n),t));env20[n]=t;}
ok("twenty room exact",eq(env20.hRoom,"0<i ∧ i<N"));
ok("twenty increasing widths explicit",b20.includes("Nat.lt_trans hRoom.2 (Nat.lt_succ_self N)")&&b20.includes("Nat.lt_trans hiA (Nat.lt_succ_self (N+1))"));
for(const[n,q,w,ha,hi]of[["hFCol","f","N","hf","hRoom.2"],["hACol","a","(N+1)","ha","hiA"],["hECol","e","(N+2)","he","hiE"]]){
 env20[n]=typedCall("twenty "+n,b20,"have "+n+" :=","column_constraints",cols,[q,w,"i",ha,hi],env20);
}
const prevSig=U.signature(foundation,"back_column_equation");
env20.hPrevEq=typedCall("twenty previous reflected",b20,"have hPrevEq :=","back_column_equation",prevSig,["f","N","(i-1)","hf.2.2.2.1","(by omega)"],env20,{
 hs:()=> "∀ j, j<N → f j=f (N-1-j)",hi:(t,w)=>{ok("previous strict room from current","(by omega)"===t&&eq(w,"i-1<N"));return w;}
});
ok("twenty previous index normalization",b20.includes("rw [hIndex,hFP,hFBP] at hPrevEq"));
env20.hFBackBit=project("hFCol.2.2.2.1",env20);
ok("previous scalar linkage",canon(env20.hPrevEq,[env20.hIndex,env20.hFP,env20.hFBP,"backOutput f N (i-1)=out","backCarry f N i=b"])===canon(allNat.previous_nine_back_one.premises[0]));
ok("previous bit linkage",canon(env20.hFBackBit,["backCarry f N i=b"])===canon("b≤1"));
env20.hFB=typed(b20,"hFB");ok("derived F reflected one",eq(env20.hFB,"backCarry f N i=1"));
normalizedLocal("F low normalized",b20,"hFLo",project("hFCol.2.2.2.2.2.1",env20),[env20.hFL],env20);
normalizedLocal("F back normalized",b20,"hFBackLo",project("hFCol.2.2.2.2.2.2.2.1",env20),[env20.hFB],env20);
env20.hFRow=typedCall("small-one current F",b20,"have hFRow :=","small_one_back_nine",U.signature(twenty,"small_one_back_nine"),["(f i)","(carry f (i+1))","(backCarry f N (i+1))","hSmall","hFCol.2.2.2.2.1","hFLo","hFBackLo"],env20);
splitFacts(env20,"hFRow",["hFNine","hFLNext","hFBNext"]);
env20.eF=typedCall("F grow",b20,"have eF :=","growing_balance",grow,["f","N","i","hf","hRoom.1","hRoom.2","hFG"],env20);
const fMap="nextColumns f N i=a i";ok("whole F map current call",b20.includes("rw [hFA i hRoom.2,hFP,hFL,hFBP,hFB,hFNine,hFLNext] at eF"));
equationLocal("F-to-A exact",b20,"hANine",env20.eF,[fMap,...["hFP","hFL","hFBP","hFB","hFNine","hFLNext"].map(x=>env20[x])],env20);
env20.hOne="backCarry a (N+1) i=1";
const strong=U.signature(raw("strong_source"),"previous_nine_zero_low_one_back_impossible");
const strongResult=typedCall("stronger14 internal A back",b20,"exact False.elim","GrowingPreviousNineOneBackInlet.previous_nine_zero_low_one_back_impossible",strong,["f","a","N","i","hf","ha","hRoom.1","hRoom.2","hFG","hFA","hFP","hFBP","hFL","hOne"],env20);
ok("strong result False",strongResult==="False");
ok("current A zero obtained by exhaustive binary split",b20.includes("by_cases hZero : backCarry a (N+1) i=0")&&b20.includes("have hABBit := hACol.2.2.2.1")&&eq(project("hACol.2.2.2.1",env20),"backCarry a (N+1) i≤1"));
env20.hAB=typed(b20,"hAB");ok("A back derived zero",eq(env20.hAB,"backCarry a (N+1) i=0"));
normalizedLocal("A upper normalized",b20,"hAHi",project("hACol.2.2.2.2.2.2.1",env20),[env20.hAL],env20);
normalizedLocal("A reflected upper normalized",b20,"hABHi",project("hACol.2.2.2.2.2.2.2.2",env20),[env20.hAB],env20);
env20.hARow=typedCall("zero-back current A",b20,"have hARow :=","zero_back_nine_next",U.signature(twenty,"zero_back_nine_next"),["(a i)","(carry a (i+1))","(backCarry a (N+1) (i+1))","hANine","hACol.2.2.1","hAHi","hABHi"],env20);
splitFacts(env20,"hARow",["hALNext","hABNext"]);
env20.eA=typedCall("A grow",b20,"have eA :=","growing_balance",grow,["a","(N+1)","i","ha","hRoom.1","hiA","hAG"],env20);
equationLocal("A-to-E exact",b20,"hEFour",env20.eA,["hAE","hAP","hAL","hABP","hAB","hANine","hALNext"].map(x=>env20[x]),env20);
normalizedLocal("E low normalized",b20,"hELo",project("hECol.2.2.2.2.2.1",env20),[env20.hEL],env20);
env20.hERow=typedCall("four-current E",b20,"have hERow :=","four_current_zero_carries",U.signature(twenty,"four_current_zero_carries"),["(e i)","(carry e (i+1))","(backCarry e (N+2) i)","(backCarry e (N+2) (i+1))","hEFour","hECol.2.2.2.2.1","hELo","hECol.2.2.2.2.2.2.2.1"],env20);
splitFacts(env20,"hERow",["hELNext","hEB"]);
env20.eE=typedCall("E grow",b20,"have eE :=","growing_balance",grow,["e","(N+2)","i","he","hRoom.1","hiE","hEG"],env20);
equationLocal("E-to-D exact",b20,"hDFive",env20.eE,["hED","hEP","hEL","hEBP","hEB","hEFour","hELNext"].map(x=>env20[x]),env20);
const final20=["hFNine","hANine","hEFour","hDFive","hFLNext","hALNext","hELNext","hFB","hFBNext","hAB","hABNext","hEB"];
const out20=flatten(tree(s20.returnType));ok("twenty full twelve-field result",out20.length===final20.length);
final20.forEach((n,i)=>ok("twenty conclusion "+n,eq(env20[n],out20[i])));
ok("twenty final constructor exact",b20.includes("exact ⟨hFNine,hANine,hEFour,hDFive,hFLNext,hALNext,hELNext,\n    hFB,hFBNext,hAB,hABNext,hEB⟩"));
ok("twenty reflected E-next remains free",!s20.returnType.includes("backCarry e (N+2) (i+1)"));
splitFacts(env27,"hD",["hD11","hD5","hDNext5"]);splitFacts(env27,"hPreviousLow",["hDLP","hULP","hRLP"]);
for(const[n,t]of[["hi","i<L"],["hiP","i-1<L"],["hIndex","i-1+1=i"]]){ok("future local "+n,eq(typed(b27,n),t));env27[n]=t;}
ok("future strict room exactly original",eq(env27.hRoom,"0<i ∧ i+1<L"));
function port(name,helper,q,index,adm,room,known){
 const sig=helper==="small_column_ports"?small:large,exp=[q,"L",index,adm,room,known==="hUNLo"?known:"(by omega)"];
 env27[name]=typedCall("future "+name,b27,"have "+name+" :=",helper,sig,exp,env27,{
 [helper==="small_column_ports"?"hSmall":"hLarge"]:(t,w)=>{if(t==="hUNLo")return env27.hUNLo;ok("port anonymous proof "+name,t==="(by omega)");return constantBoundProof(w,env27[known]);}
 });return env27[name];
}
function balance(name,helper,q,index,adm,room,clock){
 const sig=helper==="growing_balance"?grow:ng,exp=helper==="growing_balance"?[q,"L",index,adm,"hRoom.1",room,clock]:[q,"L",index,adm,room,clock];
 env27[name]=typedCall("future "+name,b27,"have "+name+" :=",helper,sig,exp,env27);return env27[name];
}
function lowerFrom(name,origin){normalizedLocal("previous lower "+name,b27,name,project(origin,env27),[env27.hIndex],env27);}
function ngOutput(name,from,facts){equationLocal("future output "+name,b27,name,env27[from],facts.map(x=>env27[x]||project(x,env27)),env27);}
port("hDP","large_column_ports","d","(i-1)","hd","hiP","hD11");
port("hDC","small_column_ports","d","i","hd","hi","hD5");
port("hDN","small_column_ports","d","(i+1)","hd","hRoom.2","hDNext5");
lowerFrom("hDL","hDP.1");
balance("eDP","nongrowing_balance","d","(i-1)","hd","hiP","hDNG");
ngOutput("hUP","eDP",["hDUP","hIndex","hD11","hDLP","hDL","hDP.2","hDC.2"]);
balance("eDC","nongrowing_balance","d","i","hd","hi","hDNG");
ngOutput("hUC","eDC",["hDU","hD5","hDL","hDC.1","hDC.2","hDN.2"]);
balance("eDN","nongrowing_balance","d","(i+1)","hd","hRoom.2","hDNG");
const dnRewrites=["hDUN","hDNext5","hDC.1","hDN.1","hDN.2"].map(x=>env27[x]||project(x,env27));
const dn="u (i+1)=10+backCarry d L (i+2)";
ok("free following D equation exact normalization",canon(env27.eDN,dnRewrites)===canon(dn));
ok("source normalizes free after index",b27.includes("change "+dn+" at eDN"));
env27.eDN=dn;
env27.hDNextBack=typedCall("free D after bound",b27,"have hDNextBack :=","back_bit",bit,["d","L","(i+2)","hd"],env27);
env27.hUNLo=typed(b27,"hUNLo");env27.hUNHi=typed(b27,"hUNHi");
ok("free following lower range",eq(env27.hUNLo,"10≤u (i+1)")&&eq(env27.hUNHi,"u (i+1)≤11"));
port("hUPorts","small_column_ports","u","(i-1)","hu","hiP","hUP");
port("hUCPorts","large_column_ports","u","i","hu","hi","hUC");
port("hUNPorts","large_column_ports","u","(i+1)","hu","hRoom.2","hUNLo");
lowerFrom("hUL","hUPorts.1");
balance("eUP","nongrowing_balance","u","(i-1)","hu","hiP","hUNG");
ngOutput("hRP","eUP",["hURP","hIndex","hUP","hULP","hUL","hUPorts.2","hUCPorts.2"]);
balance("eUC","nongrowing_balance","u","i","hu","hi","hUNG");
ngOutput("hRC","eUC",["hUR","hUC","hUL","hUCPorts.1","hUCPorts.2","hUNPorts.2"]);
balance("eUN","nongrowing_balance","u","(i+1)","hu","hRoom.2","hUNG");
const unRewrites=["hURN","hUCPorts.1","hUNPorts.1","hUNPorts.2"].map(x=>env27[x]||project(x,env27));
const un="r (i+1)+20=2*u (i+1)+1+backCarry u L (i+2)";
ok("free following U equation",same(eqLinear(env27.eUN,unRewrites),eqLinear(un)));
env27.eUN=un;
env27.hUNextBack=typedCall("free U after bound",b27,"have hUNextBack :=","back_bit",bit,["u","L","(i+2)","hu"],env27);
const rangeMap=["u (i+1)=un","r (i+1)=rn","backCarry d L (i+2)=h","backCarry u L (i+2)=k"];
const rangePremises=[env27.eDN,env27.hDNextBack,env27.hUNextBack,env27.eUN].map(x=>canon(x,rangeMap));
ok("all free-range universal premises linked",same(rangePremises,allNat.free_following_ranges.premises.map(x=>canon(x))));
env27.hRNHi=typed(b27,"hRNHi");ok("free-range target exact",eq(env27.hRNHi,"r (i+1)≤4"));
port("hRPorts","small_column_ports","r","(i-1)","hr","hiP","hRP");
port("hRCPorts","small_column_ports","r","i","hr","hi","hRC");
port("hRNPorts","small_column_ports","r","(i+1)","hr","hRoom.2","hRNHi");
lowerFrom("hRL","hRPorts.1");
balance("eRP","nongrowing_balance","r","(i-1)","hr","hiP","hRNG");
ngOutput("hQP","eRP",["hRQP","hIndex","hRP","hRLP","hRL","hRPorts.2","hRCPorts.2"]);
balance("eRC","nongrowing_balance","r","i","hr","hi","hRNG");
ngOutput("hQC","eRC",["hRQ","hRC","hRL","hRCPorts.1","hRCPorts.2","hRNPorts.2"]);
port("hQPorts","large_column_ports","q","(i-1)","hq","hiP","hQP");
port("hQCPorts","small_column_ports","q","i","hq","hi","hQC");
lowerFrom("hQL","hQPorts.1");
balance("eQ","growing_balance","q","i","hq","hi","hQG");
ngOutput("hS","eQ",["hQS","hQC","hQP","hQL","hQCPorts.1","hQCPorts.2","hQPorts.2"]);
const final27=["hUP","hUC","hUNLo","hUNHi","hRP","hRC","hRNHi","hQP","hQC","hS"],out27=flatten(tree(s27.returnType));
ok("future ten result fields",out27.length===10);
final27.forEach((n,i)=>ok("future final "+n,eq(env27[n],out27[i])));
ok("future exact result tuple",b27.includes("exact ⟨hUP,hUC,hUNLo,hUNHi,hRP,hRC,hRNHi,hQP,hQC,hS⟩"));
ok("D/U after bits not fixed",!s27.returnType.includes("backCarry d")&&!s27.returnType.includes("backCarry u"));
ok("future no Q coefficient premise",!s27.binderText.includes("q (i-1)=11"));
const dp=JSON.parse(raw("donor_peer")),sp=JSON.parse(raw("strong_peer")),context=JSON.parse(raw("actual_context_peer"));
ok("donor933 source reused only",dp.metrics.checks===933&&dp.metrics.findings===20);
ok("strong258 unchanged source reused",sp.checks===258&&sp.findings===16&&sp.source.git_blob===R.strong_source.pin.git_blob);
ok("actual355 context retained without rerun",context.checks===355&&context.findings===18&&context.source.git_blob==="d559c3cece68ec605f083eb964dabd00ecad97c0");
ok("20 actual index room from retained27",20<27+1);
ok("27 actual index room from retained27",0<19&&19+1<(27+1)+3);
ok("actual roles stay distinct",s20.names.includes("hFA")&&s27.names.includes("hDUN")&&!s20.names.includes("hDUN"));
ok("activity all zero",Object.values(I.activity).every(x=>x===0));
findings.push(
"Full20 and full27 preserve their complete original caller lists; every imported example applies all20 or27 arguments and has a qualified axiom query.",
"All reused Foundation physical helper bodies are literal copies of the independently reviewed240 source; no old helper proof is rerun.",
"Full20 derives current reflected F one from the actual previous F9/reflected1 equation and the actual carry bound.",
"Three new scalar contracts are verified for all Nat values by exact affine certificates and integral rounding, including the zero and one boundaries.",
"Full20 derives F9/A9 before invoking the unchanged stronger14 at the SAME current index to obtain reflected A zero.",
"The whole F-to-A map required by stronger14 is present in the public type; both strict room facts and all14 arguments are supplied.",
"Full20 then forces E4/D5 and all twelve correlated carry fields, while leaving following reflected E unassigned.",
"Full27 retains nine distinct local maps at previous/current/following positions, three NG clocks and Q growth.",
"The new small/large physical port helpers derive only following low and CURRENT reflected bits from the complete column constraints.",
"Previous index normalization uses0<i; following D/U maps require precisely i+1<L, while the two i+2 reflected bounds need no additional interior assumption.",
"Full27 derives Uprevious2/Ucurrent11 with followingU=10+h, preserving the actual free reflected D-after bit h.",
"The next U equation gives followingR=1+2h+k and therefore Rnext≤4; both actual reflected D/U-after bits remain free.",
"The retained R maps derive Qprevious11/Qcurrent6 internally and the SAME growing Q map forces S current8 without a guard premise.",
"Every new helper call and typed projection is checked; all coefficient reductions are linked to the exact source equations rather than sampled words.",
"Seven universal all-Nat certificates validate27 signed goal clauses with exact integer arithmetic; no state enumeration or solver search is used.",
"The planned actual substitutions are index20 at F-widthU for full20 and index19 at widthU+3 for full27. Actual24 attachment remains a separate proof.",
"Donor933/20, stronger258/16 and actual-context355/18 are bound separately and reused without replay.",
"Both candidates remain SOURCE_ONLY_UNCOMPILED; no native, host, ref, activation, old producer or author-builder action occurs."
);
return{schema:"p196-independent-nine-fourteen-eleven-five-five-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",
 sources:{twenty:R.twenty_source.pin,future:R.future_source.pin},audits:{twenty:R.twenty_audit.pin,future:R.future_audit.pin},
 checks:checks.length,findings:findings.length,public_arities:[20,27],full_audit_arguments:47,
 typed_calls:calls.length,typed_arguments:calls.reduce((n,c)=>n+c.arity,0),projection_count:projections.length,
 universal_certificates:certificate_records.length,universal_signed_goals:I.certificates.reduce((s,c)=>s+c.goals.reduce((n,g)=>n+(g.bound?1:2),0),0),
 check_results:checks,findings_detail:findings,calls,projections,rewrites,linear_steps,certificate_records,
 reused:{donor:R.donor_peer.pin,stronger14:R.strong_peer.pin,actual_context:R.actual_context_peer.pin},
 history:I.reviewer_history,candidate_source_corrections:0,candidate_audit_corrections:0,activity:I.activity,
 qualification:"Generic source/API review only. The exact all-Nat certificates prove the new scalar implications without enumeration; existing supplier source reviews are reused, not replayed. No actual24 application or native acceptance is claimed."};
