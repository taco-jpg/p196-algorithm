function reviewActualSevenOlder24(input){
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
function canon(s,eqs=[]){const sub={};for(const e of eqs){const a=ast(e);if(a.op!=="=")throw Error("rewrite not equality "+e);const left=norm(a.l),right=norm(a.r);if(JSON.stringify(left)!==JSON.stringify(right))sub[JSON.stringify(left)]=right;}return JSON.stringify(norm(ast(s),sub));}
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


const arithmetic_contexts=[],logical_cases=[],equation_checks=[];
function floorRatio(n,d){let a=BigInt(n),b=BigInt(d);if(b<0n){a=-a;b=-b;}if(b===0n)throw Error("zero divisor");let q=a/b;if(a<0n&&a%b!==0n)q--;return Number(q);}
function ceilRatio(n,d){return -floorRatio(-n,d);}
function frame(name,env,locals,known,aliasList){
 const aliases={},extra=[];
 for(const [term,v]of aliasList){const k=canon(term);if(aliases[k]&&aliases[k]!==v)throw Error("alias collision "+term);aliases[k]=v;}
 function scalarAst(a){a=norm(a);if(a.n!==undefined)return a;
  if(a.op==="+"||a.op==="*")return{op:a.op,l:scalarAst(a.l),r:scalarAst(a.r)};
  if(a.v!==undefined||a.op==="app"||a.op==="-"){const key=JSON.stringify(a);if(!aliases[key]){aliases[key]=name+"_free_"+extra.length;extra.push({symbol:aliases[key],actual_term:a});}return{v:aliases[key]};}
  throw Error("non-scalar actual term "+JSON.stringify(a));
 }
 function prop(text){const a=JSON.parse(canon(text,known));if(!["=","≤","≥","<",">"].includes(a.op))throw Error("not arithmetic relation "+text);return{op:a.op,l:scalarAst(a.l),r:scalarAst(a.r)};}
 const rows=[],equations={};
 function add(id,p,actual){
  const l=affine(p.l),r=affine(p.r);let v=plus(l,scale(r,-1));
  if(p.op===">="||p.op==="≥"){v=scale(v,-1);}
  if(p.op===">"){v=plus(scale(v,-1),{$:1});}
  if(p.op==="<"){v=plus(v,{$:1});}
  const c=v.$||0,a={...v};delete a.$;const row={id,a:clean(a),b:-c,actual};
  rows.push(row);
  if(p.op==="="){equations[id]=v;rows.push({id:id+"-reverse",a:scale(row.a,-1),b:-row.b,actual});}
 }
 for(const local of locals){const facts=flatten(tree(env[local]));for(let j=0;j<facts.length;j++)add(local+"."+j,prop(facts[j]),facts[j]);}
 return{name,rows,equations,aliases,extra,prop,scalarAst,known};
}
function symbolicRows(text,id){const p=ast(text);if(!["=","≤","≥","<",">"].includes(p.op))throw Error("symbolic relation");let v=plus(affine(p.l),scale(affine(p.r),-1));if(p.op==="≥")v=scale(v,-1);if(p.op==="<")v=plus(v,{$:1});if(p.op===">")v=plus(scale(v,-1),{$:1});const a={...v};delete a.$;const r={id,a:clean(a),b:-(v.$||0),actual:text};return p.op==="="?[r,{id:id+"-reverse",a:scale(r.a,-1),b:-r.b,actual:text}]:[r];}
function context(F,label,extra=[]){
 const rows=[...F.rows,...extra.flatMap(([id,text])=>symbolicRows(text,id))],vars=[...new Set(rows.flatMap(r=>Object.keys(r.a)))].sort(),bounds=Object.fromEntries(vars.map(v=>[v,{lo:0,hi:null}])),trace=[];
 let contradiction=null,passes=0,changed=true;
 while(changed&&!contradiction){
  changed=false;if(++passes>100)throw Error(label+" interval closure cap");
  for(const row of rows){
   let min=0,complete=true;const used=[];
   for(const [v,a]of Object.entries(row.a)){const val=a>=0?bounds[v].lo:bounds[v].hi;if(val===null){complete=false;break;}min+=a*val;used.push({variable:v,coefficient:a,side:a>=0?"lower":"upper",bound:val});}
   if(complete&&min>row.b){contradiction={kind:"INEQUALITY_BELOW_CERTIFIED_MINIMUM",row,minimum:min,bounds:used};break;}
   for(const [v,a]of Object.entries(row.a)){
    let other=0,known=true;const assumptions=[];
    for(const [w,c]of Object.entries(row.a)){if(w===v)continue;const val=c>=0?bounds[w].lo:bounds[w].hi;if(val===null){known=false;break;}other+=c*val;assumptions.push({variable:w,coefficient:c,side:c>=0?"lower":"upper",bound:val});}
    if(!known)continue;
    if(!(Number.isSafeInteger(other)&&Number.isSafeInteger(row.b-other)&&Number.isSafeInteger(a)&&a!==0))throw Error(label+" inexact interval arithmetic");
    const side=a>0?"hi":"lo",value=a>0?floorRatio(row.b-other,a):ceilRatio(row.b-other,a);
    if((side==="hi"&&(bounds[v].hi===null||value<bounds[v].hi))||(side==="lo"&&value>bounds[v].lo)){
     const prior=bounds[v][side];bounds[v][side]=value;changed=true;
     trace.push({row:row.id,variable:v,coefficient:a,other_minimum:other,rhs:row.b,bound_side:side,value,prior,rounding:a>0?"floor":"ceiling",used_bounds:assumptions,certificate:"Every other term is at least other_minimum. The inequality bounds the remaining integer term; divide with the indicated exact integer rounding."});
     if(bounds[v].hi!==null&&bounds[v].lo>bounds[v].hi){contradiction={kind:"DISJOINT_CERTIFIED_INTEGER_BOUNDS",variable:v,bounds:bounds[v]};break;}
    }
   }
   if(contradiction)break;
  }
 }
 const c={name:label,frame:F,rows,bounds,trace,contradiction,passes};
 arithmetic_contexts.push({name:label,base_frame:F.name,additional_premises:extra,rows,bounds,trace,contradiction,passes,scope:"All Nat valuations satisfying the supplied exact physical constraints. No finite word, width or coefficient census."});
 return c;
}
function needBounds(c,v,lo,hi,label){const b=c.bounds[v];ok(label+" has universal interval",!c.contradiction&&!!b&&b.lo>=lo&&(hi===null||b.hi!==null&&b.hi<=hi),{variable:v,derived:b,required:{lo,hi}});}
function needFixed(c,v,n,label){needBounds(c,v,n,n,label);}
function reduceFixed(v,c){let z={};for(const[k,a]of Object.entries(v)){if(k==="$"){z=plus(z,{$:a});continue;}const b=c.bounds[k];if(b&&b.hi!==null&&b.lo===b.hi)z=plus(z,{$:a*b.lo});else z=plus(z,{[k]:a});}return clean(z);}
function goalVector(F,text){const p=F.prop(text);if(p.op!=="=")throw Error("equality goal");return plus(affine(p.l),scale(affine(p.r),-1));}
function fixedGoal(F,c,text,label){const p=F.prop(text);let v=plus(affine(p.r),scale(affine(p.l),-1));if(p.op==="≥")v=scale(v,-1);const reduced=reduceFixed(v,c);if(p.op==="=")ok(label,same(reduced,{}),{actual:text,reduced});else if(p.op==="≤"||p.op==="≥")ok(label,Object.keys(reduced).every(k=>k==="$")&&(reduced.$||0)>=0,{actual:text,reduced});else throw Error("unsupported fixed goal "+text);}
function linearGoal(F,c,text,terms,label){
 const target=reduceFixed(goalVector(F,text),c);let actual={};
 for(const [id,k]of terms){ok(label+" exact equality multiplier "+id,Number.isInteger(k)&&!!F.equations[id]);actual=plus(actual,scale(reduceFixed(F.equations[id],c),k));}
 ok(label+" exact all-Nat coefficient identity",same(actual,target)||same(actual,scale(target,-1)),{actual_text:text,target,derived:actual,terms});
 equation_checks.push({label,text,terms,target,derived:actual,known_fixed:Object.fromEntries(Object.entries(c.bounds).filter(([,b])=>b.hi!==null&&b.lo===b.hi).map(([v,b])=>[v,b.lo]))});
}
function boundGoal(F,c,text,label){
 const p=F.prop(text);if(p.op==="="){fixedGoal(F,c,text,label);return;}
 let v=plus(affine(p.r),scale(affine(p.l),-1));if(p.op==="≥")v=scale(v,-1);if(!["≤","≥"].includes(p.op))throw Error("bound goal");
 let lower=v.$||0;const used=[];
 for(const[k,a]of Object.entries(v)){if(k==="$")continue;const b=c.bounds[k],x=a>=0?b?.lo:b?.hi;ok(label+" finite referenced bound "+k,x!==null&&x!==undefined);lower+=a*x;used.push({variable:k,coefficient:a,bound:x});}
 ok(label+" exact interval consequence",!c.contradiction&&lower>=0,{text,lower,used});
}



const source=raw("source"),audit=raw("audit"),parentSource=raw("parent_source"),parentAudit=raw("parent_audit");
const inverse=JSON.parse(raw("parent_inverse")),ledger=JSON.parse(raw("caller_ledger"));
const parentName="actual196_older_third_seventeen_one_five_two_seven_four_three_following_nine";
const currentName="actual196_older_third_seventeen_one_five_two_seven_four_seven_older_following";
const parentModule="P196.Direct196Nongrowth.ActualElevenOlderThirdSeventeenOneFiveTwoSevenFourThreeFollowingNine";
const currentModule="P196.Direct196Nongrowth.ActualElevenOlderThirdSeventeenOneFiveTwoSevenFourSevenOlderFollowing";
const genericModule="P196.Direct196Nongrowth.SevenFourSevenOlderFollowing";
const sig=U.signature(source,currentName),parentSig=U.signature(parentSource,parentName);
const body=U.decl(source,currentName).slice(sig.end-sig.start+2).trim();
const aliasDefs={ff:"columnSum f U",aa:"nextColumns ff U",ee:"nextColumns aa (U+1)",dd:"nextColumns ee (U+2)",uu:"nextColumns dd (U+3)",rr:"nextColumns uu (U+3)",qq:"nextColumns rr (U+3)",ss:"nextColumns qq (U+3)",vv:"nextColumns ss (U+4)",mm:"columnSum m N",kk:"columnSum k K",jj:"columnSum j J",cc:"columnSum c C",bb:"columnSum b B"};
const aliasRules=Object.entries(aliasDefs).filter(([n])=>["ff","mm","kk","jj","cc","bb"].includes(n)).map(([n,v])=>v+"="+n);
function typeCanon(s){
 const t=strip(s),m=/^∀\s*([A-Za-z_][A-Za-z0-9_']*)\s*,([\s\S]*)$/.exec(t);
 return m?"forall:"+canon(m[2].replace(new RegExp("\\b"+m[1]+"\\b","g"),"bound_index"),aliasRules):canon(t,aliasRules);
}
function exactPinRecord(a,b){return ["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);}
for(const [key,record] of Object.entries(R))ok("whole immutable input "+key,exactPinRecord(H.textPin(record.raw),record.pin),record.pin);
ok("selected source identity",R.source.pin.git_blob==="307cbe2b8e027905b202dcdb8d17ce222cabdf32");
ok("selected audit identity",R.audit.pin.git_blob==="0d16d84a265600aa53c5fed21839ff2b2e5acbab");
ok("single public declaration",(source.match(/^theorem /gm)||[]).length===1);
ok("exact copied private count",(source.match(/^private theorem /gm)||[]).length===5);
ok("ordinary source proof",!/(^|\n)\s*(?:axiom|sorry|admit)\b|\bnative_decide\b/.test(source));
ok("exact three imports",same([...source.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[parentModule,genericModule,"P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"]));
ok("public namespace",source.includes("namespace "+currentModule+"\n")&&source.trimEnd().endsWith("end "+currentModule));
ok("one source axiom query",source.includes("#print axioms "+currentName+"\n")&&(source.match(/^#print axioms/gm)||[]).length===1);
ok("explicit source elaboration options",["set_option autoImplicit false","set_option Elab.async false"].every(x=>source.includes(x)));
const originalNames=["t","c","b","f","a","e","d","C","B","U","V","W","L","r","hc","hb","hf","ha","he","hd","hL","hr0","hr1","hcurrent"];
ok("original24 exact ordered callers",same(sig.names,originalNames)&&same(parentSig.names,originalNames)&&same(ledger.original24,originalNames));
ok("original domain byte exact",sig.binderText===parentSig.binderText);
function replaceOnce(s,a,b,label){ok(label+" unique occurrence",s.split(a).length===2);return s.replace(a,b);}
const restoredHeader=replaceOnce(sig.header,inverse.palChange.sourceNew,inverse.palChange.sourceOld,"source guarded delta").replace(currentName,parentName);
ok("whole parent public header inverse",restoredHeader.trimEnd()===parentSig.header.trimEnd());
ok("parent header boundary difference is only trailing whitespace",restoredHeader.startsWith(parentSig.header.trimEnd()));
let restoredAudit=replaceOnce(audit,inverse.palChange.auditNew,inverse.palChange.auditOld,"audit guarded delta");
restoredAudit=restoredAudit.split(currentModule).join(parentModule).split(currentName).join(parentName);
ok("whole expanded parent audit inverse",restoredAudit===parentAudit);
ok("inverse binds selected and parent identities",exactPinRecord(inverse.source,R.source.pin)&&exactPinRecord(inverse.audit,R.audit.pin)&&exactPinRecord(inverse.parentSource,R.parent_source.pin)&&exactPinRecord(inverse.parentAudit,R.parent_audit.pin));
ok("literal complete new proof",body===inverse.proof.trim());
const oldPal=tree(inverse.palChange.sourceOld),newPal=tree(inverse.palChange.sourceNew);
ok("same future-palindrome premise",oldPal.op==="implies"&&newPal.op==="implies"&&compact(oldPal.l.raw)===compact(newPal.l.raw));
ok("entire prior guarded result first",newPal.r.op==="and"&&compact(newPal.r.l.raw)===compact(oldPal.r.raw));
ok("exact appended conclusion second",compact(newPal.r.r.raw)===compact(strip(ledger.extra)));
const oldAuditPal=tree(inverse.palChange.auditOld),newAuditPal=tree(inverse.palChange.auditNew);
ok("expanded old audit retained",newAuditPal.r.op==="and"&&compact(newAuditPal.r.l.raw)===compact(oldAuditPal.r.raw));
ok("expanded new audit same conclusion",compact(newAuditPal.r.r.raw)===compact(strip(ledger.extra)));
const parentArgs=extractArgs(body,"have hParent :=",parentName,24);
ok("all24 parent arguments unchanged",same(parentArgs,originalNames));
calls.push({label:"whole original24 parent",callee:parentName,arity:24,args:parentArgs,result_pin:H.textPin(parentSig.returnType),same_domain:true});
ok("same actual eight witnesses returned",body.includes("obtain ⟨j,k,m,w,J,K,N,Q,hj,hk,hm,hw,")&&body.includes("refine ⟨j,k,m,w,J,K,N,Q,hj,hk,hm,hw,"));
ok("same witness width joins",body.includes("hJN,hKN,hCN,hBN,hUN,hLN,hFPrefix,hExtra")&&body.includes("hJN,hKN,hCN,hBN,hUN,hLN,hFPrefix,?_"));
ok("same matchedStop obtained and returned",body.includes("obtain ⟨matchedStop,hRich,hMid,hAdmF,hPrefixSix,\n    hNine,hRoomF,hSelected,hCut⟩")&&body.includes("refine ⟨matchedStop,hRich,hMid,hAdmF,hPrefixSix,\n    hNine,hRoomF,hSelected,?_⟩"));
ok("whole parent preserved in conjunction",body.includes("refine ⟨hParent.1,?_⟩")&&body.includes("have hExisting := hCut hPal")&&body.includes("refine ⟨hExisting,?_⟩"));
ok("retained guards stay conclusion-side",body.includes("intro hr6 hD5 hThird")&&body.includes("intro hM11 hGroup hF6")&&body.includes("intro hPal"));
ok("one complete imported example",(audit.match(/^example/gm)||[]).length===1);
ok("full24 audit introduction",audit.includes("intro "+originalNames.join(" ")));
ok("full24 imported theorem application",audit.includes("exact "+currentModule+"."+currentName+" "+originalNames.join(" ")+"\n"));
ok("exact imported module",audit.startsWith("import "+currentModule+"\n"));
ok("complete imported axiom query",audit.includes("#print axioms "+currentModule+"."+currentName+"\n")&&(audit.match(/^#print axioms/gm)||[]).length===1);
const ar=audit.slice(audit.indexOf("example : ∀")+"example : ∀".length),ag=terms(ar,sig.groups.length);
ok("all imported binder groups",same(ag.map(compact),sig.groups.map(compact)));
calls.push({label:"complete expanded imported audit",callee:currentModule+"."+currentName,arity:24,args:originalNames,whole_parent_inverse:true});

const env=environment(sig);
for(const n of["j","k","m","w"])env[n]="Nat → Nat";
for(const n of["J","K","N","Q","matchedStop"])env[n]="Nat";
let witnessRoot=tree(parentSig.returnType).r;
for(const[n,want]of[["hr6","r=6"],["hD5","columnSum d L 5=14"],["hThird","wordPrefix (columnSum c C) 5=[4,14,2,16,8]"]]){
 ok("original guard "+n,witnessRoot.op==="implies"&&compact(witnessRoot.l.raw)===compact(want));env[n]=witnessRoot.l.raw;witnessRoot=witnessRoot.r;
}
const witnessPrefix="∃ (j k m w : Nat → Nat) (J K N Q : Nat),";
ok("same existential record prefix",witnessRoot.raw.startsWith(witnessPrefix));
const witnessFields=flatten(tree(witnessRoot.raw.slice(witnessPrefix.length)));
const witnessNames=["hj","hk","hm","hw","hJN","hKN","hCN","hBN","hUN","hLN","hFPrefix","hExtra"];
ok("same witness field count",witnessFields.length===witnessNames.length);
witnessNames.forEach((n,i)=>env[n]=witnessFields[i]);
for(const[n,want]of[["hJN","J=N+1"],["hKN","K=N+1"],["hCN","C=N+1"],["hBN","B=N+1"],["hUN","U=N+1"],["hLN","L=N+4"]])ok("retained exact width "+n,eq(env[n],want));
let extraRoot=tree(env.hExtra);
for(const[n,want]of[["hM11","columnSum m N 1=11"],["hGroup","wordPrefix (columnSum w Q) 6=[1,6,8,5,6,14]"],["hF6","columnSum f U 5=6"]]){
 ok("retained branch guard "+n,extraRoot.op==="implies"&&compact(extraRoot.l.raw)===compact(want));env[n]=extraRoot.l.raw;extraRoot=extraRoot.r;
}
ok("same matched-stop existential",extraRoot.raw.startsWith("∃ matchedStop,"));
const stopFields=flatten(tree(extraRoot.raw.slice("∃ matchedStop,".length)));
const stopNames=["hRich","hMid","hAdmF","hPrefixSix","hNine","hRoomF","hSelected","hCut"];
ok("complete matched-stop fields",stopFields.length===stopNames.length);stopNames.forEach((n,i)=>env[n]=stopFields[i]);
ok("old Pal projection exact",compact(strip(env.hCut))===compact(strip(inverse.palChange.sourceOld)));
env.hExisting=oldPal.r.raw;env.hPal=oldPal.l.raw;
for(const[n,v]of Object.entries(aliasDefs)){ok("same literal local function "+n,body.includes("let "+n+" := "+v));env[n]="Nat → Nat";}
const outerNames=["hF17","hF9","hF11One","hF12Four","hF13Five","hF14Two","hF15Ten","hF16Seven"];
const outerTypes=["columnSum f U 7=17","columnSum f U 9=0","columnSum f U 11=1","columnSum f U 12=4","columnSum f U 13=5","columnSum f U 14=2","columnSum f U 15=10","columnSum f U 16=7"];
outerNames.forEach((n,i)=>env[n]=outerTypes[i]);
Object.assign(env,{hSFour:"ss 16=4",hF18Four:"ff 18=4",hDFour:"dd 19=4",hF20Seven:"ff 20=7"});
const conditional_calls=[],let_bindings=[];
function conditional(label,expr,args){
 let type=project(expr,env);const consumed=[];
 for(const n of args){
  while(strip(type).startsWith("let ")){
   const s=strip(type),m=/^let\s+(\w+)\s*:=\s*([^\n]+)\n/.exec(s);if(!m)throw Error("let parse "+label);
   ok(label+" same let "+m[1],!!aliasDefs[m[1]]&&eq(m[2],aliasDefs[m[1]]));
   let_bindings.push({label,name:m[1],actual:m[2],same:aliasDefs[m[1]]});type=s.slice(m[0].length);
  }
  const t=tree(type);ok(label+" implication "+n,t.op==="implies");
  ok(label+" exact argument "+n,eq(t.l.raw,env[n]),{required:t.l.raw,actual:env[n]});
  consumed.push({name:n,type:t.l.raw});type=t.r.raw;
 }
 conditional_calls.push({label,projection:expr,args:consumed,result:type});return type;
}
env.hN27=project("hExisting."+ledger.paths.width27.join("."),env);
ok("width27 internally retained",eq(env.hN27,"27≤N")&&eq(env.hN27,typed(body,"hN27")));
env.hFollowing=conditional("retained K20 choices and same M frame","hExisting."+ledger.paths.following.join("."),[...outerNames,"hSFour","hF18Four"]);
splitFacts(env,"hFollowing",["_hKLower","_hKUpper","hKChoices","hElevenFrame"]);
env.hProfiles=conditional("retained three complete K20 profiles","hExisting."+ledger.paths.older.join("."),[...outerNames,"hSFour","hF18Four"]);
env.profileTriple=project("hProfiles.1",env);splitFacts(env,"profileTriple",["hNine20","hTen20","hEleven20"]);
env.hFuture=conditional("retained D19four F20seven future rows","hExisting."+ledger.paths.four.join("."),[...outerNames,"hSFour","hF18Four","hDFour","hF20Seven"]);
env.futureRows=project("hFuture.2",env);splitFacts(env,"futureRows",["_hAL22","_hAB21","_hEL22","_hEB21","hFRows"]);

const helperNames=["same_canonical_next_columns","same_canonical_next_width","same_actual_previous_step","equal_next_width_carry_zero","growing_next_width_carry_one"];
const donorSource=raw("donor_source"),donorReceipt=JSON.parse(raw("donor_receipt"));
ok("canonical donor exact source binding",donorReceipt.source.git_blob===R.donor_source.pin.git_blob&&donorReceipt.checks===355&&donorReceipt.findings===18);
ok("five copied canonical helpers in order",same([...source.matchAll(/^private theorem ([A-Za-z0-9_]+)/gm)].map(x=>x[1]),helperNames));
for(const n of helperNames)ok("literal independently reviewed helper "+n,bareDecl(source,n)===bareDecl(donorSource,n));
ok("complete canonical setup copied exactly",body.includes(inverse.literalCanonicalSetup)&&donorSource.includes(inverse.literalCanonicalSetup));
ok("canonical setup agrees with ledger",inverse.literalCanonicalSetup===ledger.literalCanonicalSetup);
const expectedCanonical={hm:"Canonical (orbit 196 (t-8)) m N",hk:"Canonical (orbit 196 (t-7)) k K",hj:"Canonical (orbit 196 (t-6)) j J"};
for(const[n,t]of Object.entries(expectedCanonical))ok("same canonical older row "+n,eq(env[n],t));
const foundation=raw("foundation"),widthSig=U.signature(foundation,"numeric196_width_bounds");
ok("Foundation numeric bound exact retained shape",compact(widthSig.returnType)==="∃eW,Canonical(Lychrel196.orbit196K)eW∧K+11≤4*W∧2*W≤K+7");
env.hLZ=typed(body,"hLZ");env.ht=typed(body,"ht");
ok("canonical current width equality unchanged",eq(env.hLZ,"L=Z")&&eq(env.ht,"8≤t"));
env.hUpper="2*Z≤t+7";
const timeFrame=frame("same actual time bound",env,["hN27","hLN","hLZ","hUpper"],[],[["N","N"],["L","L"],["Z","Z"],["t","t"]]);
const timeContext=context(timeFrame,"numeric width and SAME N imply sufficient predecessor time");
boundGoal(timeFrame,timeContext,env.ht,"internally derived eight-step time room");
const width_certificates=[];
function widthAffine(a){
 a=norm(a);if(a.n!==undefined)return a.n?{$:a.n}:{};
 if(a.v==="N")return{$:27,z:1};
 if(["J","K","C","B","U"].includes(a.v))return{$:28,z:1};
 if(a.v==="L")return{$:31,z:1};
 if(a.op==="+")return plus(widthAffine(a.l),widthAffine(a.r));
 if(a.op==="-"){const v=plus(widthAffine(a.l),scale(widthAffine(a.r),-1));ok("exact nonnegative Nat width subtraction",Object.values(v).every(x=>x>=0),{term:a,form:v});return v;}
 if(a.op==="*"&&a.l.n!==undefined)return scale(widthAffine(a.r),a.l.n);
 throw Error("unsupported width "+JSON.stringify(a));
}
function room(label,want){
 const a=ast(want),d=plus(widthAffine(a.r),scale(widthAffine(a.l),-1)),lo=a.op==="<"?1:0;
 ok(label+" exact internal width",["<","≤"].includes(a.op)&&(d.$||0)>=lo&&Object.entries(d).filter(([k])=>k!=="$").every(([,v])=>v>=0),{goal:want,difference:d});
 width_certificates.push({label,goal:want,from:["27≤N","J=K=C=B=U=N+1","L=N+4"],difference:d});return want;
}
for(const[n,q,L]of[["hmA","mm","N"],["hkA","kk","N+1"],["hjA","jj","N+1"],["hcA","cc","N+1"],["hbA","bb","N+1"]]){
 env[n]=typed(body,n);ok("canonical admissibility target "+n,eq(env[n],"Admissible ("+L+") "+q));
}
for(const[n,q,L,val]of[["hMGrow","mm","N",1],["hKNG","kk","N+1",0],["hJNG","jj","N+1",0],["hCNG","cc","N+1",0],["hBNG","bb","N+1",0]]){
 env[n]=typed(body,n);ok("same actual width-clock target "+n,eq(env[n],"carry "+q+" ("+L+")="+val));
}
const map_specs=[["hMK","mm","N","kk"],["hKJ","kk","N+1","jj"],["hJC","jj","N+1","cc"],["hCB","cc","N+1","bb"],["hBF","bb","N+1","ff"]];
for(const[n,q,L,r]of map_specs){
 env[n]=typed(body,n);
 ok("same canonical adjacent map domain "+n,eq(env[n],"∀ i, i<N+1 → nextColumns "+q+" ("+L+") i="+r+" i"));
}
const admDecl=U.decl(foundation,"Admissible"),admBody=admDecl.slice(admDecl.indexOf(":=")+2,admDecl.indexOf("\n\n/--")).trim();
const physicalEnv={...env};
for(const[n,q,L]of[["hmA","mm","N"],["hkA","kk","N+1"],["hjA","jj","N+1"],["hcA","cc","N+1"],["hbA","bb","N+1"]])physicalEnv[n]=inst(admBody,{q,L});
const cbBase=U.signature(foundation,"carry_bounded");
ok("Foundation curried five-argument carry bound shape",compact(cbBase.returnType)==="∀i,i≤L→carryqi≤1");
const cbSig={...cbBase,names:[...cbBase.names,"i","hi"],groups:[...cbBase.groups,"(i : Nat)","(hi : i≤L)"],returnType:"carry q i≤1"};
for(const[n,q,adm]of[["hJBack21","jj","hjA"],["hCBack21","cc","hcA"],["hBBack21","bb","hbA"]]){
 const result=typedCall("actual reflected bit "+n,body,"have "+n+" :","carry_bounded",cbSig,[q,"(N+1)",adm+".2.2.1","((N+1)-21)","(Nat.sub_le _ _)"],physicalEnv,{
  hi:(term,want)=>{ok(n+" sub_le proof",term==="(Nat.sub_le _ _)"&&eq(want,"(N+1)-21≤N+1"));return want;}
 });
 env[n]=typed(body,n);
 ok(n+" definitional reflected carry",canon(result,["carry "+q+" ((N+1)-21)=backCarry "+q+" (N+1) 21"])===canon(env[n]));
}
ok("complete inherited K20 choice",eq(env.hKChoices,"kk 20=9 ∨ kk 20=10 ∨ kk 20=11"));
const kChoices=flatten(tree(env.hKChoices),"or");
ok("three exhaustive inherited K20 cases",kChoices.length===3);
[env.hNine,env.hTen,env.hEleven]=kChoices;
env.hNineResult=conditional("K20nine profile specialization","hNine20",["hNine"]);
env.hTenResult=conditional("K20ten profile specialization","hTen20",["hTen"]);
const tailTen=project("hTenResult.2.2.2.2.2.2.2",env),tenTree=tree(tailTen);
ok("K20ten retains both exact B alternatives",tenTree.op==="or");
env.hTenLeft=tenTree.l.raw;env.hTenRight=tenTree.r.raw;
const aliases=[["ff 20","F20"],["backCarry jj (N+1) 21","Jb"],["backCarry cc (N+1) 21","Cb"],["backCarry bb (N+1) 21","Bb"]];
for(const[name,locals]of[["K20nine",["hNineResult","hF20Seven"]],["K20ten-Bnine",["hTenLeft","hF20Seven"]],["K20ten-Bten",["hTenRight","hBBack21","hF20Seven"]]]){
 const f=frame(name,env,locals,aliasRules,aliases),c=context(f,name+" contradicts SAME F20seven");
 ok(name+" excluded by exact actual output",!!c.contradiction);logical_cases.push({case:name,premises:locals,contradiction:c.contradiction});
}
env.hK20Eleven=typed(body,"hK20Eleven");
ok("remaining K20eleven result",eq(env.hK20Eleven,"kk 20=11")&&eq(env.hEleven,env.hK20Eleven));
ok("source exhausts precisely K9/K10/K11",body.includes("rcases hKChoices with hNine | hTen | hEleven")&&body.includes("rcases h.2.2.2.2.2.2.2 with hNineB | hTenB <;> omega")&&body.includes("· exact hEleven"));
env.hElevenResult=conditional("K20eleven profile specialization","hEleven20",["hK20Eleven"]);
const elevenNames=["_hJ20","_hC20","_hB20","hF20Eq","hKL21","hJL21","hCL21","hBL21","hKB21","_hF20Lower","_hF20Upper"];
splitFacts(env,"hElevenResult",elevenNames);
for(const[n,want]of[["hKL21","carry kk 21=1"],["hJL21","carry jj 21=0"],["hCL21","carry cc 21=0"],["hBL21","carry bb 21=1"],["hKB21","backCarry kk (N+1) 21=0"]])ok("exact incoming older port "+n,eq(env[n],want));
ok("actual F20 affine carry relation",eq(env.hF20Eq,"ff 20=2+4*backCarry jj (N+1) 21+2*backCarry cc (N+1) 21+backCarry bb (N+1) 21"));
const bitFrame=frame("JCB21 correlated actual bits",env,["hF20Eq","hF20Seven","hJBack21","hCBack21","hBBack21"],aliasRules,aliases);
const bitContext=context(bitFrame,"F20seven forces reflected JCB21 exactly101");
for(const[n,want]of[["hJB21","backCarry jj (N+1) 21=1"],["hCB21","backCarry cc (N+1) 21=0"],["hBB21","backCarry bb (N+1) 21=1"]]){
 env[n]=typed(body,n);ok("stated bit result "+n,eq(env[n],want));fixedGoal(bitFrame,bitContext,env[n],"new source "+n);
}
env.hMFrame=conditional("same K20eleven mixed M inlet","hElevenFrame",["hK20Eleven"]);
splitFacts(env,"hMFrame",["_hM19","_hMB19","hM20","_hML20","hML21","hMB20","hMB21","_hKB21Again"]);
for(const[n,want]of[["hM20","mm 20=9"],["hML21","carry mm 21=0"],["hMB20","backCarry mm N 20=1"],["hMB21","backCarry mm N 21=1"],["_hKB21Again","backCarry kk (N+1) 21=0"]])ok("retained mixed inlet "+n,eq(env[n],want));
const fRowTrees=flatten(tree(env.hFRows),"or");
ok("four retained future F21 rows",fRowTrees.length===4);
const fValues=[2,3,11,12];
fRowTrees.forEach((row,i)=>ok("retained future row F21="+fValues[i],eq(tree(row).l.raw,"ff 21="+fValues[i])));
env.hF21Choices=typed(body,"hF21Choices");
ok("full four-way F21 conclusion",eq(env.hF21Choices,"ff 21=2 ∨ ff 21=3 ∨ ff 21=11 ∨ ff 21=12"));
ok("source keeps all four future choices",body.includes("rcases hFRows with hTwo | hThree | hEleven | hTwelve")&&body.includes("hTwo.1")&&body.includes("hThree.1")&&body.includes("hEleven.1")&&body.includes("hTwelve.1"));

const inverseName="four_nongrowing_two_three_eleven_twelve_profiles",mixedName="growing_nine_mixed_five_six_profile";
const invSig=U.signature(raw("generic_source"),inverseName),mixedSig=U.signature(raw("generic_source"),mixedName);
ok("exact reused generic36 pair",R.generic_source.pin.git_blob==="08606b22bcc6b8abf32630e6d72cfc4d5fbd8629"&&R.generic_audit.pin.git_blob==="9d1ebebbd69448f47ea36c3308ce5e20856f223b");
ok("reviewed generic arities23 and13",invSig.names.length===23&&mixedSig.names.length===13);
function tupleProof(term,want,names,label){
 ok(label+" literal tuple",compact(term)===compact("⟨"+names.join(",")+"⟩"));
 const parts=flatten(tree(want));ok(label+" field count",parts.length===names.length);
 names.forEach((n,i)=>ok(label+" actual same field "+n,eq(env[n],parts[i]),{actual:env[n],expected:parts[i]}));return want;
}
function mapProof(term,want,name){
 ok(name+" same current-index invocation",compact(term)===compact("("+name+" 21 (by omega))"));
 const text=strip(env[name]),m=/^∀\s*(\w+)\s*,([\s\S]*)$/.exec(text);ok(name+" retained whole map",!!m);
 const t=tree(m[2].replace(new RegExp("\\b"+m[1]+"\\b","g"),"21"));
 ok(name+" bound and equation",t.op==="implies");room(name+" column21 map room",t.l.raw);
 ok(name+" exact SAME map result",eq(t.r.raw,want),{actual:t.r.raw,expected:want});return want;
}
const invArgs=["kk","jj","cc","bb","ff","(N+1)","21","hkA","hjA","hcA","hbA","(by omega)","hKNG","hJNG","hCNG","hBNG","(hKJ 21 (by omega))","(hJC 21 (by omega))","(hCB 21 (by omega))","(hBF 21 (by omega))","⟨hKL21,hJL21,hCL21,hBL21⟩","⟨hKB21,hJB21,hCB21,hBB21⟩","hF21Choices"];
env.hInverse=typedCall("full23 SAME older four-row inverse",body,"have hInverse :=",inverseName,invSig,invArgs,env,{
 hi:(term,want)=>{ok("older inverse room proof syntax",term==="(by omega)");return room("older inverse21",want);},
 hKJ:(t,w)=>mapProof(t,w,"hKJ"),hJC:(t,w)=>mapProof(t,w,"hJC"),hCB:(t,w)=>mapProof(t,w,"hCB"),hBF:(t,w)=>mapProof(t,w,"hBF"),
 hLower:(t,w)=>tupleProof(t,w,["hKL21","hJL21","hCL21","hBL21"],"incoming older lower1001"),
 hBack:(t,w)=>tupleProof(t,w,["hKB21","hJB21","hCB21","hBB21"],"incoming older reflected0101")
});
const invFields=flatten(tree(env.hInverse));
ok("entire inverse has four lower fields and four-way port disjunction",invFields.length===5);
const expectedNextLows=["carry kk 22=0","carry jj 22=1","carry cc 22=0","carry bb 22=1"];
expectedNextLows.forEach((x,i)=>ok("actual following lower field "+i,eq(invFields[i],x)));
const invArms=flatten(tree(invFields[4]),"or");
ok("entire four-row inverse remains",invArms.length===4);
const expectedRows=[
 [2,5,12,5,10,1,1,0,1,15],
 [3,5,12,5,11,1,1,1,0,15],
 [11,6,13,7,15,0,1,1,0,16],
 [12,6,13,7,15,0,1,1,1,16]
];
const correlatedRows=[];
for(let i=0;i<4;i++){
 const f=flatten(tree(invArms[i])),r=expectedRows[i];
 const expected=["ff 21="+r[0],"kk 21="+r[1],"jj 21="+r[2],"cc 21="+r[3],"bb 21="+r[4],"backCarry kk (N+1) 22="+r[5],"backCarry jj (N+1) 22="+r[6],"backCarry cc (N+1) 22="+r[7],"backCarry bb (N+1) 22="+r[8]];
 ok("row "+i+" exact full nine fields",f.length===9&&f.every((x,j)=>eq(x,expected[j])));
 correlatedRows.push({F21:r[0],K21:r[1],J21:r[2],C21:r[3],B21:r[4],lowerKJCB22:[0,1,0,1],reflectedKJCB22:r.slice(5,9),M21:r[9],M_reflected22:"UNCONSTRAINED"});
}
env.hK21Choices=typed(body,"hK21Choices");
ok("all inverse K21 choices retained",eq(env.hK21Choices,"kk 21=5 ∨ kk 21=6"));
ok("source K21 extraction uses exact disjunction",body.includes("rcases hInverse.2.2.2.2 with hTwo | hThree | hEleven | hTwelve"));
const disjFromProjection=project("hInverse.2.2.2.2",env);
ok("exact inverse port projection",eq(disjFromProjection,invFields[4]));
invArms.forEach((row,i)=>{env["row"+i]=row;ok("K choice from SAME row "+i,eq(project("row"+i+".2.1",env),"kk 21="+expectedRows[i][1]));});
const mixedArgs=["mm","kk","N","21","hmA","⟨by decide,by omega⟩","hMGrow","(hMK 21 (by omega))","hM20","hML21","hMB20","hMB21","hK21Choices"];
env.hMixed=typedCall("full13 SAME mixed growing M21",body,"have hMixed :=",mixedName,mixedSig,mixedArgs,env,{
 hRoom:(term,want)=>{
  ok("mixed strict room tuple syntax",compact(term)==="⟨bydecide,byomega⟩");
  const t=tree(want);ok("mixed positivity and strict predecessor width",t.op==="and"&&eq(t.l.raw,"0<21")&&21>0);room("mixed21 strict M room",t.r.raw);return want;
 },
 hMK:(t,w)=>mapProof(t,w,"hMK")
});
ok("ledger exact full36 argument inventory",ledger.primarySupplierArguments===36&&ledger.newCarryBoundArguments===15&&same(ledger.calls[0].actualArguments.map(compact),invArgs.map(compact))&&same(ledger.calls[1].actualArguments.map(compact),mixedArgs.map(compact)));
const mixedFields=flatten(tree(env.hMixed));
ok("mixed exact current equality",eq(mixedFields[0],"mm 21=kk 21+10"));
ok("mixed next lower carry one",eq(mixedFields[1],"carry mm 22=1"));
ok("mixed complete15/16 alternative",eq(mixedFields[2],"(kk 21=5 ∧ mm 21=15) ∨ (kk 21=6 ∧ mm 21=16)"));
const target=/change ([\s\S]*?)\n  intro hSFour/.exec(body);ok("literal complete changed target",!!target);
let targetTree=tree(target[1]);
for(const n of["hSFour","hF18Four","hDFour","hF20Seven"]){ok("new conclusion-side guard "+n,targetTree.op==="implies"&&eq(targetTree.l.raw,env[n]));targetTree=targetTree.r;}
ok("complete inverse and mixed conjunction",targetTree.op==="and"&&eq(targetTree.l.raw,env.hInverse)&&eq(targetTree.r.raw,env.hMixed));
ok("exact complete final tuple",body.includes("exact ⟨hInverse,hMixed⟩"));
ok("M reflected22 remains free",!/\bbackCarry\s+(?:mm|\(columnSum m N\))\s+N\s+22\b/.test(body)&&!compact(env.hMixed).includes("backCarry(mm)(N)22"));
ok("no new guard index or public premise in ledger",ledger.guardIndices.length===0&&ledger.newCallerPremises.length===0&&ledger.newGuardPremises.length===0);
const genericPeer=JSON.parse(raw("generic_peer")),parentPrior=JSON.parse(raw("prior312_peer")),author=JSON.parse(raw("author_report")),dep=JSON.parse(raw("dependency_status"));
ok("generic362 exact closed peer binding",genericPeer.checks===362&&genericPeer.findings===18&&genericPeer.source.git_blob===R.generic_source.pin.git_blob&&genericPeer.audit.git_blob===R.generic_audit.pin.git_blob);
ok("prior312340 exact closed scope",parentPrior.checks===340&&parentPrior.findings===18&&parentPrior.source.git_blob==="312f50b6eb3ed20717f9ad481558f8ede1c0b315"&&parentPrior.audit.git_blob==="e22982c63ccf12bbb3fa60d9e0a3179b9c1ed77b");
ok("frozen author pending qualifications preserved",dep.parent.independent==="PENDING"&&dep.generic36.independent==="PENDING_SUPPORT388");
ok("author report exact pair",author.source.git_blob===R.source.pin.git_blob&&author.audit.git_blob===R.audit.pin.git_blob);
let parentPeerBinding={status:"PENDING_VERIFICATION387_AT_INPUT_FREEZE",source:R.parent_source.pin,audit:R.parent_audit.pin,not_replayed:true};
if(R.parent_peer){
 const pp=JSON.parse(raw("parent_peer"));
 ok("separate later parent peer exact pair",pp.source.git_blob===R.parent_source.pin.git_blob&&pp.audit.git_blob===R.parent_audit.pin.git_blob&&/PASS/.test(pp.status||pp.decision||""));
 ok("later parent407 count separately bound",pp.checks===407&&pp.findings===19);
 const pr=JSON.parse(raw("parent_peer_report"));
 ok("exact later parent report",pr.checks===407&&pr.findings===19&&pr.source.git_blob===R.parent_source.pin.git_blob&&pr.audit.git_blob===R.parent_audit.pin.git_blob&&pr.decision==="PASS");
 parentPeerBinding={status:"CLOSED_SOURCE_REVIEW_SEPARATELY_BOUND",source:R.parent_source.pin,audit:R.parent_audit.pin,reproduction:R.parent_peer.pin,checks:pp.checks,findings:pp.findings,not_replayed:true};
}
const newPhysicalCalls=calls.filter(c=>c.label.startsWith("actual reflected bit"));
const newSupplierCalls=calls.filter(c=>c.label.startsWith("full23")||c.label.startsWith("full13"));
ok("all15 new carry-bound arguments",newPhysicalCalls.length===3&&newPhysicalCalls.reduce((n,c)=>n+c.arity,0)===15);
ok("all36 new supplier arguments",newSupplierCalls.length===2&&newSupplierCalls.reduce((n,c)=>n+c.arity,0)===36);
findings.push(
 {id:1,title:"Original24 unchanged",detail:"Exact caller names, order, domains and all assumptions match the retained parent."},
 {id:2,title:"Complete parent inverse",detail:"Only an additive conclusion inside the existing future-Palindrome implication is introduced; complete source header and expanded audit invert to the parent."},
 {id:3,title:"SAME witnesses and cut",detail:"The same j/k/m/w,J/K/N/Q, canonical certificates and matchedStop are obtained and returned."},
 {id:4,title:"Pending labels remain historical",detail:"Frozen author metadata retains its pending source-review labels. Later generic and parent receipts are recorded separately."},
 {id:5,title:"Literal canonical helpers reused",detail:"All five helper bodies and complete adjacent-row setup equal the independently reviewed donor; no old helper proof was rerun."},
 {id:6,title:"Internal time and width room",detail:"Retained27≤N and canonical width relations establish all21-index rooms and sufficient predecessor time from numeric196_width_bounds."},
 {id:7,title:"Actual growing and nongrowing maps",detail:"Canonical M→K and K→J→C→B→F maps refer to the same actual rows, with exact N/N+1 widths and derived clocks."},
 {id:8,title:"Complete reflected bounds",detail:"All15 arguments of the three carry_bounded calls are checked, including actual admissibility projections and Nat.sub_le."},
 {id:9,title:"K20eleven forced",detail:"The K9 case gives F20nine. Both K10 branches contradict F20seven using the actual reflected B bit bound."},
 {id:10,title:"Correlated JCB21 bits",detail:"The exact F20seven affine equation and three bit bounds force reflected J/C/B21=1/0/1 over all Nat inputs."},
 {id:11,title:"Four future choices retained",detail:"The earlier future result supplies F21=2/3/11/12 without a new caller or future guard."},
 {id:12,title:"Full23 inverse application",detail:"Every generic argument, current map, strict room and lower/reflected inlet is checked against the same actual K/J/C/B/F."},
 {id:13,title:"Four complete older rows",detail:"Every one of the four K/J/C/B/F rows retains its exact reflected22 correlations and common lower22 bits0101."},
 {id:14,title:"Mixed inlet distinguished",detail:"The full13 growing call uses previousM20nine, currentlowerM21zero and both reflectedM20/M21one; it does not invoke an inapplicable equal-inlet profile."},
 {id:15,title:"SAME M21 values",detail:"The mixed result gives M21=K21+10, hence15 or16, and lowerM22one."},
 {id:16,title:"Reflected M22 remains free",detail:"No new result assigns this later reflected carry. The whole inherited M-phase history remains returned."},
 {id:17,title:"Complete imported audit",detail:"One expanded24-argument example applies every original argument and prints the exact fully qualified endpoint axioms."},
 {id:18,title:"Source-only scope",detail:"This independent review checks the additive source composition. No native elaboration, object, occurrence, global branch closure, controller or queue action is claimed."}
);
return {
 schema:"p196-independent-actual-seven-older24-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",
 source:R.source.pin,audit:R.audit.pin,checks:checks.length,findings:findings.length,
 original_arguments:24,new_supplier_arguments:36,new_carry_bound_arguments:15,imported_audit_arguments:24,
 check_records:checks,finding_results:findings,
 calls:calls.map(c=>c.result&&c.result.length>10000?{...c,result:undefined,result_pin:H.textPin(c.result)}:c),
 conditional_calls,projections:projections.map(p=>p.type.length>10000?{term:p.term,type_pin:H.textPin(p.type)}:p),
 arithmetic_contexts,logical_cases,equation_checks,width_certificates,let_bindings,correlated_rows:correlatedRows,
 preservation:{whole_parent:true,full_source_header_inverse:true,full_expanded_audit_inverse:true,same_original24:true,same_eight_witnesses:true,same_matchedStop:true,free_M_reflected22:true},
 reused:{generic36:{source:R.generic_source.pin.git_blob,reproduction:R.generic_peer.pin.git_blob,checks:362,findings:18,replayed:false},canonical_donor:{source:R.donor_source.pin.git_blob,reproduction:R.donor_receipt.pin.git_blob,checks:355,findings:18,replayed:false},prior312:{reproduction:R.prior312_peer.pin.git_blob,checks:340,findings:18,replayed:false},parent64:parentPeerBinding},
 frozen_author:{report:R.author_report.pin.git_blob,checks:author.checks,findings:author.findings,labels_preserved:true,program_replayed:false},
 source_corrections:0,audit_corrections:0,native_execution_performed:false,host_action_performed:false,old_suites_replayed:false,author_builder_executed:false,
 complete_input:H.textPin(U.json(I))
};
}
