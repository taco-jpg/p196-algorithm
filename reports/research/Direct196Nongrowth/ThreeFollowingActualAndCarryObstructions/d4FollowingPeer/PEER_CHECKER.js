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

const source=raw("source"),audit=raw("audit"),moduleName=I.expected.module;
for(const [key,r] of Object.entries(R)){const p=H.textPin(r.raw);ok("exact complete record "+key,same(p,{bytes:r.pin.bytes,sha256:r.pin.sha256,git_blob:r.pin.git_blob}));}
ok("selected source",H.textPin(source).git_blob==="33372c2088ee96d35706ea520df727ff905ec8f4");
ok("selected audit",H.textPin(audit).git_blob==="10cc28de5fa53fff5ef38fd9eb5d1d5535863dad");
ok("Foundation-only literal import",same(source.match(/^import .+$/gm),["import P196.Foundations.LychrelDigitSums"]));
ok("exact accepted Foundation source",H.textPin(raw("foundation")).git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2");
ok("source namespace",source.includes("namespace "+moduleName+"\n"));
for(const body of [source,audit])ok("resolved exact namespace opens",body.includes("open DecimalDigits FoldedDecimal DecimalZeroGap"));
ok("no sorry/axiom/unsafe source",!/\b(?:sorry|admit|unsafe)\b/.test(source)&&!/^axiom /m.test(source));
const donorPeer=JSON.parse(raw("helper_parent_peer"));
ok("reused exact823 source authority",donorPeer.checks===823&&donorPeer.findings===18&&donorPeer.source.git_blob==="4700c958049c3935280600aa27e518f243ef116c");
for(const n of I.expected.helpers)ok("literal closed helper "+n,U.decl(source,n)===U.decl(raw("helper_parent_source"),n));
const names=I.expected.publics.map(p=>p.name);
ok("complete public inventory",same(Array.from(source.matchAll(/^theorem (\w+)/gm),m=>m[1]),names));
const sigs=names.map(n=>U.signature(source,n)),bodies=names.map(n=>{const d=U.decl(source,n),s=U.signature(d,n);return d.slice(s.end+2).trim();});
const envs=sigs.map(environment);
for(let j=0;j<2;j++)ok("full source arity "+names[j],sigs[j].names.length===I.expected.publics[j].arity);
splitFacts(envs[0],"hLower",["hDL","hUL","hRL","hQL"]);
splitFacts(envs[0],"hBack",["hDB","hUB","hRB"]);
envs[0].hi=typed(bodies[0],"hi");envs[0].hiP=typed(bodies[0],"hiP");
ok("internal current room",eq(envs[0].hi,"i<L")&&eq(project("hRoom.2",envs[0]),"i+1<L"));
ok("internal previous room",eq(envs[0].hiP,"i-1<L"));
certificate_records.push({name:"first-index-room",premises:["0<i","i+1<L"],facts:["i<L","i-1<=i","i-1<L"],method:"Nat successor is strictly larger; Nat subtraction never increases its left operand."});
splitFacts(envs[1],"hPrevious",["hFPrev","hAPrev","hEPrev"]);
splitFacts(envs[1],"hLower",["hFL","hAL","hEL"]);
splitFacts(envs[1],"hBackPrevious",["hFBPrev","hABPrev","hEBPrev"]);
const ledgers=[
[["hDC","column_constraints",["d","L","i","hd","hi"]],["hDNC","column_constraints",["d","L","(i+1)","hd","hRoom.2"]],["hUC","column_constraints",["u","L","i","hu","hi"]],["hRC","column_constraints",["r","L","i","hr","hi"]],["hQC","column_constraints",["q","L","i","hq","hi"]],["hQPC","column_constraints",["q","L","(i-1)","hq","hiP"]],["eDU","nongrowing_balance",["d","L","i","hd","hi","hDNG"]],["eUR","nongrowing_balance",["u","L","i","hu","hi","hUNG"]],["eRQ","nongrowing_balance",["r","L","i","hr","hi","hRNG"]],["eQS","growing_balance",["q","L","i","hq","hRoom.1","hi","hQG"]]],
[["hFC","column_constraints",["f","N","i","hf","hRoom.2"]],["hAC","column_constraints",["a","(N+1)","i","ha","(by omega)"]],["hEC","column_constraints",["e","(N+2)","i","he","(by omega)"]],["eFA","growing_balance",["f","N","i","hf","hRoom.1","hRoom.2","hFG"]],["eAE","growing_balance",["a","(N+1)","i","ha","hRoom.1","(by omega)","hAG"]],["eED","growing_balance",["e","(N+2)","i","he","hRoom.1","(by omega)","hEG"]]]
];
for(let j=0;j<2;j++)for(const [local,helper,args]of ledgers[j]){
 const special={hi:(term,want)=>{if(term!=="(by omega)")return infer(term,envs[j]);ok("strict wider index caller",j===1&&eq(project("hRoom.2",envs[j]),"i<N")&&(eq(want,"i<N+1")||eq(want,"i<N+2")));certificate_records.push({name:local+"-strict-room",premise:"i<N",conclusion:want,method:"Adding one or two to N preserves a strict upper bound."});return want;}};
 envs[j][local]=typedCall(names[j]+"."+local,bodies[j],"have "+local+" :=",helper,U.signature(source,helper),args,envs[j],special);
}
ok("sixteen source helper calls",calls.length===16);
ok("ninety-one source helper arguments",calls.reduce((a,c)=>a+c.arity,0)===91);
for(const line of ["rw [hDU,hTwo,hDL,hDLNext,hDB] at eDU","change u i=4+backCarry d L (i+1) at eDU","rw [hUR,hUL,hULNext,hUB] at eUR","change r i=2*u i+backCarry u L (i+1) at eUR","rw [hRQ,hRL,hRLNext,hRB] at eRQ","rw [hQS,hPreviousQ,hQL,hQPB] at eQS"])ok("first actual map rewrite "+line,bodies[0].includes(line));
for(const line of ["rw [hFA,hFPrev,hFL,hFBPrev] at eFA","rw [hAE,hAPrev,hAL,hABPrev] at eAE","rw [hED,hEPrev,hEL,hEBPrev] at eED"])ok("second actual map rewrite "+line,bodies[1].includes(line));
const auditStarts=Array.from(audit.matchAll(/^example\b/gm));
ok("two complete imported examples",auditStarts.length===2);
for(let j=0;j<2;j++){
 const start=auditStarts[j].index,end=audit.indexOf("\n#print axioms ",start),block=audit.slice(start,end),renamed=block.replace(/^example/,"theorem peer_audit_"+j),as=U.signature(renamed,"peer_audit_"+j);
 ok("full imported type "+names[j],compact(as.source_type)===compact(sigs[j].source_type));
 const ab=renamed.slice(as.end+2).trim(),fq=moduleName+"."+names[j];
 typedCall("complete imported audit "+names[j],ab,"exact ",fq,sigs[j],sigs[j].names,environment(as));
 ok("exact imported proof "+names[j],compact(ab)==="byexact"+fq+sigs[j].names.join(""));
 ok("one full source axiom query "+names[j],(source.match(new RegExp("^#print axioms "+U.esc(names[j])+"$","gm"))||[]).length===1);
 ok("one fully qualified audit axiom query "+names[j],(audit.match(new RegExp("^#print axioms "+U.esc(fq)+"$","gm"))||[]).length===1);
}
ok("source/imported axioms two each",(source.match(/^#print axioms /gm)||[]).length===2&&(audit.match(/^#print axioms /gm)||[]).length===2);
ok("forty-five imported arguments",calls.slice(16).reduce((a,c)=>a+c.arity,0)===45);
const indexLedger={source_calls:16,source_arguments:91,imported_calls:2,imported_arguments:45};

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
const known1=["hTwo","hPreviousQ","hDL","hUL","hRL","hQL","hDB","hUB","hRB","hDU","hUR","hRQ","hQS"].map(n=>envs[0][n]);
const alias1=[["d i","dcur"],["d (i+1)","Dnext"],["carry d (i+1)","dn"],["carry d (i+2)","dnn"],["backCarry d L (i+1)","db"],["backCarry d L (i+2)","dbb"],["u i","u"],["carry u (i+1)","un"],["backCarry u L (i+1)","ub"],["r i","r"],["carry r (i+1)","rn"],["backCarry r L (i+1)","rb"],["q i","q"],["carry q (i+1)","qn"],["backCarry q L i","qb"],["backCarry q L (i+1)","qbn"],["backCarry q L (i-1)","qpb"],["carry q (i-1)","qpl"],["s i","s"]];
const F1=frame("full25",envs[0],ledgers[0].map(x=>x[0]),known1,alias1);
const C1=context(F1,"full25-initial");
for(const [local,v,n]of [["hDLNext","dn",0],["hULNext","un",0],["hRLNext","rn",1],["hQPB","qpb",1]]){needFixed(C1,v,n,local);fixedGoal(F1,C1,typed(bodies[0],local),"source typed "+local);}
boundGoal(F1,C1,typed(bodies[0],"hUHi"),"source U upper five");
boundGoal(F1,C1,typed(bodies[0],"hRLo"),"source R lower nine");
const Z=context(F1,"full25-zero-after-D",[["case_db_zero","db=0"]]);
for(const [local,v,n]of [["hUFour","u",4],["hRNine","r",9],["hRBN","rb",1],["hQZero","q",0],["hQLNext","qn",0],["hQB","qb",0],["hSEight","s",8]]){needFixed(Z,v,n,"zero case "+local);fixedGoal(F1,Z,typed(bodies[0],local),"zero source typed "+local);}
ok("same current no-eight caller",eq(envs[0].hNoEight,"s i≠8")&&bodies[0].includes("exact False.elim (hNoEight hSEight)"));
needBounds(C1,"db",0,1,"exhaustive actual D-next bit");
logical_cases.push({name:"actual D-next bit forced one",domain:"db is Nat and db<=1",zero_case:"All exact physical premises plus db=0 imply SAME s=8",exclusion:"Original caller says SAME s!=8",conclusion:"db=1",source:"hDBNext"});
const P=context(F1,"full25-surviving-one-after-D",[["derived_db_one","db=1"]]);
for(const [local,v,n]of [["hDBNext","db",1],["hUFive","u",5],["hQLNext","qn",0],["hQB","qb",0]]){needFixed(P,v,n,"surviving "+local);fixedGoal(F1,P,typed(bodies[0],local),"surviving source typed "+local);}
boundGoal(F1,P,typed(bodies[0],"hDNextLo"),"next D lower uses next-column admissibility");
linearGoal(F1,P,typed(bodies[0],"hRExact"),[["eUR.0",1]],"R actual affine free port");
linearGoal(F1,P,typed(bodies[0],"hQExact"),[["eRQ.0",1],["eUR.0",2]],"Q actual affine free ports");
linearGoal(F1,P,typed(bodies[0],"hSExact"),[["eQS.0",1],["eRQ.0",1],["eUR.0",2]],"S actual affine free ports");
const ret1=flatten(tree(sigs[0].returnType));
ok("first eight-field result",ret1.length===8);
const firstLocals=["hDBNext","hDNextLo","hUFive","hRExact","hQExact","hSExact","hQLNext","hQB"];
for(let j=0;j<8;j++)ok("first result field"+j,eq(ret1[j],typed(bodies[0],firstLocals[j])));
ok("first exact tuple order",bodies[0].includes("exact ⟨"+firstLocals.join(",")+"⟩"));

const known2=["hFPrev","hAPrev","hEPrev","hFL","hAL","hEL","hFBPrev","hABPrev","hEBPrev","hFA","hAE","hED"].map(n=>envs[1][n]);
const alias2=[["f i","f"],["a i","a"],["e i","e"],["d i","d"],["carry f (i+1)","fn"],["backCarry f N i","fb"],["backCarry f N (i+1)","fbb"],["carry a (i+1)","an"],["backCarry a (N+1) i","ab"],["backCarry a (N+1) (i+1)","abb"],["carry e (i+1)","en"],["backCarry e (N+2) i","eb"],["backCarry e (N+2) (i+1)","ebb"]];
const F2=frame("full20",envs[1],[...ledgers[1].map(x=>x[0]),"hDLower"],known2,alias2);
const C2=context(F2,"full20-initial");
needBounds(C2,"fn",0,1,"source F-next binary carry");
for(const bit of [0,1]){
 const c=context(F2,"full20-A-bounds-F-next-"+bit,[["source_Fnext_case","fn="+bit]]);
 if(c.contradiction)ok("A bound case closes by certified contradiction"+bit,true,c.contradiction);
 else for(const x of flatten(tree(typed(bodies[1],"hABounds"))))boundGoal(F2,c,x,"A interval source case"+bit+" "+x);
}
logical_cases.push({name:"A lies7through17",domain:"Actual carry fn is Nat and <=1",cases:[0,1],conclusion:"7<=a<=17",source:"hABounds"});
const ae=[["derived_A_lower","7≤a"],["derived_A_upper","a≤17"]];
for(const bit of [0,1]){
 const c=context(F2,"full20-E-upper-A-next-"+bit,[...ae,["source_Anext_case","an="+bit]]);
 if(c.contradiction)ok("E upper case closes by certified contradiction"+bit,true,c.contradiction);
 else boundGoal(F2,c,typed(bodies[1],"hEHi"),"E upper source case"+bit);
}
logical_cases.push({name:"E at most15",domain:"Actual carry an is Nat and <=1 from hAC",cases:[0,1],conclusion:"e<=15",source:"hEHi"});
const eh=[...ae,["derived_E_upper","e≤15"]];
const EC=context(F2,"full20-after-E-upper",eh);
for(const [local,v,n]of [["hELNext","en",0],["hEB","eb",0],["hALNext","an",1]]){needFixed(EC,v,n,"second "+local);fixedGoal(F2,EC,typed(bodies[1],local),"second source typed "+local);}
for(const text of flatten(tree(typed(bodies[1],"hEBounds"))))boundGoal(F2,EC,text,"second E7/8 "+text);
const az=context(F2,"full20-A-back-zero-conflict",[...eh,["source_Aback_zero","ab=0"]]);
ok("A reflected-zero branch universally impossible",!!az.contradiction,az.contradiction);
needBounds(C2,"ab",0,1,"source A-back binary carry");
logical_cases.push({name:"A reflected carry forced one",domain:"ab is Nat and <=1",zero_case:"Exact growing balances plus derived E<=15 imply contradictory integer bounds when ab=0",conclusion:"ab=1",source:"hAB"});
const common=[...eh,["derived_Aback_one","ab=1"]];
const CC=context(F2,"full20-common-four-fields",common);
for(const [local,v,n]of [["hALNext","an",1],["hAB","ab",1],["hELNext","en",0],["hEB","eb",0]]){needFixed(CC,v,n,"common "+local);fixedGoal(F2,CC,typed(bodies[1],local),"common source typed "+local);}
needBounds(CC,"a",9,10,"Nat A is exactly9 or10");
ok("exact source A cases",eq(typed(bodies[1],"hACases"),"a i=9 ∨ a i=10"));
logical_cases.push({name:"A source9/10 alternatives",premises:["a is Nat","9<=a","a<=10"],conclusion:"a=9 or a=10",source:"hACases"});
const result2=flatten(tree(sigs[1].returnType));
ok("common four fields and one exact correlated disjunction",result2.length===5);
for(let j=0;j<4;j++)ok("common field position"+j,eq(result2[j],typed(bodies[1],["hALNext","hAB","hELNext","hEB"][j])));
const rows2=flatten(tree(result2[4]),"or"),expectedRows=[[0,9,2,7,9,0],[0,10,3,8,10,0],[1,9,11,7,9,1],[1,10,12,8,10,1]];
ok("all four correlated rows retained",rows2.length===4);
const expectedText=expectedRows.map(([fn,a,f,e,d,fb])=>["f i="+f,"a i="+a,"e i="+e,"d i="+d,"carry f (i+1)="+fn,"backCarry f N i="+fb]);
for(let j=0;j<4;j++){
 const [fn,a,f,e,d,fb]=expectedRows[j],c=context(F2,"full20-correlated-row-"+j,[...common,["source_Fnext_case","fn="+fn],["source_A_case","a="+a]]);
 for(const [v,n]of [["f",f],["a",a],["e",e],["d",d],["fn",fn],["fb",fb]])needFixed(c,v,n,"correlated row"+j+" "+v);
 const actual=flatten(tree(rows2[j]));ok("row"+j+" complete6 fields",actual.length===6);
 for(let k=0;k<6;k++){ok("row"+j+" field"+k+" exact statement",eq(actual[k],expectedText[j][k]));fixedGoal(F2,c,actual[k],"row"+j+" field"+k+" universal arithmetic");}
}
ok("source final common tuple",bodies[1].includes("refine ⟨hALNext,hAB,hELNext,hEB,?_⟩"));
ok("source exact ordered Or tree",bodies[1].includes("exact Or.inl ⟨by omega,hNine,by omega,by omega,hZero,hFB⟩")&&bodies[1].includes("exact Or.inr (Or.inl ⟨by omega,hTen,by omega,by omega,hZero,hFB⟩)")&&bodies[1].includes("exact Or.inr (Or.inr (Or.inl ⟨by omega,hNine,by omega,by omega,hOne,hFB⟩))")&&bodies[1].includes("exact Or.inr (Or.inr (Or.inr ⟨by omega,hTen,by omega,by omega,hOne,hFB⟩))"));
ok("first current-only extra exclusion",sigs[0].names.at(-1)==="hNoEight"&&eq(envs[0].hNoEight,"s i≠8"));
ok("first following room retained",eq(envs[0].hRoom,"0<i ∧ i+1<L"));
ok("second current-only room retained",eq(envs[1].hRoom,"0<i ∧ i<N"));
ok("no added S admissibility",!gs(sigs[0]).some(g=>g.type.includes("Admissible")&&/\bs\b/.test(g.type)));
ok("no added D admissibility",!gs(sigs[1]).some(g=>g.type.includes("Admissible")&&/\bd\b/.test(g.type)));
const parentHelperNames=JSON.parse(raw("dependency_status")).helperNames;
ok("author dependency scope matches literal reused helpers",same(parentHelperNames,I.expected.helpers));
const author=JSON.parse(raw("author_report")),affineReport=JSON.parse(raw("affine_report")),affineInput=JSON.parse(raw("affine_input"));
ok("frozen author results bound read-only",author.checks===134&&author.findings===13&&author.source.git_blob===R.source.pin.git_blob&&author.audit.git_blob===R.audit.pin.git_blob);
ok("frozen new affine87 results bound read-only",affineReport.universal_implications===87&&affineReport.source.git_blob===R.source.pin.git_blob&&affineReport.audit.git_blob===R.audit.pin.git_blob);
ok("affine source/audit input bytes same",affineInput.source.raw===source&&affineInput.audit.raw===audit);
ok("all new physical equations retained in independent frames",Object.keys(F1.equations).length===4&&Object.keys(F2.equations).length===3);
ok("free first U/R following bits absent from callers",!sigs[0].binderText.includes("backCarry u L (i+1)")&&!sigs[0].binderText.includes("backCarry r L (i+1)"));
ok("free second F/A/E following bits absent from callers",!sigs[1].binderText.includes("backCarry f N (i+1)")&&!sigs[1].binderText.includes("backCarry a (N+1) (i+1)")&&!sigs[1].binderText.includes("backCarry e (N+2) (i+1)"));
findings.push(
 {topic:"Scope",result:"Exact full25/full20 generic suppliers only; no actual196 or actual24 claim."},
 {topic:"Imported identity",result:"Literal Foundation import and resolved DecimalDigits/FoldedDecimal/DecimalZeroGap opens."},
 {topic:"Reused physical lemmas",result:"Four complete private declarations are byte-identical to selected4700 and reuse peer823/18 without old proof execution."},
 {topic:"Full public callers",result:"All45 caller arguments and complete public types retained."},
 {topic:"Source helper callers",result:"Sixteen exact helper calls,91 arguments and width-dependent substitutions independently checked."},
 {topic:"First strict room",result:"i+1<L supplies the next admissible D column; i<L and i-1<L are derived internally."},
 {topic:"First zero-after branch",result:"Actual db=0 forces SAME S=8; only the explicit original S!=8 premise eliminates it."},
 {topic:"First surviving branch",result:"db=1 yields next D>=9 and U=5 using exact reflected bounds."},
 {topic:"Free ports",result:"Both U/R following reflected bits remain actual free ports in R,Q,S affine identities; no tail is chosen."},
 {topic:"Growing widths",result:"Second caller uses N,N+1,N+2; no D admissibility or next-D hypothesis is introduced."},
 {topic:"Growing arithmetic",result:"Unbounded Nat interval deductions give A7..17,E<=15,E7/8 and the four common carry values."},
 {topic:"Four rows",result:"Exact exhaustive source carry cases yield (F,A,E,D)=(2,9,7,9),(3,10,8,10),(11,9,7,9),(12,10,8,10), with correlated F lower/back0/0 or1/1."},
 {topic:"Outgoing bits",result:"No arbitrary outgoing reflected F/A/E bit is assigned in the input or final theorem."},
 {topic:"Full audit",result:"Both imported examples apply every argument and both fully qualified axiom queries are present."},
 {topic:"Arithmetic verification",result:"Every interval update is an exact integer inequality deduction; the three free-port formulas are independently checked linear identities. Only exhaustive source-proof carry cases are split, not a word, width, orbit or valuation census."},
 {topic:"Author evidence",result:"Frozen author134/13 and affine87 outputs are bound read-only; their programs were not replayed."},
 {topic:"Actual attachment",result:"The author's intended actual inlet ledger is retained as conditional. Actual34f787/e71c is outside this review."},
 {topic:"Status",result:"No identified source or audit correction. This independent source review is not Lean elaboration, kernel replay, native admission or activation."}
);
return {schema:"p196-seven-four-seven-independent-review-v1",decision:"PASS_SOURCE_REVIEW_ONLY_UNCOMPILED",reviewer:388,source:R.source.pin,audit:R.audit.pin,checks:checks.length,findings:findings.length,public_arities:[25,20],...indexLedger,source_axiom_queries:2,imported_axiom_queries:2,projection_reads:projections.length,interval_contexts:arithmetic_contexts.length,certified_interval_updates:arithmetic_contexts.reduce((n,c)=>n+c.trace.length,0),physical_equations:7,free_port_linear_identities:equation_checks.length,check_records:checks,finding_details:findings,typed_calls:calls,projection_records:projections,source_frames:[{name:F1.name,rows:F1.rows,equations:F1.equations,aliases:F1.aliases,extra:F1.extra},{name:F2.name,rows:F2.rows,equations:F2.equations,aliases:F2.aliases,extra:F2.extra}],arithmetic_context_records:arithmetic_contexts,logical_case_records:logical_cases,equation_records:equation_checks,source_index_certificates:certificate_records,reused:{source:R.helper_parent_source.pin,peer:R.helper_parent_peer.pin,checks:823,findings:18,replayed:false},author_frozen:{report:R.author_report.pin,affine_report:R.affine_report.pin,programs_executed:false},source_corrections:0,audit_corrections:0,qualification:"Exact deterministic source/API/arithmetic review; Lean elaboration and native execution remain pending. No actual24 review is included.",activity:I.activity};
