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
for(const [key,r]of Object.entries(R)){const p=H.textPin(r.raw);ok("exact complete record "+key,same(p,{bytes:r.pin.bytes,sha256:r.pin.sha256,git_blob:r.pin.git_blob}));}
ok("selected source",R.source.pin.git_blob==="08606b22bcc6b8abf32630e6d72cfc4d5fbd8629");
ok("selected audit",R.audit.pin.git_blob==="9d1ebebbd69448f47ea36c3308ce5e20856f223b");
ok("literal Foundation-only import",same(source.match(/^import .+$/gm),["import P196.Foundations.LychrelDigitSums"]));
ok("accepted Foundation identity",R.foundation.pin.git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2");
ok("resolved opens",source.includes("open DecimalDigits FoldedDecimal DecimalZeroGap")&&audit.includes("open DecimalDigits FoldedDecimal DecimalZeroGap"));
ok("exact namespace",source.includes("namespace "+moduleName+"\n"));
ok("no proof placeholder or unsafe declaration",!/\b(?:sorry|admit|unsafe)\b/.test(source)&&!/^axiom /m.test(source));
const old=JSON.parse(raw("helper_parent_peer"));ok("reused823/18 exact helper parent",old.checks===823&&old.findings===18&&old.source.git_blob==="4700c958049c3935280600aa27e518f243ef116c");
for(const name of I.expected.helpers)ok("byte-identical closed helper "+name,U.decl(source,name)===U.decl(raw("helper_parent_source"),name));
const names=I.expected.publics.map(x=>x.name);
ok("complete two public inventory",same(Array.from(source.matchAll(/^theorem (\w+)/gm),m=>m[1]),names));
const sigs=names.map(n=>U.signature(source,n)),bodies=names.map(n=>{const d=U.decl(source,n),s=U.signature(d,n);return d.slice(s.end+2).trim();}),envs=sigs.map(environment);
for(let j=0;j<2;j++)ok("full public arity "+names[j],sigs[j].names.length===I.expected.publics[j].arity);
splitFacts(envs[0],"hLower",["hKL","hJL","hCL","hBL"]);splitFacts(envs[0],"hBack",["hKB","hJB","hCBk","hBB"]);
const ledgers=[
[["hKC","column_constraints",["k","W","i","hk","hi"]],["hJCst","column_constraints",["j","W","i","hj","hi"]],["hCC","column_constraints",["c","W","i","hc","hi"]],["hBC","column_constraints",["b","W","i","hb","hi"]],["eKJ","nongrowing_balance",["k","W","i","hk","hi","hKNG"]],["eJC","nongrowing_balance",["j","W","i","hj","hi","hJNG"]],["eCB","nongrowing_balance",["c","W","i","hc","hi","hCNG"]],["eBF","nongrowing_balance",["b","W","i","hb","hi","hBNG"]]],
[["hMC","column_constraints",["m","N","i","hm","hRoom.2"]],["hBalance","growing_balance",["m","N","i","hm","hRoom.1","hRoom.2","hGrow"]]]
];
for(let j=0;j<2;j++)for(const [local,helper,args]of ledgers[j])envs[j][local]=typedCall(names[j]+"."+local,bodies[j],"have "+local+" :=",helper,U.signature(source,helper),args,envs[j]);
ok("ten source helper calls",calls.length===10);ok("56 source helper arguments",calls.reduce((s,x)=>s+x.arity,0)===56);
for(const line of ["rw [hKJ,hKL,hKB] at eKJ","rw [hJC,hJL,hJB] at eJC","rw [hCB,hCL,hCBk,hCNextLow] at eCB","rw [hBF,hBL,hBB,hBNextLow] at eBF"])ok("actual nongrowing rewrite "+line,bodies[0].includes(line));
ok("actual mixed growing rewrite",bodies[1].includes("rw [hMK,hPrevious,hLower,hPreviousBack,hBack] at hBalance"));
const starts=Array.from(audit.matchAll(/^example\b/gm));ok("two complete audit examples",starts.length===2);
for(let j=0;j<2;j++){
 const start=starts[j].index,end=audit.indexOf("\n#print axioms ",start),block=audit.slice(start,end).replace(/^example/,"theorem review_audit_"+j),as=U.signature(block,"review_audit_"+j),ab=block.slice(as.end+2).trim(),fq=moduleName+"."+names[j];
 ok("complete imported type "+names[j],compact(as.source_type)===compact(sigs[j].source_type));
 typedCall("imported audit "+names[j],ab,"exact ",fq,sigs[j],sigs[j].names,environment(as));
 ok("complete exact audit application "+names[j],compact(ab)==="byexact"+fq+sigs[j].names.join(""));
 ok("source axiom query "+names[j],(source.match(new RegExp("^#print axioms "+U.esc(names[j])+"$","gm"))||[]).length===1);
 ok("fully qualified imported axiom query "+names[j],(audit.match(new RegExp("^#print axioms "+U.esc(fq)+"$","gm"))||[]).length===1);
}
ok("all36 audit arguments",calls.slice(10).reduce((s,x)=>s+x.arity,0)===36);
ok("two source/imported queries each",(source.match(/^#print axioms /gm)||[]).length===2&&(audit.match(/^#print axioms /gm)||[]).length===2);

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

const known1=["hKL","hJL","hCL","hBL","hKB","hJB","hCBk","hBB","hKJ","hJC","hCB","hBF"].map(n=>envs[0][n]);
const aliases1=[["k i","k"],["j i","j"],["c i","c"],["b i","b"],["f i","f"],["carry k (i+1)","kn"],["carry j (i+1)","jn"],["carry c (i+1)","cn"],["carry b (i+1)","bn"],["backCarry k W (i+1)","kb"],["backCarry j W (i+1)","jb"],["backCarry c W (i+1)","cb"],["backCarry b W (i+1)","bb"]];
const F1=frame("full23",envs[0],ledgers[0].map(x=>x[0]),known1,aliases1);
const C1=context(F1,"full23-initial");
needFixed(C1,"cn",0,"C next lower zero");fixedGoal(F1,C1,typed(bodies[0],"hCNextLow"),"source C next lower type");
boundGoal(F1,C1,typed(bodies[0],"hBLo"),"B current at least9");
needFixed(C1,"bn",1,"B next lower one");fixedGoal(F1,C1,typed(bodies[0],"hBNextLow"),"source B next lower type");
const fchoices=flatten(tree(envs[0].hChoices),"or");
ok("four exact original F choices",fchoices.length===4&&fchoices.every((x,n)=>eq(x,"f i="+[2,3,11,12][n])));
ok("source F upper type",eq(typed(bodies[0],"hFHi"),"f i≤12"));
for(const n of[2,3,11,12])ok("each explicit original F choice at most12 "+n,n<=12);
logical_cases.push({name:"F upper12",source:"hChoices",alternatives:[2,3,11,12],conclusion:"f<=12",method:"The exact original disjunction is exhaustive; every listed numeral is <=12."});
const ZJ=context(F1,"full23-J-next-zero-derivation",[["source_case","jn=0"]]);
fixedGoal(F1,ZJ,typed(bodies[0],"hJNine"),"zero J case J9");
boundGoal(F1,ZJ,typed(bodies[0],"hCLo"),"zero J case C>=8");
boundGoal(F1,ZJ,typed(bodies[0],"hBHigh"),"zero J case B>=16");
const ZJC=context(F1,"full23-J-next-zero-conflict",[["source_case","jn=0"],["derived_f_upper","f≤12"]]);
ok("J-next zero incompatible with current output choices",!!ZJC.contradiction,ZJC.contradiction);
needBounds(C1,"jn",0,1,"actual J-next bit exhaustive");
logical_cases.push({name:"J-next one",domain:"Nat jn<=1",zero_case:"jn0 gives B>=16 and F>=13, conflicting with original F<=12",conclusion:"jn1"});
const KOne=context(F1,"full23-K-next-one-derivation",[["source_case","kn=1"]]);
fixedGoal(F1,KOne,typed(bodies[0],"hKNine"),"one K case K9");
fixedGoal(F1,KOne,typed(bodies[0],"hKNextBack"),"one K case following reflected K0");
fixedGoal(F1,KOne,typed(bodies[0],"hJNine"),"one K case J9");
const KConflict=context(F1,"full23-K-next-one-conflict",[["source_case","kn=1"],["derived_j_next","jn=1"],["derived_f_upper","f≤12"]]);
ok("K-next one conflicts with derived J-next one",!!KConflict.contradiction,KConflict.contradiction);
needBounds(C1,"kn",0,1,"actual K-next bit exhaustive");
logical_cases.push({name:"K-next zero",domain:"Nat kn<=1",one_case:"kn1 forces K9/KbackNext0/J9, incompatible with J lower0 and derived next lower1",conclusion:"kn0"});
const common=[["derived_f_upper","f≤12"],["derived_j_next","jn=1"],["derived_k_next","kn=0"]],CC=context(F1,"full23-common-lower-frame",common);
const ret=flatten(tree(sigs[0].returnType)),commonNames=["hKNextLow","hJNextLow","hCNextLow","hBNextLow"];
ok("four common lower fields and correlated disjunction",ret.length===5);
for(let n=0;n<4;n++){ok("common field exact type "+n,eq(ret[n],typed(bodies[0],commonNames[n])));fixedGoal(F1,CC,ret[n],"common field universal "+n);}
ok("source common tuple exact",bodies[0].includes("refine ⟨"+commonNames.join(",")+",?_⟩"));
const rows=flatten(tree(ret[4]),"or"),expected=[
 [2,5,12,5,10,1,1,0,1],
 [3,5,12,5,11,1,1,1,0],
 [11,6,13,7,15,0,1,1,0],
 [12,6,13,7,15,0,1,1,1]
],variables=["f","k","j","c","b","kb","jb","cb","bb"],actualTerms=["f i","k i","j i","c i","b i","backCarry k W (i+1)","backCarry j W (i+1)","backCarry c W (i+1)","backCarry b W (i+1)"];
ok("exact four output rows",rows.length===4);
for(let n=0;n<4;n++){
 const c=context(F1,"full23-F-choice-"+expected[n][0],[...common,["original_F_choice","f="+expected[n][0]]]),fields=flatten(tree(rows[n]));
 ok("row"+n+" complete9 fields",fields.length===9);
 for(let z=0;z<9;z++){ok("row"+n+" exact source field"+z,eq(fields[z],actualTerms[z]+"="+expected[n][z]));needFixed(c,variables[z],expected[n][z],"row"+n+" "+variables[z]);fixedGoal(F1,c,fields[z],"row"+n+" field"+z+" universal");}
}
ok("original F disjunction split retained",bodies[0].includes("rcases hChoices with hTwo | hThree | hEleven | hTwelve"));
ok("ordered Or constructors retain every alternative",bodies[0].includes("exact Or.inl ⟨hTwo")&&bodies[0].includes("exact Or.inr (Or.inl ⟨hThree")&&bodies[0].includes("exact Or.inr (Or.inr (Or.inl ⟨hEleven")&&bodies[0].includes("exact Or.inr (Or.inr (Or.inr ⟨hTwelve"));
const known2=["hMK","hPrevious","hLower","hPreviousBack","hBack"].map(n=>envs[1][n]);
const aliases2=[["m i","m"],["k i","k"],["carry m (i+1)","mn"],["backCarry m N (i+1)","mb"]];
const F2=frame("full13-mixed",envs[1],["hMC","hBalance"],known2,aliases2),CM=context(F2,"full13-current-reflected-one");
boundGoal(F2,CM,typed(bodies[1],"hMLo"),"mixed current M at least9");
ok("unequal lower and previous reflected inlet exact",eq(envs[1].hLower,"carry m i=0")&&eq(envs[1].hPreviousBack,"backCarry m N (i-1)=1")&&eq(envs[1].hBack,"backCarry m N i=1"));
const kchoices=flatten(tree(envs[1].hChoices),"or");ok("exact original K choices",kchoices.length===2&&eq(kchoices[0],"k i=5")&&eq(kchoices[1],"k i=6"));
logical_cases.push({name:"mixed K five/six bounds",source:"hChoices",alternatives:[5,6],conclusion:"5<=k<=6"});
const mixed=[["original_K_lower","5≤k"],["original_K_upper","k≤6"]],MC=context(F2,"full13-five-six-common",mixed);
needFixed(MC,"mn",1,"mixed M next lower one");fixedGoal(F2,MC,typed(bodies[1],"hNextLow"),"source mixed next lower type");
linearGoal(F2,MC,typed(bodies[1],"hExact"),[["hBalance.0",1]],"mixed M equals K plus10");
const mr=flatten(tree(sigs[1].returnType));ok("mixed two common fields and disjunction",mr.length===3&&eq(mr[0],typed(bodies[1],"hExact"))&&eq(mr[1],typed(bodies[1],"hNextLow")));
const mrows=flatten(tree(mr[2]),"or");ok("mixed two exact alternatives",mrows.length===2);
for(let n=0;n<2;n++){
 const kval=5+n,mval=15+n,c=context(F2,"full13-K-"+kval,[["original_K_choice","k="+kval]]),fields=flatten(tree(mrows[n]));
 ok("mixed row"+n+" exact pair",fields.length===2&&eq(fields[0],"k i="+kval)&&eq(fields[1],"m i="+mval));
 needFixed(c,"k",kval,"mixed K choice"+n);needFixed(c,"m",mval,"mixed M value"+n);needFixed(c,"mn",1,"mixed next lower"+n);
 fixedGoal(F2,c,fields[0],"mixed row K"+n);fixedGoal(F2,c,fields[1],"mixed row M"+n);
 ok("mixed following M reflected bit not narrowed artificially"+n,c.bounds.mb.lo===0&&c.bounds.mb.hi===1,{derived:c.bounds.mb});
}
ok("mixed source final tuple and exact cases",bodies[1].includes("refine ⟨hExact,hNextLow,?_⟩")&&bodies[1].includes("exact Or.inl ⟨hFive,by omega⟩")&&bodies[1].includes("exact Or.inr ⟨hSix,by omega⟩"));
ok("mixed requires only current strict room",eq(envs[1].hRoom,"0<i ∧ i<N"));
ok("full23 requires no extra positive index",eq(envs[0].hi,"i<W")&&!sigs[0].names.includes("hi0"));
ok("no arbitrary F admissibility",!gs(sigs[0]).some(g=>g.type.includes("Admissible")&&/\bf\b/.test(g.type)));
ok("no K admissibility in mixed public",!gs(sigs[1]).some(g=>g.type.includes("Admissible")&&/\bk\b/.test(g.type)));
ok("following M reflected bit absent from callers and return",!sigs[1].source_type.includes("backCarry m N (i+1)"));
ok("no equal-inlet supplier call or import",!source.includes("GrowingMatchedOffset")&&!source.includes("physical_matched_growing_offset"));
const a=JSON.parse(raw("author_report")),p=JSON.parse(raw("affine_report")),ai=JSON.parse(raw("affine_input"));
ok("author144/12 bound without replay",a.checks===144&&a.findings===12&&a.source.git_blob===R.source.pin.git_blob&&a.audit.git_blob===R.audit.pin.git_blob);
ok("new82 universal implications bound read-only",p.checks===84&&p.universal_implications===82&&p.source.git_blob===R.source.pin.git_blob&&p.audit.git_blob===R.audit.pin.git_blob);
ok("author affine exact source/audit input",ai.source.raw===source&&ai.audit.raw===audit);
const ledger=JSON.parse(raw("caller_ledger"));ok("intended actual ledger conditional only",ledger.status==="SOURCE_ONLY_UNCOMPILED_GENERIC_NO_ACTUAL_MUTATION"&&ledger.intendedActualParent==="34f787e8055bf844deb68ace30dd5c84cd6b7b22");
findings.push(
 {topic:"Scope",result:"Exact full23/full13 generic source only; no actual24 mutation or occurrence claim."},
 {topic:"Foundation",result:"Literal Foundation-only import with the exact resolved namespace opens."},
 {topic:"Reused proofs",result:"All four private physical helpers are byte-identical to selected4700; peer823/18 reused without proof replay."},
 {topic:"Public interfaces",result:"All36 explicit caller arguments and complete audited types match."},
 {topic:"Caller applications",result:"All10 source helper calls/56 arguments, including current width/room/map substitutions, pass."},
 {topic:"First lower frame",result:"Current lower1001/reflected0101 yields common following lower0101."},
 {topic:"J following lower",result:"The zero case forces B>=16 and outputF>=13, contradicting the retained output alternatives."},
 {topic:"K following lower",result:"The one case forces K9, following reflectedK0 and J9, contradicting derived J following lower1."},
 {topic:"Complete correlated rows",result:"F2/3/11/12 retain all exact K/J/C/B values and all four following reflected bits; no row is discarded."},
 {topic:"Mixed inlet",result:"Current M lower0 and previous reflectedM1 are deliberately unequal; no equal-inlet theorem is invoked."},
 {topic:"Mixed balance",result:"The actual growing balance gives M=K+10 with following lowerM1 for K5/6, hence M15/16."},
 {topic:"Free M port",result:"Following reflectedM is absent from the caller and return assignments; the independent local bounds remain0..1 in both cases."},
 {topic:"Room",result:"Full23 needs i<W only. Full13 needs0<i<N; no stricter next-column room is added."},
 {topic:"No added admissibility",result:"No F admissibility is assumed by23; no K admissibility is assumed by13."},
 {topic:"Audit",result:"Both complete applied audits and fully qualified axiom queries are present."},
 {topic:"Arithmetic method",result:"Exact universal integer interval deductions and one affine identity; only original disjunction/carry proof cases are split, with no finite word/width/orbit census."},
 {topic:"History",result:"Original author144/12 and82 universal-implication outputs are preserved read-only; no author or old solver program is executed."},
 {topic:"Status",result:"No identified source/audit correction. Lean elaboration, native execution and actual attachment remain outside this review."}
);
return {schema:"p196-seven-four-seven-older-independent-review-v1",decision:"PASS_SOURCE_REVIEW_ONLY_UNCOMPILED",reviewer:388,source:R.source.pin,audit:R.audit.pin,checks:checks.length,findings:findings.length,public_arities:[23,13],source_calls:10,source_arguments:56,imported_calls:2,imported_arguments:36,source_axiom_queries:2,imported_axiom_queries:2,projection_reads:projections.length,interval_contexts:arithmetic_contexts.length,certified_interval_updates:arithmetic_contexts.reduce((n,c)=>n+c.trace.length,0),physical_equations:5,affine_identities:equation_checks.length,check_records:checks,finding_details:findings,typed_calls:calls,projection_records:projections,source_frames:[{name:F1.name,rows:F1.rows,equations:F1.equations,aliases:F1.aliases,extra:F1.extra},{name:F2.name,rows:F2.rows,equations:F2.equations,aliases:F2.aliases,extra:F2.extra}],arithmetic_context_records:arithmetic_contexts,logical_case_records:logical_cases,equation_records:equation_checks,reused:{source:R.helper_parent_source.pin,peer:R.helper_parent_peer.pin,checks:823,findings:18,replayed:false},author_frozen:{report:R.author_report.pin,affine_report:R.affine_report.pin,programs_executed:false},source_corrections:0,audit_corrections:0,qualification:"Independent exact source/API/arithmetic review; no native elaboration or actual24 review is included.",activity:I.activity};
