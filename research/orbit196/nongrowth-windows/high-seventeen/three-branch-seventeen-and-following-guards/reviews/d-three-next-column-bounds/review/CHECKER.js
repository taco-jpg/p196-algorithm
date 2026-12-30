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


for(const[k,v]of Object.entries(R)){const p=H.textPin(v.raw);for(const z of["bytes","sha256","git_blob"])ok("whole "+k+" "+z,p[z]===v.pin[z]);}
const source=raw("source"),audit=raw("audit"),parent=raw("helper_parent_source"),name="three_profile_next_column_bound",module="P196.Direct196Nongrowth.ThreeProfileNextColumnBound";
const sig=U.signature(source,name),auditSig=U.signature(audit,"audit_"+name),decl=U.decl(source,name),sLocal=U.signature(decl,name),body=decl.slice(sLocal.end+2).trim();
const case18=body.slice(body.indexOf("have hNotEighteen"),body.indexOf("have hUpper")),case17=body.slice(body.indexOf("intro hSeventeen"));
const helperNames=["back_bit","nongrowing_balance","column_constraints"],helpers=Object.fromEntries(helperNames.map(n=>[n,U.signature(source,n)]));
ok("one public18",sig.names.length===18&&(source.match(/^theorem /gm)||[]).length===1);
ok("Foundation only",same(source.match(/^import .+$/gm),["import P196.Foundations.LychrelDigitSums"]));
ok("exact three private helpers",(source.match(/^private theorem /gm)||[]).length===3);
for(const n of helperNames)ok("literal parent helper "+n,U.decl(source,n)===U.decl(parent,n));
ok("correct namespaces",source.includes("open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\n")&&audit.includes("open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\n"));
ok("audit exact import",audit.startsWith("import "+module+"\n"));
ok("entire applied audit type",compact(sig.source_type)===compact(auditSig.source_type));
ok("no holes or native shortcut",!/\b(sorry|admit|axiom|native_decide)\b/.test(source+audit));
for(const text of[source,audit])ok("one fully qualified axiom query",(text.match(/^#print axioms /gm)||[]).length===1&&text.includes("#print axioms "+module+"."+name));
const meta=JSON.parse(raw("metadata")),author=JSON.parse(raw("author_report")),ar=JSON.parse(raw("author_reproduction")),peer=JSON.parse(raw("helper_parent_peer"));
ok("metadata caller type and18 names",meta.full_arity===18&&same(meta.arguments,sig.names)&&compact(meta.complete_type)===compact(sig.source_type));
ok("metadata selected bytes",meta.source.git_blob===R.source.pin.git_blob&&meta.audit.git_blob===R.audit.pin.git_blob);
ok("original author144/8 first run retained",author.check_count===144&&author.finding_count===8&&ar.history.build_invocations===1&&ar.history.author_invocations===1&&ar.history.failed_invocations===0);
ok("parent620/16 reused",peer.checks===620&&peer.findings===16&&peer.source.git_blob===R.helper_parent_source.pin.git_blob);
const env=environment(sig);
for(const[k,t]of Object.entries(I.expected_inputs))ok("exact caller "+k,k==="hNotBoth"?compact(env[k])===compact(t):eq(env[k],t));
ok("all18 original names",same(sig.names,Object.keys(I.expected_inputs)));
ok("no guard or next coefficient",!sig.binderText.includes("Guard")&&!sig.binderText.includes("Palindrome")&&!sig.binderText.includes("d (j+1)")&&!sig.binderText.includes("j+1<L"));
ok("same current room only",eq(env.hj,"j<L")&&!sig.binderText.includes("0<j"));
const sites=[...body.matchAll(/\bhave\s+(\w+)\s*:=\s*(column_constraints|nongrowing_balance)\b/g)];
ok("all five helper sites",sites.length===5&&I.math.calls.length===5);
for(let j=0;j<sites.length;j++){
 const m=sites[j],plan=I.math.calls[j],line=body.slice(m.index,body.indexOf("\n",m.index));
 ok("helper site "+j,m[1]===plan.local&&m[2]===plan.helper);
 env[plan.local]=typedCall("source "+plan.local,line,"have "+plan.local+" :=",plan.helper,helpers[plan.helper],plan.args,env);
}
ok("full27 source helper operands",calls.length===5&&calls.reduce((n,c)=>n+c.arity,0)===27);
ok("two literal SAME rewrites",body.includes("rw [hDU] at eD")&&body.includes("rw [hUR] at eU"));
const cc=Object.fromEntries(["hDC","hUC","hRC"].map(k=>[k,flatten(tree(env[k]))]));
const aliases=Object.entries(I.math.bits).map(([k,v])=>v+"="+k),given=["hDLow","hULow","hRLow","hDBack"].map(n=>env[n]);
function inequality(s,rs=[]){const a=JSON.parse(canon(s,rs));if(a.op!=="≤")throw Error("inequality required");return form(a);}
for(const[b,h]of[["a","hDC"],["b","hUC"],["c","hRC"]])ok("actual free reflected bit "+b,eq(cc[h][4],I.math.bits[b]+"≤1"));
const certs=Object.fromEntries(I.math.certificates.map(c=>[c.name,c])),used=new Set(),proofLog=[];
function certify(name){if(!used.has(name)){verifyCertificate(certs[name]);used.add(name);}}
ok("D lower actual reflected inlet",same(inequality(cc.hDC[7],[...given,...aliases,"d j=d"]),form(ast(certs.D_lower_nine.premises[1]))));
certify("D_lower_nine");
ok("source lower bound",eq(typed(body,"hLower"),"9≤d j"));
function coefficient(label,equation,target,facts){
 const map=equation==="eD"?env.hDU:env.hUR,rs=[...given,map,...facts];
 ok("exact actual balance "+label,same(eqLinear(env[equation],rs),eqLinear(target)),{source:env[equation],rewrites:rs,result:target});
 facts.push(target);proofLog.push({kind:"coefficient",label,equation:env[equation],rewrites:rs,result:target});
}
function quotient(j,facts){
 const p=I.math.ports[j],c=certs["quotient_"+j],bounds=cc[p.physical],fields=p.kind==="lower"?[5,6]:[7,8],rs=[...given,...facts,...aliases,p.target+"=n"];
 const expected={...p.coefficients,$:p.constant};
 ok("quotient numerator polynomial "+p.name,same(affine(ast(p.expression)),clean(expected)));
 const upper=p.constant+Object.values(p.coefficients).reduce((n,x)=>n+x,0);
 ok("symbolic complete interval "+p.name,10*p.output<=p.constant&&upper<=10*p.output+9&&Object.values(p.coefficients).every(x=>x>=0&&Number.isInteger(x)));
 for(let k=0;k<2;k++)ok("physical quotient "+p.name+" "+k,same(inequality(bounds[fields[k]],rs),form(ast(c.premises[3+k]))),{physical:bounds[fields[k]],rewrites:rs,expected:c.premises[3+k]});
 certify(c.name);facts.push(p.target+"="+p.output);
 proofLog.push({kind:"quotient",name:p.name,interval:[p.constant,upper],certificate:c.name,actual_target:p.target+"="+p.output});
}
function checkType(where,n,t){ok("source local "+n+" "+t,eq(typed(where,n),t));}
const f18=["d j=18"];
quotient(0,f18);checkType(case18,"hDNextLow","carry d (j+1)=1");
coefficient("D18 U exact","eD","u j=16+backCarry d L (j+1)",f18);
certify("U18_range");checkType(case18,"hULarge","16≤u j");
quotient(1,f18);checkType(case18,"hUNextLow","carry u (j+1)=1");
quotient(2,f18);checkType(case18,"hUBack","backCarry u L j=1");
coefficient("D18 R exact","eU","r j=12+2*backCarry d L (j+1)+backCarry u L (j+1)",f18);
certify("R18_range");checkType(case18,"hRLarge","12≤r j");
quotient(3,f18);checkType(case18,"hRBack","backCarry r L j=1");
ok("D18 enters only local contradiction",case18.includes("intro hEighteen")&&case18.includes("exact hNotBoth ⟨hUBack,hRBack⟩"));
ok("exact forbidden conjunction",compact(env.hNotBoth)==="¬(backCarryuLj=1∧backCarryrLj=1)");
ok("not18 public derived fact",eq(typed(body,"hNotEighteen"),"d j≠18"));
certify("D_upper_endpoint");
ok("D admissible upper18",eq(cc.hDC[0],"d j≤18"));
checkType(body,"hUpper","d j≤17");
ok("Nat endpoint exclusion scope",I.logic.upper==="If Nat d is not≤17 then18≤d. Together with d≤18 the endpoint certificate yields d=18, contradicting the proved local hNotEighteen. This is a contradiction hypothesis, not an extra caller.");
const f17=["d j=17"];
quotient(4,f17);checkType(case17,"hDNextLow","carry d (j+1)=1");
coefficient("D17 U exact","eD","u j=14+backCarry d L (j+1)",f17);
certify("U17_range");checkType(case17,"hURange","14≤u j ∧ u j≤15");
quotient(5,f17);checkType(case17,"hUNextLow","carry u (j+1)=1");
quotient(6,f17);checkType(case17,"hUBack","backCarry u L j=1");
coefficient("D17 R free exact","eU","r j=8+2*backCarry d L (j+1)+backCarry u L (j+1)",f17);
certify("positive_bit_one");
ok("R current bit is bounded",eq(cc.hRC[3],"backCarry r L j≤1"));
ok("not-both gives only R current zero",I.logic.notBoth==="Under the already-derived U current reflected1, a nonzero Nat R current reflected bit is≥1 and≤1, hence1. This contradicts the original not-both inlet. Therefore only R current reflected is set to0; the following R bit remains free.");
f17.push("backCarry r L j=0");checkType(case17,"hRBack","backCarry r L j=0");
const rUpperActual=inequality(cc.hRC[8],[...given,"backCarry r L j=0",...aliases,"r j=r"]);
ok("same reflected upper at R",same(rUpperActual,form(ast(certs.R_upper_nine.premises[0]))));
certify("R_upper_nine");checkType(case17,"hRSmall","r j≤9");
const coarse="r j=8+2*backCarry d L (j+1)+backCarry u L (j+1)";
ok("D after-zero exact equation",same(eqLinear(coarse,[...aliases,"r j=r"]),eqLinear(certs.D17_after_zero.premises[0])));
ok("D after-zero exact reflected constraint",same(rUpperActual,form(ast(certs.D17_after_zero.premises[1]))));
certify("D17_after_zero");f17.push("backCarry d L (j+1)=0");checkType(case17,"hDNextBack","backCarry d L (j+1)=0");
const uf="u j=14",rf="r j=8+backCarry u L (j+1)";
ok("conditional U14 transport",canon("u j=14+backCarry d L (j+1)",["backCarry d L (j+1)=0"])===canon(uf));
ok("conditional R profile transport",same(eqLinear(coarse,["backCarry d L (j+1)=0"]),eqLinear(rf)));
checkType(case17,"hUFourteen",uf);checkType(case17,"hRProfile",rf);f17.push(uf,rf);
const rLowerRs=[...given,rf,...aliases,"carry r (j+1)=k"];
for(let k=0;k<2;k++)ok("same R lower quotient for equality "+k,same(inequality(cc.hRC[5+k],rLowerRs),form(ast(certs.R_next_lower_equals_U_after.premises[1+k]))));
certify("R_next_lower_equals_U_after");
checkType(case17,"hRNextLow","carry r (j+1)=backCarry u L (j+1)");
ok("same fixed R formula in following sum",same(eqLinear(rf,[...aliases,"r j=r"]),eqLinear(certs.following_reflected_sum.premises[0])));
certify("following_reflected_sum");checkType(case17,"hNextBackSum","backCarry u L (j+1)+backCarry r L (j+1)≤1");
certify("fixed_R_range");
ok("all18 current universal contracts used",used.size===18&&certificate_records.length===18);
for(const [n,expression,physical,target]of[["U18_range","v=16+a","u j=16+backCarry d L (j+1)","u j=v"],["R18_range","v=12+2*a+b","r j=12+2*backCarry d L (j+1)+backCarry u L (j+1)","r j=v"],["U17_range","v=14+a","u j=14+backCarry d L (j+1)","u j=v"]]){ok("source-bound affine range "+n,certs[n].premises[3]===expression);ok("actual affine range instantiation "+n,same(eqLinear(physical,[...aliases,target]),eqLinear(expression)));}
const top=flatten(tree(sig.returnType));ok("three top result fields",top.length===3&&eq(top[0],"9≤d j")&&eq(top[1],"d j≤17"));
const cond=tree(top[2]);ok("D17 is conclusion-side only",cond.op==="implies"&&eq(cond.l.raw,"d j=17")&&!sig.binderText.includes("d j=17"));
const fields=flatten(cond.r);ok("eleven exact conditional fields",fields.length===11&&fields.every((x,j)=>eq(x,I.math.conditional_fields[j])));
ok("outer complete constructor",body.includes("refine ⟨hLower,hUpper,?_⟩")&&body.includes("intro hSeventeen"));
const tupleMatch=/exact\s*⟨([\s\S]*?)⟩\s*$/.exec(case17),tuple=tupleMatch?tupleMatch[1].split(",").map(x=>x.trim()):[];
ok("eleven complete returned proofs",same(tuple,I.math.return_terms));
const resultEnv={...env};
for(const n of["hDNextBack","hUFourteen","hDNextLow","hUNextLow","hUBack","hRBack","hRProfile","hRNextLow","hNextBackSum","hRSmall"])resultEnv[n]=typed(case17,n);
for(let j=0;j<tuple.length;j++){
 if(tuple[j]==="(by omega)"){ok("only returned R lower bound gap",j===9&&eq(fields[j],"8≤r j"));continue;}
 ok("returned conditional field "+j,eq(infer(tuple[j],resultEnv),fields[j]));
}
const aa=extractArgs(audit,"exact "+module+"."+name,module+"."+name,18);ok("complete18 audit arguments",same(aa,sig.names));
const ae=environment(auditSig);for(const g of gs(sig))for(const n of g.names)ok("audit input "+n,n==="hNotBoth"?compact(ae[n])===compact(g.type):eq(ae[n],g.type));
findings.push(
 {id:"type",result:"Single unchanged full18 endpoint, exact imported18-argument audit, two bound fields and a conclusion-side17 case with11 correlated fields."},
 {id:"domain",result:"Only current room j<L, SAME D/U/R admissibility, two nongrowth clocks and two current maps. No future guard, next coefficient or additional room assumption."},
 {id:"helpers",result:"Three helper bodies are byte-literal from b13f; completed620/16 is reused without proof-suite replay."},
 {id:"calls",result:"Five exact helper calls27 arguments and every audit argument are checked."},
 {id:"lower",result:"The actual reflected-D inequality with its following bit≤1 proves D≥9."},
 {id:"eighteen",result:"Hypothetical D18 yields U16+a and R12+2a+b, forcing both forbidden current reflected carries1. The endpoint is excluded."},
 {id:"upper",result:"Admissibility D≤18 plus excluded endpoint yields D≤17 by Nat order; no new caller assumption."},
 {id:"seventeen",result:"D17 yields U14+a and R8+2a+b. Original not-both gives only current R reflected0."},
 {id:"zero",result:"The same reflected R upper bound gives2a+b+c≤1 and integer rounding forces a0, yielding U14."},
 {id:"free",result:"Remaining following U/R reflected bits b/c remain free with the exact correlation b+c≤1."},
 {id:"next_lower",result:"Two exact integer-rounding certificates prove R next lower carry=b without case enumeration."},
 {id:"range",result:"The returned R=8+b profile retains8≤R≤9 and the exact next-lower relation."},
 {id:"universal",result:"Seven source-bound quotient intervals and eleven further affine/logical contracts cover unbounded Nat variables; no solver or orbit census."},
 {id:"audit",result:"One fully qualified axiom query occurs in the source and one in the complete imported audit."},
 {id:"custody",result:"The original first-build/first-author history and historical transport labels are preserved; no candidate correction was made."},
 {id:"status",result:"Independent source/API/arithmetic review only. Native compilation, runtime objects, original admission and actual24 application are outside scope."}
);
return{schema:"p196-independent-three-profile-next-review-v1",decision:"PASS_SOURCE_REVIEW_ONLY_UNCOMPILED",reviewer:"support_witness_lean / Serotine388",source:R.source.pin,audit:R.audit.pin,
 checks:checks.length,findings:findings.length,public_arity:18,conditional_fields:11,helper_calls:calls.length,helper_arguments:calls.reduce((n,c)=>n+c.arity,0),audit_arguments:18,
 universal_contracts:certificate_records.length,universal_signed_goals:I.math.certificates.reduce((n,c)=>n+c.goals.reduce((z,g)=>z+(g.bound?1:2),0),0),source_bound_quotient_intervals:7,
 checks_detail:checks,findings_detail:findings,helper_calls_detail:calls,proof_ledger:proofLog,certificates:certificate_records,logic:I.logic,
 full_type:sig.source_type,conditional_profile:fields,custody:Object.fromEntries(Object.entries(R).map(([k,r])=>[k,r.pin])),reuse:I.reuse,reviewer_history:I.reviewer_history,
 activity:{source_edits:0,audit_edits:0,author_replay:0,old_proof_replay:0,solver_search:0,enumeration:0,host:0,native:0,activation:0,ref:0}};
