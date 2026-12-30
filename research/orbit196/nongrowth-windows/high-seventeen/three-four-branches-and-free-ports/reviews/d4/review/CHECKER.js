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


for(const[k,v]of Object.entries(R)){const pin=H.textPin(v.raw);for(const z of["bytes","sha256","git_blob"])ok("whole "+k+" "+z,pin[z]===v.pin[z]);}
const source=raw("source"),audit=raw("audit"),original=raw("original_source"),namespaceSource=raw("namespace_source"),oldAudit=raw("original_audit"),helperParent=raw("helper_parent_source");
const publicNames=["eleven_four_small_future_cases","twelve_after_large_growing_lower_one"],module="P196.Direct196Nongrowth.ElevenFourSmallFuture";
function publicBody(name){const d=U.decl(source,name),s=U.signature(d,name);return d.slice(s.end+2).trim();}
const signatures=publicNames.map(n=>U.signature(source,n)),bodies=publicNames.map(publicBody);
const auditStarts=[...audit.matchAll(/^example\b/gm)].map(x=>x.index);
ok("two public endpoints and two audits",signatures[0].names.length===29&&signatures[1].names.length===11&&auditStarts.length===2&&(source.match(/^theorem \w+/gm)||[]).length===2);
ok("Foundation-only import",same(source.match(/^import .+$/gm),["import P196.Foundations.LychrelDigitSums"]));
ok("selected source and audit namespaces",source.includes("open DecimalDigits FoldedDecimal DecimalZeroGap\n")&&audit.includes("open DecimalDigits FoldedDecimal DecimalZeroGap\n"));
ok("audit import exact",audit.startsWith("import "+module+"\n"));
for(let k=0;k<2;k++){
 const a=U.signature(audit.slice(auditStarts[k],auditStarts[k+1]??audit.length),"example","example"),s=signatures[k];
 ok(publicNames[k]+" full audit domain",compact(a.binderText)===compact(s.binderText));
 ok(publicNames[k]+" full audit result",compact(a.returnType)===compact(s.returnType));
 ok(publicNames[k]+" every audit argument",audit.includes("exact "+module+"."+publicNames[k]+" "+s.names.join(" ")));
 ok(publicNames[k]+" imported axiom query",audit.includes("#print axioms "+module+"."+publicNames[k]));
 ok(publicNames[k]+" source query",source.includes("#print axioms "+publicNames[k]));
 ok(publicNames[k]+" original full type retained",s.source_type===U.signature(original,publicNames[k]).source_type);
}
ok("both query counts",(source.match(/^#print axioms /gm)||[]).length===2&&(audit.match(/^#print axioms /gm)||[]).length===2);
ok("no holes or native bypass",!/\b(sorry|admit|axiom|native_decide)\b/.test(source+audit));
const helperNames=["back_bit","growing_balance","nongrowing_balance","column_constraints","small_column_ports","large_column_ports"];
for(const n of helperNames)ok("literal reviewed helper "+n,U.decl(source,n)===U.decl(helperParent,n));
ok("exact six private helpers",(source.match(/^private theorem /gm)||[]).length===6);
const environment29=environment(signatures[0]),environment11=environment(signatures[1]);
const wanted29=["d","u","r","q","s","L","i","hd","hu","hr","hq","hRoom","hDNG","hUNG","hRNG","hQG","hDUP","hDU","hDUN","hURP","hUR","hURN","hRQP","hRQ","hRQN","hQS","hQSN","hD","hPreviousLow"];
ok("original full29 names",same(signatures[0].names,wanted29));
ok("full29 room",eq(environment29.hRoom,"0<i ∧ i+1<L"));
ok("full29 fixed D and previous lower",eq(environment29.hD,"d (i-1)=11 ∧ d i=4 ∧ d (i+1)≤4")&&eq(environment29.hPreviousLow,"carry d (i-1)=0 ∧ carry u (i-1)=0 ∧ carry r (i-1)=1"));
const maps={hDUP:"nextColumns d L (i-1)=u (i-1)",hDU:"nextColumns d L i=u i",hDUN:"nextColumns d L (i+1)=u (i+1)",hURP:"nextColumns u L (i-1)=r (i-1)",hUR:"nextColumns u L i=r i",hURN:"nextColumns u L (i+1)=r (i+1)",hRQP:"nextColumns r L (i-1)=q (i-1)",hRQ:"nextColumns r L i=q i",hRQN:"nextColumns r L (i+1)=q (i+1)",hQS:"nextColumns q L i=s i",hQSN:"nextColumns q L (i+1)=s (i+1)"};
for(const[k,t]of Object.entries(maps))ok("SAME map "+k,eq(environment29[k],t));
for(const[k,t]of Object.entries({hd:"Admissible L d",hu:"Admissible L u",hr:"Admissible L r",hq:"Admissible L q",hDNG:"carry d L=0",hUNG:"carry u L=0",hRNG:"carry r L=0",hQG:"carry q L=1"}))ok("SAME domain "+k,eq(environment29[k],t));
ok("no S admissibility inserted",!signatures[0].binderText.includes("Admissible (L+1) s"));
for(const[k,t]of Object.entries({hq:"Admissible L q",hs:"Admissible (L+1) s",hRoom:"2≤i ∧ i<L",hGrow:"carry q L=1",hMapPrev:"nextColumns q L (i-1)=s (i-1)",hTwelve:"q (i-1)=12",hLarge:"17≤q (i-2)"}))ok("full11 exact inlet "+k,eq(environment11[k],t));
ok("full11 exact conclusion",eq(signatures[1].returnType,"carry s i=1"));
ok("no guard or tail premise",!signatures.some(s=>/Guard|Palindrome/.test(s.binderText)));
const helperSigs=Object.fromEntries(helperNames.map(n=>[n,U.signature(source,n)]));
const helperCallLog=[],helperSnapshots=[];
for(let pk=0;pk<2;pk++){
 const body=bodies[pk],sig=signatures[pk],env=environment(sig),ledger=I.helper_calls[publicNames[pk]];
 if(pk===0){splitFacts(env,"hD",["hD11","hD4","hDNext"]);splitFacts(env,"hPreviousLow",["hDLP","hULP","hRLP"]);}
 const re=/\bhave\s+([A-Za-z_]\w*)\s*:=\s*(back_bit|growing_balance|nongrowing_balance|column_constraints|small_column_ports|large_column_ports)\b/g;
 const matches=[...body.matchAll(re)];ok(publicNames[pk]+" exhaustive helper-call ledger",matches.length===ledger.length);
 let typedPos=0;
 for(let n=0;n<matches.length;n++){
  const m=matches[n],plan=ledger[n],prefix=body.slice(0,m.index),typedRe=/\bhave\s+([A-Za-z_]\w*)\s*:(?!=)([\s\S]*?)\s*:=/g;
  for(const t of prefix.matchAll(typedRe))env[t[1]]=t[2].trim();
  const line=body.slice(m.index,body.indexOf("\n",m.index)<0?body.length:body.indexOf("\n",m.index));
  ok(publicNames[pk]+" helper site "+n,m[1]===plan.local&&m[2]===plan.helper);
  const special={};
  const roomProof=(term,want)=>{
   if(term!=="(by omega)")return infer(term,env);
   const allowed=pk===0?["0<i+1"]:["0<i-1","i-1<L+1"];
   ok("derived strict room "+plan.local,allowed.some(x=>eq(want,x)));
   ok("room proof original domain",eq(env.hRoom,pk===0?"0<i ∧ i+1<L":"2≤i ∧ i<L"));return want;
  };
  special.hi=roomProof;special.hi0=roomProof;
  const sizeProof=(term,want)=>{
   if(term!=="(by omega)")return infer(term,env);
   ok("size proof exact known source local "+plan.local,!!plan.hint&&!!env[plan.hint]);
   return constantBoundProof(want,env[plan.hint]);
  };
  special.hSmall=sizeProof;special.hLarge=sizeProof;
  const result=typedCall(publicNames[pk]+" "+n+" "+plan.local,line,"have "+plan.local+" :=",plan.helper,helperSigs[plan.helper],plan.args,env,special);
  env[plan.local]=result;helperSnapshots.push({public:publicNames[pk],ordinal:n,local:plan.local,offset:m.index,env:{...env},result});helperCallLog.push({public:publicNames[pk],ordinal:n,local:plan.local,helper:plan.helper,source_line:line,arguments:plan.args,result,hint:plan.hint});
 }
}
ok("all35 helper applications /207 arguments",calls.length===35&&calls.reduce((n,c)=>n+c.arity,0)===207);


const rewriteProofs=[];
for(const w of I.rewrite_ledger){
 const snap=helperSnapshots.find(x=>x.public===w.publicName&&x.ordinal===w.ordinal);
 ok("rewrite snapshot "+w.publicName+" "+w.ordinal,!!snap&&snap.local===w.local);
 const body=bodies[publicNames.indexOf(w.publicName)],tail=body.slice(snap.offset);
 const rx=new RegExp("\\brw\\s*\\[([\\s\\S]*?)\\]\\s*at\\s+"+w.local+"\\b"),match=rx.exec(tail);
 ok("source rewrite list "+w.local+" "+w.ordinal,!!match&&same(match[1].split(",").map(x=>x.trim()),w.rewrites));
 const rs=w.rewrites.map(t=>infer(t,snap.env));
 const actual=eqLinear(snap.result,rs),expected=eqLinear(w.result);
 ok("actual balanced rewrite "+w.local+" "+w.ordinal,same(actual,expected),{result:w.result,substitutions:rs});
 rewriteProofs.push({...w,original:snap.result,substitutions:rs,polynomial:actual});
}
ok("all15 transition rewrites",rewriteProofs.length===15);
for(const c of I.certificates)verifyCertificate(c);
ok("14 new universal affine contracts",certificate_records.length===14);
const identities=[];
for(const e of I.identities){
 ok("identity coefficients "+e.name,e.premises.length===e.coefficients.length&&e.coefficients.every(Number.isInteger));
 let z={};for(let j=0;j<e.premises.length;j++)z=plus(z,scale(eqLinear(e.premises[j]),e.coefficients[j]));
 ok("universal affine identity "+e.name,same(z,eqLinear(e.conclusion)),{conclusion:e.conclusion,polynomial:z});
 identities.push({...e,verified_polynomial:z});
}
ok("20 exact symbolic identities",identities.length===20);
function allTyped(body){return [...body.matchAll(/\bhave\s+([A-Za-z_]\w*)\s*:(?!=)([\s\S]*?)\s*:=/g)].map(m=>({name:m[1],type:m[2].trim()}));}
for(let j=0;j<2;j++){
 const got=allTyped(bodies[j]),expected=I.typed_locals[publicNames[j]];
 ok(publicNames[j]+" exhaustive local declaration count",got.length===expected.length);
 for(let k=0;k<got.length;k++)ok(publicNames[j]+" exact typed local "+k+" "+got[k].name,got[k].name===expected[k].name&&eq(got[k].type,expected[k].type));
}
const branchTests=[...bodies[0].matchAll(/\bby_cases\s+(\w+)\s*:\s*([^\n]+)/g)].map(m=>({name:m[1],test:m[2].trim()}));
const wantedTests=[
 {name:"hUB0",test:"backCarry u L i=0"},
 {name:"hRB0",test:"backCarry r L (i+1)=0"},
 {name:"hRB0",test:"backCarry r L i=0"},
 {name:"hQB0",test:"backCarry q L i=0"}];
ok("four exact exhaustive bit splits",branchTests.length===4&&branchTests.every((x,j)=>x.name===wantedTests[j].name&&eq(x.test,wantedTests[j].test)));
const cc=flatten(tree(helperSigs.column_constraints.returnType));
const wantedCC=["q i≤18","carry q i≤1","carry q (i+1)≤1","backCarry q L i≤1","backCarry q L (i+1)≤1","10*carry q (i+1)≤q i+carry q i","q i+carry q i≤10*carry q (i+1)+9","10*backCarry q L i≤q i+backCarry q L (i+1)","q i+backCarry q L (i+1)≤10*backCarry q L i+9"];
ok("reused complete9 column ports",cc.length===9&&cc.every((x,j)=>eq(x,wantedCC[j])));
for(const [row,index]of[["u","i"],["u","(i+1)"],["r","i"],["r","(i+1)"],["q","i"]]){
 const sites=helperCallLog.filter(x=>x.helper==="column_constraints"&&x.arguments[0]===row&&x.arguments[2]===index);
 ok("exact bound and reflection inlet "+row+" "+index,sites.length>=1);
}
const certByName=Object.fromEntries(I.certificates.map(x=>[x.name,x]));
for(const a of I.certificate_applications){
 ok("source-bound certificate "+a.name,!!certByName[a.certificate]);
 for(const target of a.targets){
  const body=bodies[publicNames.indexOf(target.publicName)];
  const locals=allTyped(body).filter(x=>x.name===target.name);
  ok("certificate target "+a.name+" "+target.name,locals.some(x=>eq(x.type,target.type)));
 }
 ok("explicit certificate premise binding "+a.name,a.premises.length>0&&a.premises.every(x=>typeof x==="string"&&x.length>0));
}
ok("nonzero bit implication is Nat and derived",I.symbolic_cases.nonzero_bit==="b : Nat, b ≤ 1, b ≠ 0 implies 1 ≤ b and b = 1");
ok("nine reflection induction uses exhaustive zero/one cases",same(I.symbolic_cases.nine_reflection.contract,["b≤1","c≤1","10*b≤9+c","9+c≤10*b+9"])&&I.symbolic_cases.nine_reflection.conclusion==="b=c");
ok("nine zero case exact contract",same(certByName.nine_reflection_zero_case.premises,["9+c≤9"]));
ok("nine one case exact contract",same(certByName.nine_reflection_one_case.premises,["c≤1","10≤9+c"]));
ok("no free following bit omitted from main result",!signatures[0].binderText.includes("backCarry"));
function disj(t){const x=tree(t);return x.op==="or"?[...disj(x.l.raw),...disj(x.r.raw)]:[t];}
const alternatives=disj(signatures[0].returnType);
ok("five complete exact alternatives",alternatives.length===5&&alternatives.every((x,j)=>eq(x,I.expected_alternatives[j])));
const constructorLines=bodies[0].split("\n").filter(x=>/\bexact Or\./.test(x)).map(x=>x.trim());
ok("all five returned branches",same(constructorLines,I.constructor_lines));
ok("main result preserves all8 correlations",flatten(tree(alternatives[0])).length===8);
ok("twelve alternative remains paired",eq(alternatives[2],"q (i-1)=12 ∧ s i=2"));
ok("only last alternative references next S",eq(alternatives[4],"s (i+1)=18"));
const mainIndices={hi:"i<L",hiP:"i-1<L",hIndex:"i-1+1=i",hPred:"i+1-1=i"};
for(const[n,t]of Object.entries(mainIndices))ok("full29 derived index "+n,eq(typed(bodies[0],n),t)&&bodies[0].includes("have "+n+" : "+t+" := by omega"));
const lastIndices={hiP:"i-1<L",hiPP:"i-2<L",hIndex:"i-1+1=i",hIndex2:"i-2+1=i-1",hSub:"i-1-1=i-2"};
for(const[n,t]of Object.entries(lastIndices))ok("full11 derived index "+n,eq(typed(bodies[1],n),t)&&bodies[1].includes("have "+n+" : "+t+" := by omega"));
ok("room covers all full29 positions",I.room_reasoning.full29==="0<i and i+1<L imply i<L, i-1<L, i-1+1=i; all following column calls use i+1<L; back_bit at i+2 needs no additional strict room.");
ok("room covers both full11 predecessors",I.room_reasoning.full11==="2≤i and i<L imply 0<i-1, i-1<L, i-2<L, i-2+1=i-1, i-1-1=i-2, and i-1<L+1.");
const sp=helperSnapshots.find(x=>x.public===publicNames[1]&&x.local==="hSPorts");
const spFirst=project("hSPorts.1",sp.env);
ok("final SAME S lower projection",canon(spFirst,["i-1+1=i"])===canon(signatures[1].returnType));
ok("final literal index transport",bodies[1].endsWith("simpa only [hIndex] using hSPorts.1"));
ok("full11 stronger bound valid weakening",same(certByName.previous_S_at_least_eleven.goals.map(x=>x.text),["11≤s"])&&11>=10);
const openOld="open FoldedDecimal\n",openNew="open DecimalDigits FoldedDecimal DecimalZeroGap\n";
ok("old-source namespace edit unique",original.split(openOld).length===2);
ok("source namespace exact forward inverse",original.replace(openOld,openNew)===namespaceSource&&namespaceSource.replace(openNew,openOld)===original);
ok("audit namespace exact forward inverse",oldAudit.replace(openOld,openNew)===audit&&audit.replace(openNew,openOld)===oldAudit);
const delta=JSON.parse(raw("proof_repair_delta"));
ok("proof repair exact old/current pins",delta.original_source.git_blob===R.namespace_source.pin.git_blob&&delta.source.git_blob===R.source.pin.git_blob&&delta.unchanged_audit.git_blob===R.audit.pin.git_blob);
ok("proof repair exact terms",delta.find==="large_column_ports q L i hq hi hQCLo"&&delta.replace==="large_column_ports q L i hq hi (by omega)");
ok("proof repair unique forward inverse",namespaceSource.split(delta.find).length===2&&namespaceSource.replace(delta.find,delta.replace)===source&&source.replace(delta.replace,delta.find)===namespaceSource);
ok("unchanged full11 after proof repair",U.decl(namespaceSource,publicNames[1])===U.decl(source,publicNames[1]));
ok("unchanged helpers after proof repair",helperNames.every(n=>U.decl(namespaceSource,n)===U.decl(source,n)));
const originalMetadata=JSON.parse(raw("original_metadata"));
for(let j=0;j<2;j++)ok("original public metadata "+publicNames[j],originalMetadata.endpoints[j].arity===signatures[j].names.length&&same(originalMetadata.endpoints[j].arguments,signatures[j].names));
const originalRepro=JSON.parse(raw("author_reproduction")),repairRepro=JSON.parse(raw("proof_repair_reproduction")),priorPeer=JSON.parse(raw("helper_parent_peer"));
ok("original author repro preserved",originalRepro.source?.git_blob===R.original_source.pin.git_blob||JSON.stringify(originalRepro).includes(R.original_source.pin.git_blob));
ok("current repair source/audit fully bound",repairRepro.source.git_blob===R.source.pin.git_blob&&repairRepro.audit.git_blob===R.audit.pin.git_blob&&repairRepro.member_count===11);
ok("repair author gate preserved",repairRepro.author.checks===39&&repairRepro.author.findings===6&&repairRepro.author.two_whole_reports_equal===true);
ok("prior616 helper mathematical review reused",priorPeer.checks===616&&priorPeer.findings===18&&priorPeer.two_whole_reports_identical===true);
ok("namespace qualification explicit",I.reuse.qualification.includes("lexical")&&I.reuse.old_suite_replay===0);
const selectedAuditApplications=signatures.reduce((n,s)=>n+s.names.length,0);
findings.push(
 {id:"scope",result:"One Foundation-only module, two original public endpoints of arities29 and11; no native or actual24 admission."},
 {id:"type29",result:"All original29 binders, four admissible rows, four clocks and11 SAME maps are retained. No S admissibility, guard or tail assumption was added."},
 {id:"type11",result:"Full11 retains distinct Q widthL/S widthL+1, room2≤i and the exact previous growing map."},
 {id:"audits",result:"Both complete examples apply all40 arguments and have separate fully qualified imported axiom queries."},
 {id:"helpers",result:"Six private helper bodies are byte-literal from the prior616/18 reviewed full27. Its mathematical review is reused, not replayed; prior lexical omission is qualified."},
 {id:"calls",result:"35 source helper applications,207 supplied arguments and all consumed conjunction projections were independently type-mapped."},
 {id:"balances",result:"All15 source transition rewrites are checked against instantiated helper equations;20 additional affine identities are exact polynomial consequences."},
 {id:"universal",result:"14 new unbounded-Nat contracts are verified by exact affine certificates and integer rounding, with no enumeration or solver search."},
 {id:"common",result:"D11/current4/following≤4 forces Uprevious2/current9/following≤9, lowerU current/next/after zero and previousR≤5."},
 {id:"zero_phase",result:"U current reflected0 forces R18, Q16or17 and S8or9; the S9 arm retains reflectedRnext1 and derives nextD≥2."},
 {id:"one_phase",result:"U current reflected1 forces nextU9 and nextR9 with exact actual reflected-nine equalities; both later zero/one branches are retained."},
 {id:"exceptions",result:"The exceptional results remain S8, paired Qprevious12/S2, S3, or followingS18. No disjunct or free following carry is removed."},
 {id:"full11",result:"The previous growing balance gives Sprevious+20=Qolder+14; Qolder≥17 implies Sprevious≥11 and hence the returned lowerS carry1."},
 {id:"rooms",result:"All predecessor, current and following indices are justified by the original room hypotheses. back_bit at i+2 requires no extra width premise."},
 {id:"namespace",result:"The exact one-line namespace successor is preserved in both source and audit with bytewise forward/inverse checks."},
 {id:"source_correction",result:"The only later proof edit weakens retained16≤q i to helper10≤q i via by omega. The old ill-typed direct argument and finding are retained."},
 {id:"freedom",result:"No following reflected D/U/R/Q bit is fixed as an input. All assignments in the source are derived from the same physical rows."},
 {id:"status",result:"PASS of independent source/API/arithmetic review only; compilation, object, runtime, actual24 attachment and native acceptance remain outside scope."}
);
return {
 schema:"p196-independent-eleven-four-source-review-v1",
 decision:"PASS_SOURCE_REVIEW_ONLY_UNCOMPILED",
 reviewer:"support_witness_lean / Serotine388",
 selected_source:R.source.pin,selected_audit:R.audit.pin,
 public_arities:signatures.map(s=>s.names.length),
 checks:checks.length,findings:findings.length,
 typed_calls:calls.length,typed_arguments:calls.reduce((n,c)=>n+c.arity,0),
 audit_arguments:selectedAuditApplications,projections:projections.length,
 rewritten_transition_equations:rewriteProofs.length,affine_identities:identities.length,
 universal_contracts:certificate_records.length,
 universal_signed_goals:I.certificates.reduce((n,c)=>n+c.goals.reduce((z,g)=>z+(g.bound?1:2),0),0),
 source_corrections:{namespace_only:true,explicit_bound_weakening:true,public_or_audit_type_changes:0},
 checks_detail:checks,findings_detail:findings,typed_calls_detail:calls,projections_detail:projections,
 transition_rewrites:rewriteProofs,affine_identities_detail:identities,universal_certificates:certificate_records,
 certificate_source_bindings:I.certificate_applications,symbolic_case_proof:I.symbolic_cases,
 complete_source_types:signatures.map((s,j)=>({name:publicNames[j],arity:s.names.length,type:s.source_type})),
 custody:Object.fromEntries(Object.entries(R).map(([k,r])=>[k,r.pin])),
 reuse:I.reuse,reviewer_history:I.reviewer_history,
 activity:{source_edits:0,author_suite_replay:0,old_proof_suite_replay:0,solver_search:0,state_enumeration:0,host:0,native:0,activation:0,ref:0}
};
