function reviewActualThreeFollowing24(input){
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
const metadata=JSON.parse(raw("metadata")),inverse=JSON.parse(raw("parent_inverse"));
const parentName="actual196_older_third_seventeen_one_five_two_seven_four_seven_following";
const currentName="actual196_older_third_seventeen_one_five_two_seven_four_three_following";
const parentModule="P196.Direct196Nongrowth.ActualElevenOlderThirdSeventeenOneFiveTwoSevenFourSevenFollowing";
const currentModule="P196.Direct196Nongrowth.ActualElevenOlderThirdSeventeenOneFiveTwoSevenFourThreeFollowing";
const supplierName="three_growing_three_twelve_seven_small_profiles";
const sig=U.signature(source,currentName),parentSig=U.signature(parentSource,parentName);
const supplierSig=U.signature(raw("supplier_source"),supplierName);
const body=U.decl(source,currentName).slice(sig.end-sig.start+2).trim();
for(const [key,record] of Object.entries(R))ok("whole immutable input "+key,same(H.textPin(record.raw),record.pin),record.pin);
ok("selected source identity",R.source.pin.git_blob==="312f50b6eb3ed20717f9ad481558f8ede1c0b315");
ok("selected audit identity",R.audit.pin.git_blob==="e22982c63ccf12bbb3fa60d9e0a3179b9c1ed77b");
ok("single public declaration",(source.match(/^theorem /gm)||[]).length===1);
ok("no new private declarations",(source.match(/^private theorem /gm)||[]).length===0);
ok("ordinary source proof",!/(^|\n)\s*(?:axiom|sorry|admit)\b|\bnative_decide\b/.test(source));
ok("exact two imports",same([...source.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[parentModule,"P196.Direct196Nongrowth.ThreeTwelveSevenFollowing"]));
ok("public namespace",source.includes("namespace "+currentModule+"\n")&&source.trimEnd().endsWith("end "+currentModule));
ok("source axiom query applied to endpoint",source.includes("#print axioms "+currentName+"\n"));
ok("explicit elaboration options",["set_option autoImplicit false","set_option Elab.async false"].every(x=>source.includes(x)));
const originalNames=["t","c","b","f","a","e","d","C","B","U","V","W","L","r","hc","hb","hf","ha","he","hd","hL","hr0","hr1","hcurrent"];
ok("original24 exact ordered callers",same(sig.names,originalNames)&&same(parentSig.names,originalNames));
ok("original domain byte exact",sig.binderText===parentSig.binderText&&sig.binderText===metadata.original_domain);
function replaceOnce(s,a,b,label){ok(label+" unique occurrence",s.split(a).length===2);return s.replace(a,b);}
const restoredHeader=replaceOnce(sig.header,inverse.palChange.sourceNew,inverse.palChange.sourceOld,"source guarded delta").replace(currentName,parentName);
ok("whole parent source header inverse plus exact separator space",restoredHeader===parentSig.header+" ");
let restoredAudit=replaceOnce(audit,inverse.palChange.auditNew,inverse.palChange.auditOld,"audit guarded delta");
restoredAudit=restoredAudit.split(currentModule).join(parentModule).split(currentName).join(parentName);
ok("whole expanded parent audit inverse",restoredAudit===parentAudit);
ok("inverse source/audit identity binding",same(inverse.current.source,R.source.pin)&&same(inverse.current.audit,R.audit.pin)&&same(inverse.parent.source,R.parent_source.pin)&&same(inverse.parent.audit,R.parent_audit.pin));
ok("literal constructed proof",body===inverse.proof.trim());
const oldPal=tree(inverse.palChange.sourceOld),newPal=tree(inverse.palChange.sourceNew);
ok("same palindrome guard",oldPal.op==="implies"&&newPal.op==="implies"&&compact(oldPal.l.raw)===compact(newPal.l.raw));
ok("new parent is first conjunct",newPal.r.op==="and"&&compact(newPal.r.l.raw)===compact(oldPal.r.raw));
ok("new exact conclusion is second conjunct",compact(newPal.r.r.raw)===compact(metadata.new_extra));
const oldAuditPal=tree(inverse.palChange.auditOld),newAuditPal=tree(inverse.palChange.auditNew);
ok("new literal audit conclusion",newAuditPal.r.op==="and"&&compact(newAuditPal.r.r.raw)===compact(metadata.new_extra));
ok("audit old expansion preserved",compact(newAuditPal.r.l.raw)===compact(oldAuditPal.r.raw));
const originalArgs=extractArgs(body,"have hParent :=",parentName,24);
ok("full24 parent call",same(originalArgs,originalNames));
calls.push({label:"whole original24 parent",callee:parentName,arity:24,args:originalArgs,result_pin:H.textPin(parentSig.returnType),same_domain:true});
ok("exact original eight witnesses obtained and returned",body.includes("obtain ⟨j,k,m,w,J,K,N,Q,hj,hk,hm,hw,")&&body.includes("refine ⟨j,k,m,w,J,K,N,Q,hj,hk,hm,hw,"));
ok("original witness width joins unchanged",body.includes("hJN,hKN,hCN,hBN,hUN,hLN,hFPrefix,hExtra")&&body.includes("hJN,hKN,hCN,hBN,hUN,hLN,hFPrefix,?_"));
ok("same matched stop obtained and returned",body.includes("obtain ⟨matchedStop,hRich,hMid,hAdmF,hPrefixSix,\n    hNine,hRoomF,hSelected,hCut⟩")&&body.includes("refine ⟨matchedStop,hRich,hMid,hAdmF,hPrefixSix,\n    hNine,hRoomF,hSelected,?_⟩"));
ok("whole parent retained before new consequent",body.includes("refine ⟨hParent.1,?_⟩")&&body.includes("have hExisting := hCut hPal")&&body.includes("refine ⟨hExisting,?_⟩"));
ok("no caller guard promotion",body.includes("intro hr6 hD5 hThird")&&body.includes("intro hM11 hGroup hF6")&&body.includes("intro hPal"));
const auditIntro="intro "+originalNames.join(" "),auditCall="exact "+currentModule+"."+currentName+" "+originalNames.join(" ");
ok("one complete imported example",(audit.match(/^example/gm)||[]).length===1);
ok("full24 audit introduction",audit.includes(auditIntro));
ok("full24 audit application",audit.includes(auditCall+"\n"));
ok("full qualified imported axiom query",audit.includes("#print axioms "+currentModule+"."+currentName+"\n")&&(audit.match(/^#print axioms/gm)||[]).length===1);
const ar=audit.slice(audit.indexOf("example : ∀")+"example : ∀".length);
const ag=terms(ar,sig.groups.length);
ok("all audit binder groups unchanged",same(ag.map(compact),sig.groups.map(compact)));
calls.push({label:"complete expanded imported audit",callee:currentModule+"."+currentName,arity:24,args:originalNames,whole_parent_inverse:true});
const env=environment(sig);
for(const n of ["j","k","m","w"])env[n]="Nat → Nat";
for(const n of ["J","K","N","Q","matchedStop"])env[n]="Nat";
const top=tree(parentSig.returnType);
let witnessRoot=top.r;
for(const [n,expected]of [["hr6","r=6"],["hD5","columnSum d L 5=14"],["hThird","wordPrefix (columnSum c C) 5=[4,14,2,16,8]"]]){
 ok("original guard "+n,witnessRoot.op==="implies"&&compact(witnessRoot.l.raw)===compact(expected));env[n]=witnessRoot.l.raw;witnessRoot=witnessRoot.r;
}
const witnessPrefix="∃ (j k m w : Nat → Nat) (J K N Q : Nat),";
ok("same existential function/width variables",witnessRoot.raw.startsWith(witnessPrefix));
const witnessFields=flatten(tree(witnessRoot.raw.slice(witnessPrefix.length)));
const witnessNames=["hj","hk","hm","hw","hJN","hKN","hCN","hBN","hUN","hLN","hFPrefix","hExtra"];
ok("complete witness record field count",witnessFields.length===witnessNames.length);
witnessNames.forEach((n,i)=>env[n]=witnessFields[i]);
ok("same actual F width",compact(env.hUN)==="U=N+1");
let extraRoot=tree(env.hExtra);
for(const [n,expected]of [["hM11","columnSum m N 1=11"],["hGroup","wordPrefix (columnSum w Q) 6=[1,6,8,5,6,14]"],["hF6","columnSum f U 5=6"]]){
 ok("retained branch guard "+n,extraRoot.op==="implies"&&compact(extraRoot.l.raw)===compact(expected));env[n]=extraRoot.l.raw;extraRoot=extraRoot.r;
}
ok("same matched-stop existential",extraRoot.raw.startsWith("∃ matchedStop,"));
const stopFields=flatten(tree(extraRoot.raw.slice("∃ matchedStop,".length)));
const stopNames=["hRich","hMid","hAdmF","hPrefixSix","hNine","hRoomF","hSelected","hCut"];
ok("complete matched-stop record",stopFields.length===stopNames.length);
stopNames.forEach((n,i)=>env[n]=stopFields[i]);
ok("same old guarded result",compact(strip(env.hCut))===compact(strip(inverse.palChange.sourceOld)));
env.hExisting=oldPal.r.raw;env.hPal=oldPal.l.raw;
const aliasDefs={ff:"columnSum f U",aa:"nextColumns ff U",ee:"nextColumns aa (U+1)",dd:"nextColumns ee (U+2)",uu:"nextColumns dd (U+3)",rr:"nextColumns uu (U+3)",qq:"nextColumns rr (U+3)",ss:"nextColumns qq (U+3)",vv:"nextColumns ss (U+4)"};
for(const[n,v]of Object.entries(aliasDefs)){ok("same literal local function "+n,body.includes("let "+n+" := "+v));env[n]="Nat → Nat";}
ok("F admissibility from same witness",canon(env.hAdmF,["columnSum f U=ff"])===canon("Admissible U ff"));env.hAdmF="Admissible U ff";
const outerGuardNames=["hF17","hF9","hF11One","hF12Four","hF13Five","hF14Two","hF15Ten","hF16Seven"];
const outerGuardTypes=["columnSum f U 7=17","columnSum f U 9=0","columnSum f U 11=1","columnSum f U 12=4","columnSum f U 13=5","columnSum f U 14=2","columnSum f U 15=10","columnSum f U 16=7"];
outerGuardNames.forEach((n,i)=>env[n]=outerGuardTypes[i]);
env.hSFour="ss 16=4";env.hF18Four="ff 18=4";env.hDThree="dd 19=3";env.hDSeventeen="dd 20=17";
const conditional_calls=[],let_bindings=[];
function conditional(label,expr,argumentNames){
 let type=project(expr,env);const consumed=[];
 for(const name of argumentNames){
  while(strip(type).startsWith("let ")){
   const x=strip(type),m=/^let\s+(\w+)\s*:=\s*([^\n]+)\n/.exec(x);
   if(!m)throw Error("let parse "+label);
   ok(label+" same definition "+m[1],!!aliasDefs[m[1]]&&eq(m[2],aliasDefs[m[1]]));
   let_bindings.push({label,name:m[1],actual:m[2],same:aliasDefs[m[1]]});type=x.slice(m[0].length);
  }
  const t=tree(type);ok(label+" implication for "+name,t.op==="implies");
  ok(label+" exact retained argument "+name,eq(t.l.raw,env[name]),{required:t.l.raw,actual:env[name]});
  consumed.push({name,type:t.l.raw});type=t.r.raw;
 }
 conditional_calls.push({label,projection:expr,args:consumed,result:type});return type;
}
env.hN27=project("hExisting."+metadata.paths.width27.join("."),env);
ok("internal width27 projection",eq(env.hN27,typed(body,"hN27"))&&eq(env.hN27,"27≤N"));
env.hNextBound=conditional("retained next18 bound","hExisting."+metadata.paths.next18.join("."),[...outerGuardNames,"hSFour","hF18Four","hDThree"]);
env.hNext=conditional("same D20 seventeen arm","hNextBound.2.2",["hDSeventeen"]);
env.hCommon=conditional("retained same F/A/E relations","hExisting."+metadata.paths.common.join("."),[...outerGuardNames,"hSFour","hF18Four"]);
env.hInlet=conditional("retained actual iterated frame","hExisting."+metadata.paths.inlet.join("."),[...outerGuardNames,"hSFour","hF18Four"]);
splitFacts(env,"hCommon",["_hDNotFive","_hFBack19","_hA19","hE19","_hFL21","hA20Eq","_hAL21","hE20Eq","hCases"]);
env.inletFirst=project("hInlet.1",env);
splitFacts(env,"inletFirst",["_hIter","hFG","hAG","hEG","_hDNG","_hUNG","_hRNG","_hQG","hAA","hEA","hDA","_hUA","_hRA","_hQA","_hSA","_hVA","_hSNG","_hVNG","_hWNG"]);
env.inletPorts=project("hInlet.2.2.1",env);
splitFacts(env,"inletPorts",["_hFL20","_hAB19","_hAL20","hEL20","_hA19Eq","_hE19Eq","_hFBackEq","_hOldCases"]);
ok("common current equations exact",eq(env.hE19,"ee 19=9")&&eq(env.hEL20,"carry ee 20=1")&&eq(env.hA20Eq,"aa 20=ff 20+9")&&eq(env.hE20Eq,"ee 20=ff 20+3+backCarry aa (U+1) 20"));
ok("next reflected D carry from retained next18",eq(project("hNext.1",env),"backCarry dd (U+3) 21=0"));
const cases=tree(env.hCases);
ok("exact two retained common cases",cases.op==="or");
const leftCase=flatten(cases.l),rightCase=flatten(cases.r);
ok("D19three case retains both zero E reflected carries",same(leftCase.map(x=>canon(x)),["dd 19=3","backCarry ee (U+2) 19=0","backCarry ee (U+2) 20=0","ff 20≤5"].map(x=>canon(x))));
ok("D19four alternative contradicts same actual D19three",eq(rightCase[0],"dd 19=4")&&eq(env.hDThree,"dd 19=3")&&3!==4);
env.hEBacks=typed(body,"hEBacks");
ok("derived E reflected pair exact",eq(env.hEBacks,"backCarry ee (U+2) 19=0 ∧ backCarry ee (U+2) 20=0"));
ok("source eliminates only contrary D19 case",body.includes("rcases hCases with hThree | hFour <;> omega"));


const foundation=raw("foundation");
const physicalEnv={...env};
const admDef=U.decl(foundation,"Admissible");
const admBody=admDef.slice(admDef.indexOf(":=")+2,admDef.indexOf("\n\n/--")).trim();
for(const[n,q,L]of [["hAA","aa","U+1"],["hEA","ee","U+2"],["hDA","dd","U+3"]]){
 ok("same retained admissibility "+n,eq(env[n],"Admissible ("+L+") "+q));
 physicalEnv[n]=inst(admBody,{q,L});
}
const width_certificates=[];
function widthAffine(a){
 a=norm(a);
 if(a.n!==undefined)return a.n?{$:a.n}:{};
 if(a.v==="N")return{$:27,z:1};
 if(a.v==="U")return{$:28,z:1};
 if(a.op==="+")return plus(widthAffine(a.l),widthAffine(a.r));
 if(a.op==="-"){
  const v=plus(widthAffine(a.l),scale(widthAffine(a.r),-1));
  ok("Nat subtraction is exact on internally derived width cone",Object.values(v).every(x=>x>=0),{term:a,form:v});
  return v;
 }
 if(a.op==="*"&&a.l.n!==undefined)return scale(widthAffine(a.r),a.l.n);
 throw Error("width expression "+JSON.stringify(a));
}
function room(label,want){
 const a=ast(want),l=widthAffine(a.l),r=widthAffine(a.r),v=plus(r,scale(l,-1));
 const lower=a.op==="<"?1:0;
 ok(label+" exact internal width consequence",["<","≤"].includes(a.op)&&(v.$||0)>=lower&&Object.entries(v).filter(([k])=>k!=="$").every(([,x])=>x>=0),{wanted:want,substitution:"N=27+z,U=28+z,z:Nat",difference:v});
 width_certificates.push({label,want,from:["27≤N","U=N+1"],substitution:{N:"27+z",U:"28+z"},difference:v});
 return want;
}
ok("width slack introduced only internally",eq(env.hN27,"27≤N")&&eq(env.hUN,"U=N+1"));
const bcSig=U.signature(foundation,"back_column_equation"),outSig=U.signature(foundation,"output_bounded"),growSig=U.signature(foundation,"next_column_overflow_interior");
env.hE20BackEq=typedCall("E current reflected column",body,"have hE20BackEq :=","back_column_equation",bcSig,
 ["ee","(U+2)","20","hEA.2.2.2.1","(by omega)"],physicalEnv,{hi:(term,want)=>{ok("E reflected room proof syntax",term==="(by omega)");return room("E reflected room",want);}});
env.hA20BackEq=typedCall("A current reflected column",body,"have hA20BackEq :=","back_column_equation",bcSig,
 ["aa","(U+1)","20","hAA.2.2.2.1","(by omega)"],physicalEnv,{hi:(term,want)=>{ok("A reflected room proof syntax",term==="(by omega)");return room("A reflected room",want);}});
for(const[n,q,L]of [["hE20BackOut","ee","U+2"],["hA20BackOut","aa","U+1"]]){
 const t=typedCall(n+" actual output bound",body,"have "+n+" :","output_bounded",outSig,[q,"(("+L+")-1-20)"],env);
 env[n]=typed(body,n);
 ok(n+" backOutput definitional identity",canon(t,["output "+q+" (("+L+")-1-20)=backOutput "+q+" ("+L+") 20"])===canon(env[n]));
}
const g=typedCall("same growing E20 to D20",body,"have hE20Grow :=","next_column_overflow_interior",growSig,
 ["ee","(U+2)","20","(by decide)","(by omega)","hEA.2.2.2.1","hEG"],physicalEnv,
 {hi0:(term,want)=>{ok("closed positive index",term==="(by decide)"&&eq(want,"0<20")&&20>0);return want;},
  hi:(term,want)=>{ok("E growth room syntax",term==="(by omega)");return room("E growth current room",want);}});
env.hEIndex=typed(body,"hEIndex");
const idx=ast(env.hEIndex);
ok("exact reflected growing index identity",idx.op==="="&&same(widthAffine(idx.l),widthAffine(idx.r)),{type:env.hEIndex});
ok("actual index rewrite at the same equation",body.includes("rw [hEIndex] at hE20Grow"));
const ch=/  change (dd 20[\s\S]*?) at hE20Grow/.exec(body);
ok("explicit actual E/D balance normalization",!!ch);
env.hE20Grow=ch[1].trim();
const growRs=[env.hEIndex,"nextColumns ee (U+2) 20=dd 20","carry ee ((U+2)-19)=backCarry ee (U+2) 19","carry ee ((U+2)-20)=backCarry ee (U+2) 20"];
ok("same actual normalized growing balance",same(eqLinear(g,growRs),eqLinear(env.hE20Grow)),{from:g,to:env.hE20Grow,rewrites:growRs});
rewrites.push({label:"E20 grow normalization",from:g,to:env.hE20Grow,rewrites:growRs});
const cbBase=U.signature(foundation,"carry_bounded");
ok("Foundation carry bound exact curried shape",compact(cbBase.returnType)==="∀i,i≤L→carryqi≤1");
const cbSig={...cbBase,names:[...cbBase.names,"i","hi"],groups:[...cbBase.groups,"(i : Nat)","(hi : i≤L)"],returnType:"carry q i≤1"};
const abRaw=typedCall("actual A20 reflected bit bound",body,"have hAB20Bound :","carry_bounded",cbSig,
 ["aa","(U+1)","hAA.2.2.1","((U+1)-20)","(Nat.sub_le _ _)"],physicalEnv,{
 hi:(term,want)=>{ok("subtraction bounded by minuend proof",term==="(Nat.sub_le _ _)"&&eq(want,"(U+1)-20≤U+1"));return want;}
});
env.hAB20Bound=typed(body,"hAB20Bound");
ok("actual reflected A bit definition",canon(abRaw,["carry aa ((U+1)-20)=backCarry aa (U+1) 20"])===canon(env.hAB20Bound));
for(const n of ["hE20Small","hE20Seven","hEL21","hF20Lower","hA20Lower","hAB20","hF20Three","hA20Twelve"])env[n]=typed(body,n);
const fixedLocalTypes={hE20Small:"ee 20≤9",hE20Seven:"ee 20=7",hEL21:"carry ee 21=0",hF20Lower:"3≤ff 20",hA20Lower:"12≤aa 20",hAB20:"backCarry aa (U+1) 20=1",hF20Three:"ff 20=3",hA20Twelve:"aa 20=12"};
for(const[n,t]of Object.entries(fixedLocalTypes))ok("new local conclusion "+n,eq(env[n],t));
ok("full22 supplier identity reused",R.supplier_source.pin.git_blob==="6be10dfe794cbdef7fac7a06de5acb120c3a7a67"&&supplierSig.names.length===22);
const supplierExpected=["ff","aa","ee","dd","U","21","hAdmF","hAA","hEA","hDA","(by decide)","(by omega)","hFG","hAG","hEG","rfl","rfl","rfl","hF20Three","hA20Twelve","hE20Seven","hNext.1"];
function reflMap(term,want,from,to,L){ok("exact same nextColumns map "+to,term==="rfl"&&eq(want,"nextColumns "+from+" ("+L+") 21="+to+" 21")&&eq(aliasDefs[to],"nextColumns "+from+" ("+L+")"));return want;}
env.hProfile=typedCall("same actual following-column22",body,"have hProfile :=",supplierName,supplierSig,supplierExpected,env,{
 hi0:(term,want)=>{ok("closed following index positivity",term==="(by decide)"&&eq(want,"0<21")&&21>0);return want;},
 hi:(term,want)=>{ok("following room derived internally",term==="(by omega)");return room("full22 following column",want);},
 hFA:(t,w)=>reflMap(t,w,"ff","aa","U"),
 hAE:(t,w)=>reflMap(t,w,"aa","ee","U+1"),
 hED:(t,w)=>reflMap(t,w,"ee","dd","U+2")
});
const target=/change ([\s\S]*?)\n  intro hSFour/.exec(body);
ok("explicit entire appended result",!!target);
let targetTree=tree(target[1]);
for(const n of ["hSFour","hF18Four","hDThree","hDSeventeen"]){
 ok("appended conclusion-side guard "+n,targetTree.op==="implies"&&eq(targetTree.l.raw,env[n]));targetTree=targetTree.r;
}
const resultFields=[];let resultTail=targetTree;for(let n=0;n<4;n++){ok("returned prefix conjunction "+n,resultTail.op==="and");resultFields.push(resultTail.l.raw);resultTail=resultTail.r;}resultFields.push(resultTail.raw);
ok("five complete returned fields",resultFields.length===5);
const resultNames=["hF20Three","hA20Twelve","hE20Seven","hEL21","hProfile"];
resultNames.forEach((n,i)=>ok("returned same actual field "+n,eq(resultFields[i],env[n])));
ok("source exact result tuple",body.includes("exact ⟨hF20Three,hA20Twelve,hE20Seven,hEL21,hProfile⟩"));
const profileFields=flatten(tree(env.hProfile));
ok("full supplier result retained",profileFields.length===7&&tree(profileFields[6]).op==="or");
const profileArms=tree(profileFields[6]),arms=[profileArms.l,profileArms.r.l,profileArms.r.r];
const sixRows=[];
for(let j=0;j<arms.length;j++){
 const f=flatten(arms[j]),last=tree(f.at(-1));
 ok("both F wraps remain in following arm "+j,last.op==="or");
 sixRows.push({arm:j+1,common:f.slice(0,-1),alternatives:[last.l.raw,last.r.raw]});
}
ok("exact six following F values",["ff 21=4","ff 21=13","ff 21=5","ff 21=14","ff 21=6","ff 21=15"].every(x=>canon(env.hProfile).includes(canon(x))));


const aliasList=[
 ["ee 20","E20"],["ee 19","E19"],["carry ee 20","El20"],["carry ee 21","El21"],
 ["backCarry ee (U+2) 19","Eb19"],["backCarry ee (U+2) 20","Eb20"],["backCarry ee (U+2) 21","Eb21"],
 ["backOutput ee (U+2) 20","Eout"],["dd 20","D20"],["ff 20","F20"],["aa 20","A20"],
 ["backCarry aa (U+1) 20","Ab20"],["backCarry aa (U+1) 21","Ab21"],["backOutput aa (U+1) 20","Aout"]
];
const eFacts=["hEBacks","hE20BackEq","hE20BackOut"];
const eF=frame("E20 reflected upper",env,eFacts,[],aliasList),eC=context(eF,"E20 small from its SAME reflected output");
boundGoal(eF,eC,env.hE20Small,"source hE20Small");
const gFacts=[...eFacts,"hE20Grow","hE19","hEL20","hDSeventeen"];
const gF=frame("E20 growth at actual D20seventeen",env,gFacts,[],aliasList),gC=context(gF,"E20 exact seven and no next low carry");
fixedGoal(gF,gC,env.hE20Seven,"source hE20Seven");fixedGoal(gF,gC,env.hEL21,"source hEL21");
const faFacts=[...gFacts,"hAB20Bound","hA20Eq","hE20Eq"];
const faF=frame("current F/A lower bounds",env,faFacts,[],aliasList),faC=context(faF,"F20atleast3/A20atleast12 from free bounded A reflected bit");
boundGoal(faF,faC,env.hF20Lower,"source hF20Lower");boundGoal(faF,faC,env.hA20Lower,"source hA20Lower");
const finalF=frame("A20 reflected equation",env,[...faFacts,"hA20BackEq","hA20BackOut"],[],aliasList),finalC=context(finalF,"F20three A20twelve E20seven");
for(const n of ["hAB20","hF20Three","hA20Twelve"])fixedGoal(finalF,finalC,env[n],"source "+n);
ok("free after-E and after-A ports have no introduced assignments",!body.includes("have hEB21")&&!body.includes("have hAB21")&&["Eb21","Ab21"].every(k=>finalC.bounds[k]&&finalC.bounds[k].lo!==finalC.bounds[k].hi));
const parentPeer=JSON.parse(raw("parent_peer_report")),supplierPeer=JSON.parse(raw("supplier_peer_report")),parentBinding=JSON.parse(raw("parent_peer_binding")),supplierRepro=JSON.parse(raw("supplier_peer"));
ok("closed parent537 review exact source/audit",parentPeer.checks===537&&parentPeer.findings===16&&parentPeer.source.git_blob===R.parent_source.pin.git_blob&&parentPeer.audit.git_blob===R.parent_audit.pin.git_blob);
ok("closed generic603 review exact source/audit",supplierPeer.checks===603&&supplierPeer.findings===16&&supplierPeer.source.git_blob===R.supplier_source.pin.git_blob&&supplierPeer.audit.git_blob===R.supplier_audit.pin.git_blob);
ok("separate prior447 binding preserved",parentBinding.actual.source===R.parent_source.pin.git_blob&&parentBinding.checks===79&&parentBinding.findings===6&&parentBinding.supplier.checks===447);
ok("current22 independent receipt",supplierRepro.checks===603&&supplierRepro.findings===16&&supplierRepro.source.git_blob===R.supplier_source.pin.git_blob);
const correction=JSON.parse(raw("author_correction")),failure=JSON.parse(raw("author_failure")),author=JSON.parse(raw("author_report"));
let repairedAuthor=raw("author_checker_r0");
for(const [a,b]of correction.replacements)repairedAuthor=replaceOnce(repairedAuthor,a,b,"preserved author-checker correction");
ok("exact historical author checker-only inverse",repairedAuthor===raw("author_checker"));
ok("author failure is parser-only and unpromoted",failure.status==="FAIL_SOURCE_COMPARISON"&&failure.error.includes("not affine")&&correction.source_edits===0&&correction.audit_edits===0);
ok("selected author348 status retained",author.check_count===348&&author.finding_count===12&&author.native===0&&author.source_edits===0&&author.audit_edits===0);
const authorRepro=JSON.parse(raw("reproduction"));
ok("whole44 author reproduction bound",authorRepro.files.length===44&&authorRepro.history.source_builds===1&&authorRepro.history.author_comparisons===2&&authorRepro.history.failed_comparisons===1);
findings.push(
 {id:"public24",finding:"The original 24 ordered callers and their complete domain are byte-identical to the reviewed parent."},
 {id:"whole-parent",finding:"Removing the new palindrome-consequent conjunct recovers the complete parent public type and expanded imported audit. The source header additionally retains exactly one separator space before :=."},
 {id:"same-eight",finding:"The same four older function witnesses and four width witnesses are destructured and returned with every original canonical/time/width field."},
 {id:"same-stop",finding:"The existing matchedStop, rich exit record, midpoint, F admissibility/prefix/nine interval, room and selected result are retained; no new stop is chosen."},
 {id:"guards",finding:"All new branch conditions remain inside the original conclusion-side palindrome implication; no added public hypothesis or following-column guard."},
 {id:"same-chain",finding:"The ff, aa, ee, dd, uu, rr, qq, ss and vv definitions agree exactly with the inherited iterated chain, including definitional U+4 width normalization."},
 {id:"projection",finding:"All five inherited projection paths are checked against the actual full parent statement; 31 conditional arguments and original witness destructuring are aligned."},
 {id:"internal-room",finding:"The original U=N+1 join and inherited 27≤N imply U≥28 and all current/following strict rooms. The reflected subtraction identity is checked on the exact nonnegative width cone."},
 {id:"Ebacks",finding:"At the SAME D19=3, the retained D19=4 alternative is contradictory; both E reflected carries at19/20 are zero without assigning after-E21."},
 {id:"E20",finding:"The current reflected E equation gives E20≤9. The actual growing E→D equation with D20=17/E19=9/lowE20=1 forces E20=7 and lowE21=0 over all Nat valuations."},
 {id:"A20",finding:"The free bounded A reflected bit and current F/A/E relations imply F20≥3 and A20≥12. The actual A reflected equation forces its current bit1, hence F20=3 and A20=12."},
 {id:"maps",finding:"The full22 consumer uses exactly the SAME definitional F→A→E→D maps at21, inherited admissibilities and three growing clocks."},
 {id:"following-six",finding:"The complete supplier result is returned: all three A/E/D rows and both F wraps per row, giving F21 values4/13,5/14,6/15 with their exact carry correlations."},
 {id:"freedom",finding:"The free after-E21 and after-A21 bits are not assigned by the added proof; all supplier-unconstrained ports remain unconstrained."},
 {id:"audit",finding:"One fully applied 24-argument imported example and one fully qualified axiom query bind the expanded complete public result."},
 {id:"reuse",finding:"Closed parent537/16, separate447 binding79/6 and full22 supplier603/16 are reused by exact identities; no old mathematical suite or author program is executed."},
 {id:"history",finding:"The historical author signed-affine parser failure and its exact two-literal checker correction are preserved. Candidate source and audit are unchanged."},
 {id:"scope",finding:"Independent source/API/arithmetic review only. No Lean elaboration, native object, actual196 reachability, activation, controller, queue, original or ref action is claimed."}
);
const callRecords=calls.map(c=>c.result&&c.result.length>10000?{...c,result:undefined,result_pin:H.textPin(c.result)}:c);
return {
 schema:"p196-independent-actual-three-following24-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",
 checks:checks.length,findings:findings.length,source:R.source.pin,audit:R.audit.pin,
 original_arity:24,supplier_arity:22,check_records:checks,findings_detail:findings,
 calls:callRecords,conditional_calls,projection_records:projections.map(p=>p.type.length>10000?{term:p.term,type_pin:H.textPin(p.type)}:p),
 let_bindings,width_certificates,arithmetic_contexts,equation_checks,rewrites,
 same_witness_names:["j","k","m","w","J","K","N","Q"],same_stop:"matchedStop",six_rows:sixRows,
 preservation:{source_inverse:true,audit_inverse:true,original_domain:true,whole_parent:true},
 reused:{parent:{source:R.parent_source.pin.git_blob,report:R.parent_peer_report.pin.git_blob,checks:537,findings:16},
 supplier:{source:R.supplier_source.pin.git_blob,reproduction:R.supplier_peer.pin.git_blob,checks:603,findings:16},
 prior447_binding:R.parent_peer_binding.pin.git_blob,old_suite_invocations:0},
 source_corrections:0,audit_corrections:0,native:0,host:0,activation:false,ref_actions:0,
 complete_input_pin:H.textPin(U.json(I))
};

}
