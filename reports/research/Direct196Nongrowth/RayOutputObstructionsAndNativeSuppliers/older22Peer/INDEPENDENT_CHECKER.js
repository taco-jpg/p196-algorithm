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

const I=typeof input==="string"?JSON.parse(input):input;
const checks=[],findings=[],calls=[],projections=[],simpReads=[],linearReads=[],boundsReads=[];
function ok(label,pass,detail=null){if(!pass)throw Error(label+" :: "+JSON.stringify(detail));checks.push({label,pass:true,...(detail===null?{}:{detail})});}
function flat(s){return s.replace(/\s+/g,"");}
function inst(t,s){return t.replace(/\b[A-Za-z_][A-Za-z0-9_]*\b/g,x=>Object.hasOwn(s,x)?"("+s[x]+")":x);}
function envSig(sig){const e={};for(const g of gs(sig))for(const n of g.names)e[n]=g.type;return e;}
function eqType(a,b){return canon(a)===canon(b);}
function proj(term,env){
 const [base,...steps]=term.split(".");if(!Object.hasOwn(env,base))throw Error("unknown projection "+term);
 let t=tree(env[base]);for(const d of steps){if(t.op!=="and"||!["1","2"].includes(d))throw Error("bad projection "+term);t=d==="1"?t.l:t.r;}
 projections.push({term,type:t.raw});return t.raw;
}
const natTypes={carry:"(Nat → Nat) → Nat → Nat",backCarry:"(Nat → Nat) → Nat → Nat → Nat",nextColumns:"(Nat → Nat) → Nat → Nat → Nat"};
function inferAST(a,env){
 if(a.n!==undefined)return"Nat";
 if(a.v!==undefined){if(Object.hasOwn(env,a.v))return env[a.v];if(Object.hasOwn(natTypes,a.v))return natTypes[a.v];if(/^\w+(?:\.[12])+$/.test(a.v))return proj(a.v,env);throw Error("unknown term "+a.v);}
 if(["+","-","*"].includes(a.op)){ok("Nat arithmetic "+JSON.stringify(a),eqType(inferAST(a.l,env),"Nat")&&eqType(inferAST(a.r,env),"Nat"));return"Nat";}
 if(a.op==="app"){const f=tree(inferAST(a.l,env));if(f.op!=="implies"||!eqType(inferAST(a.r,env),f.l.raw))throw Error("application type");return f.r.raw;}
 throw Error("term operator "+a.op);
}
function infer(t,e){return inferAST(ast(strip(t)),e);}
function typed(src,n){const m="have "+n+" :",a=src.indexOf(m);if(a<0)throw Error("typed local "+n);return src.slice(a+m.length,src.indexOf(":=",a)).trim();}
function natBoundProof(want,env){
 const t=norm(ast(want));if(t.op!=="≤"||t.r.n===undefined)throw Error("unexpected anonymous proof "+want);
 for(const[n,s]of Object.entries(env)){let z;try{z=norm(ast(s));}catch{continue;}
  if(["≤","="].includes(z.op)&&JSON.stringify(z.l)===JSON.stringify(t.l)&&z.r.n!==undefined&&z.r.n<=t.r.n){
   ok("anonymous omega bound from "+n,true,{given:s,expected:want});return want;
  }}
 throw Error("no bounded proof for "+want);
}
function call(label,src,marker,callee,sig,args,env){
 const at=src.indexOf(marker);ok(label+" unique marker",at>=0&&src.indexOf(marker,at+marker.length)<0);
 const cp=src.indexOf(callee,at);ok(label+" callee found",cp>=at);
 const got=terms(src.slice(cp+callee.length),sig.names.length).map(t=>"([{⟨".includes(t[0])?t:t.replace(/\)+$/,""));
 ok(label+" exact "+sig.names.length+" actual arguments",U.json(got.map(flat))===U.json(args.map(flat)));
 const fields=gs(sig).flatMap(g=>g.names.map(n=>({name:n,type:g.type}))),sub={};
 for(let n=0;n<fields.length;n++){
  const f=fields[n],want=inst(f.type,sub),actual=strip(got[n])==="by omega"?natBoundProof(want,env):infer(got[n],env);
  ok(label+" argument "+f.name,eqType(actual,want),{term:got[n],expected:want,actual});
  sub[f.name]=strip(got[n]);
 }
 const result=inst(sig.returnType,sub);calls.push({label,callee,arity:sig.names.length,args:got,result});return result;
}
function rewriteLocal(label,src,n,from,rewrites,env){
 const target=typed(src,n);
 ok(label,canon(from,rewrites)===canon(target),{from,rewrites,target});
 env[n]=target;simpReads.push({label,from,rewrites,target});return target;
}
function atomKey(a){return JSON.stringify(norm(a));}
function lf(a){
 a=norm(a);if(a.n!==undefined)return a.n?{$:a.n}:{};
 if(a.v!==undefined||a.op==="app")return{[atomKey(a)]:1};
 if(a.op==="+")return plus(lf(a.l),lf(a.r));
 if(a.op==="*"&&a.l.n!==undefined)return scale(lf(a.r),a.l.n);
 if(a.op==="*"&&a.r.n!==undefined)return scale(lf(a.l),a.r.n);
 throw Error("not linear term "+JSON.stringify(a));
}
function lp(s,rew=[]){const x=JSON.parse(canon(s,rew));if(x.op!=="=")throw Error("not equality "+s);return plus(lf(x.l),scale(lf(x.r),-1));}
function linearLocal(label,src,n,from,rewrites,env){
 const target=typed(src,n),a=lp(from,rewrites),b=lp(target);
 ok(label,U.json(a)===U.json(b)||U.json(a)===U.json(scale(b,-1)),{from,rewrites,target});
 env[n]=target;linearReads.push({label,from,rewrites,target});return target;
}
function boundOfAtom(a,env){
 let upper=null;for(const [name,t]of Object.entries(env)){let z;try{z=norm(ast(t));}catch{continue;}
  if(z.op==="≤"&&atomKey(z.l)===atomKey(a)&&z.r.n!==undefined)upper=upper===null?z.r.n:Math.min(upper,z.r.n);
 }
 if(upper===null)throw Error("unbounded atom "+JSON.stringify(a));return[0,upper];
}
function rangeOf(a,env){
 a=norm(a);if(a.n!==undefined)return[a.n,a.n];
 if(a.v!==undefined||a.op==="app")return boundOfAtom(a,env);
 if(a.op==="+"){const x=rangeOf(a.l,env),y=rangeOf(a.r,env);return[x[0]+y[0],x[1]+y[1]];}
 if(a.op==="*"){const x=rangeOf(a.l,env),y=rangeOf(a.r,env);return[x[0]*y[0],x[1]*y[1]];}
 throw Error("range expression "+JSON.stringify(a));
}
function intervalFromFormula(label,src,n,formula,env){
 const target=typed(src,n),f=norm(ast(formula));if(f.op!=="=")throw Error("formula");
 const r=rangeOf(f.r,env),fields=flatten(tree(target));
 for(const t of fields){
  const z=norm(ast(t));if(z.op!=="≤")throw Error("range goal");
  const upper=atomKey(z.l)===atomKey(f.l)&&z.r.n!==undefined;
  const lower=atomKey(z.r)===atomKey(f.l)&&z.l.n!==undefined;
  ok(label+" "+t,upper?r[1]<=z.r.n:lower?r[0]>=z.l.n:false,{formula,range:r});
 }
 env[n]=target;boundsReads.push({label,formula,range:r,target});return target;
}
function closedLocal(label,src,n,rewrites,env){
 const target=typed(src,n),v=JSON.parse(canon(target,rewrites));
 ok(label,value(v,{})===true,{target,rewrites});env[n]=target;return target;
}
function tupleTerms(t){
 t=t.trim();if(!t.startsWith("⟨")||!t.endsWith("⟩"))throw Error("tuple");
 const s=t.slice(1,-1),a=[];let d=0,last=0;
 for(let i=0;i<s.length;i++){if("([{⟨".includes(s[i]))d++;if(")]}⟩".includes(s[i]))d--;if(s[i]===","&&d===0){a.push(s.slice(last,i).trim());last=i+1;}}
 a.push(s.slice(last).trim());return a;
}
function exactTuple(label,raw,expected,env){
 const terms=tupleTerms(raw),fields=flatten(tree(expected));ok(label+" length",terms.length===fields.length);
 for(let i=0;i<terms.length;i++)ok(label+" field "+i,eqType(infer(terms[i],env),fields[i]),{term:terms[i],expected:fields[i]});
}

const R=I.raws,S=R.source,A=R.audit,D=R.donor,M=JSON.parse(R.metadata),AR=JSON.parse(R.author_report),DP=JSON.parse(R.donor_peer);
for(const [key,raw]of Object.entries(R)){
 const pin=H.textPin(raw);for(const f of ["bytes","sha256","git_blob"])ok("complete input "+key+" "+f,pin[f]===I.pins[key][f]);
}
ok("selected exact source",H.textPin(S).git_blob==="0193a4080195e35acd738fcdb4402197b0ed3db1");
ok("selected exact audit",H.textPin(A).git_blob==="a7d7f3bc356a4514e337a79a0306f4fee74cbad3");
ok("Foundation only",U.json(S.match(/^import .*$/gm))===U.json(["import P196.Foundations.LychrelDigitSums"]));
ok("source namespace",S.includes("namespace P196.Direct196Nongrowth.SevenFourNextOlderProfiles"));
ok("source options",S.includes("set_option autoImplicit false")&&S.includes("set_option Elab.async false"));
for(const [label,raw]of [["source",S],["audit",A]])ok("no holes "+label,!/\b(sorry|admit|axiom)\b/.test(raw));
ok("one public and eight private",U.count(S,/^theorem /gm)===1&&U.count(S,/^private theorem /gm)===8);
const helperNames=["back_bit","nongrowing_balance","column_constraints","zero_back_c_nine","one_back_b_nine"];
for(const name of helperNames)ok("literal reviewed240 helper "+name,U.decl(S,name)===U.decl(D,name));
ok("exact donor933 peer",DP.checks===933&&DP.findings===20&&DP.source.git_blob===H.textPin(D).git_blob&&DP.scope.native===0);
ok("parent proof suite not executed",I.activity.old_proof_replay===0&&I.activity.author_builder_replay===0);
const endpoint="four_nongrowing_nine_ten_eleven_profiles";
const pub=U.signature(S,endpoint),audit=U.signature(A,"example","example"),env=envSig(pub),decl=U.decl(S,endpoint),body=decl.slice(decl.indexOf(":= by")+5).trim();
const ordered=["k","j","c","b","f","N","i","hk","hj","hc","hb","hi","hKNG","hJNG","hCNG","hBNG","hKJ","hJC","hCB","hBF","hLow","hBack"];
ok("full22 actual names",U.json(pub.names)===U.json(ordered));
ok("metadata22",M.endpoints.length===1&&M.endpoints[0].arity===22&&U.json(M.endpoints[0].arguments)===U.json(ordered));
ok("complete source audit domain",flat(pub.binderText)===flat(audit.binderText));
ok("complete source audit return",eqType(pub.returnType,audit.returnType));
ok("metadata full exact domain",flat(M.endpoints[0].domain)===flat(pub.binderText));
ok("metadata full exact result",flat(M.endpoints[0].complete_type)===flat("∀ "+pub.binderText+", "+pub.returnType));
ok("single room remains i<N",flat(env.hi)==="i<N"&&!pub.binderText.includes("i+1<N")&&!pub.binderText.includes("0<i"));
ok("no public guard or growth or following bit premise",!pub.binderText.includes("Guard")&&!pub.binderText.includes("Canonical")&&!pub.binderText.includes("Palindrome")&&!pub.binderText.includes("i+1"));
for(const [row,adm,ng,map,next]of [["k","hk","hKNG","hKJ","j"],["j","hj","hJNG","hJC","c"],["c","hc","hCNG","hCB","b"],["b","hb","hBNG","hBF","f"]]){
 ok("same width admissible "+row,eqType(env[adm],"Admissible N "+row));
 ok("same NG clock "+row,eqType(env[ng],"carry "+row+" N=0"));
 ok("same current map "+row,eqType(env[map],"nextColumns "+row+" N i="+next+" i"));
}
ok("no unnecessary F admissibility",!pub.names.includes("hf"));
const lows=flatten(tree(env.hLow)),backs=flatten(tree(env.hBack));
ok("four lower bits",lows.length===4);ok("four reflected bits",backs.length===4);
for(let n=0;n<4;n++){const row=["k","j","c","b"][n];ok("lower frame "+row,eqType(lows[n],"carry "+row+" i="+[0,1,1,0][n]));ok("reflected frame "+row,eqType(backs[n],"backCarry "+row+" N i="+[1,0,0,1][n]));}
ok("exact lower destructuring",body.includes("rcases hLow with ⟨hKL,hJL,hCL,hBL⟩"));
ok("exact back destructuring",body.includes("rcases hBack with ⟨hKB,hJB,hCBk,hBB⟩"));
["hKL","hJL","hCL","hBL"].forEach((x,i)=>env[x]=lows[i]);
["hKB","hJB","hCBk","hBB"].forEach((x,i)=>env[x]=backs[i]);
const branches=flatten(tree(pub.returnType));
ok("three conclusion-side implications",branches.length===3);
const bn=tree(branches[0]),bt=tree(branches[1]),be=tree(branches[2]);
ok("nine exact conclusion guard",bn.op==="implies"&&eqType(bn.l.raw,"k i=9"));
ok("ten exact conclusion guard",bt.op==="implies"&&eqType(bt.l.raw,"k i=10"));
ok("eleven retains additional following-zero guard",be.op==="implies"&&eqType(be.l.raw,"k i=11")&&be.r.op==="implies"&&eqType(be.r.l.raw,"backCarry k N (i+1)=0"));
const nineWant=["j i=9","c i=9","b i=9","f i=9","carry k (i+1)=0","carry j (i+1)=1","carry c (i+1)=1","carry b (i+1)=0","backCarry k N (i+1)=1","backCarry j N (i+1)=0","backCarry c N (i+1)=0","backCarry b N (i+1)=1"];
const tenWant=["j i=1","c i=4","carry k (i+1)=1","carry j (i+1)=0","carry c (i+1)=0","backCarry k N (i+1)=1","backCarry j N (i+1)=1"];
const elevenWant=["j i=2","c i=5+backCarry j N (i+1)","b i=11+2*backCarry j N (i+1)+backCarry c N (i+1)","f i=2+4*backCarry j N (i+1)+2*backCarry c N (i+1)+backCarry b N (i+1)","carry k (i+1)=1","carry j (i+1)=0","carry c (i+1)=0","carry b (i+1)=1","backCarry k N (i+1)=0","2≤f i","f i≤9"];
for(const[label,t,want]of [["nine",bn.r.raw,nineWant],["eleven",be.r.r.raw,elevenWant]]){
 const fs=flatten(tree(t));ok(label+" field count",fs.length===want.length);fs.forEach((f,i)=>ok(label+" complete port "+i,eqType(f,want[i])));
}
const tenFields=flatten(bt.r);ok("ten seven common plus two-arm result",tenFields.length===8);
tenWant.forEach((f,i)=>ok("ten common port "+i,eqType(tenFields[i],f)));
const tenAlt=tree(tenFields[7]);ok("ten correlated alternatives",tenAlt.op==="or");
const tenAlts=[["b i=9","f i=9","carry b (i+1)=0","backCarry c N (i+1)=0","backCarry b N (i+1)=1"],["b i=10","carry b (i+1)=1","backCarry c N (i+1)=1","f i=backCarry b N (i+1)"]];
[tenAlt.l,tenAlt.r].forEach((t,a)=>{const fs=flatten(t);ok("ten branch length "+a,fs.length===tenAlts[a].length);fs.forEach((f,n)=>ok("ten branch exact "+a+"/"+n,eqType(f,tenAlts[a][n])));});
ok("B bit is not fixed in ten B10 branch",!tenAlt.r.raw.includes("backCarry b N (i+1)="));
ok("all three J/C/B after bits remain parameters in eleven",!/[jcb] N \(i\+1\)=\d/.test(be.r.r.raw));
const sigs={};for(const name of ["column_constraints","nongrowing_balance","one_back_b_nine","zero_back_c_nine","medium_one_back_emission","small_zero_back_emission","ten_chain_forces_four"])sigs[name]=U.signature(S,name);
const newNames=["medium_one_back_emission","small_zero_back_emission","ten_chain_forces_four"];
const expectedContracts=[
 "(x y n b : Nat) (hX : 10≤x ∧ x≤14) (_hLo : 10*n≤x) (_hHi : x≤10*n+9) (_hEq : y+10*(n+1)=2*x+b) : n=1 ∧ y+20=2*x+b",
 "(x y n b : Nat) (_hX : x≤8) (_hLo : 10*n≤x+1) (_hEq : y+10*n=2*x+1+b) : n=0 ∧ y=2*x+1+b",
 "(j c b jb cb bb : Nat) (_hJ : j≤1) (_hJB : jb≤1) (_hCB : cb≤1) (_hBB : bb≤1) (_hC : c=2*j+1+jb) (_hB : b=2*c+1+cb) (_hReflectedB : 10≤b+bb) : j=1 ∧ c=4 ∧ jb=1 ∧ b=9+cb"
];
newNames.forEach((n,i)=>ok("new full scalar contract "+n,flat(sigs[n].source_type)===flat(expectedContracts[i])));
const scalarCertificates=AR.universal_affine_certificates;
const medium=envSig(sigs.medium_one_back_emission),small=envSig(sigs.small_zero_back_emission),ten=envSig(sigs.ten_chain_forces_four);
function vec(prop,vars,mult=1){const q=scale(form(ast(prop)),mult);return vars.map(v=>BigInt(q[v==="1"?"$":v]||0));}
const linked=[
 ["medium-upper",[[medium._hLo,1],[flatten(tree(medium.hX))[1],1]]],
 ["medium-lower",[[flatten(tree(medium.hX))[0],1],[medium._hHi,1]]],
 ["small-upper",[[small._hLo,1],[small._hX,1]]],
 ["ten-c-upper",[[ten._hJ,2],[ten._hJB,1],[ten._hC,-1]]],
 ["ten-b-lower",[[ten._hReflectedB,1],[ten._hBB,1]]],
 ["ten-c-lower",[["9≤b",1],[ten._hCB,1],[ten._hB,-1]]],
 ["ten-j-lower",[["2*j+jb=3",1],[ten._hJB,1]]]
];
ok("seven recorded affine certificates",scalarCertificates.length===linked.length);
for(let n=0;n<linked.length;n++){
 const[name,ps]=linked[n],c=scalarCertificates[n];ok("certificate identity "+name,c.name===name&&c.terms.length===ps.length);
 const vs=ps.map(([q,w],i)=>{const v=vec(q,c.vars,w);ok(name+" exact premise link "+i,U.json(v.map(String))===U.json(c.terms[i].map(String)),{premise:q,multiplier:w});return v;});
 const sum=c.vars.map((_,i)=>vs.reduce((z,v)=>z+v[i],0n));
 ok(name+" exact BigInt affine sum",U.json(sum.map(String))===U.json(c.target.map(String)));
}
ok("medium Nat rounding to exactly one",Math.floor(14/10)===1&&Math.ceil(1/10)===1);
ok("small Nat rounding to zero",Math.floor(9/10)===0);
ok("ten c upper4 plus lower ceil7/2 gives4",Math.ceil(7/2)===4);
ok("ten j upper1 plus lower1 gives1",Math.ceil(2/2)===1);
ok("ten c4 substituted into its source equation",U.json(lp(ten._hC,["c=4"]))===U.json(scale(lp("2*j+jb=3"),-1)));
ok("ten jb exact1 after j1/c4",U.json(lp(ten._hC,["c=4","j=1"]))===U.json(scale(lp("jb=1"),-1)));
ok("ten b exact9+cb",U.json(lp(ten._hB,["c=4"]))===U.json(lp("b=9+cb")));
ok("medium remaining equation at n1",U.json(lp(medium._hEq,["n=1"]))===U.json(lp("y+20=2*x+b")));
ok("small remaining equation at n0",U.json(lp(small._hEq,["n=0"]))===U.json(lp("y=2*x+1+b")));
for(const name of newNames)ok("new scalar has no bit case or external theorem",!U.decl(S,name).includes("native_decide")&&!U.decl(S,name).includes("exact?"));

for(const[row,Rn,adm,ng,map,low,back]of [["k","K","hk","hKNG","hKJ","hKL","hKB"],["j","J","hj","hJNG","hJC","hJL","hJB"],["c","C","hc","hCNG","hCB","hCL","hCBk"],["b","B","hb","hBNG","hBF","hBL","hBB"]]){
 env["h"+Rn+"Col"]=call("physical column "+row,body,"have h"+Rn+"Col :=","column_constraints",sigs.column_constraints,[row,"N","i",adm,"hi"],env);
 env["h"+Rn+"Bn"]=proj("h"+Rn+"Col.2.2.2.2.1",env);
 ok("actual next reflected projection "+row,body.includes("have h"+Rn+"Bn := h"+Rn+"Col.2.2.2.2.1")&&eqType(env["h"+Rn+"Bn"],"backCarry "+row+" N (i+1)≤1"));
 env["e"+Rn]=call("physical NG "+row,body,"have e"+Rn+" :=","nongrowing_balance",sigs.nongrowing_balance,[row,"N","i",adm,"hi",ng],env);
 ok("source exact NG rewrites "+row,body.includes("rw ["+map+","+low+","+back+"] at e"+Rn));
 rewriteLocal("current NG specialization "+row,body,"e"+Rn+"'",env["e"+Rn],[env[map],env[low],env[back]],env);
 rewriteLocal("lower lower-bound "+row,body,row+"Lo",proj("h"+Rn+"Col.2.2.2.2.2.1",env),[env[low]],env);
 rewriteLocal("lower upper-bound "+row,body,row+"Hi",proj("h"+Rn+"Col.2.2.2.2.2.2.1",env),[env[low]],env);
 const reflectedPath=["k","b"].includes(row)?".2.2.2.2.2.2.2.1":".2.2.2.2.2.2.2.2";
 rewriteLocal("reflected interval "+row,body,row+"Back",proj("h"+Rn+"Col"+reflectedPath,env),[env[back]],env);
}
const nStart=body.indexOf("  · intro hNine"),tStart=body.indexOf("  · intro hTen"),eStart=body.indexOf("  · intro hEleven hKZero");
ok("three exact branch entry points",nStart>=0&&tStart>nStart&&eStart>tStart);
const nineBody=body.slice(nStart,tStart).trim(),tenBody=body.slice(tStart,eStart).trim(),elevenBody=body.slice(eStart).trim();
const nenv={...env,hNine:bn.l.raw};
nenv.hKRow=call("nine K one-back",nineBody,"have hKRow :=","one_back_b_nine",sigs.one_back_b_nine,["(k i)","(j i)","(carry k (i+1))","(backCarry k N (i+1))","hNine","hKBn","kBack","kLo","kHi","eK'"],nenv);
nenv.hJRow=call("nine J zero-back",nineBody,"have hJRow :=","zero_back_c_nine",sigs.zero_back_c_nine,["(j i)","(c i)","(carry j (i+1))","(backCarry j N (i+1))","hKRow.2.2","hJBn","jBack","jLo","jHi","eJ'"],nenv);
nenv.hCRow=call("nine C zero-back",nineBody,"have hCRow :=","zero_back_c_nine",sigs.zero_back_c_nine,["(c i)","(b i)","(carry c (i+1))","(backCarry c N (i+1))","hJRow.2.2","hCBn","cBack","cLo","cHi","eC'"],nenv);
nenv.hBRow=call("nine B one-back",nineBody,"have hBRow :=","one_back_b_nine",sigs.one_back_b_nine,["(b i)","(f i)","(carry b (i+1))","(backCarry b N (i+1))","hCRow.2.2","hBBn","bBack","bLo","bHi","eB'"],nenv);
exactTuple("nine returned complete frame",nineBody.slice(nineBody.lastIndexOf("exact ⟨")+6),bn.r.raw,nenv);

const tenEnv={...env,hTen:bt.l.raw};
closedLocal("ten K medium range",tenBody,"hKRange",[tenEnv.hTen],tenEnv);
tenEnv.hKRow=call("ten K medium emission",tenBody,"have hKRow :=","medium_one_back_emission",sigs.medium_one_back_emission,["(k i)","(j i)","(carry k (i+1))","(backCarry k N (i+1))","hKRange","kLo","kHi","eK'"],tenEnv);
ok("ten K equation exact projection",tenBody.includes("have hKEq := hKRow.2"));tenEnv.hKEq=proj("hKRow.2",tenEnv);
linearLocal("ten J is following K bit",tenBody,"hJBackEq",tenEnv.hKEq,[tenEnv.hTen],tenEnv);
tenEnv.hJBound=typed(tenBody,"hJBound");
ok("ten J upper1 from same K bit",canon(tenEnv.hJBound,[tenEnv.hJBackEq])===canon(tenEnv.hKBn));
tenEnv.hJRow=call("ten J small emission",tenBody,"have hJRow :=","small_zero_back_emission",sigs.small_zero_back_emission,["(j i)","(c i)","(carry j (i+1))","(backCarry j N (i+1))","(by omega)","jLo","eJ'"],tenEnv);
ok("ten C equation exact projection",tenBody.includes("have hCEq := hJRow.2"));tenEnv.hCEq=proj("hJRow.2",tenEnv);
intervalFromFormula("ten C upper4",tenBody,"hCBound",tenEnv.hCEq,tenEnv);
tenEnv.hCRow=call("ten C small emission",tenBody,"have hCRow :=","small_zero_back_emission",sigs.small_zero_back_emission,["(c i)","(b i)","(carry c (i+1))","(backCarry c N (i+1))","(by omega)","cLo","eC'"],tenEnv);
ok("ten B equation exact projection",tenBody.includes("have hBEq := hCRow.2"));tenEnv.hBEq=proj("hCRow.2",tenEnv);
const chain=call("ten six-Nat chain",tenBody,"obtain ⟨hJOne,hCFour,hJBOne,hBFormula⟩ :=","ten_chain_forces_four",sigs.ten_chain_forces_four,["(j i)","(c i)","(b i)","(backCarry j N (i+1))","(backCarry c N (i+1))","(backCarry b N (i+1))","hJBound","hJBn","hCBn","hBBn","hCEq","hBEq","bBack"],tenEnv);
const chainFields=flatten(tree(chain));ok("ten obtain four exact fields",chainFields.length===4);
["hJOne","hCFour","hJBOne","hBFormula"].forEach((n,i)=>tenEnv[n]=chainFields[i]);
rewriteLocal("ten K after-bit one",tenBody,"hKBOne",tenEnv.hJOne,[tenEnv.hJBackEq],tenEnv);
const rf=tenBody.indexOf("refine ⟨"),rt=tenBody.slice(rf+7,tenBody.indexOf("⟩",rf)+1),rterms=tupleTerms(rt);
ok("ten outer common fields count",rterms.length===8&&rterms[7]==="?_");
for(let n=0;n<7;n++)ok("ten outer field "+n,eqType(infer(rterms[n],tenEnv),tenFields[n]));
ok("ten exact actual next C bit split",tenBody.includes("have hCBits : backCarry c N (i+1)=0 ∨ backCarry c N (i+1)=1 := by omega")&&eqType(tenEnv.hCBn,"backCarry c N (i+1)≤1"));
const zStart=tenBody.indexOf("    · have hBNine"),oStart=tenBody.indexOf("    · have hBTen");
ok("ten two proof subcases",zStart>=0&&oStart>zStart);
const tenZeroBody=tenBody.slice(zStart,oStart).trim(),tenOneBody=tenBody.slice(oStart).trim();
const tz={...tenEnv,hCZero:"backCarry c N (i+1)=0"};
linearLocal("ten zero branch B9",tenZeroBody,"hBNine",tz.hBFormula,[tz.hCZero],tz);
tz.hBRow=call("ten zero branch old B9 helper",tenZeroBody,"have hBRow :=","one_back_b_nine",sigs.one_back_b_nine,["(b i)","(f i)","(carry b (i+1))","(backCarry b N (i+1))","hBNine","hBBn","bBack","bLo","bHi","eB'"],tz);
exactTuple("ten B9 correlated return",tenZeroBody.slice(tenZeroBody.lastIndexOf("exact Or.inl ")+13),tenAlt.l.raw,tz);
const to={...tenEnv,hCOne:"backCarry c N (i+1)=1"};
linearLocal("ten one branch B10",tenOneBody,"hBTen",to.hBFormula,[to.hCOne],to);
closedLocal("ten B medium range",tenOneBody,"hBRange",[to.hBTen],to);
to.hBRow=call("ten one branch medium B10 helper",tenOneBody,"have hBRow :=","medium_one_back_emission",sigs.medium_one_back_emission,["(b i)","(f i)","(carry b (i+1))","(backCarry b N (i+1))","hBRange","bLo","bHi","eB'"],to);
ok("ten B output projection",tenOneBody.includes("have hBOutput := hBRow.2"));to.hBOutput=proj("hBRow.2",to);
linearLocal("ten free B bit preserved",tenOneBody,"hF",to.hBOutput,[to.hBTen],to);
exactTuple("ten B10 correlated return",tenOneBody.slice(tenOneBody.lastIndexOf("exact Or.inr ")+13),tenAlt.r.raw,to);

const ee={...env,hEleven:be.l.raw,hKZero:be.r.l.raw};
closedLocal("eleven K medium range",elevenBody,"hKRange",[ee.hEleven],ee);
ee.hKRow=call("eleven K medium emission",elevenBody,"have hKRow :=","medium_one_back_emission",sigs.medium_one_back_emission,["(k i)","(j i)","(carry k (i+1))","(backCarry k N (i+1))","hKRange","kLo","kHi","eK'"],ee);
ok("eleven K equation projection",elevenBody.includes("have hKEq := hKRow.2"));ee.hKEq=proj("hKRow.2",ee);
linearLocal("eleven J2 only with K nextzero",elevenBody,"hJTwo",ee.hKEq,[ee.hEleven,ee.hKZero],ee);
ee.hJRow=call("eleven J small emission",elevenBody,"have hJRow :=","small_zero_back_emission",sigs.small_zero_back_emission,["(j i)","(c i)","(carry j (i+1))","(backCarry j N (i+1))","(by omega)","jLo","eJ'"],ee);
ok("eleven C equation projection",elevenBody.includes("have hCEq := hJRow.2"));ee.hCEq=proj("hJRow.2",ee);
linearLocal("eleven C correlated formula",elevenBody,"hCFormula",ee.hCEq,[ee.hJTwo],ee);
intervalFromFormula("eleven C upper6",elevenBody,"hCBound",ee.hCFormula,ee);
ee.hCRow=call("eleven C small emission",elevenBody,"have hCRow :=","small_zero_back_emission",sigs.small_zero_back_emission,["(c i)","(b i)","(carry c (i+1))","(backCarry c N (i+1))","(by omega)","cLo","eC'"],ee);
ok("eleven B equation projection",elevenBody.includes("have hBEq := hCRow.2"));ee.hBEq=proj("hCRow.2",ee);
linearLocal("eleven B correlated formula",elevenBody,"hBFormula",ee.hBEq,[ee.hCFormula],ee);
intervalFromFormula("eleven B medium interval",elevenBody,"hBRange",ee.hBFormula,ee);
ee.hBRow=call("eleven B medium emission",elevenBody,"have hBRow :=","medium_one_back_emission",sigs.medium_one_back_emission,["(b i)","(f i)","(carry b (i+1))","(backCarry b N (i+1))","hBRange","bLo","bHi","eB'"],ee);
ok("eleven F equation projection",elevenBody.includes("have hFEq := hBRow.2"));ee.hFEq=proj("hBRow.2",ee);
linearLocal("eleven F full free-bit formula",elevenBody,"hFFormula",ee.hFEq,[ee.hBFormula],ee);
intervalFromFormula("eleven F lower2",elevenBody,"hFLower",ee.hFFormula,ee);
intervalFromFormula("eleven F upper9",elevenBody,"hFUpper",ee.hFFormula,ee);
exactTuple("eleven complete returned frame",elevenBody.slice(elevenBody.lastIndexOf("exact ⟨")+6),be.r.r.raw,ee);
const fq="P196.Direct196Nongrowth.SevenFourNextOlderProfiles."+endpoint;
call("complete imported audit",A,"  exact "+fq,fq,pub,ordered,envSig(audit));
ok("one source axiom query",U.count(S,/^#print axioms /gm)===1&&S.includes("#print axioms "+endpoint));
ok("one audit qualified axiom query",U.count(A,/^#print axioms /gm)===1&&A.includes("#print axioms "+fq));
ok("full23 calls189 arguments",calls.length===23&&calls.reduce((n,c)=>n+c.arity,0)===189);
ok("source and audit unchanged",I.history.candidate_source_corrections===0&&I.history.candidate_audit_corrections===0);
const hist=JSON.parse(R.history);
ok("author preexecution assembly failure preserved",hist.status==="NO_EXECUTION"&&hist.source_corrections===0&&hist.audit_corrections===0&&hist.tool_error==="SyntaxError: missing ) after argument list");
ok("no native/host/ref/solver/old-suite action",Object.values(I.activity).every(x=>x===0));
findings.push(
 "The complete22 caller interface uses four admissible rows at one width/index, four actual nongrowing maps, and exact lower0110/reflected1001.",
 "The only room is i<N. No extra positive-index or strict next-index premise was introduced.",
 "Five private helpers are literal copies of independently reviewed240; its933+20 receipt is reused without replay.",
 "The three new scalar contracts are linked to seven saved affine certificates and explicit Nat rounding, not a solver or a finite sample.",
 "The nine arm returns J/C/B/F9 with the full repeated lower0110/reflected1001 frame.",
 "The ten arm forces J1/C4 and retains both B9/F9 and B10/F=the actual following B reflected bit.",
 "The eleven arm keeps following K reflected zero as a conclusion-side hypothesis; it is not strengthened into a caller assumption.",
 "The following J/C/B reflected bits remain free in the eleven affine formulas, giving the exact F interval2..9.",
 "Every14 scalar application, eight physical setup applications, and the applied public audit is checked by instantiated argument types.",
 "All189 arguments and the tuple projections use the same row functions, current index, width and actual carry ports.",
 "The local rewrites are checked against actual column-frame projections; new derived equations are checked by exact affine normalization.",
 "All branch range bounds are derived from the same earlier equations and actual bit bounds; no independent replacement bits are supplied.",
 "The entire imported audit type equals the public source type and applies all22 arguments.",
 "One source axiom query and one fully qualified imported query are present; no proof holes or external admitted axioms are introduced.",
 "The author's preexecution JavaScript assembly failure is retained; it did not change the Lean source or audit.",
 "The source asserts necessary conditional profiles only. It supplies no actual196 occurrence, future guard, or global exclusion.",
 "Old donor proofs, author construction/checker, census, solver, native processes and refs were not replayed.",
 "This is an independent source/API/arithmetic review. Lean compilation remains pending."
);
return U.json({schema:"independent-seven-four-next-older-full22-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",source:H.textPin(S),audit:H.textPin(A),checks:checks.length,findings:findings.length,
 arities:[22],new_scalar_contracts:3,saved_affine_certificates:7,typed_calls:calls.length,typed_arguments:calls.reduce((n,c)=>n+c.arity,0),
 source_queries:1,audit_queries:1,check_results:checks,findings_detail:findings,calls,projections,simp_reads:simpReads,linear_reads:linearReads,bounds_reads:boundsReads,
 reused:{source:H.textPin(D),peer:H.textPin(R.donor_peer),checks:933,findings:20,old_suite_replay:0},
 history:I.history,author_history:hist,activity:I.activity});
