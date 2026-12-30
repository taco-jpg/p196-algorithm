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
const checks=[],findings=[],calls=[],projections=[],simpReads=[],certificates=[];
function ok(label,pass,detail=null){if(!pass)throw Error(label+" :: "+JSON.stringify(detail));checks.push({label,pass:true,...(detail===null?{}:{detail})});}
function flat(s){return s.replace(/\s+/g,"");}
function instantiate(type,sub){return type.replace(/\b[A-Za-z_][A-Za-z0-9_]*\b/g,t=>Object.hasOwn(sub,t)?"("+sub[t]+")":t);}
function tc(t){t=strip(t);const q=/^∀\s+([A-Za-z_][A-Za-z0-9_]*),\s*([\s\S]*)$/.exec(t);return q?"forall:"+canon(q[2].replace(new RegExp("\\b"+q[1]+"\\b","g"),"bound_index")):canon(t);}
function envSig(sig){const e={};for(const g of gs(sig))for(const n of g.names)e[n]=g.type;return e;}
function projection(term,env){
 const a=term.split("."),base=a.shift();if(!Object.hasOwn(env,base))throw Error("unknown "+term);let t=tree(env[base]);
 for(const v of a){if(t.op!=="and"||!["1","2"].includes(v))throw Error("projection "+term);t=v==="1"?t.l:t.r;}
 projections.push({term,type:t.raw});return t.raw;
}
const natTypes={carry:"(Nat → Nat) → Nat → Nat",output:"(Nat → Nat) → Nat → Nat",backCarry:"(Nat → Nat) → Nat → Nat → Nat",nextColumns:"(Nat → Nat) → Nat → Nat → Nat"};
function inferAST(a,env){
 if(a.n!==undefined)return"Nat";
 if(a.v!==undefined){if(Object.hasOwn(env,a.v))return env[a.v];if(Object.hasOwn(natTypes,a.v))return natTypes[a.v];if(/^\w+(?:\.[12])+$/.test(a.v))return projection(a.v,env);throw Error("term "+a.v);}
 if(["+","-","*"].includes(a.op)){if(tc(inferAST(a.l,env))!==tc("Nat")||tc(inferAST(a.r,env))!==tc("Nat"))throw Error("Nat arithmetic");return"Nat";}
 if(a.op==="app"){const f=tree(inferAST(a.l,env));if(f.op!=="implies"||tc(inferAST(a.r,env))!==tc(f.l.raw))throw Error("application type");return f.r.raw;}
 throw Error("term op "+a.op);
}
function infer(term,env){
 term=strip(term);
 if(flat(term)==="Nat.pos_of_ne_zerohNonzero"){ok("positive proof exact nonzero",tc(env.hNonzero)===tc("backCarry d (N+3) i≠0"));return"0<backCarry d (N+3) i";}
 return inferAST(ast(term),env);
}
function call(label,src,marker,callee,sig,args,env){
 const at=src.indexOf(marker);ok(label+" marker",at>=0&&src.indexOf(marker,at+marker.length)<0);
 const pos=src.indexOf(callee,at)+callee.length;
 const got=terms(src.slice(pos),sig.names.length).map(t=>"([{⟨".includes(t[0])?t:t.replace(/\)+$/,""));
 ok(label+" complete actual call",U.json(got.map(flat))===U.json(args.map(flat)),{arity:sig.names.length});
 const fields=gs(sig).flatMap(g=>g.names.map(n=>({name:n,type:g.type}))),sub={};
 for(let z=0;z<fields.length;z++){
  const f=fields[z],want=instantiate(f.type,sub),actual=infer(got[z],env);
  ok(label+" arg "+f.name,tc(actual)===tc(want),{term:got[z],expected:want,actual});
  sub[f.name]=strip(got[z]);
 }
 const result=instantiate(sig.returnType,sub);calls.push({label,callee,arity:sig.names.length,args:got,result});return result;
}
function local(src,name){
 const marker="have "+name+" :",at=src.indexOf(marker);if(at<0)throw Error("typed have "+name);
 return src.slice(at+marker.length,src.indexOf(":=",at)).trim();
}
function simp(label,src,name,from,rewrites,env){
 const target=local(src,name);
 ok(label+" rewritten proposition",canon(from,rewrites)===canon(target),{from,rewrites,target});
 env[name]=target;simpReads.push({label,name,from,rewrites,target});
}

function gcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b){[a,b]=[b,a%b];}return a;}
function floor(a,b){const q=a/b,r=a%b;return r<0n?q-1n:q;}
function normPoly(p){let g=0n;for(const x of p.slice(0,-1))g=gcd(g,x);return g>1n?p.map((x,i)=>i===p.length-1?floor(x,g):x/g):p;}
function polyKey(p){return p.slice(0,-1).join(",");}
function canonical(list){const m=new Map();for(const raw of list){const p=normPoly(raw);if(p.slice(0,-1).every(x=>x===0n)&&p.at(-1)>=0n)continue;const k=polyKey(p),old=m.get(k);if(!old||p.at(-1)<old.at(-1))m.set(k,p);}return [...m.entries()].sort((a,b)=>a[0]<b[0]?-1:a[0]>b[0]?1:0).map(x=>x[1]);}
function plusP(a,b){return a.map((x,i)=>x+b[i]);}
function mulP(a,n){return a.map(x=>x*n);}
function constantP(n,vars){return vars.map(()=>0n).concat([BigInt(n)]);}
function linear(a,vars){if(a.n!==undefined)return constantP(a.n,vars);if(a.v!==undefined){const j=vars.indexOf(a.v);if(j<0)throw Error("linear variable");const p=constantP(0,vars);p[j]=1n;return p;}if(a.op==="+")return plusP(linear(a.l,vars),linear(a.r,vars));if(a.op==="*"&&a.l.n!==undefined)return mulP(linear(a.r,vars),BigInt(a.l.n));if(a.op==="*"&&a.r.n!==undefined)return mulP(linear(a.l,vars),BigInt(a.r.n));throw Error("nonlinear certificate");}
function joinDNF(a,b){return a.flatMap(x=>b.map(y=>x.concat(y)));}
function dnf(a,truth,vars){
 if(a.op==="∧")return truth?joinDNF(dnf(a.l,true,vars),dnf(a.r,true,vars)):dnf(a.l,false,vars).concat(dnf(a.r,false,vars));
 if(a.op==="∨")return truth?dnf(a.l,true,vars).concat(dnf(a.r,true,vars)):joinDNF(dnf(a.l,false,vars),dnf(a.r,false,vars));
 const v=plusP(linear(a.l,vars),mulP(linear(a.r,vars),-1n)),neg=mulP(v,-1n),strict=x=>plusP(x,constantP(-1,vars));
 if(a.op==="=")return truth?[[v,neg]]:[[strict(neg)],[strict(v)]];
 if(a.op==="≤")return [[truth?neg:strict(v)]];
 if(a.op==="<")return [[truth?strict(neg):v]];
 if(a.op==="≥")return [[truth?v:strict(neg)]];
 if(a.op===">")return [[truth?strict(v):neg]];
 throw Error("certificate relation");
}
function fromShown(p,vars){if(p.relation!==">=0")throw Error("relation");return vars.map(v=>BigInt(p.coefficients[v]??"0")).concat([BigInt(p.constant)]);}
function pjson(ps){return JSON.stringify(ps.map(p=>p.map(String)));}
function validateSavedCertificates(source,li,lr){
 ok("saved exact integer status",lr.status==="PASS_EXACT_INTEGER_IMPLICATION_CHECKS_NOT_NATIVE"&&lr.native===0);
 ok("saved two composed implications",li.cases.length===2&&lr.implications===2&&lr.counterexample_clauses===16);
 const sourceSig=U.signature(source,"narrow_previous_nine_one_back_force_nine");
 const sourceGroups=gs(sourceSig),basePremises=sourceGroups.slice(1).map(x=>x.type);
 ok("first implication original seven premises",U.json(li.cases[0].positive.map(flat))===U.json(basePremises.map(flat)));
 ok("derived intermediate is next-low zero",tc(li.cases[0].target)===tc("n=0"));
 ok("second implication only derived intermediate added",U.json(li.cases[1].positive.map(flat))===U.json(basePremises.concat(["n=0"]).map(flat)));
 ok("second implication original source result",tc(li.cases[1].target)===tc(sourceSig.returnType));
 let total=0,steps=0;
 for(let z=0;z<li.cases.length;z++){
  const c=li.cases[z],pr=lr.proofs[z],sig=sourceSig,sg=sourceGroups,positive=z===0?basePremises:basePremises.concat(["n=0"]);
  ok(c.id+" exact source premises",U.json(positive.map(flat))===U.json(c.positive.map(flat)));
  ok(c.id+" exact composition result",tc(c.target)===tc(z===0?"n=0":sig.returnType));
  ok(c.id+" report binding",U.json(pr.positive)===U.json(c.positive)&&pr.target===c.target&&pr.id===c.id&&U.json(pr.bits)===U.json(c.bits));
  const vars=pr.variables;ok(c.id+" complete variables",U.json([...sg[0].names].sort())===U.json(vars));
  let clauses=[[]];for(const p of c.positive)clauses=joinDNF(clauses,dnf(ast(p),true,vars));clauses=joinDNF(clauses,dnf(ast(c.target),false,vars));
  let choices=[{}];for(const bit of c.bits){ok(c.id+" complete justified bit "+bit,c.positive.includes(bit+"≤1"));choices=choices.flatMap(x=>[{...x,[bit]:0},{...x,[bit]:1}]);}
  ok(c.id+" all counterexample clauses present",pr.runs.length===choices.length*clauses.length);
  let ri=0;
  for(const choice of choices)for(let ci=0;ci<clauses.length;ci++){
   const run=pr.runs[ri++];ok(c.id+" branch "+ri,U.json(run.binary_case)===U.json(choice)&&run.clause===ci&&run.proved===true);
   const naturals=vars.map((v,i)=>{const p=constantP(0,vars);p[i]=1n;return p;});
   const raw=naturals.concat(clauses[ci]).map(p=>{const q=p.slice();for(const[v,n]of Object.entries(choice)){const j=vars.indexOf(v);q[q.length-1]+=q[j]*BigInt(n);q[j]=0n;}return q;});
   let current=canonical(raw);
   ok(c.id+" initial constraints "+ri,pjson(current)===pjson(run.initial.map(x=>fromShown(x,vars))));
   for(const step of run.steps){
    const j=vars.indexOf(step.variable);ok(c.id+" elimination variable",j>=0);
    const pos=current.filter(x=>x[j]>0n),neg=current.filter(x=>x[j]<0n),zero=current.filter(x=>x[j]===0n);
    ok(c.id+" recorded elimination counts",current.length===step.input_count&&pos.length===step.positive_count&&neg.length===step.negative_count&&pos.length*neg.length===step.nonnegative_combinations);
    const next=zero.concat(pos.flatMap(a=>neg.map(b=>plusP(mulP(a,-b[j]),mulP(b,a[j])))));
    current=canonical(next);
    ok(c.id+" exact nonnegative combination and integer rounding",pjson(current)===pjson(step.rounded_remaining.map(x=>fromShown(x,vars))));
    steps++;
   }
   const contrad=fromShown(run.contradiction,vars);
   ok(c.id+" exact negative-constant contradiction "+ri,contrad.slice(0,-1).every(x=>x===0n)&&contrad.at(-1)<0n&&current.some(x=>pjson([x])===pjson([contrad])));
   total++;
  }
  certificates.push({id:c.id,source_contract:sig.source_type,target:c.target,role:z===0?"DERIVED_INTERMEDIATE":"SOURCE_RESULT_AFTER_DERIVED_INTERMEDIATE",clauses:pr.runs.length,status:"SAVED_CERTIFICATE_VALIDATED_NO_SOLVER_EXECUTION"});
 }
 ok("all saved current certificates",total===I.expected_counterexample_clauses);return{implications:2,clauses:total,recorded_steps_validated:steps,composition:"original seven premises imply n=0; the same seven premises plus derived n=0 imply original q=9",extra_caller_premises:0,producer_executed:false,search_or_solver_executed:false};
}

const R=I.raws,S=R.source,A=R.audit,M=JSON.parse(R.metadata),V=JSON.parse(R.inverse),PS=R.parent_source,PA=R.parent_audit;
for(const[k,v]of Object.entries(R))ok("whole input pin "+k,U.json(H.textPin(v))===U.json(I.pins[k]));
const oldName="previous_nine_zero_low_one_back_excludes_nine",name="previous_nine_zero_low_one_back_impossible";
const oldSig=U.signature(PS,oldName),sig=U.signature(S,name),body=U.decl(S,name);
ok("complete public inventory",[...S.matchAll(/^theorem\s+(\w+)/gm)].map(x=>x[1]).join(",")===[oldName,name].join(","));
ok("source append occurs exactly once",S.split(V.source_append).length===2);
ok("audit append occurs exactly once",A.split(V.audit_append).length===2);
ok("whole original source inverse",S.replace(V.source_append,"")===PS);
ok("whole original audit inverse",A.replace(V.audit_append,"")===PA);
ok("namespace endings retained",S.endsWith(V.source_end)&&A.endsWith(V.audit_end));
ok("original full14 body literal",U.decl(S,oldName)===U.decl(PS,oldName));
ok("source previous pin",U.json(V.old_source)===U.json(H.textPin(PS))&&U.json(M.old_source)===U.json(H.textPin(PS)));
ok("audit previous pin",U.json(V.old_audit)===U.json(H.textPin(PA))&&U.json(M.old_audit)===U.json(H.textPin(PA)));
ok("current source binding",U.json(M.source)===U.json(H.textPin(S)));
ok("current audit binding",U.json(M.audit)===U.json(H.textPin(A)));
ok("old14 exact statement",U.signature(S,oldName).source_type===oldSig.source_type);
ok("new14 identical binders",sig.names.length===14&&sig.binderText===oldSig.binderText&&U.json(sig.names)===U.json(oldSig.names));
ok("only stronger conclusion",tc(sig.returnType)===tc("False"));
ok("full28 metadata",M.publics.length===2&&M.publics.every(x=>x.arity===14)&&M.total_public_arguments===28&&M.premise_changes===0);
for(const x of M.publics)ok("metadata header "+x.name,x.header===U.signature(S,x.name).header);
ok("imports unchanged",S.match(/^import .+$/gm).join("\n")===PS.match(/^import .+$/gm).join("\n"));
ok("source0 audit2 queries",!/^#print/m.test(S)&&[...A.matchAll(/^#print axioms /gm)].length===2);
ok("no holes/new axioms/native_decide",!/\b(?:sorry|admit|native_decide)\b|^\s*axiom\s/m.test(S));
ok("new scalar exactly five Nat variables",U.signature(S,"narrow_previous_nine_one_back_force_nine").groups[0]==="(q s n b sbn : Nat)");
const oldPeer=JSON.parse(R.parent_report),oldRepro=JSON.parse(R.parent_reproduction);
ok("parent175 reused without execution",oldPeer.checks===175&&oldPeer.findings===14&&oldPeer.source.git_blob===H.textPin(PS).git_blob&&oldRepro.source.git_blob===H.textPin(PS).git_blob);
ok("exact prior peer metadata",M.old_independent==="f7c9f775a68dfba75cae5b85197423d732826b22");
const certificateScope=validateSavedCertificates(S,JSON.parse(R.linear_input),JSON.parse(R.linear_report));
const env=envSig(sig);
env.hNotNine=call("whole old14 new application",body,"have hNotNine :=",oldName,oldSig,sig.names,env);
ok("old result exact non-nine",tc(env.hNotNine)===tc("q i≠9"));
for(const n of ["hiS","hiPrevious","hPreviousSucc"])env[n]=local(body,n);
ok("current S room",tc(env.hiS)===tc("i<N+1")&&body.includes("Nat.lt_trans hi (Nat.lt_succ_self N)"));
ok("previous q room",tc(env.hiPrevious)===tc("i-1<N")&&body.includes("Nat.lt_of_le_of_lt (Nat.sub_le i 1) hi"));
ok("previous successor",tc(env.hPreviousSucc)===tc("i-1+1=i")&&body.includes("Nat.sub_add_cancel (Nat.succ_le_of_lt hi0)"));
const col=U.signature(PS,"column_constraints"),grow=U.signature(PS,"growing_balance");
for(const[n,args]of[
 ["hQCol",["q","N","i","hq","hi"]],
 ["hPreviousCol",["q","N","(i-1)","hq","hiPrevious"]],
 ["hSCol",["s","(N+1)","i","hs","hiS"]]
])env[n]=call(n,body,"have "+n+" :=","column_constraints",col,args,env);
env.hEq=call("current SAME growing balance",body,"have hEq :=","growing_balance",grow,["q","N","i","hq","hi0","hi","hGrow"],env);
simp("previous reflected bound",body,"hPreviousBackLo",projection("hPreviousCol.2.2.2.2.2.2.2.1",env),[env.hPrevious,env.hBackPrevious,env.hPreviousSucc],env);
ok("previous reflected rewrite syntax",body.includes("simpa only [hPrevious,hBackPrevious,hPreviousSucc]\n      using hPreviousCol.2.2.2.2.2.2.2.1"));
simp("current low upper",body,"hLowUpper",projection("hQCol.2.2.2.2.2.2.1",env),[env.hLow],env);
ok("current low upper syntax",body.includes("simpa only [hLow,Nat.add_zero] using hQCol.2.2.2.2.2.2.1"));
simp("current S reflected lower",body,"hSBackLower",projection("hSCol.2.2.2.2.2.2.2.1",env),[env.hSBack],env);
ok("S reflected lower syntax",body.includes("simpa only [hSBack] using hSCol.2.2.2.2.2.2.2.1"));
ok("S following bit from actual column",tc(projection("hSCol.2.2.2.2.1",env))===tc("backCarry s (N+1) (i+1)≤1"));
ok("whole SAME map current use",tc(env.hMap)===tc("∀ r, r<N → nextColumns q N r=s r")&&body.includes("[hMap i hi,hPrevious,hLow,hBackPrevious,Nat.add_zero]"));
simp("current growth without q9 assumption",body,"hEq'",env.hEq,["nextColumns q N i=s i",env.hPrevious,env.hLow,env.hBackPrevious],env);
env.hNine=call("new five-Nat scalar application",body,"    narrow_previous_nine_one_back_force_nine","narrow_previous_nine_one_back_force_nine",U.signature(S,"narrow_previous_nine_one_back_force_nine"),["(q i)","(s i)","(carry q (i+1))","(backCarry q N i)","(backCarry s (N+1) (i+1))","hQCol.1","hQCol.2.2.2.1","hSCol.2.2.2.2.1","hPreviousBackLo","hLowUpper","hSBackLower","hEq'"],env);
ok("derived q9 exact",tc(env.hNine)===tc(local(body,"hNine"))&&tc(env.hNine)===tc("q i=9"));
ok("final contradiction exact",body.includes("exact hNotNine hNine")&&tc(env.hNotNine)===tc("q i≠9"));
ok("no current-q9 hypothesis",!sig.names.includes("hNine")&&!sig.header.includes("q i=9"));
ok("no current-q reflected lower added",!U.signature(S,"narrow_previous_nine_one_back_force_nine").header.includes("10*b"));
const aud=U.signature(A,"audited_"+name);
ok("new full14 imported statement",aud.source_type===sig.source_type);
const ar=call("new complete imported14",A,"  exact "+M.namespace+"."+name,M.namespace+"."+name,sig,sig.names,envSig(sig));
ok("new audit result",tc(ar)===tc("False"));
ok("new qualified audit query",A.includes("#print axioms "+M.namespace+"."+name));
ok("new call scope7/62",calls.length===7&&calls.reduce((n,c)=>n+c.arity,0)===62);
findings.push(
 "The whole previous source and imported audit are recovered by exact removal of the two recorded append strings; the original full14 statement/proof remains literal.",
 "The new endpoint has exactly the same14 caller binders and concludes False; no guard, width, following map, or coefficient premise is added.",
 "The prior175/14 peer is reused by exact source/report/reproduction binding without executing its checker or old scalar suite.",
 "The only new scalar has five Nat variables; its seven source hypotheses bind the saved all-Nat certificate exactly.",
 "Both saved all-Nat implications are validated and explicitly composed: original seven premises imply n=0, then the same seven plus that derived fact imply q=9. The intermediate is not a new caller premise.",
 "The failed original one-step certificate search is preserved separately; it is not a mathematical counterexample or a candidate source correction. No author solver or source builder runs.",
 "Original0<i gives i-1+1=i; i<N supplies both the predecessor q room and current S room at widthN+1.",
 "The previous q reflected lower window and current S reflected lower window both use the SAME actual functions and indices.",
 "The current S following reflected bit bound is derived from admissibility, without a stronger i+1<N caller requirement.",
 "The growing equality is derived without assuming currentq9; the scalar uses only the actual coefficient upper18, current lower upper-window, and stated reflected data.",
 "No current-q reflected lower inequality is needed by the selected new scalar; its omission is mathematically sound.",
 "The derived currentq9 contradicts the already reviewed first public14 statement, retaining the accepted ray through that unchanged dependency.",
 "Seven new calls and62 arguments, all new tuple projections and four rewriting equalities, and the complete new applied audit are checked.",
 "The inherited imported audit remains literal, so the complete public audit covers14+14 with source0 queries and audit2 queries.",
 "Both sources remain source-only/uncompiled; native, host, ref, actual24 edits, old proof replay, and solver executions remain zero.",
 "Complete current checker/input bytes are saved and whole-read before both deterministic report executions."
);
return U.json({schema:"previous-nine-one-back-strong-incremental-peer-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks:checks.length,findings:findings.length,source:H.textPin(S),audit:H.textPin(A),arities:[14,14],source_queries:0,audit_queries:2,check_results:checks,findings_detail:findings,calls,argument_checks:62,projections,simp_reads:simpReads,certificate_validation:certificateScope,certificates,parent_reused:{checks:175,findings:14,source:H.textPin(PS),report:H.textPin(R.parent_report),reproduction:H.textPin(R.parent_reproduction),replayed:false},source_corrections:0,audit_corrections:0,history:I.history,activity:I.activity});
