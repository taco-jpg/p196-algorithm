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
 if(flat(term)==="Nat.le_of_lthiS"){ok("actual S room for carry bound",tc(env.hiS)===tc("i<N+1"));return "i≤N+1";}
 if(flat(term)==="Nat.zero_lt_succi"){ok("next index positive from Nat",tc(env.i)===tc("Nat"));return "0<i+1";}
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

function polyOf(a,vars){const f=affine(a);return vars.map(n=>BigInt(f[n]||0)).concat([BigInt(f.$||0)]);}
function relOf(t,vars){const a=ast(t);if(!["=","≤"].includes(a.op))throw Error("non-affine relation");const l=polyOf(a.l,vars),r=polyOf(a.r,vars);return{relation:a.op==="="?"eq":"le",vector:l.map((x,i)=>x-r[i])};}
function vecEq(a,b){return JSON.stringify(a.map(String))===JSON.stringify(b.map(String));}
function sumCert(ctx,c){
 let v=Array(c.target.length).fill(0n),allEq=true;
 for(const[n,m]of c.terms){ok(c.name+" available premise "+n,!!ctx[n]);ok(c.name+" legal multiplier "+n,Number.isSafeInteger(m)&&(ctx[n].relation==="eq"||m>=0));allEq=allEq&&ctx[n].relation==="eq";v=v.map((x,j)=>x+BigInt(m)*ctx[n].vector[j]);}
 ok(c.name+" exact polynomial",vecEq(v,c.target.map(BigInt)));
 ok(c.name+" requested equality justified",c.relation!=="eq"||allEq);
 ctx[c.name]={relation:c.relation,vector:v};return{name:c.name,terms:c.terms,relation:c.relation,polynomial:v.map(String)};
}
function verifyAllNat(S,C){
 const out=[];ok("two new all-Nat contracts",C.contracts.length===2);
 for(const c of C.contracts){
  const sig=U.signature(S,c.name),sg=gs(sig),vars=sg[0].names;
  ok(c.name+" exact Nat variables",U.json(vars)===U.json(c.variables)&&sg[0].type==="Nat");
  ok(c.name+" complete premises",U.json(sg.slice(1).map(g=>flat(g.type)))===U.json(c.premises.map(flat)));
  ok(c.name+" exact conclusion",tc(sig.returnType)===tc(c.conclusion));
  const ctx={},steps=[];
  if(c.name==="two_five_after_back_zero"){
   ctx.c_bound=relOf(c.premises[0],vars);ctx.equation=relOf(c.premises[1],vars);
   steps.push(sumCert(ctx,c.certificates[0]));
   ok("A rounding linked to actual upper vector",vecEq(ctx.ten_w_upper_one.vector,[10n,0n,-1n]));
   ok("A exact Nat rounding",c.rounding.numerator===1&&c.rounding.denominator===10&&1n/10n===0n&&c.rounding.quotient===0);
   ctx.w_zero=relOf("w=0",vars);
   steps.push(sumCert(ctx,c.certificates[1]));
   ok("A source result certified",vecEq(ctx.c_zero.vector,relOf(c.conclusion,vars).vector));
  }else if(c.name==="sixteen_fourteen_ports_one"){
   ctx.a_bound=relOf(c.premises[0],vars);ctx.c_bound=relOf(c.premises[1],vars);ctx.equation=relOf(c.premises[2],vars);
   ctx.a_nat=relOf("0≤a",vars);ctx.c_nat=relOf("0≤c",vars);
   steps.push(sumCert(ctx,c.certificates[0]));steps.push(sumCert(ctx,c.certificates[1]));
   ok("B rounding linked to actual vectors",vecEq(ctx.ten_w_upper_twenty.vector,[10n,0n,0n,-20n])&&vecEq(ctx.ten_w_lower_eighteen.vector,[-10n,0n,0n,18n]));
   ok("B exact upper rounding",20n/10n===2n&&c.rounding.upper_numerator===20&&c.rounding.denominator===10&&c.rounding.integer_upper===2);
   ok("B exact lower rounding",(18n+10n-1n)/10n===2n&&c.rounding.lower_numerator===18&&c.rounding.integer_lower===2);
   ctx.w_two=relOf("w=2",vars);
   steps.push(sumCert(ctx,c.certificates[2]));steps.push(sumCert(ctx,c.certificates[3]));
   ok("B a opposite bounds",vecEq(ctx.a_lower_one.vector,ctx.a_bound.vector.map(x=>-x)));
   ok("B c opposite bounds",vecEq(ctx.c_lower_one.vector,ctx.c_bound.vector.map(x=>-x)));
   ok("B complete conjunction",U.json(flatten(tree(sig.returnType)).map(tc))===U.json(["a=1","c=1"].map(tc)));
  }else throw Error("unknown scalar contract");
  out.push({name:c.name,source_type:sig.source_type,variables:vars,certificates:steps,rounding:c.rounding,status:"ALL_NAT_AFFINE_CERTIFICATE_VALIDATED"});
 }
 return{contracts:2,affine_certificates:6,nat_rounding_steps:3,all_nat:true,solver_executed:false,enumeration:false,details:out};
}

const R=I.raws,S=R.source,A=R.audit,F=R.foundation,M=JSON.parse(R.metadata),BI=JSON.parse(R.build_input);
function pinEq(a,b){return ["git_blob","bytes","sha256"].every(k=>a[k]===b[k]);}
for(const[k,v]of Object.entries(R))ok("whole author input pin "+k,pinEq(H.textPin(v),I.pins[k]));
const names=["two_five_zero_back_nine_impossible","sixteen_fourteen_one_back_nine_impossible"];
const sigs=names.map(n=>U.signature(S,n));
ok("exact two public endpoints",[...S.matchAll(/^theorem\s+(\w+)/gm)].map(x=>x[1]).join(",")===names.join(","));
ok("full18/17 arities",sigs[0].names.length===18&&sigs[1].names.length===17);
ok("imports exact reused obstructions",S.match(/^import .+$/gm).join("\n")===BI.imports.map(x=>"import "+x).join("\n"));
ok("source and audit pins",pinEq(M.source,H.textPin(S))&&pinEq(M.audit,H.textPin(A)));
ok("source2 audit2 queries",[...S.matchAll(/^#print axioms /gm)].length===2&&[...A.matchAll(/^#print axioms /gm)].length===2);
ok("no holes/native_decide/new axiom",!/\b(?:sorry|admit|native_decide)\b|^\s*axiom\s/m.test(S));
for(const n of ["back_bit","nongrowing_balance"])ok("literal reused helper "+n,U.decl(S,n)===U.decl(R.donor,n));
ok("Foundation exact authority",H.textPin(F).git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2");
const p13=JSON.parse(R.zero13_peer_repro),p14=JSON.parse(R.one14_peer_repro);
ok("source-only zero13 peer bound",p13.checks===430&&p13.findings===20&&M.dependencies.zero13.source.git_blob===H.textPin(R.zero13).git_blob&&M.dependencies.zero13.peer_reproduction.git_blob===H.textPin(R.zero13_peer_repro).git_blob);
ok("source-only one14 peer bound",p14.checks===258&&p14.findings===16&&p14.source.git_blob===H.textPin(R.one14).git_blob&&M.dependencies.one14.peer_reproduction.git_blob===H.textPin(R.one14_peer_repro).git_blob);
ok("zero13 precise reviewed target",p13.targets.some(x=>x.module==="P196.Direct196Nongrowth.GrowingMatchedNextZeroNineRay"&&x.arity===13&&x.source.git_blob===H.textPin(R.zero13).git_blob));
const dp=JSON.parse(R.donor_peer_repro);ok("donor565 exact reviewed source",dp.checks===565&&dp.findings===16&&dp.source.git_blob===H.textPin(R.donor).git_blob);
ok("neither pending dependency promoted",M.dependencies.zero13.status==="SOURCE_ONLY_INDEPENDENT_REVIEWED_NATIVE_PENDING"&&M.dependencies.one14.status==="SOURCE_ONLY_INDEPENDENT_REVIEWED_NATIVE_PENDING");
const expectedA={
 m:"Nat → Nat",k:"Nat → Nat",u:"Nat → Nat",N:"Nat",i:"Nat",
 hm:"Admissible N m",hk:"Admissible (N+1) k",hNext:"i+1<N",hMGrow:"carry m N=1",
 hMK:"∀ r,r<N+1 → nextColumns m N r=k r",hMNine:"m i=9",hMBack:"backCarry m N i=0",hMLowNext:"carry m (i+1)=1",
 hKNG:"carry k (N+1)=0",hKU:"nextColumns k (N+1) i=u i",hKTwo:"k i=2",hUFive:"u i=5",hKLow:"carry k i=1"
};
const expectedB={
 q:"Nat → Nat",s:"Nat → Nat",v:"Nat → Nat",N:"Nat",i:"Nat",
 hq:"Admissible N q",hs:"Admissible (N+1) s",hNext:"i+1<N",hQGrow:"carry q N=1",
 hQS:"∀ r,r<N → nextColumns q N r=s r",hQNine:"q i=9",hQBack:"backCarry q N i=1",hQLowNext:"carry q (i+1)=0",
 hSNG:"carry s (N+1)=0",hSV:"nextColumns s (N+1) i=v i",hSSixteen:"s i=16",hVFourteen:"v i=14"
};
for(let z=0;z<2;z++){
 const expected=z===0?expectedA:expectedB;
 ok("public"+z+" exact caller order",U.json(sigs[z].names)===U.json(Object.keys(expected)));
 for(const[n,t]of Object.entries(envSig(sigs[z])))ok("public"+z+" type "+n,tc(t)===tc(expected[n]));
 ok("public"+z+" False",tc(sigs[z].returnType)===tc("False"));
 ok("public"+z+" no future guard",!sigs[z].header.includes("Guard")&&!sigs[z].header.includes("Palindrome"));
 ok("metadata"+z+" exact header",M.publics[z].header===sigs[z].header);
}
ok("B no target low-one caller",!sigs[1].header.includes("carry s i=1"));
const scalarCertificates=verifyAllNat(S,JSON.parse(R.certificate_input));
const ng=U.signature(S,"nongrowing_balance"),bit=U.signature(S,"back_bit");
const bodyA=U.decl(S,names[0]),EA=envSig(sigs[0]);
EA.hiN=local(bodyA,"hiN");EA.hiK=local(bodyA,"hiK");
ok("A original next room implies current room",tc(EA.hiN)===tc("i<N")&&bodyA.includes("Nat.lt_trans (Nat.lt_succ_self i) hNext"));
ok("A growing target width room",tc(EA.hiK)===tc("i<N+1")&&bodyA.includes("Nat.lt_trans hiN (Nat.lt_succ_self N)"));
EA.hEquation=call("A actual NG balance",bodyA,"have hEquation :=","nongrowing_balance",ng,["k","(N+1)","i","hk","hiK","hKNG"],EA);
EA.hNextBit=call("A next reflected bound",bodyA,"have hNextBit :=","back_bit",bit,["k","(N+1)","(i+1)","hk"],EA);
simp("A two/five actual equation",bodyA,"hFiveEquation",EA.hEquation,[EA.hKU,EA.hKTwo,EA.hUFive,EA.hKLow],EA);
ok("A exact equation rewrite syntax",bodyA.includes("simpa only [hKU,hKTwo,hUFive,hKLow] using hEquation"));
EA.hKBackNext=call("A scalar zero after-back",bodyA,"    two_five_after_back_zero","two_five_after_back_zero",U.signature(S,"two_five_after_back_zero"),["(carry k (i+1)+backCarry k (N+1) i)","(backCarry k (N+1) (i+1))","hNextBit","hFiveEquation"],EA);
ok("A exact derived next K bit",tc(EA.hKBackNext)===tc(local(bodyA,"hKBackNext")));
const zero13=U.signature(R.zero13,"growing_next_zero_nine_ray_impossible");
const az=call("A existing shifted13",bodyA,"  exact P196.Direct196Nongrowth.GrowingMatchedNextZeroNineRay.","P196.Direct196Nongrowth.GrowingMatchedNextZeroNineRay.growing_next_zero_nine_ray_impossible",zero13,["m","k","N","i","hm","hk","hNext","hMGrow","hMK","hMNine","hMLowNext","hMBack","hKBackNext"],EA);
ok("A False via existing13",tc(az)===tc("False"));
const bodyB=U.decl(S,names[1]),EB=envSig(sigs[1]);
EB.hiN=local(bodyB,"hiN");EB.hiS=local(bodyB,"hiS");
ok("B current q room",tc(EB.hiN)===tc("i<N")&&bodyB.includes("Nat.lt_trans (Nat.lt_succ_self i) hNext"));
ok("B current s room",tc(EB.hiS)===tc("i<N+1")&&bodyB.includes("Nat.lt_trans hiN (Nat.lt_succ_self N)"));
EB.hEquation=call("B actual NG balance",bodyB,"have hEquation :=","nongrowing_balance",ng,["s","(N+1)","i","hs","hiS","hSNG"],EB);
const ad=U.decl(F,"Admissible"),adBody=ad.slice(ad.indexOf(":=")+2).split("/--")[0].trim();
EB["hs.2.2.1"]=projection("hs.2.2.1",{hs:instantiate(adBody,{q:"s",L:"N+1"})});
ok("B actual admissible bound",tc(EB["hs.2.2.1"])===tc("∀ j,j<N+1 → s j≤18"));
const cb0=U.signature(F,"carry_bounded");
ok("Foundation returned binders exact",tc(cb0.returnType)===tc("∀ j,j≤L → carry q j≤1"));
const cb={...cb0,names:cb0.names.concat(["j","hj"]),groups:cb0.groups.concat(["(j : Nat)","(hj : j≤L)"]),returnType:"carry q j≤1"};
EB.hCurrentLow=call("B actual current lower bound",bodyB,"have hCurrentLow :","carry_bounded",cb,["s","(N+1)","hs.2.2.1","i","(Nat.le_of_lt hiS)"],EB);
ok("B lower bound typed",tc(EB.hCurrentLow)===tc(local(bodyB,"hCurrentLow")));
EB.hNextBack=call("B next reflected bound",bodyB,"have hNextBack :=","back_bit",bit,["s","(N+1)","(i+1)","hs"],EB);
simp("B sixteen/fourteen actual equation",bodyB,"hFourteenEquation",EB.hEquation,[EB.hSV,EB.hSSixteen,EB.hVFourteen],EB);
ok("B exact equation rewrite syntax",bodyB.includes("simpa only [hSV,hSSixteen,hVFourteen] using hEquation"));
EB.hPorts=call("B scalar actual two ones",bodyB,"    sixteen_fourteen_ports_one","sixteen_fourteen_ports_one",U.signature(S,"sixteen_fourteen_ports_one"),["(carry s (i+1)+backCarry s (N+1) i)","(carry s i)","(backCarry s (N+1) (i+1))","hCurrentLow","hNextBack","hFourteenEquation"],EB);
ok("B complete actual ports",tc(EB.hPorts)===tc(local(bodyB,"hPorts"))&&tc(projection("hPorts.1",EB))===tc("carry s i=1")&&tc(projection("hPorts.2",EB))===tc("backCarry s (N+1) (i+1)=1"));
EB.hPrevious=local(bodyB,"hPrevious");EB.hBackPrevious=local(bodyB,"hBackPrevious");
ok("B previous coefficient shift exact",tc(EB.hPrevious)===tc(EB.hQNine)&&bodyB.includes("simpa only [Nat.add_sub_cancel] using hQNine"));
ok("B previous reflected shift exact",tc(EB.hBackPrevious)===tc(EB.hQBack)&&bodyB.includes("simpa only [Nat.add_sub_cancel] using hQBack"));
const one14=U.signature(R.one14,"previous_nine_zero_low_one_back_impossible");
const bo=call("B existing stronger14 at next index",bodyB,"  exact P196.Direct196Nongrowth.GrowingPreviousNineOneBackInlet.","P196.Direct196Nongrowth.GrowingPreviousNineOneBackInlet.previous_nine_zero_low_one_back_impossible",one14,["q","s","N","(i+1)","hq","hs","(Nat.zero_lt_succ i)","hNext","hQGrow","hQS","hPrevious","hBackPrevious","hQLowNext","hPorts.2"],EB);
ok("B False via unchanged14",tc(bo)===tc("False"));
for(let z=0;z<2;z++){
 const aud=U.signature(A,"audited_"+names[z]);
 ok("audit"+z+" complete literal type",aud.source_type===sigs[z].source_type);
 const result=call("audit"+z+" fully applied",A,"  exact "+M.module+"."+names[z],M.module+"."+names[z],sigs[z],sigs[z].names,envSig(sigs[z]));
 ok("audit"+z+" exact False",tc(result)===tc("False"));
 ok("audit"+z+" qualified query",A.includes("#print axioms "+M.module+"."+names[z]));
 ok("source"+z+" qualified query",S.includes("#print axioms "+M.module+"."+names[z]));
}
ok("full11 actual applications/97 args",calls.length===11&&calls.reduce((n,c)=>n+c.arity,0)===97);
findings.push(
 "Two new raw SAME-row endpoints have exact18 and17 caller interfaces; both conclude False without an actual196 wrapper.",
 "The A whole growing map includes the boundary r<N+1 exactly as required by unchanged shifted13; B keeps the exact r<N domain of stronger14.",
 "Both public inlets require i+1<N, without an additional original0<i assumption; the shifted B index is positive by Nat.zero_lt_succ.",
 "The physical nongrowing balance and reflected-bit helper are literal copies of the reviewed donor; no carry induction is reauthored.",
 "A specializes current k2/u5/lowerk1 to5+10*w=5+c with c<=1, deriving the actual next reflected k carry0.",
 "A then applies the existing shifted13 at the original i with the original SAME m/k functions and all13 arguments explicit.",
 "B specializes current s16/v14 while retaining the current lower s bit as an unknown bounded Nat; it is not a caller-one premise.",
 "The B scalar proves current lower s1 and next reflected s1 from their sum constraint, keeping other following bits unconstrained until derivation.",
 "B invokes the existing stronger14 at i+1; both previous-index equalities use the explicit Nat.add_sub_cancel identity.",
 "The two private scalar claims are certified over all Nat by6 exact affine identities and3 integer-rounding steps, without a solver or enumeration.",
 "All11 applications/97 arguments and both full applied audits are checked against exact dependency signatures and Foundation binders.",
 "Source and imported audit each carry2 qualified axiom queries; source/audit types and bindings are complete.",
 "No future guard, palindrome, target u/v admissibility, or unneeded after-bit premise is added.",
 "The reused13 and stronger14 have their separate independent-source receipts; this packet does not promote either to a new native admission.",
 "The single source construction and two complete author reports are recorded separately; no old source builder, proof suite, native process, or ref action runs.",
 "This is an author-checked source packet, with independent review and native compilation still pending."
);
return U.json({schema:"previous-nine-output-author-review-v1",status:"AUTHOR_PASS_SOURCE_ONLY_UNCOMPILED",checks:checks.length,findings:findings.length,source:H.textPin(S),audit:H.textPin(A),arities:[18,17],source_queries:2,audit_queries:2,check_results:checks,findings_detail:findings,calls,argument_checks:97,projections,simp_reads:simpReads,all_nat_certificates:scalarCertificates,source_corrections:0,audit_corrections:0,history:I.history,activity:I.activity});
