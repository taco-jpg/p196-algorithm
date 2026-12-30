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
const natTypes={backOutput:"(Nat → Nat) → Nat → Nat → Nat",carry:"(Nat → Nat) → Nat → Nat",output:"(Nat → Nat) → Nat → Nat",backCarry:"(Nat → Nat) → Nat → Nat → Nat",nextColumns:"(Nat → Nat) → Nat → Nat → Nat"};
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
  const f=fields[z],want=instantiate(f.type,sub),actual=strip(got[z])==="by omega"?env["__anonymous_"+label+"_"+f.name]:infer(got[z],env); if(typeof actual!=="string")throw Error("missing separately checked anonymous proof "+label+"/"+f.name);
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

function sourcePoly(a,vars){const f=affine(a);return vars.map(v=>BigInt(f[v]||0)).concat([BigInt(f.$||0)]);}
function relationPoly(text,vars){const a=ast(text);if(!["=","≤"].includes(a.op))throw Error("relation "+text);return {kind:a.op==="="?"eq":"le",v:sourcePoly(a.l,vars).map((x,i)=>x-sourcePoly(a.r,vars)[i])};}
function sameVec(a,b){return JSON.stringify(a.map(String))===JSON.stringify(b.map(String));}
function scalarSavedAffine(source,report){
 const sig=U.signature(source,"one_eleven_scalar"),sg=gs(sig),vars=sg[0].names;
 ok("six Nat scalar variables",U.json(vars)===U.json(["v","b","bn","n","h","o"])&&sg[0].type==="Nat");
 const ctx={},sourceHyp=Object.fromEntries(sg.slice(1).flatMap(g=>g.names.map(n=>[n,g.type])));
 for(const[k,n]of Object.entries({g:"hGrow",c:"hColumn",vBound:"hv",bBound:"hb",bnBound:"hbn",out:"hOutput",backLow:"hBackLow"}))ctx[k]=relationPoly(sourceHyp[n],vars);
 const one=(n,c=1)=>vars.map(x=>BigInt(x===n?c:0)).concat([0n]);
 ctx.hNat={kind:"le",v:one("h",-1)};ctx.nNat={kind:"le",v:one("n",-1)};
 const saved=report.checks.filter(x=>/^universal-affine-/.test(x.name));
 const names=["tenNAtMostNine","vPlusHAtMostNine","vAtLeastNine","vAtMostNine","hAtMostZero","bEqualsOne","bnAtLeastOne","outputEqualsNine"];
 ok("all eight saved affine rows",saved.length===8&&saved.map(x=>x.name).join(",")===names.map(x=>"universal-affine-"+x).join(","));
 const expected=[
 [0,0,0,10,0,0,-9],[1,0,0,0,1,0,-9],[-1,0,0,0,0,0,9],[1,0,0,0,0,0,-9],
 [0,0,0,0,1,0,0],[0,-1,0,0,0,0,1],[0,0,-1,0,0,0,1],[0,0,0,0,0,1,-9]
 ];
 const witnesses=[];
 for(let z=0;z<saved.length;z++){
  const row=saved[z],name=names[z],d=row.detail;
  ok(name+" exact variable order",U.json(d.variable_order)===U.json(vars.concat(["constant"])));
  let sum=Array(7).fill(0n),allEq=true;
  for(const[k,c]of d.terms){
   ok(name+" existing certificate premise "+k,!!ctx[k]&&Number.isSafeInteger(c));
   ok(name+" legal coefficient "+k,ctx[k].kind==="eq"||c>=0);
   allEq=allEq&&ctx[k].kind==="eq";
   sum=sum.map((x,i)=>x+BigInt(c)*ctx[k].v[i]);
  }
  ok(name+" exact recorded affine combination",sameVec(sum,d.polynomial.map(BigInt)));
  ok(name+" required mathematical target",sameVec(sum,expected[z].map(BigInt)));
  ctx[name]={kind:allEq?"eq":"le",v:sum};
  if(name==="tenNAtMostNine"){
   ok("Nat rounding n zero exact",sum[3]===10n&&sum[6]===-9n&&9n/10n===0n&&sg[0].type==="Nat");
   ctx.nZero={kind:"eq",v:one("n")};
  }
  if(name==="vAtMostNine"){
   ok("derive vNine from opposite bounds",sameVec(ctx.vAtMostNine.v,ctx.vAtLeastNine.v.map(x=>-x)));
   ctx.vNine={kind:"eq",v:ctx.vAtMostNine.v};
  }
  if(name==="hAtMostZero"){
   ok("derive hZero with Nat lower",sameVec(ctx.hAtMostZero.v,ctx.hNat.v.map(x=>-x)));
   ctx.hZero={kind:"eq",v:one("h")};
  }
  if(name==="bEqualsOne"){
   ok("derive bOne from opposite bounds",sameVec(ctx.bEqualsOne.v,ctx.bBound.v.map(x=>-x)));
   ctx.bOne={kind:"eq",v:ctx.bBound.v};
  }
  if(name==="bnAtLeastOne"){
   ok("derive bnOne from opposite bounds",sameVec(ctx.bnAtLeastOne.v,ctx.bnBound.v.map(x=>-x)));
   ctx.bnOne={kind:"eq",v:ctx.bnBound.v};
  }
  witnesses.push({name,terms:d.terms,polynomial:sum.map(String),relation:ctx[name].kind});
 }
 const result=flatten(tree(sig.returnType));
 ok("complete five scalar conclusions",U.json(result.map(tc))===U.json(["h=0","v=9","n=0","b=1","bn=1"].map(tc)));
 for(const[k,t]of Object.entries({hZero:"h=0",vNine:"v=9",nZero:"n=0",bOne:"b=1",bnOne:"bn=1"})){
  ok("certified scalar conclusion "+t,ctx[k].kind==="eq"&&sameVec(ctx[k].v,relationPoly(t,vars).v));
 }
 return{affine_certificates:8,nat_rounding_steps:1,source_contract:sig.source_type,witnesses,extra_hypotheses:0,author_checker_executed:false,solver_or_enumeration_executed:false};
}
function checkAffineEquality(label,left,right,rewrites){
 const l=JSON.parse(canon(left,rewrites)),r=JSON.parse(canon(right,rewrites));
 if(l.op!=="="||r.op!=="=")throw Error("equality comparison");
 const lp=plus(affine(l.l),scale(affine(l.r),-1)),rp=plus(affine(r.l),scale(affine(r.r),-1));
 ok(label,U.json(lp)===U.json(rp),{left,right,rewrites,polynomial:lp});
}

const R=I.raws,S=R.source,A=R.audit,F=R.foundation,M=JSON.parse(R.metadata),AR=JSON.parse(R.author_report);
function pinEq(a,b){return ["git_blob","bytes","sha256"].every(k=>a[k]===b[k]);}
for(const[k,v]of Object.entries(R))ok("whole input pin "+k,pinEq(H.textPin(v),I.pins[k]));
const name="growing_matched_one_eleven_frame",sig=U.signature(S,name),body=U.decl(S,name);
ok("one public full9",[...S.matchAll(/^theorem\s+(\w+)/gm)].map(x=>x[1]).join(",")===name&&sig.names.length===9);
ok("Foundation only exact import",S.match(/^import .+$/gm).join("\n")==="import P196.Foundations.LychrelDigitSums");
ok("bound Foundation source",H.textPin(F).git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2");
ok("metadata complete pins",pinEq(M.source,H.textPin(S))&&pinEq(M.audit,H.textPin(A)));
ok("author79 exact source/audit receipt",AR.check_count===79&&AR.findings_count===12&&pinEq(AR.source,H.textPin(S))&&pinEq(AR.audit,H.textPin(A)));
ok("source1/audit1 queries",[...S.matchAll(/^#print axioms /gm)].length===1&&[...A.matchAll(/^#print axioms /gm)].length===1);
ok("source query resolves inside namespace",S.includes("#print axioms "+name+"\nend P196.Direct196Nongrowth.GrowingMatchedOneEleven"));
ok("no holes/new axioms/native_decide",!/\b(?:sorry|admit|native_decide)\b|^\s*axiom\s/m.test(S));
const expectedNames=["q","L","i","h","hq","hRoom","hGrow","hMatched","hOutput"];
ok("exact public callers",U.json(sig.names)===U.json(expectedNames));
const expected={q:"Nat → Nat",L:"Nat",i:"Nat",h:"Nat",hq:"Admissible L q",hRoom:"0<i ∧ i<L",hGrow:"carry q L=1",hMatched:"q (i-1)=1+9*h ∧ carry q i=h ∧ backCarry q L (i-1)=h",hOutput:"nextColumns q L i=11"};
const env=envSig(sig);for(const[n,t]of Object.entries(env))ok("public type "+n,tc(t)===tc(expected[n]));
const expectedResult="h=0 ∧ q i=9 ∧ carry q i=0 ∧ carry q (i+1)=0 ∧ backCarry q L i=1 ∧ backCarry q L (i+1)=1";
ok("exact six correlated fields",tc(sig.returnType)===tc(expectedResult));
ok("no stricter next room",!sig.header.includes("i+1<L")&&!sig.header.includes("i + 1 < L"));
ok("metadata exact9",M.endpoints.length===1&&M.endpoints[0].arity===9&&M.endpoints[0].header===sig.header.trim());
for(const n of ["back_bit","growing_balance"])ok("literal donor helper "+n,U.decl(S,n)===U.decl(R.donor,n));
ok("donor source identity",H.textPin(R.donor).git_blob==="1e52b86fcf4ed3fa3b2e5081fe8d3433174dd903");
const admission=JSON.parse(R.donor_admission);
ok("donor scoped admission binding",admission.accepted_context["P196/Direct196Nongrowth/GrowingMatchedNineFiniteRay.lean"].computed_git_blob===H.textPin(R.donor).git_blob);
ok("no ray application",!body.includes("ray_impossible")&&!S.includes("import P196.Direct196Nongrowth.GrowingMatchedNine"));
const scalarCertificate=scalarSavedAffine(S,AR);
const matched=flatten(tree(env.hMatched));["hPrevious","hLow","hBackPrevious"].forEach((n,z)=>env[n]=matched[z]);
ok("exact matched triple destructure",body.includes("obtain ⟨hPrevious,hLow,hBackPrevious⟩ := hMatched"));
env.hBalance=call("growing physical balance",body,"have hBalance :=","growing_balance",U.signature(S,"growing_balance"),["q","L","i","hq","hRoom.1","hRoom.2","hGrow"],env);
ok("output eleven rewrite",body.includes("rw [hOutput] at hBalance"));
env.hGrowing=local(body,"hGrowing");
const abstract=["carry q (i+1)=n","q i=v","backCarry q L i=b",env.hPrevious,env.hLow,env.hBackPrevious,env.hOutput];
checkAffineEquality("matched h cancellation is exact",env.hBalance,env.hGrowing,abstract);
ok("growing reduced target",tc(env.hGrowing)===tc("11+10*carry q (i+1)=q i+1+backCarry q L i"));
const ce=call("Foundation lower column",body,"have hColumn :=","column_equation",U.signature(F,"column_equation"),["q","i"],env);
ok("lower change exact",tc(ce)===tc("output q i+10*carry q (i+1)=q i+carry q i")&&body.includes("change output q i+10*carry q (i+1)=q i+carry q i at hColumn"));
env.hColumn="output q i+10*carry q (i+1)=q i+h";
ok("matched lower rewrite exact",canon(ce,[env.hLow])===canon(env.hColumn)&&body.includes("rw [hLow] at hColumn"));
const ad=U.decl(F,"Admissible"),adBody=ad.slice(ad.indexOf(":=")+2).split("/--")[0].trim();
const adEnv={hq:adBody};
env["hq.2.2.1"]=projection("hq.2.2.1",adEnv);
env["hq.2.2.2.1"]=projection("hq.2.2.2.1",adEnv);
ok("admissible current bound authority",tc(env["hq.2.2.1"])===tc("∀ j,j<L → q j≤18"));
ok("admissible SAME symmetry authority",tc(env["hq.2.2.2.1"])===tc("∀ j,j<L → q j=q (L-1-j)"));
env.hBound="q i≤18";
ok("current bound specialization",body.includes("have hBound := hq.2.2.1 i hRoom.2")&&tc(projection("hRoom.2",env))===tc("i<L"));
env.hBit=call("current reflected bit",body,"have hBit :=","back_bit",U.signature(S,"back_bit"),["q","L","i","hq"],env);
env.hNextBit=call("following reflected bit without next room",body,"have hNextBit :=","back_bit",U.signature(S,"back_bit"),["q","L","(i+1)","hq"],env);
env.hBackColumn=call("Foundation reflected column",body,"have hBackColumn :=","back_column_equation",U.signature(F,"back_column_equation"),["q","L","i","hq.2.2.2.1","hRoom.2"],env);
ok("reflected change exact",tc(env.hBackColumn)===tc("backOutput q L i+10*backCarry q L i=q i+backCarry q L (i+1)")&&body.includes("change backOutput q L i+10*backCarry q L i =\n    q i+backCarry q L (i+1) at hBackColumn"));
const bo=call("Foundation reflected output bound",body,"have hBackOutput :","output_bounded",U.signature(F,"output_bounded"),["q","(L-1-i)"],env);
env.hBackOutput=local(body,"hBackOutput");
ok("exact backOutput definition",flat(U.decl(F,"backOutput"))==="defbackOutput(q:Nat→Nat)(Li:Nat):Nat:=outputq(L-1-i)");
ok("reflected output bound definitional conversion",tc(bo)===tc("output q (L-1-i)≤9")&&tc(env.hBackOutput)===tc("backOutput q L i≤9"));
env.hOutBound=call("Foundation lower output bound",body,"have hOutBound :=","output_bounded",U.signature(F,"output_bounded"),["q","i"],env);
const backRw=["backOutput q L i=z","backCarry q L i=b","backCarry q L (i+1)=bn","q i=v"];
const backEqAst=JSON.parse(canon(env.hBackColumn,backRw)),backEqPoly=plus(affine(backEqAst.l),scale(affine(backEqAst.r),-1));
const backLow="10*backCarry q L i≤q i+backCarry q L (i+1)",backHigh="q i+backCarry q L (i+1)≤10*backCarry q L i+9";
const lAst=JSON.parse(canon(backLow,backRw)),hAst=JSON.parse(canon(backHigh,backRw));
const lowPoly=plus(affine(lAst.l),scale(affine(lAst.r),-1)),highPoly=plus(affine(hAst.l),scale(affine(hAst.r),-1));
ok("anonymous reflected lower from Nat output",U.json(lowPoly)===U.json(plus(backEqPoly,{z:-1})));
ok("anonymous reflected upper from actual output<=9",U.json(highPoly)===U.json(plus(scale(backEqPoly,-1),{z:1,$:-9})));
env["__anonymous_scalar application_hBackLow"]=backLow;
env["__anonymous_scalar application__hBackHigh"]=backHigh;
env.scalarResult=call("scalar application",body,"    one_eleven_scalar","one_eleven_scalar",U.signature(S,"one_eleven_scalar"),["(q i)","(backCarry q L i)","(backCarry q L (i+1))","(carry q (i+1))","h","(output q i)","hBound","hBit","hNextBit","(by omega)","(by omega)","hGrowing","hColumn","hOutBound"],env);
const scalarFields=flatten(tree(env.scalarResult));
["hZero","hNine","hLowNext","hBack","hBackNext"].forEach((n,z)=>env[n]=scalarFields[z]);
ok("five scalar fields destructured exactly",body.includes("obtain ⟨hZero,hNine,hLowNext,hBack,hBackNext⟩ :=")&&scalarFields.length===5);
ok("current low uses matched equality transitivity",tc(env.hLow)===tc("carry q i=h")&&tc(env.hZero)===tc("h=0"));
const final=[env.hZero,env.hNine,"carry q i=0",env.hLowNext,env.hBack,env.hBackNext];
ok("complete final six-field tuple",body.includes("exact ⟨hZero,hNine,hLow.trans hZero,hLowNext,hBack,hBackNext⟩")&&U.json(final.map(tc))===U.json(flatten(tree(sig.returnType)).map(tc)));
const auditSig=U.signature(A,"","example");
ok("full9 audit exact type",auditSig.source_type===sig.source_type);
const auditResult=call("complete imported full9",A,"  exact "+M.module+".",M.module+"."+name,sig,expectedNames,envSig(sig));
ok("audit complete result",tc(auditResult)===tc(sig.returnType));
ok("qualified audit query",A.includes("#print axioms "+M.module+"."+name));
ok("complete call inventory9/49",calls.length===9&&calls.reduce((n,c)=>n+c.arity,0)===49);
findings.push(
 "The Foundation-only endpoint has exactly9 callers and6 correlated conclusions, with original room0<i and i<L only.",
 "The single matched h remains the SAME previous coefficient/lower/reflected parameter; h=0 is derived without an extra bound or caller assumption.",
 "The two physical helper bodies are literal copies of the held admitted one-ray source, but no ray is imported or applied.",
 "The actual growing equality cancels the matched10*h terms exactly; the Foundation lower-column equality keeps outputq_i and h correlated.",
 "All eight saved affine certificate combinations are independently verified from the source hypotheses, with nonnegative inequality coefficients and arbitrary equality coefficients.",
 "The Nat rounding step derives n=0 from10*n<=9; subsequent v9/h0/b1/bn1 facts are justified by their exact derived opposite bounds, not inserted as premises.",
 "Current admissibility supplies q_i<=18 and SAME reflection; all Foundation argument types and the reflected-output definition are bound to the exact accepted source.",
 "The following reflected bit bound uses the global back_bit helper, remaining valid at i+1=L without a stricter current room.",
 "Both anonymous omega arguments follow from the exact reflected equation, Nat output nonnegativity, and its actual<=9 bound.",
 "All9 applications/49 arguments, actual tuple projections, and the final hLow.trans hZero step preserve the complete physical carry frame.",
 "The imported audit applies all9 callers and has the complete source result; source1 and audit1 axiom-query counts are explicit.",
 "No following output, target-row reflected bit, S guard, actual occurrence, or global exclusion is asserted.",
 "The source and audit remain unchanged. This source review is not a Lean/native compilation or admission.",
 "Complete current checker/input bytes are saved and whole-read before two independent whole-report executions; author builders, solvers, old proofs and census are not executed."
);
return U.json({schema:"matched-one-eleven-independent-review-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks:checks.length,findings:findings.length,source:H.textPin(S),audit:H.textPin(A),arities:[9],source_queries:1,audit_queries:1,check_results:checks,findings_detail:findings,calls,argument_checks:49,projections,scalar_certificate:scalarCertificate,source_corrections:0,audit_corrections:0,history:I.history,activity:I.activity});
