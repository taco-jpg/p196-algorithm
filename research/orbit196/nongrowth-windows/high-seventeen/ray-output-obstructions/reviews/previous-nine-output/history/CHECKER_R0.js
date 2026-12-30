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
 if(flat(term)==="Nat.zero_lt_succi"){ok("positive successor binder",tc(env.i)===tc("Nat"));return "0<i+1";}
 if(flat(term)==="Nat.le_of_lthiS"){ok("S room weakened",tc(env.hiS)===tc("i<N+1"));return "i≤N+1";}
 if(flat(term)==="hs.2.2.1"){ok("admissible S coefficient bound projection",tc(env.hs)===tc("Admissible (N+1) s"));return "∀ j, j<N+1 → s j≤18";}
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


const R=I.raws,S=R.source,A=R.audit,M=JSON.parse(R.metadata);
for(const[k,v]of Object.entries(R))ok("whole input pin "+k,U.json(H.textPin(v))===U.json(I.pins[k]));
const names=["two_five_zero_back_nine_impossible","sixteen_fourteen_one_back_nine_impossible"],ns="P196.Direct196Nongrowth.PreviousNineOutputObstructions";
ok("complete public inventory",[...S.matchAll(/^theorem\s+(\w+)/gm)].map(x=>x[1]).join(",")===names.join(","));
ok("only selected imports",S.match(/^import .+$/gm).join("\n")==="import P196.Direct196Nongrowth.GrowingMatchedNextZeroNineRay\nimport P196.Direct196Nongrowth.GrowingPreviousNineOneBackInlet");
ok("no holes or unproved axioms",!/\b(?:sorry|admit|native_decide)\b|^\s*axiom\s/m.test(S+A));
ok("selected native pending status",M.status==="SOURCE_ONLY_UNCOMPILED"&&M.native===0);
ok("selected source metadata",U.json(H.textPin(S))===U.json(M.source));
ok("selected audit metadata",U.json(H.textPin(A))===U.json(M.audit));
ok("complete metadata arities",U.json(M.full_arities)===U.json([18,17]));
ok("complete two source queries",[...S.matchAll(/^#print axioms /gm)].length===2&&names.every(n=>S.includes("#print axioms "+ns+"."+n)));
ok("complete two audit queries",[...A.matchAll(/^#print axioms /gm)].length===2&&names.every(n=>A.includes("#print axioms "+ns+"."+n)));
for(const n of ["back_bit","nongrowing_balance"])ok("literal accepted helper "+n,bareDecl(S,n)===bareDecl(R.helper_parent,n));
const admission=JSON.parse(R.helper_admission);
ok("Root54 accepted helper source binding",H.textPin(admission.source).git_blob===H.textPin(R.helper_parent).git_blob&&admission.status==="ADMITTED_EXACT_CONDITIONAL_THREE_PUBLICS_FULL54");
ok("Root54 existing stages retained",admission.native_stages.length===3&&admission.native_stages.every(s=>s.exit_code===0&&s.status==="PASS"));
const zp=JSON.parse(R.zero_peer),op=JSON.parse(R.one_peer);
ok("existing zero13 peer exact binding",JSON.stringify(zp).includes(H.textPin(R.zero_source).git_blob)&&JSON.stringify(zp).includes('"checks":430'));
ok("existing stronger14 peer exact binding",op.source.git_blob===H.textPin(R.one_source).git_blob&&op.checks===258&&op.findings===16);
ok("exact source dependencies",M.dependencies.zero13.source.git_blob===H.textPin(R.zero_source).git_blob&&M.dependencies.one14.source.git_blob===H.textPin(R.one_source).git_blob);
ok("Foundation exact accepted source",H.textPin(R.foundation).git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2");
const ad=bareDecl(R.foundation,"Admissible").split("/--")[0].trim();
ok("physical coefficient bound is third conjunct",flat(ad)==="defAdmissible(L:Nat)(q:Nat→Nat):Prop:=0<L∧0<q0∧(∀i,i<L→qi≤18)∧(∀i,i<L→qi=q(L-1-i))∧(∀i,i<L→i=L-1-i→qi%2=0)");
const specs=[
 {m:"Nat → Nat",k:"Nat → Nat",u:"Nat → Nat",N:"Nat",i:"Nat",hm:"Admissible N m",hk:"Admissible (N+1) k",hNext:"i+1<N",hMGrow:"carry m N=1",hMK:"∀ r, r<N+1 → nextColumns m N r=k r",hMNine:"m i=9",hMBack:"backCarry m N i=0",hMLowNext:"carry m (i+1)=1",hKNG:"carry k (N+1)=0",hKU:"nextColumns k (N+1) i=u i",hKTwo:"k i=2",hUFive:"u i=5",hKLow:"carry k i=1"},
 {q:"Nat → Nat",s:"Nat → Nat",v:"Nat → Nat",N:"Nat",i:"Nat",hq:"Admissible N q",hs:"Admissible (N+1) s",hNext:"i+1<N",hQGrow:"carry q N=1",hQS:"∀ r, r<N → nextColumns q N r=s r",hQNine:"q i=9",hQBack:"backCarry q N i=1",hQLowNext:"carry q (i+1)=0",hSNG:"carry s (N+1)=0",hSV:"nextColumns s (N+1) i=v i",hSSixteen:"s i=16",hVFourteen:"v i=14"}
];
const sigs=names.map(n=>U.signature(S,n));
for(let z=0;z<2;z++){
 const sig=sigs[z],env=envSig(sig),spec=specs[z];
 ok(names[z]+" exact binder names",U.json(sig.names)===U.json(Object.keys(spec)));
 for(const[n,t]of Object.entries(spec))ok(names[z]+" binder "+n,tc(env[n])===tc(t));
 ok(names[z]+" exact False conclusion",tc(sig.returnType)===tc("False"));
 ok(names[z]+" metadata header",M.publics[z].header===sig.header&&M.publics[z].arity===sig.names.length);
}
function polyEqual(label,a,b){ok(label,JSON.stringify(clean(a))===JSON.stringify(clean(b)),{left:clean(a),right:clean(b)});}
function rounded(label,p,d){
 ok(label+" positive exact divisor",Number.isSafeInteger(d)&&d>0);
 const q={};for(const[k,v]of Object.entries(p)){
  ok(label+" safe integral coefficient "+k,Number.isSafeInteger(v));
  if(k==="$")q[k]=Math.floor(v/d);
  else{ok(label+" variable divisible "+k,v%d===0);q[k]=v/d;}
 }
 return clean(q);
}
const zsig=U.signature(S,"two_five_after_back_zero"),osig=U.signature(S,"sixteen_fourteen_ports_one");
ok("zero scalar exact contract",flat(zsig.source_type)==="(wc:Nat)(hc:c≤1)(heq:5+10*w=5+c):c=0");
ok("one scalar exact contract",flat(osig.source_type)==="(wac:Nat)(ha:a≤1)(hc:c≤1)(heq:14+10*w=32+a+c):a=1∧c=1");
const ze=form(ast("5+10*w=5+c")),zc=form(ast("c≤1")),zu=plus(zc,scale(ze,-1));
polyEqual("zero scalar upper combination",zu,{$:1,w:-10});
const zw=rounded("zero scalar Nat division",zu,10);polyEqual("zero scalar w at most0",zw,{w:-1});
const zn={w:1};polyEqual("zero scalar w natural lower",zn,form(ast("0≤w")));
polyEqual("zero scalar opposite bounds give w0",scale(zw,-1),zn);
polyEqual("zero scalar c0 from original equation and w0",plus(scale(ze,-1),scale(form(ast("w=0")),10)),form(ast("c=0")));
certificates.push({source:"two_five_after_back_zero",all_Nat:true,steps:["c≤1 and 10w=c give 10w≤1","integer division gives w≤0; Nat gives w=0","original equality gives c=0"],enumeration:false,solver_execution:false});
const oe=form(ast("14+10*w=32+a+c")),oa=form(ast("a≤1")),oc=form(ast("c≤1"));
const ou=plus(plus(oa,oc),scale(oe,-1)),ol=plus(plus({a:1},{c:1}),oe);
polyEqual("one scalar w upper combination",ou,{$:20,w:-10});polyEqual("one scalar w lower combination",ol,{$:-18,w:10});
const owu=rounded("one scalar upper Nat division",ou,10),owl=rounded("one scalar lower Nat division",ol,10);
polyEqual("one scalar w at most2",owu,{$:2,w:-1});polyEqual("one scalar w at least2",owl,{$:-2,w:1});
polyEqual("one scalar matching w2 bounds",scale(owu,-1),owl);
const residual=plus(oe,scale(form(ast("w=2")),-10));polyEqual("one scalar a+c=2 residual",residual,{$:2,a:-1,c:-1});
polyEqual("one scalar a at least1",plus(oc,scale(residual,-1)),form(ast("1≤a")));
polyEqual("one scalar c at least1",plus(oa,scale(residual,-1)),form(ast("1≤c")));
polyEqual("one scalar a bounds agree",scale(oa,-1),form(ast("1≤a")));
polyEqual("one scalar c bounds agree",scale(oc,-1),form(ast("1≤c")));
certificates.push({source:"sixteen_fourteen_ports_one",all_Nat:true,steps:["18≤10w≤20 from Nat a,c and upper bounds1","integer rounding gives w=2","original equality gives a+c=2; both upper bounds force a=c=1"],enumeration:false,solver_execution:false});
const ng=U.signature(S,"nongrowing_balance"),bb=U.signature(S,"back_bit");
const cbs=U.signature(R.foundation,"carry_bounded");
ok("Foundation carry bounded original returned quantifier",flat(cbs.source_type)==="(q:Nat→Nat)(L:Nat)(hq:∀i,i<L→qi≤18):∀i,i≤L→carryqi≤1");
const cb={...cbs,names:cbs.names.concat(["i","hi"]),groups:cbs.groups.concat(["(i : Nat)","(hi : i≤L)"]),returnType:"carry q i≤1"};
const auditPositions=[...A.matchAll(/^example\b/gm)].map(m=>m.index);ok("exact full imported examples",auditPositions.length===2);
for(let z=0;z<2;z++){
 const name=names[z],sig=sigs[z],body=U.decl(S,name),env=envSig(sig),letter=z===0?"k":"s",adm=z===0?"hk":"hs",hi=z===0?"hiK":"hiS",ngrow=z===0?"hKNG":"hSNG";
 for(const n of ["hiN",hi])env[n]=local(body,n);
 ok(name+" input room reused",tc(env.hNext)===tc("i+1<N")&&tc(env.hiN)===tc("i<N")&&body.includes("Nat.lt_trans (Nat.lt_succ_self i) hNext"));
 ok(name+" successor width room",tc(env[hi])===tc("i<N+1")&&body.includes("Nat.lt_trans hiN (Nat.lt_succ_self N)"));
 env.hEquation=call(name+" SAME current nongrowing equation",body,"have hEquation :=","nongrowing_balance",ng,[letter,"(N+1)","i",adm,hi,ngrow],env);
 if(z===0){
  env.hNextBit=call("zero next reflected bit",body,"have hNextBit :=","back_bit",bb,["k","(N+1)","(i+1)","hk"],env);
  simp("zero current output equation",body,"hFiveEquation",env.hEquation,[env.hKU,env.hKTwo,env.hUFive,env.hKLow],env);
  ok("zero exact rewrite syntax",body.includes("simpa only [hKU,hKTwo,hUFive,hKLow] using hEquation"));
  env.hKBackNext=call("zero scalar applied",body,"have hKBackNext :","two_five_after_back_zero",zsig,["(carry k (i+1)+backCarry k (N+1) i)","(backCarry k (N+1) (i+1))","hNextBit","hFiveEquation"],env);
  ok("zero missing target bit derived",tc(env.hKBackNext)===tc(local(body,"hKBackNext")));
  const parent=U.signature(R.zero_source,"growing_next_zero_nine_ray_impossible"),qualified="P196.Direct196Nongrowth.GrowingMatchedNextZeroNineRay.growing_next_zero_nine_ray_impossible";
  const got=call("complete existing shifted13",body,"  exact "+qualified,qualified,parent,["m","k","N","i","hm","hk","hNext","hMGrow","hMK","hMNine","hMLowNext","hMBack","hKBackNext"],env);
  ok("zero contradiction exact",tc(got)===tc("False"));
 }else{
  env.hCurrentLow=call("one Foundation current lower bit",body,"have hCurrentLow :","carry_bounded",cb,["s","(N+1)","hs.2.2.1","i","(Nat.le_of_lt hiS)"],env);
  ok("one current lower bound exact",tc(env.hCurrentLow)===tc(local(body,"hCurrentLow")));
  env.hNextBack=call("one next reflected bit",body,"have hNextBack :=","back_bit",bb,["s","(N+1)","(i+1)","hs"],env);
  simp("one current output equation",body,"hFourteenEquation",env.hEquation,[env.hSV,env.hSSixteen,env.hVFourteen],env);
  ok("one exact rewrite syntax",body.includes("simpa only [hSV,hSSixteen,hVFourteen] using hEquation"));
  env.hPorts=call("one scalar applied",body,"have hPorts :","sixteen_fourteen_ports_one",osig,["(carry s (i+1)+backCarry s (N+1) i)","(carry s i)","(backCarry s (N+1) (i+1))","hCurrentLow","hNextBack","hFourteenEquation"],env);
  ok("one both missing bits derived",tc(env.hPorts)===tc(local(body,"hPorts")));
  for(const[n,g]of [["hPrevious","hQNine"],["hBackPrevious","hQBack"]]){
   env[n]=local(body,n);ok("one predecessor index "+n,canon(env[n])===canon(env[g])&&body.includes("simpa only [Nat.add_sub_cancel] using "+g));
  }
  const parent=U.signature(R.one_source,"previous_nine_zero_low_one_back_impossible"),qualified="P196.Direct196Nongrowth.GrowingPreviousNineOneBackInlet.previous_nine_zero_low_one_back_impossible";
  const got=call("complete existing strong14",body,"  exact "+qualified,qualified,parent,["q","s","N","(i+1)","hq","hs","(Nat.zero_lt_succ i)","hNext","hQGrow","hQS","hPrevious","hBackPrevious","hQLowNext","hPorts.2"],env);
  ok("one contradiction exact",tc(got)===tc("False"));
 }
 const auditBody=A.slice(auditPositions[z],z+1<auditPositions.length?auditPositions[z+1]:A.length),as=U.signature(auditBody,"","example");
 ok(name+" complete imported statement",flat(as.source_type)===flat(sig.source_type));
 const applied=call(name+" full imported audit",auditBody,"  exact "+ns+"."+name,ns+"."+name,sig,sig.names,envSig(sig));
 ok(name+" imported False",tc(applied)===tc("False"));
}
ok("exact current call scope",calls.length===11&&calls.reduce((n,x)=>n+x.arity,0)===97);
findings.push(
"Both exact raw-output endpoints preserve the complete SAME growing map, both admissibilities, growth bits and original successor room.",
"The zero output endpoint retains18 arguments; current2→5 with lower1 forces the next target reflected bit0 and applies the unchanged shifted13 at the same index.",
"The one output endpoint retains17 arguments; current16→14 forces current target lower1 and next target reflected1 without assuming either as a new caller.",
"The one endpoint applies the unchanged stronger14 at i+1; Nat successor subtraction derives the exact previous-nine terms.",
"The zero map is boundary-inclusive r<N+1, while the one map has precisely the inherited r<N domain. They are not interchanged.",
"Only two new scalar arguments are checked universally over Nat using explicit affine combinations and integral rounding; no finite search or solver execution is used.",
"The copied nongrowing balance and reflected-bit helper are literal from the exact Root54 source now admitted by native compilation, replay and imported audit.",
"Admissible's third conjunct and the full Foundation carry_bounded quantifier supply the current S lower-bit bound.",
"All11 source/audit applications and97 typed arguments are checked, including both complete imported audits.",
"Existing zero13/strong14 peer records are bound and reused without reexecuting their source builders, scalar searches, peer suites, ray inductions or accepted proofs.",
"No future guard, width change, actual24 wrapper, original196 occurrence or global conclusion is introduced.",
"This is an independent source-only review. The selected source requires native compilation and its exact prerequisite modules before theorem admission."
);
return U.json({schema:"p196-root370-previous-nine-output-independent-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks:checks.length,findings:findings.length,source:H.textPin(S),audit:H.textPin(A),full_arities:[18,17],calls:calls.length,typed_arguments:97,projections:projections.length,rewrites:simpReads.length,universal_scalar_certificates:certificates,check_results:checks,findings_detail:findings,calls_detail:calls,projection_details:projections,simp_reads:simpReads,native:0,old_proof_reexecutions:0,solver_executions:0,source_corrections:0,audit_corrections:0});
