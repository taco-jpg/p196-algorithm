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
      if(!stack.length && s.slice(i,i+5)===":= by") { end=i; break; }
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
const checks=[],findings=[],calls=[],projections=[],typed=[],room=[];
function ok(label,pass,detail=null){if(!pass)throw Error(label+" :: "+JSON.stringify(detail));checks.push({label,pass:true,...(detail===null?{}:{detail})});}
function flat(s){return s.replace(/\s+/g,"");}
const R=I.raws,S=R.core_source,C=R.consumer_source,M=JSON.parse(R.metadata);
for(const[k,v]of Object.entries(R))ok("whole pin "+k,U.json(H.textPin(v))===U.json(I.pins[k]));
const cs=U.signature(S,M.core.endpoint),ds=U.signature(C,M.consumer.endpoint);
ok("selected full13",cs.names.length===13);
ok("consumer full30",ds.names.length===30);
ok("literal consumer public type",ds.source_type===U.signature(R.consumer_source_r0,M.consumer.endpoint).source_type);
ok("literal consumer audit",R.consumer_audit===R.consumer_audit_r0);
for(const[tag,src,expected]of[["core",S,I.expected.core_imports],["consumer",C,I.expected.consumer_imports]]){
 ok(tag+" imports",U.json([...src.matchAll(/^import\s+([^\s]+)/gm)].map(x=>x[1]))===U.json(expected));
 ok(tag+" one source query",[...src.matchAll(/^#print axioms /gm)].length===1);
 ok(tag+" no admitted claim",src.includes("SOURCE_ONLY_UNCOMPILED"));
 ok(tag+" no sorry/admit/axiom/native_decide",!/\b(?:sorry|admit|native_decide)\b|^\s*axiom\s/m.test(src));
}
for(const n of ["back_bounds","growth_identity"])ok("literal accepted helper "+n,U.decl(S,n)===U.decl(R.zero_ray,n));
ok("only those two prior helpers",[...S.matchAll(/^private theorem\s+(\w+)/gm)].map(x=>x[1]).join(",")==="back_bounds,growth_identity,shifted_zero_nine_scalar");
const authority=JSON.parse(R.zero_admission),accepted=authority.accepted_modules["P196.Direct196Nongrowth.GrowingMatchedNineZeroRay"];
ok("scoped ray source admitted",accepted.source.computed_git_blob===H.textPin(R.zero_ray).git_blob);
ok("scoped ray audit admitted",accepted.audit.computed_git_blob===H.textPin(R.zero_audit).git_blob);
ok("scoped ray object exact",accepted.object.computed_git_blob===I.dependency_scope.accepted_ray_object);
ok("ray complete full14",accepted.full_explicit_arguments===14&&U.signature(R.zero_ray,"growing_matched_nine_zero_ray_impossible").names.length===14);
ok("ray original3 stages",accepted.completed_stages.join(",")==="04-compile,05-replay,06-audit");
ok("no broader admission",authority.full_scope_exclusions.full_component_admission===false);
const fa=JSON.parse(R.foundation_api);
ok("Foundation identity",fa.source.git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2");
ok("exact reflected definition",flat(fa.backCarry_definition)==="defbackCarry(q:Nat→Nat)(Li:Nat):Nat:=carryq(L-i)");
const scalar=U.signature(S,"shifted_zero_nine_scalar");
ok("new scalar four Nat",scalar.names.slice(0,4).join(",")==="m,k,o,n"&&scalar.names.length===8);
const sg=gs(scalar),premises=sg.slice(1).map(x=>x.type);
ok("exact scalar premises",U.json(premises.map(flat))===U.json(["m≤9","k≤9","k=o+9","o+10*n=m+1"]));
const f=Object.fromEntries(sg.slice(1).map(g=>[g.names[0],form(ast(g.type))]));
const certs=[
 {label:"m<=9",computed:f.hm,expected:{"$":9,m:-1}},
 {label:"k<=9",computed:f.hk,expected:{"$":9,k:-1}},
 {label:"o<=0 from output and K bound",computed:plus(f.hk,f.hOut),expected:{o:-1}},
 {label:"10*n<=10 from column and M bound",computed:plus(plus(f.hm,scale(f.hColumn,-1)),{o:1}),expected:{"$":10,n:-10}}
];
for(const c of certs)ok("all-Nat complete bound "+c.label,U.json(clean(c.computed))===U.json(clean(c.expected)),c);
let tested=0;const sat=[];
for(let m=0;m<=9;m++)for(let k=0;k<=9;k++)for(let o=0;o<=0;o++)for(let n=0;n<=1;n++){
 tested++;const v={m,k,o,n};
 if(premises.every(p=>value(ast(p),v))){ok("new scalar satisfying row "+sat.length,value(ast(scalar.returnType),v),v);sat.push(v);}
}
ok("complete scalar counts",tested===200&&sat.length===1);
ok("exact forced scalar row",U.json(sat)===U.json([{m:9,k:9,o:0,n:1}]));
function instantiate(type,sub){return type.replace(/\b[A-Za-z_][A-Za-z0-9_]*\b/g,t=>Object.hasOwn(sub,t)?"("+sub[t]+")":t);}
function typeCanon(type){
 const t=strip(type),q=/^∀\s+([A-Za-z_][A-Za-z0-9_]*),\s*([\s\S]*)$/.exec(t);
 return q?"forall:"+q[1]+":"+canon(q[2]):canon(t);
}
function envSig(sig){const e={};for(const g of gs(sig))for(const n of g.names)e[n]=g.type;return e;}
const natFunctions={carry:"(Nat → Nat) → Nat → Nat",output:"(Nat → Nat) → Nat → Nat",backCarry:"(Nat → Nat) → Nat → Nat → Nat",nextColumns:"(Nat → Nat) → Nat → Nat → Nat"};
function project(term,env){
 const a=term.split("."),base=a.shift();
 if(!Object.hasOwn(env,base))throw Error("unknown projection "+term);
 let t=tree(env[base]);
 for(const x of a){if(t.op!=="and"||!["1","2"].includes(x))throw Error("invalid projection "+term);t=x==="1"?t.l:t.r;}
 const result=t.raw;projections.push({term,type:result});return result;
}
function inferAst(a,env){
 if(a.n!==undefined)return"Nat";
 if(a.v!==undefined){if(Object.hasOwn(env,a.v))return env[a.v];if(Object.hasOwn(natFunctions,a.v))return natFunctions[a.v];if(/^[A-Za-z_]\w*(?:\.[12])+$/.test(a.v))return project(a.v,env);throw Error("unknown term "+a.v);}
 if(["+","-","*"].includes(a.op)){if(typeCanon(inferAst(a.l,env))!==typeCanon("Nat")||typeCanon(inferAst(a.r,env))!==typeCanon("Nat"))throw Error("non-Nat arithmetic");return"Nat";}
 if(a.op==="app"){const ft=tree(inferAst(a.l,env));if(ft.op!=="implies")throw Error("not function");if(typeCanon(inferAst(a.r,env))!==typeCanon(ft.l.raw))throw Error("function argument type");return ft.r.raw;}
 throw Error("unsupported term op "+a.op);
}
function roomProof(goal){
 const c=canon(goal),choices=["i<N","i<N+1","i+1<N+1","0<i+1"];
 const hit=choices.find(x=>canon(x)===c);if(!hit)throw Error("unapproved room "+goal);
 room.push({goal,from:"i+1<N and Nat nonnegativity",normal_form:hit});return true;
}
function infer(term,env,expected){
 term=strip(term.replace(/(?<!\))\)+$/,""));
 if(term==="by omega"){roomProof(expected);return expected;}
 if(term==="⟨hi0,by omega⟩"){ok("room pair uses original hi0",typeCanon(env.hi0)===typeCanon("0<i"));roomProof("i<N");return"0<i ∧ i<N";}
 if(flat(term)==="hMKi(byomega)"){roomProof("i<N+1");ok("whole SAME map inlet",typeCanon(env.hMK)===typeCanon("∀ r, r<N+1 → nextColumns m N r=k r"));return"nextColumns m N i=k i";}
 return inferAst(ast(term),env);
}
function call(label,src,marker,callee,sig,args,env){
 const at=src.indexOf(marker);ok(label+" marker",at>=0&&src.indexOf(marker,at+marker.length)<0);
 const pos=src.indexOf(callee,at)+callee.length;
 const got=terms(src.slice(pos),sig.names.length).map(t=>{if(!"([{⟨".includes(t[0]))t=t.replace(/\)+$/,"");return t;});
 ok(label+" exact complete call",U.json(got.map(flat))===U.json(args.map(flat)),{arity:sig.names.length,args:got});
 const sub={},fields=gs(sig).flatMap(g=>g.names.map(n=>({name:n,type:g.type})));
 for(let z=0;z<fields.length;z++){
  const f=fields[z],want=instantiate(f.type,sub),actual=infer(got[z],env,want);
  ok(label+" arg "+f.name,typeCanon(actual)===typeCanon(want),{term:got[z],expected:want,actual});
  sub[f.name]=strip(got[z]);
 }
 const result=instantiate(sig.returnType,sub);calls.push({label,callee,arity:sig.names.length,args:got,result});return result;
}
function localType(src,name){
 const marker="have "+name+" :",at=src.indexOf(marker);
 if(at<0)throw Error("missing typed have "+name);
 const type=src.slice(at+marker.length,src.indexOf(":=",at)).trim();
 typed.push({name,type});return type;
}
const ec=envSig(cs),bSig=U.signature(R.zero_ray,"back_bounds"),gSig=U.signature(R.zero_ray,"growth_identity");
ec.mb=call("current M reflected bounds",S,"have mb :=","back_bounds",bSig,["m","N","i","hm","(by omega)"],ec);
for(const n of ["hMBackNext","hPred","hOut","hMNextBound","hKNextBound","hColumn"])ec[n]=localType(S,n);
ok("derived current-next reflected zero",typeCanon(ec.hMBackNext)===typeCanon("backCarry m N (i+1)=0"));
ok("successor subtraction exact",typeCanon(ec.hPred)===typeCanon("(i+1)-1=i"));
ec.gm=call("next growing identity",S,"have gm :=","growth_identity",gSig,["m","N","(i+1)","hm","hGrow","(by omega)","hNext"],ec);
ok("explicit index rewrite",S.includes("rw [hPred] at gm"));
ok("literal definitional reflected change",S.includes("change nextColumns m N (i+1)+10*backCarry m N i =\n      output m (i+1)+m i+backCarry m N (i+1) at gm"));
ok("actual next map rewrite",S.includes("rw [hMK (i+1) (by omega)] at gm"));
const changed="k (i+1)+10*backCarry m N i=output m (i+1)+m i+backCarry m N (i+1)";
ok("output equation after actual substitutions",canon(changed,["m i=9","backCarry m N i=0","backCarry m N (i+1)=0"])===canon(ec.hOut));
ec.mbNext=call("next M reflected bounds",S,"have mbNext :=","back_bounds",bSig,["m","N","(i+1)","hm","hNext"],ec);
ec.kbNext=call("next K reflected bounds",S,"have kbNext :=","back_bounds",bSig,["k","(N+1)","(i+1)","hk","(by omega)"],ec);
ok("next M bound type",typeCanon(ec.hMNextBound)===typeCanon("m (i+1)≤9"));
ok("next K bound type",typeCanon(ec.hKNextBound)===typeCanon("k (i+1)≤9"));
ec.cm=call("actual next M column",S,"have cm :=","column_equation",U.signature(fa.declaration,"column_equation"),["m","(i+1)"],ec);
ok("next column equality rewrite",canon(ec.cm,["carry m (i+1)=1"])===canon(ec.hColumn));
const scalarResult=call("shifted scalar",S,"    shifted_zero_nine_scalar","shifted_zero_nine_scalar",scalar,["(m (i+1))","(k (i+1))","(output m (i+1))","(carry m ((i+1)+1))","hMNextBound","hKNextBound","hOut","hColumn"],ec);
const st=tree(scalarResult);ok("scalar result pair",st.op==="and");ec.hMNineNext=st.l.raw;ec.hKNineNext=st.r.raw;
const ray=U.signature(R.zero_ray,"growing_matched_nine_zero_ray_impossible");
const rr=call("accepted zero ray",S,"  exact GrowingMatchedNineZeroRay.","GrowingMatchedNineZeroRay.growing_matched_nine_zero_ray_impossible",ray,["m","k","N","(i+1)","hm","hk","hNext","hGrow","hMK","hMNineNext","hKNineNext","hMLowNext","hMBackNext","hKBackNext"],ec);
ok("core contradiction result",typeCanon(rr)===typeCanon("False"));
const ep=envSig(ds),oldSig=U.signature(R.parent240,"four_nongrowing_one_back_nine"),invSig=U.signature(R.parent240,"growing_matched_three_output_two_inverse");
ep.hOld=call("retained full23",C,"    SevenFourForwardContinuation.four_nongrowing_one_back_nine","SevenFourForwardContinuation.four_nongrowing_one_back_nine",oldSig,["k","j","c","b","f","(N+1)","i","hk","hj","hc","hb","(by omega)","hKNG","hJNG","hCNG","hBNG","hKJ","hJC","hCB","hBF","hLow","hBack","hK"],ep);
const dt=tree(ds.returnType);ok("consumer retains entire old result",dt.op==="and"&&typeCanon(dt.l.raw)===typeCanon(ep.hOld));
const fields=flatten(tree(ep.hOld));ok("full23 ten retained fields",fields.length===10);
const cases=tree(fields[9]);ok("two original correlated arms",cases.op==="or");ep.hTwo=cases.l.raw;ep.hFour=cases.r.raw;
ok("consumer stronger result exact second original arm",typeCanon(dt.r.raw)===typeCanon(ep.hFour));
ok("literal whole-parent constructor",C.includes("refine ⟨hOld, ?_⟩"));
ok("all ten retained projections",C.includes("���hC,hB,hF,hKNext,hCNext,hBNext,hJBackNext,hCBackNext,hBBackNext,hCases⟩"));
ep.hInv=call("unchanged full11 inverse",C,"      SevenFourForwardContinuation.growing_matched_three_output_two_inverse","SevenFourForwardContinuation.growing_matched_three_output_two_inverse",invSig,["m","k","N","i","h","hm","⟨hi0,by omega⟩","hMGrow","(hMK i (by omega))","hMatched","hTwo.1"],ep);
const r2=call("new full13 on SAME ports",C,"      (GrowingMatchedNextZeroNineRay.","GrowingMatchedNextZeroNineRay.growing_next_zero_nine_ray_impossible",cs,["m","k","N","i","hm","hk","hNext","hMGrow","hMK","hInv.2.1","hInv.2.2.1","hInv.2.2.2.1","hTwo.2.2.2"],ep);
ok("K2 branch exact False elimination",typeCanon(r2)===typeCanon("False")&&C.includes("exact False.elim"));
ok("K4 arm preserved literal",C.includes("· exact hFour"));
for(const[tag,a,src,sig,module]of[["core",R.core_audit,S,cs,M.core.module],["consumer",R.consumer_audit,C,ds,M.consumer.module]]){
 const eSig=U.signature(a.replace(/\bexample\b/,"theorem audited"),"audited");
 ok(tag+" complete audit header",eSig.source_type===sig.source_type);
 ok(tag+" exactly one audit query",[...a.matchAll(/^#print axioms /gm)].length===1);
 const ar=call(tag+" fully applied audit",a,"  exact "+module+".",module+"."+sig.header.match(/^theorem\s+(\w+)/)[1],sig,sig.names,envSig(sig));
 ok(tag+" audit exact return",typeCanon(ar)===typeCanon(sig.returnType));
}
const necessaryArithmetic=[
 {name:"current M reflected zero",premise:"9+b≤9",bound:{b:[0,0]},conclusion:"b=0"},
 {name:"reflected-zero upper",premise:"x+b≤9",bound:{x:[0,9],b:[0,9]},conclusion:"x≤9"}
];
for(const row of necessaryArithmetic){
 let count=0;const vars=Object.keys(row.bound);
 function walk(j,v){if(j===vars.length){if(value(ast(row.premise),v)){ok("local implication "+row.name+" "+count,value(ast(row.conclusion),v),v);count++;}return;}const n=vars[j];for(let z=row.bound[n][0];z<=row.bound[n][1];z++)walk(j+1,{...v,[n]:z});}
 walk(0,{});row.satisfying_rows=count;
}
findings.push(
 "The minimal core has full13, and the separate composition has full30; the original core19 draft remains immutable history.",
 "The admitted full14 is reused once at i+1. No finite induction, outer-column contradiction or accepted proof is reauthored.",
 "Whole SAME M-to-K equality including the outer column remains explicit; a current-only map is not substituted.",
 "Strict i+1<N is retained. No new actual196 or palindrome premise appears.",
 "Two admitted physical helpers are literal copies; the only new private scalar has four Nat variables.",
 "Source-derived affine bounds justify the complete200 scalar domain and its unique nine/nine/output-zero/next-low-one row.",
 "M-current-nine and reflected-zero internally force the next M reflected carry zero.",
 "The next reflected-zero upper bounds and actual growing equation force the five exact accepted-ray inlets.",
 "The full30 result retains all ten fields of the original full23 corridor before adding the surviving K4/J9 arm.",
 "The original inverse11 supplies M-current-nine, next M low one and current M reflected-zero without a new low-current premise.",
 "The K2/J4 branch already supplies next K reflected-zero; no duplicate K-to-J arithmetic is used.",
 "Both original matched previous phases remain unassigned in the surviving arm.",
 "All complete audit arguments and both axiom queries are retained.",
 "The native admission is scoped to the exact accepted zero-ray source/object; no new-source native claim is made.",
 "Parent240 independent933+20 is bound without replaying its scalar suite or builder.",
 "No following K-to-J map, future guard, numeric-width census or chosen-tail realization is assumed."
);
return U.json({schema:"support242-source-author-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks:checks.length,findings:findings.length,source:{core:H.textPin(S),consumer:H.textPin(C)},audit:{core:H.textPin(R.core_audit),consumer:H.textPin(R.consumer_audit)},check_results:checks,findings_detail:findings,scalar:{source_type:scalar.source_type,certificates:certs,complete_valuations:tested,satisfying_rows:sat},calls,projections,typed,room,local_arithmetic:necessaryArithmetic,arities:[13,30],dependency_scope:I.dependency_scope,history:I.history,activity:I.activity});
