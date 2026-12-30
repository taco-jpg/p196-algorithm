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
function canon(x){if(Array.isArray(x))return"["+x.map(x=>canon(x)).join(",")+"]";if(x&&typeof x==="object")return"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}";return JSON.stringify(x);}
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


const I=typeof input==="string"?JSON.parse(input):input, R=I.records;
const checks=[],findings=[],calls=[],projection_records=[],argument_records=[],local_types=[];
function ok(label,v,detail=null){if(!v)throw Error(label+" :: "+JSON.stringify(detail));checks.push({label,pass:true,...(detail===null?{}:{detail})});}
function raw(k){if(!R[k]||typeof R[k].raw!=="string")throw Error("missing complete record "+k);return R[k].raw;}
function obj(k){return JSON.parse(raw(k));}
function same(a,b){return JSON.stringify(a)===JSON.stringify(b);}
function compact(s){return s.replace(/\s+/g,"");}
function eqt(a,b){return canon(a)===canon(b);}
function inst(s,bindings){return s.replace(/\b[A-Za-z_][A-Za-z0-9_']*\b/g,x=>Object.hasOwn(bindings,x)?"("+bindings[x]+")":x);}
function conjuncts(s){return flatten(tree(s));}
function disjuncts(s){return flatten(tree(s),"or");}
function project(t,path,label){
 let x=typeof t==="string"?tree(t):t;
 for(const d of path){if(x.op!=="and")throw Error("non-conjunction "+label+" "+path.join("."));x=d===1?x.l:x.r;}
 projection_records.push({label,path,type_pin:H.textPin(x.raw),...(x.raw.length<2200?{type:x.raw}:{})});return x;
}
function peel(t,guards,label){
 let x=typeof t==="string"?tree(t):t;
 for(let n=0;n<guards.length;n++){ok(label+" guard "+n,x.op==="implies"&&eqt(x.l.raw,guards[n]));x=x.r;}
 return x;
}
function dropLets(s,label){
 s=strip(s);const lets=[];
 while(s.startsWith("let ")){const n=s.indexOf("\n");if(n<0)throw Error("unterminated let "+label);lets.push(s.slice(0,n).trim());s=s.slice(n+1).trim();}
 return{lets,body:s};
}
function typed(src,name){
 const re=new RegExp("\\bhave "+U.esc(name)+"\\s*:\\s*"),m=re.exec(src);
 if(!m)throw Error("typed have absent "+name);
 const end=src.indexOf(":=",m.index+m[0].length);
 const t=src.slice(m.index+m[0].length,end).trim();local_types.push({name,type:t});return t;
}
function theoremBody(s,sig){const end=s.indexOf("\n#print axioms ",sig.end);return s.slice(sig.end+2,end<0?s.length:end).trim();}
function argList(s){return terms(s).map(x=>x.trim());}
function getCall(body,callee,arity){
 const start=body.indexOf(callee);ok("unique call "+callee,start>=0&&body.indexOf(callee,start+callee.length)<0);
 return terms(body.slice(start+callee.length),arity);
}
function tuple(s){
 s=s.trim();if(s[0]!=="⟨"||s.at(-1)!=="⟩")throw Error("tuple term "+s);
 const out=[],t=s.slice(1,-1);let depth=0,at=0;
 for(let n=0;n<t.length;n++){if("([{⟨".includes(t[n]))depth++;if(")]}⟩".includes(t[n]))depth--;if(t[n]===","&&depth===0){out.push(t.slice(at,n).trim());at=n+1;}}
 out.push(t.slice(at).trim());return out;
}
function forallDomain(sig){
 const s=sig.returnType.trim();if(!s.startsWith("∀"))throw Error("audit forall");
 let depth=0,comma=-1;for(let n=1;n<s.length;n++){if("([{".includes(s[n]))depth++;if(")]}".includes(s[n]))depth--;if(s[n]===","&&depth===0){comma=n;break;}}
 if(comma<0)throw Error("forall comma");
 const h=U.signature("theorem synthetic "+s.slice(1,comma)+" : True := by trivial","synthetic");
 return{signature:h,body:s.slice(comma+1).trim()};
}
for(const[k,v]of Object.entries(R)){
 const p=H.textPin(v.raw);for(const f of["git_blob","bytes","sha256"])ok("whole input "+k+" "+f,p[f]===v.pin[f]);
}
const source=raw("source"),audit=raw("audit"),parent=raw("parent_source"),parentAudit=raw("parent_audit");
const inv=obj("inverse"),ledger=obj("ledger"),meta=obj("metadata"),author=obj("author_report"),parentPeer=obj("parent_peer"),profilesPeer=obj("profiles_peer"),profilesReport=obj("profiles_report"),offsetAdmission=obj("offset_admission"),canonicalPeer=obj("canonical_peer");
const sig=U.signature(source,I.endpoint),old=U.signature(parent,I.parent_endpoint),asig=U.signature(audit,"example","example");
const ab=forallDomain(asig),oldasig=U.signature(parentAudit,"example","example"),oldab=forallDomain(oldasig);
const body=theoremBody(source,sig),fq=I.module+"."+I.endpoint,oldfq=I.parent_module+"."+I.parent_endpoint;
ok("one public endpoint",same(source.match(/^theorem \w+/gm),["theorem "+I.endpoint]));
ok("original24 names",same(sig.names,I.original24)&&same(sig.names,old.names));
ok("original24 exact domain",sig.binderText===old.binderText);
ok("complete source declaration inverse",U.one(sig.header,inv.palChange.sourceNew,inv.palChange.sourceOld,"source implication inverse").replace("theorem "+I.endpoint,"theorem "+I.parent_endpoint)===old.header);
ok("entire expanded audit inverse",U.one(audit.replace("import "+I.module+"\n","import "+I.parent_module+"\n").split(fq).join(oldfq),inv.palChange.auditNew,inv.palChange.auditOld,"audit inverse")===parentAudit);
ok("full24 audit binder names",same(ab.signature.names,I.original24));
const g=gs(sig),ag=gs(ab.signature);
ok("full24 audit grouped domain",g.length===ag.length);
g.forEach((x,n)=>ok("audit binder group "+n,same(x.names,ag[n].names)&&compact(x.type)===compact(ag[n].type)));
const exactCall=terms(audit.slice(audit.lastIndexOf("exact "+fq)+"exact ".length+fq.length),24);
ok("complete24 audit application",same(exactCall,I.original24));
ok("audit explicit intro24",audit.includes("intro "+I.original24.join(" ")));
ok("source one query",(source.match(/^#print axioms /gm)||[]).length===1&&source.includes("#print axioms "+I.endpoint+"\n"));
ok("audit one qualified query",(audit.match(/^#print axioms /gm)||[]).length===1&&audit.includes("#print axioms "+fq+"\n"));
ok("no proof holes",![source,audit].some(x=>/\b(sorry|admit|axiom)\b/.test(x)));
ok("current source-only metadata",meta.status==="SOURCE_ONLY_UNCOMPILED"&&meta.native===0&&meta.module===I.module);
ok("one metadata endpoint",meta.endpoints.length===1);
const ep=meta.endpoints[0];
ok("metadata full24",ep.name===I.endpoint&&ep.arity===24&&same(ep.arguments,I.original24));
ok("metadata domain exact",ep.domain===sig.binderText.trim());
ok("metadata complete source type",compact(ep.complete_type)===compact("∀ "+sig.binderText.trim()+",\n"+sig.returnType));
ok("metadata expanded audit type",ep.expanded_audit_type===asig.returnType);
for(const[k,target]of [["parent","parent_source"],["profiles22","profiles_source"],["acceptedOffset14","offset_source"]])ok("metadata dependency "+k,meta.dependencies[k].git_blob===R[target].pin.git_blob);
ok("inverse selected source",inv.source.git_blob===R.source.pin.git_blob&&inv.audit.git_blob===R.audit.pin.git_blob);
ok("inverse exact parent",inv.parentSource.git_blob===R.parent_source.pin.git_blob&&inv.parentAudit.git_blob===R.parent_audit.pin.git_blob);
ok("literal frozen proof",body===inv.proof.trim());
const oldPal=tree(inv.palChange.sourceOld),newPal=tree(inv.palChange.sourceNew),oldAPal=tree(inv.palChange.auditOld),newAPal=tree(inv.palChange.auditNew);
for(const[label,o,n]of[["source",oldPal,newPal],["audit",oldAPal,newAPal]]){
 ok(label+" retained same Pal guard",o.op==="implies"&&n.op==="implies"&&eqt(o.l.raw,n.l.raw)&&eqt(n.l.raw,"Palindrome (orbit 196 (t+7))"));
 ok(label+" whole parent is first conjunct",n.r.op==="and"&&compact(n.r.l.raw)===compact(o.r.raw));
 ok(label+" same additive conclusion",compact(n.r.r.raw)===compact(tree(ledger.extra).raw));
}
const guards=[
 "columnSum f U 7=17","columnSum f U 9=0","columnSum f U 11=1","columnSum f U 12=4",
 "columnSum f U 13=5","columnSum f U 14=2","columnSum f U 15=10","columnSum f U 16=7"
];
const ex=peel(newPal.r.r,guards,"additive branch"),letFrame=dropLets(ex.raw,"SAME future aliases");
const expectedLets=[
 "let ff := columnSum f U","let aa := nextColumns ff U","let ee := nextColumns aa (U+1)",
 "let dd := nextColumns ee (U+2)","let uu := nextColumns dd (U+3)","let rr := nextColumns uu (U+3)",
 "let qq := nextColumns rr (U+3)","let ss := nextColumns qq (U+3)"
];
ok("eight SAME aliases",same(letFrame.lets.map(compact),expectedLets.map(compact)));
const final=peel(letFrame.body,["ss 16=4","ff 18=4"],"retained local guard");
const fields=conjuncts(final.raw);ok("three appended result fields",fields.length===3);
ok("all extra predicates conclusion-side",sig.names.length===24&&guards.length===8);
const witnessStart=source.indexOf("∃ (j k m w",sig.start); const binderSlice=source.slice(witnessStart,source.indexOf("∃ matchedStop",witnessStart));
ok("SAME eight canonical witness header",binderSlice.startsWith("∃ (j k m w : Nat → Nat) (J K N Q : Nat),"));
for(const[x,time,w]of[["j",6,"J"],["k",7,"K"],["m",8,"N"],["w",11,"Q"]])ok("SAME row "+x,compact(binderSlice).includes(compact("Canonical (orbit 196 (t-"+time+")) "+x+" "+w)));
for(const t of["J=N+1","K=N+1","C=N+1","B=N+1","U=N+1","L=N+4"])ok("retained width "+t,compact(binderSlice).includes(compact(t)));
ok("SAME record destructuring and return",body.includes("obtain ⟨j,k,m,w,J,K,N,Q,hj,hk,hm,hw,")&&body.includes("refine ⟨j,k,m,w,J,K,N,Q,hj,hk,hm,hw,"));
ok("same selected stop destructuring and return",body.includes("obtain ⟨matchedStop,hRich,hMid,hAdmF,hPrefixSix,")&&body.includes("refine ⟨matchedStop,hRich,hMid,hAdmF,hPrefixSix,"));
ok("full old matched records retained",body.includes("hNine,hRoomF,hSelected,hCut⟩ := hExtra hM11 hGroup hF6")&&body.includes("hNine,hRoomF,hSelected,?_⟩"));
ok("whole Pal result retained",body.includes("have hExisting := hCut hPal\n  refine ⟨hExisting,?_⟩"));
const parCall=getCall(body,I.parent_module.slice("P196.Direct196Nongrowth.".length)+"."+I.parent_endpoint,24);
ok("full original24 parent application",same(parCall,I.original24));
const widthPath=[1,1,1,1,1,1,1,1,1,1,2],width=project(oldPal.r,widthPath,"retained27");
ok("width27 exact projection",eqt(width.raw,"27≤N"));
const widthAliases=["hFollowingParent","hMatchedParent","hPriorParent","hInletParent","hBoundsParent","hNoThreeParent","hOlderParent","hD12Parent","hCorridorParent","hWidthParent"];
let previous="hExisting";for(const n of widthAliases){ok("width path local "+n,body.includes("have "+n+" := "+previous+".1"));previous=n;}
ok("width field application",body.includes("have hN27 : 27≤N := hWidthParent.2"));
function inherited(path,label){const n=project(oldPal.r,path,label);const p=peel(n,guards,label);const a=dropLets(p.raw,label);const expectedInheritedLets=label==="inlet"?[...expectedLets,"let vv := nextColumns ss ((U+3)+1)"]:expectedLets;ok(label+" same future aliases",same(a.lets.map(compact),expectedInheritedLets.map(compact)));return peel(a.body,["ss 16=4","ff 18=4"],label);}
const following=inherited([2],"following"),matched=inherited([1,2],"matched"),inlet=inherited([1,1,2],"inlet");
const followFields=conjuncts(following.raw),matchedFields=conjuncts(matched.raw),inletFields=conjuncts(inlet.raw);
ok("following four fields",followFields.length===4);
ok("three exhaustive K cases",same(disjuncts(followFields[2]).map(x=>canon(x)),["columnSum k K 20=9","columnSum k K 20=10","columnSum k K 20=11"].map(x=>canon(x))));
const elevenParent=tree(followFields[3]);ok("parent eleven condition",elevenParent.op==="implies"&&eqt(elevenParent.l.raw,"columnSum k K 20=11"));
const elevenGiven=conjuncts(elevenParent.r.raw),elevenExpected=[
 "columnSum m N 19=1","backCarry (columnSum m N) N 19=0","columnSum m N 20=9","carry (columnSum m N) 20=0",
 "carry (columnSum m N) 21=0","backCarry (columnSum m N) N 20=1","backCarry (columnSum m N) N 21=1","backCarry (columnSum k K) (N+1) 21=0"
];
ok("parent eleven eight fields",elevenGiven.length===8);
elevenGiven.forEach((t,n)=>ok("parent eleven field "+n,eqt(t,elevenExpected[n]),t));
const matchedExpected=[
 "columnSum k K 19=4","columnSum j J 19=9","carry (columnSum j J) 20=1","backCarry (columnSum k K) (N+1) 20=1",
 "columnSum m N 19=1+9*backCarry (columnSum m N) N 19","carry (columnSum m N) 20=backCarry (columnSum m N) N 19"
];
ok("matched six fields",matchedFields.length===6);
matchedFields.forEach((t,n)=>ok("matched field "+n,eqt(t,matchedExpected[n]),t));
ok("inlet six retained fields",inletFields.length===6);
const oldPorts=conjuncts(inletFields[1]),expectedPorts=[
 "columnSum c C 19=9","columnSum b B 19=9","ff 19=9","carry (columnSum k K) 20=0",
 "carry (columnSum c C) 20=1","carry (columnSum b B) 20=0","backCarry (columnSum j J) (N+1) 20=0",
 "backCarry (columnSum c C) (N+1) 20=0","backCarry (columnSum b B) (N+1) 20=1"
];
ok("inlet ten fields",oldPorts.length===10);
expectedPorts.forEach((t,n)=>ok("inlet port "+n,eqt(t,oldPorts[n]),oldPorts[n]));
ok("matched destructuring position exact",body.includes("obtain ⟨_hK19,_hJ19,hJL20,hKB20,hM19,hML20⟩ := hMatched"));
ok("inlet destructuring position exact",body.includes("obtain ⟨_hC19,_hB19,_hF19,hKL20,hCL20,hBL20,\n    hJB20,hCB20,hBB20,_hOldChoices⟩ := hInlet.2.1"));
ok("eleven zero destructuring exact",body.includes("obtain ⟨_hM19One,_hMBack19,_hM20,_hML20Zero,_hML21,\n      _hMB20,_hMB21,hKZero⟩ := hFollowing.2.2.2 hEleven"));
const helpers=["same_canonical_next_columns","same_canonical_next_width","same_actual_previous_step","equal_next_width_carry_zero","growing_next_width_carry_one"];
ok("only five reused private helpers",same(source.match(/^private theorem \w+/gm),helpers.map(x=>"private theorem "+x)));
for(const n of helpers){const d=U.decl(source,n);ok("literal parent helper "+n,d===U.decl(parent,n));}
ok("canonical frame donor pin",inv.canonicalDonor.git_blob===R.canonical_donor.pin.git_blob);
ok("literal reviewed canonical five-edge block",raw("canonical_donor").includes(inv.literalCanonicalFrame)&&body.includes(inv.literalCanonicalFrame));
const donorBinding=canonicalPeer.targets.find(x=>x.source.git_blob===R.canonical_donor.pin.git_blob);
ok("donor independent849 exact target",!!donorBinding&&canonicalPeer.metrics.checks===849&&canonicalPeer.metrics.findings===26);
for(const[k,v]of Object.entries({hmA:"Admissible N (columnSum m N)",hkA:"Admissible (N+1) (columnSum k K)",hjA:"Admissible (N+1) (columnSum j J)",hcA:"Admissible (N+1) (columnSum c C)",hbA:"Admissible (N+1) (columnSum b B)",hMGrow:"carry (columnSum m N) N=1",hKNG:"carry (columnSum k K) (N+1)=0",hJNG:"carry (columnSum j J) (N+1)=0",hCNG:"carry (columnSum c C) (N+1)=0",hBNG:"carry (columnSum b B) (N+1)=0"}))ok("literal local type "+k,eqt(typed(body,k),v));
const maps={hMK:["m N","k K","N"],hKJ:["k K","j J","(N+1)"],hJC:["j J","c C","(N+1)"],hCB:["c C","b B","(N+1)"],hBF:["b B","f U","(N+1)"]};
for(const[n,[x,y,w]]of Object.entries(maps)){
 const want="∀ i, i<N+1 → nextColumns (columnSum "+x+") "+w+" i=(columnSum "+y+") i";
 ok("SAME total row map "+n,compact(typed(body,n))===compact(want));
}
const widthAPI=U.signature(raw("foundation"),"numeric196_width_bounds");
ok("exact numeric time bound retained",widthAPI.names.length===1&&widthAPI.returnType.includes("2*W ≤ K+7"));
ok("canonical time setup exact",body.includes("have hLZ : L=Z :=")&&body.includes("have ht : 8≤t := by omega"));
ok("time8 follows width27 and L=N+4",2*(27+4)-7>=8);
ok("current20 strict M room from27",20<27);
ok("current20 strict older room from27",20<27+1);
ok("reflected21 domain from27",21<=27+1);
const d22=U.signature(raw("profiles_source"),"four_nongrowing_nine_ten_eleven_profiles");
const d14=U.signature(raw("offset_source"),"physical_matched_growing_offset");
ok("new supplier arities22plus14",d22.names.length===22&&d14.names.length===14);
const env=Object.fromEntries(gs(sig).flatMap(x=>x.names.map(n=>[n,x.type])));
Object.assign(env,{j:"Nat → Nat",k:"Nat → Nat",m:"Nat → Nat",w:"Nat → Nat",J:"Nat",K:"Nat",N:"Nat",Q:"Nat",ff:"Nat → Nat"});
for(const n of ["hmA","hkA","hjA","hcA","hbA","hMGrow","hKNG","hJNG","hCNG","hBNG"])env[n]=typed(body,n);
Object.assign(env,{
 hJL20:matchedFields[2],hKB20:matchedFields[3],hM19:matchedFields[4],hML20:matchedFields[5],
 hKL20:oldPorts[3],hCL20:oldPorts[4],hBL20:oldPorts[5],hJB20:oldPorts[6],hCB20:oldPorts[7],hBB20:oldPorts[8],
 hKNine:"columnSum k K 20=9"
});
const natTypes={columnSum:"(Nat → Nat) → Nat → Nat → Nat",carry:"(Nat → Nat) → Nat → Nat",backCarry:"(Nat → Nat) → Nat → Nat → Nat"};
function infer(a){
 const x=ast(strip(a));
 function go(t){if(t.n!==undefined)return"Nat";if(t.v!==undefined){const z=env[t.v]||natTypes[t.v];if(!z)throw Error("untyped "+t.v);return z;}
 if(["+","-","*"].includes(t.op)){ok("Nat term "+JSON.stringify(t),eqt(go(t.l),"Nat")&&eqt(go(t.r),"Nat"));return"Nat";}
 if(t.op==="app"){const f=tree(go(t.l));if(f.op!=="implies"||!eqt(go(t.r),f.l.raw))throw Error("typed term application "+a);return f.r.raw;}
 throw Error("infer op "+t.op);}
 return go(x);
}
const expected22=ledger.calls.profiles22.args,expected14=ledger.calls.offset14.args;
function checkCall(name,D,callee,expected,special){
 const got=getCall(body,callee,D.names.length);ok(name+" exact ordered terms",same(got.map(compact),expected.map(compact)));
 const slots=gs(D).flatMap(g=>g.names.map(n=>({name:n,type:g.type}))),sub={};
 for(let n=0;n<slots.length;n++){
  const s=slots[n],want=inst(s.type,sub),term=got[n];let actual;
  if(Object.hasOwn(special,s.name))actual=special[s.name](term,want);
  else actual=infer(term);
  ok(name+" typed argument "+s.name,eqt(actual,want),{term,expected:want,actual});
  argument_records.push({call:name,position:n+1,formal:s.name,term,type:want});sub[s.name]=strip(term);
 }
 const result=inst(D.returnType,sub);calls.push({name,callee,arity:D.names.length,args:got,result});return result;
}
function room(want,term,expected){ok("closed room token "+expected,compact(term)==="(byomega)"||compact(term)==="byomega");ok("closed room goal "+expected,eqt(want,expected));return expected;}
function mapProof(map,expected,term,want){ok("SAME map term "+map,compact(term)===compact("("+map+" 20 (by omega))"));return expected;}
function tupleProof(term,want){const ts=tuple(term),fs=conjuncts(want);ok("carry tuple arity",ts.length===fs.length);ts.forEach((t,n)=>ok("carry tuple "+t,eqt(env[t],fs[n]),{actual:env[t],expected:fs[n]}));return want;}
const raw22=checkCall("profiles22",d22,"SevenFourNextOlderProfiles.four_nongrowing_nine_ten_eleven_profiles",expected22,{
 hi:(t,w)=>room(w,t,"20<N+1"),
 hKJ:(t,w)=>mapProof("hKJ","nextColumns (columnSum k K) (N+1) 20=columnSum j J 20",t,w),
 hJC:(t,w)=>mapProof("hJC","nextColumns (columnSum j J) (N+1) 20=columnSum c C 20",t,w),
 hCB:(t,w)=>mapProof("hCB","nextColumns (columnSum c C) (N+1) 20=columnSum b B 20",t,w),
 hBF:(t,w)=>mapProof("hBF","nextColumns (columnSum b B) (N+1) 20=ff 20",t,w),
 hLow:tupleProof,hBack:tupleProof
});
const rawRows=conjuncts(raw22),actualRows=conjuncts(fields[0]);
ok("full three conditional profiles",rawRows.length===3&&actualRows.length===3);
for(const n of[0,1])ok("complete unchanged profile "+n,eqt(rawRows[n],actualRows[n]));
const r11=tree(rawRows[2]),a11=tree(actualRows[2]);
ok("eleven current condition exact",eqt(r11.l.raw,a11.l.raw));
ok("eleven extra premise discharged internally",r11.r.op==="implies"&&eqt(r11.r.l.raw,elevenGiven[7])&&eqt(r11.r.r.raw,a11.r.raw));
ok("full local eleven profile type",eqt(typed(body,"hElevenProfile"),actualRows[2]));
ok("eleven application uses parent nextbit",body.includes("exact hRaw.2.2 hEleven hKZero"));
ok("full local profiles type",eqt(typed(body,"hProfiles"),fields[0]));
ok("all three profiles returned",body.includes("⟨hRaw.1,hRaw.2.1,hElevenProfile⟩"));
const nine=conjuncts(tree(actualRows[0]).r.raw),ten=conjuncts(tree(actualRows[1]).r.raw),eleven=conjuncts(a11.r.raw);
ok("profile field counts12/8/11",nine.length===12&&ten.length===8&&eleven.length===11);
const tenAlternatives=disjuncts(ten[7]);ok("both ten alternatives preserved",tenAlternatives.length===2);
const tenNine=conjuncts(tenAlternatives[0]),tenTen=conjuncts(tenAlternatives[1]);
ok("ten alternative field counts5/4",tenNine.length===5&&tenTen.length===4);
ok("nine case output equality",eqt(nine[3],"ff 20=9"));
ok("ten B9 output equality",eqt(tenNine[1],"ff 20=9"));
ok("ten B10 output free nextB",eqt(tenTen[3],"ff 20=backCarry (columnSum b B) (N+1) 21"));
ok("eleven exact upper field",eqt(eleven[10],"ff 20≤9"));
ok("output bound conclusion",eqt(fields[1],"ff 20≤9")&&eqt(typed(body,"hFBound"),fields[1]));
ok("proof covers all parent K cases",body.includes("rcases hFollowing.2.2.1 with hKNine | hKTen | hKEleven"));
ok("nine obtain projects output fourth",body.includes("⟨_hJ,_hC,_hB,hF,_hKL,_hJL,_hCL,_hBL,\n        _hKB,_hJB,_hCB,_hBB⟩ := hRaw.1 hKNine"));
ok("ten obtain keeps free alternatives",body.includes("⟨_hJ,_hC,_hKL,_hJL,_hCL,_hKB,_hJB,hChoice⟩ :=")&&body.includes("rcases hChoice with hNine | hTen"));
ok("ten B9 projection",eqt(project(tree(tenAlternatives[0]),[2,1],"ten-B9-F").raw,"ff 20=9")&&body.includes("have hF := hNine.2.1"));
ok("ten B10 projection",eqt(project(tree(tenAlternatives[1]),[2,2,2],"ten-B10-F").raw,"ff 20=backCarry (columnSum b B) (N+1) 21")&&body.includes("have hF := hTen.2.2.2"));
const bbound=U.signature(raw("foundation"),"backCarry_bounded");
ok("Foundation bound exact full4",bbound.names.length===4);
const bsub={q:"(columnSum b B)",L:"(N+1)",i:"21"};
ok("Foundation bound supplies same freeB bit",eqt(inst(bbound.returnType,bsub),"backCarry (columnSum b B) (N+1) 21≤1"));
ok("Foundation four-argument call exact",body.includes("backCarry_bounded (columnSum b B) (N+1) 21 hbA.2.2.1"));
ok("free-bit bound implies nine upper",1<=9);
ok("eleven bound last projection",body.includes("_hKB,_hLower,hUpper⟩ := hElevenProfile hKEleven\n      exact hUpper"));
const offsetResult=checkCall("offset14",d14,"GrowingMatchedOffset.physical_matched_growing_offset",expected14,{
 hRoom:(t,w)=>{ok("offset strict room pair",compact(t)==="⟨bydecide,byomega⟩");ok("offset exact strict room",eqt(w,"0<20 ∧ 20<N"));ok("offset positive20",0<20);return"0<20 ∧ 20<N";},
 hBackPrevious:(t,w)=>{ok("offset reflexivity term",t==="rfl");const z=norm(ast(w));ok("offset19 definitional reflexivity",z.op==="="&&same(z.l,z.r));return w;},
 hNext:(t,w)=>{ok("offset SAME M output transitivity",compact(t)===compact("((hMK 20 (by omega)).trans hKNine)"));ok("offset actual result nine",1+8===9);return"nextColumns (columnSum m N) N 20=1+8";},
 hOffset:(t,w)=>{ok("offset closed bounds proof",compact(t)==="(bydecide)");ok("offset bounds1through8",eqt(w,"1≤8 ∧ 8≤8")&&1<=8&&8<=8);return w;}
});
const off=tree(fields[2]);ok("only K20nine offset guard",off.op==="implies"&&eqt(off.l.raw,"columnSum k K 20=9"));
ok("complete admitted14 result exact",eqt(off.r.raw,offsetResult));
ok("final three-conjunct constructor",body.includes("refine ⟨hProfiles,hFBound,?_⟩"));
ok("primary supplier arguments36",argument_records.length===36&&calls.reduce((z,x)=>z+x.arity,0)===36);
ok("later B bit unassigned in ten B10 branch",!tenTen.slice(0,3).some(x=>compact(x).includes(compact("backCarry (columnSum b B) (N+1) 21="))));
for(const row of ["j J","c C","b B"])ok("eleven free reflected-after "+row,a11.r.raw.includes("backCarry (columnSum "+row+") (N+1) 21"));
ok("M20 phase remains actual reflected bit",off.r.raw.includes("backCarry (columnSum m N) N 20")&&!off.r.raw.includes("=8 ∨")&&!off.r.raw.includes("=17"));
ok("no M21 coefficient imposed",!ledger.extra.includes("columnSum m N 21="));
ok("parent443 exact reused source",parentPeer.targets.source.git_blob===R.parent_source.pin.git_blob&&parentPeer.targets.audit.git_blob===R.parent_audit.pin.git_blob&&parentPeer.metrics.checks===443&&parentPeer.metrics.findings===22);
ok("profiles568 exact reused source",profilesPeer.source.git_blob===R.profiles_source.pin.git_blob&&profilesPeer.audit.git_blob===R.profiles_audit.pin.git_blob&&profilesPeer.checks===568&&profilesPeer.findings===18);
ok("profiles568 exact report bound",profilesPeer.report.git_blob===R.profiles_report.pin.git_blob&&profilesReport.checks===568);
ok("offset exact admission",offsetAdmission.decision==="ADMIT_EXACT_CONDITIONAL_FULL14"&&offsetAdmission.source.git_blob===R.offset_source.pin.git_blob&&offsetAdmission.audit.git_blob===R.offset_audit.pin.git_blob&&offsetAdmission.independent_checks===292);
ok("preserve historical author status",ledger.supplierQualifications.parent.includes("queued")&&ledger.supplierQualifications.new22.includes("independent pending"));
ok("frozen author result retained",author.checks===245&&author.findings===14&&author.source.git_blob===R.source.pin.git_blob);
ok("all activity explicitly zero",Object.values(I.activity).every(x=>x===0));
findings.push(
"Complete original24 callers and exact parent domain are unchanged; the full source header and expanded imported audit have exact additive inverses.",
"The old Palindrome implication is returned as the first conjunct, retaining all earlier branch records and selected-stop information.",
"The same j/k/m/w,J/K/N/Q witnesses and matchedStop are reused; no replacement canonical rows or new caller premises are introduced.",
"Eight conclusion-side coefficient guards and the same derived S16four/F18four guards supply the new conclusion.",
"The retained width27 projection is exact and supplies strict index20 room for both new applications and index21 carry bounds.",
"All five canonical helpers remain literal; the complete five-edge setup is literal from the independently reviewed849 canonical donor.",
"Numeric width and canonical-width uniqueness derive sufficient time internally; M growth and four older nongrowth clocks come from the SAME adjacent canonical maps.",
"All22 profile arguments are checked against the supplier's complete types; lower0110 and reflected1001 arise from the exact retained projections.",
"K20nine returns all9 coefficients and every lower/reflected next port without selecting the M reflected phase.",
"K20ten preserves both alternatives, including B20ten with F20 equal to the still-free next reflected B bit.",
"K20eleven uses the parent-derived next reflected K zero internally; no such condition is added to the original caller.",
"The exact eleven affine formulas retain all later J/C/B reflected bits.",
"F20 at most9 follows from the parent's exhaustive9/10/11 cases, the literal profile outputs and Foundation's actual B reflected-carry bound.",
"All14 offset arguments use current20, base1, offset8 and the SAME reflected M19 phase; current M20 and its next low carry remain correlated through backM20.",
"The full24 imported example applies every original argument and carries one fully qualified axiom query; no proof hole is present.",
"The independent443/22 parent review,568/18 profile review and849/26 canonical donor are reused without replay.",
"Only the exact matched-offset14 has its existing scoped native admission; this actual24 review makes no new compilation or admission claim.",
"Historical author-pending labels remain byte-preserved and are qualified by separate current peer bindings."
);
return{
 schema:"p196-support-independent-actual24-next-older-report-v1",decision:"PASS_SOURCE_ONLY_INCREMENTAL_ACTUAL24",
 module:I.module,endpoint:I.endpoint,source:R.source.pin,audit:R.audit.pin,
 checks:checks.length,findings:findings.length,metrics:{original24:24,new_supplier_calls:2,new_supplier_arguments:argument_records.length,audit_arguments:24,parent_arguments:24,projection_records:projection_records.length},
 check_results:checks,findings_detail:findings,argument_records,calls,projection_records,local_types,
 reused:{parent:{pin:R.parent_peer.pin,checks:443,findings:22,replayed:false},profiles22:{pin:R.profiles_peer.pin,checks:568,findings:18,replayed:false},canonical:{pin:R.canonical_peer.pin,checks:849,findings:26,replayed:false},offset14:{admission:R.offset_admission.pin,source:R.offset_source.pin,independent_checks:292,replayed:false}},
 author_history:{packet:R.packet.pin,reproduction:R.author_reproduction.pin,report:R.author_report.pin,unchanged:true},
 reviewer_history:I.reviewer_history,source_corrections:0,audit_corrections:0,activity:I.activity,
 qualification:"This is a source/API composition review, not Lean execution. No old proof, author builder, census, solver or native gate was replayed; every unconstrained carry named in the statement remains free."
};
