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





function groups(sig){return sig.groups.map(g=>{const z=g.slice(1,-1),c=z.indexOf(":");return {names:z.slice(0,c).trim().split(/\s+/),type:z.slice(c+1).trim()};});}
function tokenize(s){const out=[],re=/\s*(≤|≥|≠|∧|∨|→|=|<|>|\+|\*|-|\(|\)|[A-Za-z_][A-Za-z0-9_']*|[0-9]+)/y;let p=0;while(p<s.length){if(/^\s*$/.test(s.slice(p)))break;re.lastIndex=p;const m=re.exec(s);if(!m)throw Error("expression token "+s.slice(p));out.push(m[1]);p=re.lastIndex;}return out;}
const bp={"→":0,"∨":1,"∧":2,"=":3,"≤":3,"≥":3,"<":3,">":3,"≠":3,"+":4,"-":4,"*":5};
function expr(s){const t=tokenize(s);let p=0;function go(min=0){let x;if(t[p]==="("){p++;x=go();if(t[p++]!==")")throw Error("close "+s);}else{const z=t[p++];if(z===undefined)throw Error("empty "+s);x=/^[0-9]+$/.test(z)?{n:Number(z)}:{v:z};}while(p<t.length&&bp[t[p]]>=min){const op=t[p++],r=go(bp[op]+((op==="→"||op==="∧"||op==="∨")?0:1));x={op,l:x,r};}return x;}const r=go();if(p!==t.length)throw Error("trailing "+s);return r;}
function ev(a,v){if(a.n!==undefined)return a.n;if(a.v!==undefined){if(a.v==="False")return false;if(!(a.v in v))throw Error("variable "+a.v);return v[a.v];}const l=ev(a.l,v),r=ev(a.r,v);switch(a.op){case"+":return l+r;case"-":return Math.max(0,l-r);case"*":return l*r;case"=":return l===r;case"≤":return l<=r;case"≥":return l>=r;case"<":return l<r;case">":return l>r;case"≠":return l!==r;case"∧":return l&&r;case"∨":return l||r;case"→":return !l||r;default:throw Error(a.op);}}
function affine(a){if(a.n!==undefined)return {$:a.n};if(a.v!==undefined)return {[a.v]:1};if(a.op==="+")return add(affine(a.l),affine(a.r));if(a.op==="*"){if(a.l.n!==undefined)return scale(affine(a.r),a.l.n);if(a.r.n!==undefined)return scale(affine(a.l),a.r.n);}throw Error("nonaffine");}
function add(a,b){const c={...a};for(const[k,v]of Object.entries(b))c[k]=(c[k]||0)+v;return clean(c);}
function scale(a,s){return clean(Object.fromEntries(Object.entries(a).map(([k,v])=>[k,s*v])));}
function clean(a){return Object.fromEntries(Object.entries(a).filter(([,v])=>v!==0).sort(([a],[b])=>a.localeCompare(b)));}
function diff(eq){if(eq.op!=="=")throw Error("not equality");return add(affine(eq.l),scale(affine(eq.r),-1));}
function parseTerms(s,limit=Infinity){const out=[];let i=0;while(i<s.length&&out.length<limit){while(i<s.length&&/\s/.test(s[i]))i++;if(i>=s.length)break;const start=i;if("([{⟨".includes(s[i])){const st=[s[i++]];const close={")":"(","]":"[","}":"{","⟩":"⟨"};while(st.length&&i<s.length){const c=s[i++];if("([{⟨".includes(c))st.push(c);else if(")]}⟩".includes(c)&&st.pop()!==close[c])throw Error("term delimiters");}}else{while(i<s.length&&!/\s/.test(s[i]))i++;}out.push(s.slice(start,i));}return out;}
function stripParens(s){s=s.trim();while(s[0]==="("&&s[s.length-1]===")"){let d=0,whole=true;for(let i=0;i<s.length-1;i++){if(s[i]==="(")d++;if(s[i]===")")d--;if(d===0){whole=false;break;}}if(!whole)break;s=s.slice(1,-1).trim();}return s;}
function tree(s){s=stripParens(s);for(const[op,key]of [["→","implies"],["∨","or"],["∧","and"]]){let d=0;for(let i=0;i<s.length;i++){if(s[i]==="(")d++;else if(s[i]===")")d--;else if(d===0&&s[i]===op)return{op:key,l:tree(s.slice(0,i)),r:tree(s.slice(i+1)),raw:s};}}return{raw:s};}



const I=typeof input==="string"?JSON.parse(input):input,checks=[],findings=[];
function ok(name,v,detail){if(!v)throw Error("241 author "+name);checks.push({name,status:"PASS",...(detail===undefined?{}:{detail})});}
const S=I.raws.source,A=I.raws.audit,M=JSON.parse(I.raws.metadata),BI=JSON.parse(I.raws.build_input),compact=s=>s.replace(/\s/g,"");
for(const [k,raw] of Object.entries(I.raws))ok("whole input "+k,U.json(H.textPin(raw))===U.json(I.pins[k]));
ok("exact sole Foundation import",JSON.stringify([...S.matchAll(/^import (.+)$/gm)].map(x=>x[1]))===JSON.stringify(["P196.Foundations.LychrelDigitSums"]));
ok("accepted Foundation source identity",BI.foundation.source.git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2");
ok("exact public declaration set",JSON.stringify([...S.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]))===JSON.stringify([BI.name]));
const sg=U.signature(S,BI.name),ag=U.signature(A,"","example");
ok("full32 argument list",sg.names.length===32&&JSON.stringify(sg.names)===JSON.stringify(BI.expected_public_names));
ok("complete11 result",compact(sg.returnType)===compact(BI.expected_return));
ok("complete literal audit type",compact(sg.source_type)===compact(ag.source_type));
ok("fully applied audit32",A.includes("exact "+BI.module+"."+BI.name+" "+sg.names.join(" ")));
ok("one complete audit example",[...A.matchAll(/^example\b/gm)].length===1);
ok("source1 axiom query",JSON.stringify([...S.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]))===JSON.stringify([BI.name]));
ok("audit1 qualified axiom query",JSON.stringify([...A.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]))===JSON.stringify([BI.module+"."+BI.name]));
ok("metadata pins and argument list",U.json(M.source)===U.json(I.pins.source)&&U.json(M.audit)===U.json(I.pins.audit)&&M.publics[0].header===sg.header&&M.publics[0].arity===32&&JSON.stringify(M.publics[0].arguments)===JSON.stringify(sg.names));

const RH=JSON.parse(I.raws.repair_history);
let inverse=S;
for(const e of RH.edits){ok("unique source repair inverse "+e.to.trim(),U.count(inverse,e.to)===1);inverse=inverse.replace(e.to,e.from);}
ok("whole repaired source inverse",inverse===I.raws.source_r0);
ok("literal unchanged audit across source repair",A===I.raws.audit_r0);
ok("public full32/11 unchanged across source repair",U.signature(I.raws.source_r0,BI.name).source_type===sg.source_type);

ok("no placeholder proofs",!/\b(sorry|admit|axiom|unsafe|native_decide|sorryAx)\b/.test(S));
ok("both origin sources exact",Object.values(BI.origins).every(o=>U.json(H.textPin(o.source))===U.json(o.pin)));
for(const [key,o] of Object.entries(BI.origins))for(const n of o.names)ok("literal "+key+"."+n,U.decl(S,n)===U.decl(o.source,n));
ok("prior independent scopes reused without replay",BI.origins.upstream54.peer.checks===245&&BI.origins.d12.peer.checks===195&&Object.values(BI.origins).every(o=>o.peer.replay===false)&&I.activity.old_source_review_replay===0);
ok("exact new five scalar bodies",BI.new_scalars===I.raws.new_scalars&&["matched_eight_lower","eleven_after_large_current","six_after_small_current","zero_zero_after_seven_nines","nine_zero_image"].every(n=>U.decl(S,n)===U.decl(BI.new_scalars,n)));
const scalarResults=[];
function upper(a,v){if(a.op==="∧")return Math.min(upper(a.l,v),upper(a.r,v));if(a.op==="∨")return Math.max(upper(a.l,v),upper(a.r,v));if(a.op==="≤"&&a.l.v===v&&a.r.n!==undefined)return a.r.n;if(a.op==="="&&a.l.v===v&&a.r.n!==undefined)return a.r.n;return Infinity;}
for(const spec of I.domains){
 const sig=U.signature(S,spec.name),gs=groups(sig),variables=gs.filter(g=>g.type==="Nat").flatMap(g=>g.names),hyps=Object.fromEntries(gs.filter(g=>g.type!=="Nat").map(g=>[g.names[0],expr(g.type)])),result=expr(sig.returnType),bounds={};
 ok(spec.name+" at most5 Nat",variables.length<=5);
 ok(spec.name+" exact source-bound variables",JSON.stringify(variables)===JSON.stringify(Object.keys(spec.bounds)));
 for(const [v,b] of Object.entries(spec.bounds)){
  const actual=upper(hyps[b.premise],v);
  ok(spec.name+" all-Nat bound "+v,actual===b.upper&&Number.isSafeInteger(actual)&&actual>=0,{premise:b.premise,upper:actual});
  bounds[v]=actual;
 }
 let tested=0,passing=0;const rows=[];
 function visit(n,env){if(n===variables.length){tested++;if(Object.values(hyps).every(h=>ev(h,env))){if(!ev(result,env))throw Error("scalar counterexample "+spec.name+" "+JSON.stringify(env));passing++;rows.push({...env});}return;}const v=variables[n];for(let x=0;x<=bounds[v];x++)visit(n+1,{...env,[v]:x});}
 visit(0,{});
 ok(spec.name+" complete source-bounded implication",passing>0,{tested,passing});
 const body=U.decl(S,spec.name);
 ok(spec.name+" ordinary Nat omega proof",body.includes("omega")&&!/\bby_contra\b/.test(body));
 scalarResults.push({name:spec.name,statement:sig.source_type,bounds,tested,passing,satisfying_rows:rows});
}
const totalTested=scalarResults.reduce((a,x)=>a+x.tested,0);

const contracts={};for(const m of S.matchAll(/^private theorem (\w+)/gm))contracts[m[1]]=U.signature(S,m[1]);
const decl=U.decl(S,BI.name),ds=U.signature(decl,BI.name),body=decl.slice(ds.end+5),ctx={},calls=[],projections=[],argumentTypes=[],simpRecords=[],finalFields=[];
function flatten(t,op="and"){const a=[];while(t.op===op){a.push(t.l.raw);t=t.r;}a.push(t.raw);return a;}
for(const g of groups(sg))for(const n of g.names)ctx[n]=g.type;
for(const m of body.matchAll(/rcases\s+([A-Za-z0-9_']+)\s+with\s+⟨([^⟩]+)⟩/g)){
 const names=m[2].split(",").map(s=>s.trim()),fields=flatten(tree(ctx[m[1]]));ok("full retained frame "+m[1],names.length===fields.length);names.forEach((n,i)=>ctx[n]=fields[i]);
}
for(const[n,c]of Object.entries(contracts)){
 const re=new RegExp("\\b"+n+"\\b","g");let m;
 while((m=re.exec(body))){
  const args=parseTerms(body.slice(m.index+n.length),c.names.length);
  ok("full private call "+n+" @"+m.index,args.length===c.names.length&&!args.some(x=>/^(have|exact|rcases|end)$/.test(x)));
  const call={callee:n,position:m.index,arguments:args};calls.push(call);
  const head=/have\s+([A-Za-z0-9_']+)\s*:=\s*$/.exec(body.slice(0,m.index));
  if(head)ctx[head[1]]=U.replaceNames(c.returnType,Object.fromEntries(c.names.map((n,j)=>[n,args[j]])));
 }
}
for(const m of body.matchAll(/have\s+([A-Za-z0-9_']+)\s*:(?!=)\s*((?:(?!:=)[\s\S])*?)\s*:=/g))ctx[m[1]]=m[2].trim();
function project(term){
 const parts=term.split("."),base=parts.shift();if(!(base in ctx))throw Error("projection base "+term);
 let current=ctx[base];
 for(const p of parts){const t=tree(current);if(t.op!=="and"||!(p==="1"||p==="2"))throw Error("projection "+term+" on "+current);current=(p==="1"?t.l:t.r).raw;}
 if(parts.length)projections.push({term,type:current});
 return current;
}
const implication=tree(project("eRow.2"));
ok("E conditional exact type",implication.op==="implies");
ok("E conditional application exact source",body.includes("have eExact := eRow.2 dRow.1"));
ctx.eExact=implication.r.raw;
const funcs={f:"N",a:"(N+1)",e:"(N+2)",d:"(N+3)",u:"(N+3)",r:"(N+3)"};
const frame={L_f:"h",L_a:1,L_e:0,L_d:1,L_u:0,Prev_f:"8+9*h",Prev_a:11,Prev_e:6,BPrev_f:"h",BPrev_a:1,BPrev_e:0,B_d:0,B_u:0,Out_f:"Val_a",Out_a:"Val_e",Out_e:"Val_d",Out_d:"Val_u",Out_u:"Val_r"};
function atomize(t){
 t=compact(t);const pairs=[];
 for(const[q,w]of Object.entries(funcs))pairs.push(["backCarry"+q+w+"(i+1)","BNext_"+q],["backCarry"+q+w+"(i-1)","BPrev_"+q],["backCarry"+q+w+"i","B_"+q],["carry"+q+"(i+1)","LNext_"+q],["carry"+q+"i","L_"+q],["nextColumns"+q+w+"i","Out_"+q],[q+"(i-1)","Prev_"+q],[q+"i","Val_"+q]);
 pairs.sort((a,b)=>b[0].length-a[0].length);for(const[a,b]of pairs)t=t.split(a).join(b);return t;
}
function canon(t,extra={}){
 const values=Object.fromEntries(Object.entries({...frame,...extra}).map(([k,v])=>[k,typeof v==="number"?{n:v}:expr(v)]));
 function norm(a){if(a.n!==undefined)return a;if(a.v!==undefined)return values[a.v]||a;const l=norm(a.l),r=norm(a.r);if(l.n!==undefined&&r.n!==undefined&&["+","*","-"].includes(a.op))return{n:ev({...a,l,r},{})};if(a.op==="+"&&l.n===0)return r;if(a.op==="+"&&r.n===0)return l;if(a.op==="*"&&(l.n===0||r.n===0))return{n:0};if(a.op==="*"&&l.n===1)return r;if(a.op==="*"&&r.n===1)return l;return{op:a.op,l,r};}
 return U.json(norm(expr(atomize(t))));
}
ok("E conditional premise derived from SAME D row",canon(implication.l.raw)===canon(project("dRow.1")));
for(const call of calls.filter(c=>I.domains.some(d=>d.name===c.callee)||c.callee==="narrow_high_back")){
 const c=contracts[call.callee],map=Object.fromEntries(c.names.map((n,j)=>[n,call.arguments[j]]));
 for(const g of groups(c).filter(g=>g.type!=="Nat"))for(const n of g.names){
  const expected=U.replaceNames(g.type,map),actual=project(map[n]);
  ok(call.callee+" proof argument "+n,canon(expected)===canon(actual));
  argumentTypes.push({callee:call.callee,binder:n,argument:map[n],expected,actual});
 }
}

for(const m of body.matchAll(/have\s+([A-Za-z0-9_']+)\s*:(?!=)\s*((?:(?!:=)[\s\S])*?)\s*:= by\s*\n\s*simpa only \[([^\]]*)\] using ([A-Za-z0-9_'.]+)/g)){
 const extra=m[3].includes("dRow.2.1")?{Val_u:9}:{},actual=project(m[4]);
 if(m[3].includes("dRow.2.1"))ok("SAME U9 simp source "+m[1],canon(project("dRow.2.1"))===canon("u i=9"));
 ok("typed simpa "+m[1],canon(m[2].trim(),extra)===canon(actual,extra));
 simpRecords.push({name:m[1],target:m[2].trim(),source:m[4],source_type:actual,simp:m[3]});
}
for(const [name,a,b] of [["hARange","hALower","hACol.1"],["hDRange","eRow.1","hDCol.1"]]){
 const expected=flatten(tree(ctx[name]));ok(name+" exact two-field construction",body.includes(":= ⟨"+a+","+b+"⟩")&&expected.length===2);
 ok(name+" first field",canon(expected[0])===canon(project(a)));
 ok(name+" second field",canon(expected[1])===canon(project(b)));
}
const high=tree(ctx.hRHigh);ok("literal R18 high disjunction",high.op==="or"&&body.includes(":= Or.inr uRow.2.2")&&canon(high.r.raw)===canon(project("uRow.2.2")));
const end=/\n  exact ⟨([^⟩]+)⟩\s*$/.exec(body);if(!end)throw Error("final11 tuple missing");
const terms=end[1].split(",").map(x=>x.trim()),fields=flatten(tree(sg.returnType));
ok("all11 final fields",terms.length===11&&fields.length===11);
for(let i=0;i<11;i++){const actual=project(terms[i]);ok("final field "+(i+1),canon(fields[i])===canon(actual));finalFields.push({argument:terms[i],expected:fields[i],actual});}
ok("no broad public omega",!/\bomega\b/.test(body));
ok("strict original room transported exactly",body.includes("have hAi : i<N+1 := Nat.lt_trans hi (Nat.lt_succ_self N)")&&body.includes("have hEi : i<N+2 := Nat.lt_trans hAi (Nat.lt_succ_self (N+1))")&&body.includes("have hDi : i<N+3 := Nat.lt_trans hEi (Nat.lt_succ_self (N+2))"));
ok("five SAME maps and clocks only",["hFA","hAE","hED","hDU","hUR","hFG","hAG","hEG","hDNG","hUNG"].every(n=>sg.names.includes(n)));
ok("no Q/S or guard public hypothesis",!/\b(q|s|hGuard|DoubleLowGuard)\b/.test(sg.source_type));
ok("source and audit uncompiled labels",M.status==="SOURCE_ONLY_UNCOMPILED"&&M.independent_review==="PENDING"&&M.native_calls===0);
findings.push(
"Exact full32 interface and eleven requested current/following equalities; no public premise was added.",
"Only the accepted Foundation module is imported; the historical unbound Foundation alias is absent.",
"Four literal balance/column helpers reuse Root54 independent245+18; no parent suite is replayed.",
"Literal D12 narrow_high_back reuses independent195+19; its public theorem is not reauthored.",
"Five new scalar implications have at most five Nat variables each and explicit source-derived complete bounds.",
"The new scalar checks cover all Nat inputs satisfying their explicit hypotheses, not chosen-width examples.",
"Matched previous8+9*h and actual low/back h give A at least7 without fixing h.",
"The A profile gives E in1..11 and the E balance gives D at least7.",
"Actual D/U reflected-zero constraints force D=U=9, nextDlow1 and nextDback0.",
"U9 plus actual R coefficient bound forces R18, nextUlow0 and nextUback0.",
"The original E balance at D9 refines E3, nextElow0 and currentEback0.",
"R18 and the literal reflected bound force currentRback1; the following R reflected carry stays free.",
"Every private scalar application is bound to its exact proof-argument type and SAME functions.",
"Every typed simpa and all eleven final projections are checked against the source types.",
"Strict i<N and0<i are retained; the three width extensions use only Nat.lt_trans.",
"No future guard, Q/S frame, older K map, actual orbit occurrence, or global exclusion is asserted.",
"Current code and complete inputs are saved before two executions; no old graph/census/native is invoked.",
"Actual24 ownership remains Direct386; Root owns the complementary20/22/47 aggregation."
);
return U.json({schema:"p196-support241-author-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",source:I.pins.source,audit:I.pins.audit,checks:checks.length,findings:findings.length,check_results:checks,findings_detail:findings,new_scalar_contracts:scalarResults,total_scalar_valuations:totalTested,private_calls:calls,projection_records:projections,scalar_argument_types:argumentTypes,typed_simp_records:simpRecords,final_fields:finalFields,full_arguments:32,source_queries:1,audit_queries:1,origins:Object.fromEntries(Object.entries(BI.origins).map(([k,o])=>[k,{source:o.pin,peer:o.peer,replayed:false}])),source_corrections:1,audit_corrections:0,source_history:RH,activity:I.activity});
