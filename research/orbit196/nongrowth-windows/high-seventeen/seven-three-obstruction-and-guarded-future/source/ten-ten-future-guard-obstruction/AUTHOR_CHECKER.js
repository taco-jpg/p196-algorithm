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
function tokenize(s){const out=[],re=/\s*(≤|≥|≠|∧|∨|=|<|>|\+|\*|-|\(|\)|[A-Za-z_][A-Za-z0-9_']*|[0-9]+)/y;let p=0;while(p<s.length){if(/^\s*$/.test(s.slice(p)))break;re.lastIndex=p;const m=re.exec(s);if(!m)throw Error("expression token "+s.slice(p));out.push(m[1]);p=re.lastIndex;}return out;}
const bp={"∨":1,"∧":2,"=":3,"≤":3,"≥":3,"<":3,">":3,"≠":3,"+":4,"-":4,"*":5};
function expr(s){const t=tokenize(s);let p=0;function go(min=0){let x;if(t[p]==="("){p++;x=go();if(t[p++]!==")")throw Error("close "+s);}else{const z=t[p++];if(z===undefined)throw Error("empty "+s);x=/^[0-9]+$/.test(z)?{n:Number(z)}:{v:z};}while(p<t.length&&bp[t[p]]>=min){const op=t[p++],r=go(bp[op]+((op==="∧"||op==="∨")?0:1));x={op,l:x,r};}return x;}const r=go();if(p!==t.length)throw Error("trailing "+s);return r;}
function ev(a,v){if(a.n!==undefined)return a.n;if(a.v!==undefined){if(a.v==="False")return false;if(!(a.v in v))throw Error("variable "+a.v);return v[a.v];}const l=ev(a.l,v),r=ev(a.r,v);switch(a.op){case"+":return l+r;case"-":return Math.max(0,l-r);case"*":return l*r;case"=":return l===r;case"≤":return l<=r;case"≥":return l>=r;case"<":return l<r;case">":return l>r;case"≠":return l!==r;case"∧":return l&&r;case"∨":return l||r;default:throw Error(a.op);}}
function affine(a){if(a.n!==undefined)return {$:a.n};if(a.v!==undefined)return {[a.v]:1};if(a.op==="+")return add(affine(a.l),affine(a.r));if(a.op==="*"){if(a.l.n!==undefined)return scale(affine(a.r),a.l.n);if(a.r.n!==undefined)return scale(affine(a.l),a.r.n);}throw Error("nonaffine");}
function add(a,b){const c={...a};for(const[k,v]of Object.entries(b))c[k]=(c[k]||0)+v;return clean(c);}
function scale(a,s){return clean(Object.fromEntries(Object.entries(a).map(([k,v])=>[k,s*v])));}
function clean(a){return Object.fromEntries(Object.entries(a).filter(([,v])=>v!==0).sort(([a],[b])=>a.localeCompare(b)));}
function diff(eq){if(eq.op!=="=")throw Error("not equality");return add(affine(eq.l),scale(affine(eq.r),-1));}
function parseTerms(s,limit=Infinity){const out=[];let i=0;while(i<s.length&&out.length<limit){while(i<s.length&&/\s/.test(s[i]))i++;if(i>=s.length)break;const start=i;if("([{⟨".includes(s[i])){const st=[s[i++]];const close={")":"(","]":"[","}":"{","⟩":"⟨"};while(st.length&&i<s.length){const c=s[i++];if("([{⟨".includes(c))st.push(c);else if(")]}⟩".includes(c)&&st.pop()!==close[c])throw Error("term delimiters");}}else{while(i<s.length&&!/\s/.test(s[i]))i++;}out.push(s.slice(start,i));}return out;}
function stripParens(s){s=s.trim();while(s[0]==="("&&s[s.length-1]===")"){let d=0,whole=true;for(let i=0;i<s.length-1;i++){if(s[i]==="(")d++;if(s[i]===")")d--;if(d===0){whole=false;break;}}if(!whole)break;s=s.slice(1,-1).trim();}return s;}
function tree(s){s=stripParens(s);for(const[op,key]of [["∨","or"],["∧","and"]]){let d=0;for(let i=0;i<s.length;i++){if(s[i]==="(")d++;else if(s[i]===")")d--;else if(d===0&&s[i]===op)return{op:key,l:tree(s.slice(0,i)),r:tree(s.slice(i+1)),raw:s};}}return{raw:s};}

const I=typeof input==="string"?JSON.parse(input):input,checks=[],findings=[];
function ok(name,v,detail){if(!v)throw Error("239 author: "+name);checks.push({name,status:"PASS",...(detail===undefined?{}:{detail})});}
for(const k of ["source","audit","metadata","build_input","builder"])ok("exact input pin "+k,U.json(H.textPin(I[k].raw))===U.json(I[k].pin));
const S=I.source.raw,A=I.audit.raw,M=JSON.parse(I.metadata.raw),BI=JSON.parse(I.build_input.raw),compact=s=>s.replace(/\s/g,"");
for(const[k,d]of Object.entries(BI.dependencies))ok("exact dependency "+k,U.json(H.textPin(d.raw))===U.json(d.pin));
ok("Foundation-only import",JSON.stringify([...S.matchAll(/^import (.+)$/gm)].map(x=>x[1]))===JSON.stringify(["P196.Foundations.LychrelDigitSums"]));
ok("exact Foundation source binding",BI.dependencies.foundation.pin.git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2");
ok("all scopes correct",S.includes("open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization")&&A.includes("open P196.Direct196Nongrowth")&&!/open P196\.(Lychrel196|DecimalDigits|FoldedDecimal|DecimalZeroGap)/.test(S+A));
ok("one complete public endpoint",JSON.stringify([...S.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]))===JSON.stringify(["ten_ten_current_guard_impossible"]));
const sg=U.signature(S,"ten_ten_current_guard_impossible"),ag=U.signature(A,"","example"),gs=groups(sg);
ok("full32 exact argument names",sg.names.length===32&&JSON.stringify(sg.names)===JSON.stringify(I.expected_arguments));
ok("metadata complete type",M.publics.length===1&&M.publics[0].arity===32&&compact(M.publics[0].header)===compact(sg.header)&&JSON.stringify(M.publics[0].arguments)===JSON.stringify(sg.names));
ok("complete imported type",compact(ag.source_type)===compact(sg.source_type));
ok("complete applied full32 audit",A.includes("exact "+M.module+".ten_ten_current_guard_impossible "+sg.names.join(" ")));
ok("source and imported query counts",S.match(/^#print axioms /gm).length===1&&A.match(/^#print axioms /gm).length===1);
ok("strict current/next room only",gs.filter(g=>g.names.some(n=>n==="hi0"||n==="hRoom")).map(g=>compact(g.type)).join("|")==="0<i|i+1<L");
ok("four admissible input rows",gs.filter(g=>g.type.startsWith("Admissible")).map(g=>compact(g.type)).join("|")==="AdmissibleLd|AdmissibleLu|AdmissibleLr|AdmissibleLq");
ok("S admissibility not added",!sg.source_type.includes("Admissible L s"));
ok("both guard inlets arbitrary Nat",gs.some(g=>g.names.join(" ")==="L i x y"&&g.type==="Nat")&&!sg.names.includes("hX")&&!sg.names.includes("hY"));
const expectedMaps={hDU:"nextColumns d L i=u i",hUR:"nextColumns u L i=r i",hRQ:"nextColumns r L i=q i",hQS:"nextColumns q L i=s i",hDUNext:"nextColumns d L (i+1)=u (i+1)",hURNext:"nextColumns u L (i+1)=r (i+1)"};
for(const[n,t]of Object.entries(expectedMaps))ok("SAME exact map "+n,compact(gs.find(g=>g.names[0]===n).type)===compact(t));
ok("incoming lower0011",compact(gs.find(g=>g.names[0]==="hLow").type)==="carrydi=0∧carryui=0∧carryri=1∧carryqi=1");
ok("incoming reflected100",compact(gs.find(g=>g.names[0]==="hBack").type)==="backCarrydLi=1∧backCarryuLi=0∧backCarryrLi=0");
ok("both exact D ten values",compact(gs.find(g=>g.names[0]==="hD").type)==="di=10"&&compact(gs.find(g=>g.names[0]==="hDNext").type)==="d(i+1)=10");
ok("Q previous17/back1",compact(gs.find(g=>g.names[0]==="hQPrevious").type)==="q(i-1)=17"&&compact(gs.find(g=>g.names[0]==="hQBackPrevious").type)==="backCarryqL(i-1)=1");
const guardExpected="a%5=0∨(a%5=1∧2*s+t≤5)∨(a%5=2∧s=0∧t≤1)∨(a%5=4∧(s=2∨(s=1∧1≤t)))";
const guardBody=/def DoubleLowGuard[\s\S]*?:=\s*([\s\S]*?)(?=\n\n\/--)/.exec(BI.dependencies.guard_definition.raw)[1];
ok("exact original DoubleLowGuard definition",compact(guardBody)===guardExpected);
const publicGuard="si%5=0∨(si%5=1∧2*x+y≤5)∨(si%5=2∧x=0∧y≤1)∨(si%5=4∧(x=2∨(x=1∧1≤y)))";
ok("complete literal current guard",compact(gs.find(g=>g.names[0]==="hGuard").type)===publicGuard);
ok("no following S guard",!sg.source_type.includes("s (i+1)%5")&&!sg.names.some(x=>/GuardNext|NextGuard/.test(x)));
ok("no following reflected bit fixed as premise",!gs.filter(g=>!["hDUNext","hURNext","hRoom","hDNext"].includes(g.names[0])).some(g=>/backCarry.*\(i\+2\)/.test(g.type)));
for(const n of BI.helpers)ok("literal physical helper "+n,U.decl(S,n)===U.decl(BI.dependencies.helper_parent.raw,n));
ok("no unsafe hole or unavailable tactic",!/\bsorry\b|\badmit\b|\bby_contra\b|\bnative_decide\b|^\s*axiom\b/m.test(S+A));
function info(name){const sig=U.signature(S,name),g=groups(sig);return{sig,names:g.filter(x=>x.type==="Nat").flatMap(x=>x.names),hyps:Object.fromEntries(g.filter(x=>x.type!=="Nat").map(x=>[x.names[0],{type:x.type,ast:expr(x.type)}])),result:expr(sig.returnType)};}
function form(a){if(a.op==="=")return diff(a);if(a.op==="≤")return add(affine(a.r),scale(affine(a.l),-1));throw Error("not an exact linear scalar");}
const scalarRecords=[];
for(const c of I.scalar_domains){
 const z=info(c.name),bounds={};
 ok(c.name+" exact Nat data",JSON.stringify(z.names)===JSON.stringify(Object.keys(c.bounds)));
 for(const[v,cert]of Object.entries(c.bounds)){
  let sum={};for(const[h,w]of Object.entries(cert.terms)){if(!z.hyps[h]||(z.hyps[h].ast.op!=="="&&w<0))throw Error("invalid multiplier");sum=add(sum,scale(form(z.hyps[h].ast),w));}
  const target=clean({$:cert.numerator,[v]:-cert.denominator});
  ok(c.name+" all-Nat bound certificate "+v,U.json(clean(sum))===U.json(target)&&cert.denominator>0&&Math.floor(cert.numerator/cert.denominator)===cert.upper,{certificate:cert,derived:target});
  bounds[v]=cert.upper;
 }
 let tested=0;const rows=[];
 function walk(p,v){if(p===z.names.length){tested++;if(Object.values(z.hyps).every(h=>ev(h.ast,v))){if(!ev(z.result,v))throw Error("counterexample "+c.name+" "+JSON.stringify(v));rows.push({...v});}return;}const n=z.names[p];for(let x=0;x<=bounds[n];x++)walk(p+1,{...v,[n]:x});}
 walk(0,{});
 ok(c.name+" complete source implication",rows.length>0,{tested,satisfying:rows.length});
 scalarRecords.push({name:c.name,source_type:z.sig.source_type,complete_bounds:c.bounds,tested,satisfying_rows:rows});
}
const guardSig=U.signature(S,"thirteen_guard_impossible");
ok("guard remains arbitrary two Nat inputs",groups(guardSig).filter(g=>g.type==="Nat").flatMap(g=>g.names).join(" ")==="x y");
ok("guard exact thirteen substitution",compact(groups(guardSig).find(g=>g.names[0]==="hGuard").type)===publicGuard.replaceAll("si","13"));
ok("thirteen residue exact",13%5===3);
const residueCertificate=[0,1,2,4].map(r=>({required:r,actual:13%5,equal:r===13%5}));
ok("all guard disjuncts eliminated for all x/y",residueCertificate.every(x=>!x.equal));
ok("closed Lean residue proof explicit",S.includes("have hMod : 13%5=3 := by decide")&&S.includes("rcases hGuard with hZero | hOne | hTwo | hFour"));

const body=S.slice(sg.end+5,S.indexOf("\n#print axioms",sg.end)),contracts={},ctx={},callRecords=[],projectionRecords=[];
for(const m of S.matchAll(/^private theorem (\w+)/gm))contracts[m[1]]=U.signature(S,m[1]);
for(const g of gs)for(const n of g.names)ctx[n]=g.type;
for(const[name,c]of Object.entries(contracts)){
 const re=new RegExp("\\b"+name+"\\b","g");let hit;
 while((hit=re.exec(body))){
  const args=parseTerms(body.slice(hit.index+name.length),c.names.length);
  ok("full call "+name+" at"+hit.index,args.length===c.names.length&&!args.some(x=>/^(have|exact|rcases|end)$/.test(x)));
  callRecords.push({callee:name,position:hit.index,arguments:args,expected:c.names});
  const lm=/have\s+([A-Za-z0-9_']+)\s*:=\s*$/.exec(body.slice(0,hit.index));
  if(lm)ctx[lm[1]]=U.replaceNames(c.returnType,Object.fromEntries(c.names.map((n,i)=>[n,args[i]])));
 }
}
function project(s){
 const m=/^(\w+)((?:\.[12])+)$/.exec(s);if(!m||!(m[1]in ctx))throw Error("unregistered projection "+s);
 let t=tree(ctx[m[1]]);for(const p of m[2].split(".").filter(Boolean)){if(t.op!=="and")throw Error("bad projection "+s);t=p==="1"?t.l:t.r;}return t.raw;
}
for(const m of body.matchAll(/\b(\w+)((?:\.[12])+)/g))projectionRecords.push({expression:m[0],type:project(m[0])});
ok("all conjunction projections complete",projectionRecords.length>0,{count:projectionRecords.length});
const counts={};for(const c of callRecords)counts[c.callee]=(counts[c.callee]||0)+1;
ok("seven actual column constraints",counts.column_constraints===7);
ok("five current/next nongrowing balances",counts.nongrowing_balance===5);
ok("one current growing Q balance",counts.growing_balance===1);
const finalGrowth=callRecords.filter(x=>x.callee==="growing_balance");
ok("exact current Q growing application",finalGrowth.length===1&&JSON.stringify(finalGrowth[0].arguments)===JSON.stringify(["q","L","i","hq","hi0","hi","hQGrow"]));
const ngCalls=callRecords.filter(x=>x.callee==="nongrowing_balance").map(x=>x.arguments.map(compact).join("|")).sort();
ok("exact nongrowing current and next domains",JSON.stringify(ngCalls)===JSON.stringify([
 ["d","L","i","hd","hi","hDNG"],["d","L","(i+1)","hd","hRoom","hDNG"],
 ["u","L","i","hu","hi","hUNG"],["u","L","(i+1)","hu","hRoom","hUNG"],
 ["r","L","i","hr","hi","hRNG"]].map(x=>x.map(compact).join("|")).sort()));
const tenCalls=callRecords.filter(x=>x.callee==="narrow_ten_bit").map(x=>x.arguments.slice(0,2).map(compact).join("|"));
ok("both ten lower bits and ten reflected bit actual",JSON.stringify(tenCalls)===JSON.stringify(["(carryd(i+1))|0","(backCarrydL(i+1))|(backCarrydL(i+2))","(carryd(i+2))|1"]));
const zeroCalls=callRecords.filter(x=>x.callee==="narrow_small_back_zero");
ok("three actual reflected-zero deductions",zeroCalls.length===3&&zeroCalls[0].arguments.slice(0,3).map(compact).join("|")==="(u(i+1))|(backCarryuL(i+2))|(backCarryuL(i+1))"&&zeroCalls[1].arguments.slice(0,3).map(compact).join("|")==="(r(i+1))|(backCarryrL(i+2))|(backCarryrL(i+1))"&&zeroCalls[2].arguments.slice(0,3).map(compact).join("|")==="5|(backCarryqL(i+1))|(backCarryqLi)");
ok("explicit exact index normalization",body.includes("have hIndex : i+1+1=i+2 := by omega")&&!body.includes("Nat.add_assoc"));
ok("only two elementary index omega steps",body.match(/\bomega\b/g).length===2);
const typed=[];
for(const m of body.matchAll(/have\s+([A-Za-z0-9_']+)\s*:(?!=)\s*([\s\S]*?)\s*:= by/g))typed.push({name:m[1],type:m[2].trim()});
for(const[n,t]of [
 ["hUEquation","u i+20=21"],["hUNextEquation","u (i+1)+20=21+backCarry d L (i+2)"],
 ["hRTwo","r i=2"],["hRNextEquation","r (i+1)=2*u (i+1)+backCarry u L (i+2)"],
 ["hQFive","q i=5"],["hSEquation","s i+10=23"]
])ok("exact shared intermediate "+n,typed.some(x=>x.name===n&&compact(x.type)===compact(t)));
ok("final current guard applied with actual S value",body.includes("exact thirteen_guard_impossible x y (by\n    simpa only [hSThirteen] using hGuard)"));
ok("no current Q back caller introduced",!sg.names.includes("hQB")&&!sg.names.includes("hQLNext"));
ok("no after-D/U/R or Q following bit fixed",!sg.names.some(n=>/After|Two|NextBit|BackNext/.test(n)));
ok("new scalar source bodies remain small",I.scalar_domains.every(c=>groups(U.signature(S,c.name)).filter(g=>g.type==="Nat").flatMap(g=>g.names).length<=3));
findings.push(
"The generic endpoint has32 explicit arguments, one exact full32 imported example, and source1/audit1 axiom queries.",
"The source imports only the accepted Foundation module; the current DoubleLowGuard is a complete literal formula in the public type.",
"Both guard inlets x/y are arbitrary Nat values, with no extra carry or bound premise.",
"All four input rows D/U/R/Q are admissible of the same width; S needs no separate admissibility premise.",
"Only the original current maps and the next D->U/U->R maps are required. No next R->Q or Q->S map is assumed.",
"The strict i+1<L premise supplies every following reflected equation internally;0<i supplies the current growing Q equation.",
"The current D10 and next D10 facts force current nextLowD1 and nextBackD1, hence U_i1.",
"The same next D map leaves its after-carry free and proves U_next=1+afterD<=2.",
"That necessary upper bound forces reflectedU_next0, giving R_i2.",
"The same next U map gives R_next<=5 without fixing either next-after U or R reflected bit.",
"The R upper bound forces reflectedR_next0, giving Q_i5.",
"Current Q admissibility forces reflectedQ_i0 and nextLowQ_i0.",
"The growing Q equation with previousQ17/previousBack1 forces the SAME S_i13.",
"Residue13%5=3 rejects every current guard disjunct independently of both arbitrary inlets.",
"Seven new scalar contracts are checked from their source statements over complete domains, with explicit all-Nat linear certificates proving every finite bound.",
"Four physical helper declarations are literal baeb copies; no older source suite, producer, graph or census is rerun.",
"Every used projection and complete theorem call is checked, and next indices are rewritten by one explicit i+1+1=i+2 equality.",
"No original actual24 source, caller, witness, native status or branch admission is changed by this generic source packet."
);
return U.json({schema:"p196-support239-author-report-v1",status:"AUTHOR_CHECKED_SOURCE_ONLY_UNCOMPILED",source:I.source.pin,audit:I.audit.pin,checks:checks.length,findings:findings.length,check_results:checks,findings_detail:findings,arity:32,source_axiom_queries:1,audit_axiom_queries:1,scalar_contracts:scalarRecords,guard_certificate:{residue:3,cases:residueCertificate,x_unbounded:true,y_unbounded:true},call_records:callRecords.sort((a,b)=>a.position-b.position),projection_records:projectionRecords,typed_local_equations:typed,source_corrections:0,audit_corrections:0,reviewer_corrections:[],activity:I.activity});
