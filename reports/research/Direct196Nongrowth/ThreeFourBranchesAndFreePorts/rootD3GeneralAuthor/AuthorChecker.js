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
function tokens(s){const out=[],re=/\s*(→|∧|∨|≤|≥|≠|=|<|>|\+|-|\*|%|\(|\)|[A-Za-z_][A-Za-z0-9_'.]*|[0-9]+)/y;let i=0;while(i<s.length){if(!s.slice(i).trim())break;re.lastIndex=i;const m=re.exec(s);if(!m)throw Error("token "+s.slice(i));out.push(m[1]);i=re.lastIndex;}return out;}
const bp={"→":0,"∨":1,"∧":2,"=":3,"≤":3,"≥":3,"≠":3,"<":3,">":3,"+":4,"-":4,"*":5,"%":5};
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


const checks=[],findings=[],eq=(a,b,label)=>{if(JSON.stringify(a)!==JSON.stringify(b))throw Error(label+" mismatch");checks.push({label,pass:true});},ok=(v,label)=>{if(!v)throw Error(label);checks.push({label,pass:true});};
const s=input.raws.source,a=input.raws.audit,parent=input.raws.parent,m=JSON.parse(input.raws.metadata);
const module="P196.Direct196Nongrowth.ElevenThreeFreePorts",endpoint="eleven_three_free_port_profile";
for(const[k,raw]of Object.entries(input.raws))eq(H.textPin(raw),input.pins[k],"whole input "+k);
eq(H.textPin(s).git_blob,"b13f298acc765eb46ca97714cb43e608b5319561","first frozen source");
eq(H.textPin(a).git_blob,"9c076b31eb961657c8cbfa29abf3903c8d47cff0","first frozen audit");
eq(H.textPin(parent).git_blob,"4700c958049c3935280600aa27e518f243ef116c","selected helper parent");
eq(H.textPin(input.raws.foundation).git_blob,"8a865176625283648a8a20dd2411ed77670eb0a2","accepted Foundation source");
const helperNames=["back_bit","growing_balance","nongrowing_balance","column_constraints"];
for(const name of helperNames)eq(bareDecl(s,name),bareDecl(parent,name),"literal helper "+name);
const sig=U.signature(s,endpoint),asig=U.signature(a,"audit_"+endpoint),body=bareDecl(s,endpoint);
eq(sig.names.length,30,"full30 arity");eq(sig.source_type,asig.source_type,"full literal imported audit type");
eq(sig.names,m.arguments,"metadata every argument");eq(sig.source_type,m.complete_type,"metadata whole type");
const expectedGroups=[
["d u r q s","Nat → Nat"],["L i","Nat"],["hd","Admissible L d"],["hu","Admissible L u"],
["hr","Admissible L r"],["hq","Admissible L q"],["hi0","0<i"],["hi","i<L"],
["hDNG","carry d L=0"],["hUNG","carry u L=0"],["hRNG","carry r L=0"],["hQGrow","carry q L=1"],
["hDUPrev","nextColumns d L (i-1)=u (i-1)"],["hDU","nextColumns d L i=u i"],
["hURPrev","nextColumns u L (i-1)=r (i-1)"],["hUR","nextColumns u L i=r i"],
["hRQPrev","nextColumns r L (i-1)=q (i-1)"],["hRQ","nextColumns r L i=q i"],
["hQS","nextColumns q L i=s i"],["hDPrev","d (i-1)=11"],["hDCurrent","d i=3"],
["hDNextBack","backCarry d L (i+1)=1"],["hDLowPrev","carry d (i-1)=0"],
["hULowPrev","carry u (i-1)=0"],["hRLowPrev","carry r (i-1)=1"]];
const groups=gs(sig);eq(groups.length,expectedGroups.length,"exact premise groups");
groups.forEach((g,j)=>{eq(g.names,expectedGroups[j][0].split(" "),"binder group "+j);eq(canon(g.type),canon(expectedGroups[j][1]),"premise group "+j);});
const expectedResults=[
"u (i-1)=2","u i=8","r (i-1)=4","r i=16+backCarry u L (i+1)","q (i-1)=10",
"q i=12+2*backCarry u L (i+1)+backCarry r L (i+1)",
"s i=4+2*backCarry u L (i+1)+backCarry r L (i+1)","4≤s i","s i≤7",
"backCarry u L (i+1)≤1","backCarry r L (i+1)≤1",
"carry d i=1","carry d (i+1)=0","backCarry d L i=0",
"carry u i=0","carry u (i+1)=0","backCarry u L i=0",
"carry r i=0","carry r (i+1)=1","backCarry r L i=1",
"carry q i=1","carry q (i+1)=1","backCarry q L i=1"];
const resultFields=flatten(tree(sig.returnType));eq(resultFields.length,23,"all23 result fields");
resultFields.forEach((f,j)=>eq(canon(f),canon(expectedResults[j]),"result field "+j));
const auditMarker="  exact "+module+"."+endpoint;
const auditArgs=terms(a.slice(a.indexOf(auditMarker)+auditMarker.length,a.indexOf("\n\n#print")));
eq(auditArgs,sig.names,"all30 imported audit arguments");
const calls=[
["hDP","column_constraints",["d","L","(i-1)","hd","hPrev"]],
["hDC","column_constraints",["d","L","i","hd","hi"]],
["hUP","column_constraints",["u","L","(i-1)","hu","hPrev"]],
["hUC","column_constraints",["u","L","i","hu","hi"]],
["hRP","column_constraints",["r","L","(i-1)","hr","hPrev"]],
["hRC","column_constraints",["r","L","i","hr","hi"]],
["hQP","column_constraints",["q","L","(i-1)","hq","hPrev"]],
["hQC","column_constraints",["q","L","i","hq","hi"]],
["eDP","nongrowing_balance",["d","L","(i-1)","hd","hPrev","hDNG"]],
["eDC","nongrowing_balance",["d","L","i","hd","hi","hDNG"]],
["eUP","nongrowing_balance",["u","L","(i-1)","hu","hPrev","hUNG"]],
["eUC","nongrowing_balance",["u","L","i","hu","hi","hUNG"]],
["eRP","nongrowing_balance",["r","L","(i-1)","hr","hPrev","hRNG"]],
["eRC","nongrowing_balance",["r","L","i","hr","hi","hRNG"]],
["eQC","growing_balance",["q","L","i","hq","hi0","hi","hQGrow"]]];
let argc=0;
for(const [out,name,args]of calls){
 const marker="  have "+out+" := "+name+" ",at=body.indexOf(marker);
 ok(at>=0,"call exists "+out);
 const got=terms(body.slice(at+marker.length,body.indexOf("\n",at)));
 eq(got.length,U.signature(s,name).names.length,"complete callee arity "+out);
 got.forEach((v,j)=>eq(v,args[j],"argument "+out+"."+j));argc+=got.length;
}
eq(calls.length,15,"fifteen helper calls");eq(argc,83,"eighty-three helper arguments");
ok(body.includes("have hPrev : i-1<L := by omega"),"previous room derived internally");
ok(body.includes("have hStep : i-1+1=i := by omega"),"positive index predecessor identity");
ok(body.includes("simp only [hStep] at hDP hUP hRP hQP"),"previous port equations normalize same index");
for(const [map,e,prev]of [["hDUPrev","eDP",true],["hDU","eDC",false],["hURPrev","eUP",true],["hUR","eUC",false],["hRQPrev","eRP",true],["hRQ","eRC",false],["hQS","eQC",false]])
 ok(body.includes("rw ["+map+(prev?",hStep":"")+"] at "+e),"exact SAME map rewrite "+e);
const cp=flatten(tree(U.signature(s,"column_constraints").returnType));
eq(canon(cp[4]),canon("backCarry q L (i+1)≤1"),"bit projection fifth field");
ok(body.includes("hUC.2.2.2.2.1,hRC.2.2.2.2.1"),"both free-bit proof projections");
const finalMatch=/refine ⟨hUPrev,hUCurrent,hRPrev,hRCurrent,hQPrev,hQCurrent,hSCurrent,([\s\S]*?)⟩ <;> omega/.exec(body);
ok(!!finalMatch,"complete final constructor");
const actualFields=("hUPrev,hUCurrent,hRPrev,hRCurrent,hQPrev,hQCurrent,hSCurrent,"+finalMatch[1]).split(",").map(x=>x.trim());
const expectedProofs=["hUPrev","hUCurrent","hRPrev","hRCurrent","hQPrev","hQCurrent","hSCurrent","?_","?_","hUC.2.2.2.2.1","hRC.2.2.2.2.1","hDPorts.1","hDPorts.2.1","hDPorts.2.2.1","hUPorts.1","hUPorts.2.1","hUPorts.2.2.1","hRPorts.1","hRPorts.2.1","hRPorts.2.2.1","hQPorts.1","hQPorts.2.1","hQPorts.2.2.1"];
eq(actualFields,expectedProofs,"all23 final constructor proofs");
for(const [role,raw]of [["source",s],["audit",a]]){
 const stripped=raw.replace(/\/-[\s\S]*?-\//g,"");
 ok(!/\b(?:sorry|admit|axiom|unsafe|native_decide)\b/.test(stripped),"no holes or untrusted shortcut "+role);
 eq([...raw.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),[module+"."+endpoint],"single exact axiom query "+role);
 ok(raw.includes("open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization"),"complete namespace opens "+role);
}
eq([...s.matchAll(/^theorem ([A-Za-z0-9_]+)/gm)].map(x=>x[1]),[endpoint],"sole public declaration");
eq([...s.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.Foundations.LychrelDigitSums"],"Foundation-only import");
eq([...a.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[module],"audit sole import");
const scalarHistory=[];
const C=n=>clean({$:n}),V=v=>({[v]:1}),add=(...xs)=>xs.reduce(plus,{}),sub=(x,y)=>plus(x,scale(y,-1));
const ranges={x:[0,1],y:[0,1],z:[0,1],w:[0,1]};
function interval(p){let lo=p.$||0,hi=lo;for(const[k,v]of Object.entries(p)){if(k==="$")continue;if(!(k in ranges))throw Error("unbounded unknown "+k);const[a,b]=ranges[k];lo+=v*(v<0?b:a);hi+=v*(v<0?a:b);}return[lo,hi];}
function forcedCarry(label,p,expected){
 const [lo,hi]=interval(p),lower=Math.max(0,Math.ceil((lo-9)/10)),upper=Math.floor(hi/10);
 eq([lower,upper],[expected,expected],"all-Nat carry interval "+label);
 scalarHistory.push({label,numerator:p,range:[lo,hi],constraints:"10*k≤numerator≤10*k+9",forced_carry:expected});
 return C(expected);
}
function row(label,previous,current,lowPrevious,nextBack,expected){
 const low=forcedCarry(label+".lowCurrent",add(previous,lowPrevious),expected[0]);
 const lowNext=forcedCarry(label+".lowNext",add(current,low),expected[1]);
 const back=forcedCarry(label+".backCurrent",add(current,nextBack),expected[2]);
 const backPrev=forcedCarry(label+".backPrevious",add(previous,back),expected[3]);
 return{previous,current,lowPrevious,low,lowNext,backPrev,back,nextBack};
}
function nextNG(v){
 return{substituted_previous:sub(add(scale(v.previous,2),v.lowPrevious,v.back),scale(add(v.low,v.backPrev),10)),
 substituted_current:sub(add(scale(v.current,2),v.low,v.nextBack),scale(add(v.lowNext,v.back),10))};
}
const D=row("D",C(11),C(3),C(0),C(1),[1,0,0,1]),DU=nextNG(D);
eq(DU.substituted_previous,C(2),"unbounded D→U previous identity");eq(DU.substituted_current,C(8),"unbounded D→U current identity");
const UU=row("U",DU.substituted_previous,DU.substituted_current,C(0),V("x"),[0,0,0,0]),UR=nextNG(UU);
eq(UR.substituted_previous,C(4),"unbounded U→R previous identity");eq(UR.substituted_current,clean({$:16,x:1}),"unbounded U→R current identity");
const R=row("R",UR.substituted_previous,UR.substituted_current,C(1),V("y"),[0,1,1,0]),RQ=nextNG(R);
eq(RQ.substituted_previous,C(10),"unbounded R→Q previous identity");eq(RQ.substituted_current,clean({$:12,x:2,y:1}),"unbounded R→Q current identity");
const Q=row("Q",RQ.substituted_previous,RQ.substituted_current,V("z"),V("w"),[1,1,1,1]);
const S=sub(add(Q.current,Q.previous,Q.low,Q.back),scale(add(Q.lowNext,Q.backPrev),10));
eq(S,clean({$:4,x:2,y:1}),"unbounded growing Q→S identity");
eq(interval(S),[4,7],"all-Nat output range");
eq(scalarHistory.length,16,"sixteen exact carry quotient certificates");
const NG=U.signature(s,"nongrowing_balance").returnType,G=U.signature(s,"growing_balance").returnType;
eq(canon(NG),canon("nextColumns q L i+10*(carry q (i+1)+backCarry q L i)=2*q i+carry q i+backCarry q L (i+1)"),"scalar model bound to literal NG equation");
eq(canon(G),canon("nextColumns q L i+10*(carry q (i+1)+backCarry q L (i-1))=q i+q (i-1)+carry q i+backCarry q L i"),"scalar model bound to literal growing equation");
findings.push(
"All30 original inputs and all23 correlated conclusion fields are retained literally in the imported audit.",
"Four helper declarations are copied literally from selected4700; helper proofs are reused without prior-suite replay.",
"Fifteen helper applications supply every one of83 operands at the exact SAME row and index.",
"The i−1 room and predecessor normalization are internal consequences of0<i and i<L.",
"Seven local SAME map equations transport every previous/current nongrowing edge and the current growing edge.",
"Sixteen carry values follow from exact integer quotient intervals over bounded free bits; no finite enumeration, search cap or guessed port.",
"Seven transformed coefficient identities are verified symbolically for unbounded natural variables.",
"Next reflected U and R remain independent bit variables; next D coefficient and all guards remain absent.",
"Q previous lower and Q next reflected carry are free bits and do not appear in the final coefficient identity.",
"The complete final constructor preserves all23 fields including exact bit and carry projections.",
"Complete namespace openings and Foundation-only imports are explicit; observed native axioms remain unavailable.",
"This author source review is not Lean compilation, an actual196 attachment, or a global P196 closure.");
return{schema:"p196-eleven-three-free-ports-author-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",source:H.textPin(s),audit:H.textPin(a),checks,check_count:checks.length,findings,finding_count:findings.length,full_arity:30,result_fields:23,helper_calls:15,helper_arguments:83,scalar_certificate:{method:"symbolic affine identities plus exact Nat quotient intervals",free_bits:ranges,rows:{D,U:UU,R,Q},transforms:{DU,UR,RQ,S},carry_steps:scalarHistory,finite_enumeration:false},native:0,source_edits:0,audit_edits:0,old_proof_replays:0};
