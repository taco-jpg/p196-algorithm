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
const s=input.raws.source,a=input.raws.audit,o=input.raws.original,strong=input.raws.stronger,m=JSON.parse(input.raws.metadata),name="nongrowing_maximum_one_back_nine_impossible",module="P196.Direct196Nongrowth.GrowingNineMaximumOutputObstruction";
for(const[k,v]of Object.entries(input.raws)){eq(H.textPin(v),input.pins[k],"whole input "+k);}
eq(H.textPin(s).git_blob,"16f43cfab1823d54cd1397546d5d4fdd96ab6323","selected source");
eq(H.textPin(a).git_blob,"970fcebfbbe67dc9fe7b91d132ce8a8dba5cd0a7","selected audit");
eq(H.textPin(o).git_blob,"862c1afd36919ff90206ee891d097c1ffd8fae9d","original source");
eq(H.textPin(strong).git_blob,"a75a1351381186626dc2e147648edfba9d6a1e42","stronger source");
eq(H.textPin(input.raws.foundation).git_blob,"8a865176625283648a8a20dd2411ed77670eb0a2","Foundation source");
eq(input.reuse.raw35_peer,"300e5e8ba3368fd521290162e5a9c5d3715bb53e","original peer reused");
eq(input.reuse.strong28_peer,"39547e8c01e5ecf446878ece86ef321b93ad7269","stronger peer reused");
for(const n of["back_bit","nongrowing_balance"])eq(bareDecl(s,n),bareDecl(o,n),"literal reused helper "+n);
let forward=bareDecl(o,"sixteen_fourteen_one_back_nine_impossible");
for(const p of input.patches){eq(U.count(forward,p.old),1,"unique edit "+p.label);forward=forward.replace(p.old,p.replacement);}
eq(forward,bareDecl(s,name),"complete forward declaration");
let inverse=bareDecl(s,name);
for(const p of input.patches.slice().reverse()){eq(U.count(inverse,p.replacement),1,"unique inverse "+p.label);inverse=inverse.replace(p.replacement,p.old);}
eq(inverse,bareDecl(o,"sixteen_fourteen_one_back_nine_impossible"),"complete inverse declaration");
const ns=U.signature(s,name),os=U.signature(o,"sixteen_fourteen_one_back_nine_impossible"),as=U.signature(a,"audit_"+name);
eq(ns.names.length,16,"full sixteen arguments");
eq(os.names.length,17,"original seventeen arguments");
eq(ns.source_type,as.source_type,"literal full audit type");
eq(ns.source_type,m.complete_type,"metadata complete type");
eq(ns.names,m.arguments,"metadata complete arguments");
eq(ns.returnType,"False","public conclusion");
const ng=gs(ns),og=gs(os);
eq(ng.length+1,og.length,"exact one-premise decrease");
for(let i=0;i<ng.length-1;i++)eq(ng[i],og[i],"retained premise group "+i);
eq(ng.at(-1),{names:["hMaximum"],type:"v i+18=2*s i"},"only new hypothesis");
const auditCall=a.slice(a.indexOf("  exact "+module+"."+name)+("  exact "+module+"."+name).length,a.indexOf("\n\n#print"));
eq(terms(auditCall),ns.names,"all sixteen audit arguments");
eq([...s.matchAll(/^theorem ([A-Za-z0-9_]+)/gm)].map(x=>x[1]),[name],"sole public");
eq([...s.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.Direct196Nongrowth.GrowingPreviousNineOneBackInlet"],"sole source import");
eq([...a.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[module],"sole audit import");
for(const [label,raw]of[["source",s],["audit",a]]){ok(!/\b(?:sorry|admit|axiom|unsafe)\b/.test(raw.replace(/\/-[\s\S]*?-\//g,"")),"no holes "+label);eq([...raw.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),[module+"."+name],"exact query "+label);}
const scalar=U.signature(s,"maximum_output_ports_one");
eq(scalar.names,["x","y","w","a","c","ha","hc","hEdge","hMaximum"],"scalar nine arguments");
eq(scalar.returnType,"a=1 ∧ c=1","scalar conclusion");
const sg=gs(scalar);
eq(sg[1],{names:["ha"],type:"a≤1"},"scalar a bound");
eq(sg[2],{names:["hc"],type:"c≤1"},"scalar c bound");
eq(sg[3],{names:["hEdge"],type:"y+10*w=2*x+a+c"},"scalar edge");
eq(sg[4],{names:["hMaximum"],type:"y+18=2*x"},"scalar maximum");
const newBody=bareDecl(s,name),scalarStart=newBody.indexOf("\n    maximum_output_ports_one");
const callText=newBody.slice(scalarStart+"\n    maximum_output_ports_one".length,newBody.indexOf("\n  have hPrevious",scalarStart));
const scalarArgs=terms(callText);
eq(scalarArgs,["(s i)","(v i)","(carry s (i+1)+backCarry s (N+1) i)","(carry s i)","(backCarry s (N+1) (i+1))","hCurrentLow","hNextBack","hGeneralEquation","hMaximum"],"all nine scalar arguments");
const substitution={x:"(s i)",y:"(v i)",w:"(carry s (i+1)+backCarry s (N+1) i)",a:"(carry s i)",c:"(backCarry s (N+1) (i+1))"};
const intended=["carry s i≤1","backCarry s (N+1) (i+1)≤1","v i+10*(carry s (i+1)+backCarry s (N+1) i)=2*s i+carry s i+backCarry s (N+1) (i+1)","v i+18=2*s i"];
sg.slice(1).forEach((g,i)=>eq(canon(U.replaceNames(g.type,substitution)),canon(intended[i]),"scalar substituted premise "+i));
eq(canon(U.replaceNames(scalar.returnType,substitution)),canon("carry s i=1 ∧ backCarry s (N+1) (i+1)=1"),"scalar substituted conclusion");
const E=form(ast(sg[3].type)),M=form(ast(sg[4].type)),R=plus(E,scale(M,-1)),ua=form(ast(sg[1].type)),uc=form(ast(sg[2].type));
eq(R,clean({w:10,a:-1,c:-1,$:-18}),"edge minus maximum exact relation");
const lower=plus(R,{a:1,c:1}),upper=plus(plus(ua,uc),scale(R,-1));
eq(lower,clean({w:10,$:-18}),"Nat lower bound by nonnegative a,c");
eq(upper,clean({w:-10,$:20}),"upper bound by two bit bounds");
eq([Math.ceil(18/10),Math.floor(20/10)],[2,2],"integer division forces w two");
const residual=plus(R,clean({w:-10,$:20}));
eq(residual,clean({a:-1,c:-1,$:2}),"relation after w two");
eq(plus(uc,scale(residual,-1)),clean({a:1,$:-1}),"a lower one");
eq(plus(ua,scale(residual,-1)),clean({c:1,$:-1}),"c lower one");
eq(ua,clean({a:-1,$:1}),"a upper one");
eq(uc,clean({c:-1,$:1}),"c upper one");
const strongName="previous_nine_zero_low_one_back_impossible",strongSig=U.signature(strong,strongName),marker="  exact P196.Direct196Nongrowth.GrowingPreviousNineOneBackInlet."+strongName;
const oldBody=bareDecl(o,"sixteen_fourteen_one_back_nine_impossible"),oldStrongCall=oldBody.slice(oldBody.indexOf(marker)),newStrongCall=newBody.slice(newBody.indexOf(marker));
eq(newStrongCall,oldStrongCall,"unchanged stronger14 application");
eq(terms(newStrongCall.slice(marker.length)).length,14,"all stronger14 arguments retained");
eq(strongSig.names.length,14,"stronger full14 interface");
ok(newBody.includes("simpa only [hSV] using hEquation"),"general equation uses only current SAME map");
ok(newBody.includes("hPrevious hBackPrevious hQLowNext hPorts.2"),"stronger next-back input from new port result");
findings.push(
"Full16 preserves the original room, admissibility, whole growing map, carries and current nongrowing output map.",
"Two fixed values16/14 are replaced only by v_i+18=2*s_i.",
"Both existing balance helpers are copied literally; their accepted/source-reviewed arguments are reused, not replayed.",
"The all-Nat certificate is an exact affine combination with integral rounding; no finite enumeration or solver search.",
"The nine-argument scalar application supplies the exact four required premises.",
"The existing stronger14 application is byte-identical at i+1.",
"The audit supplies every explicit argument and preserves the full conclusion.",
"Stronger28 native admission remains pending; this report is not Lean compilation.",
"No future guard, actual196 occurrence, branch closure or global conclusion is asserted.");
return{schema:"p196-growing-nine-maximum-output-author-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",source:H.textPin(s),audit:H.textPin(a),checks,check_count:checks.length,findings,finding_count:findings.length,scalar_certificate:{edge:E,maximum:M,relation:R,nat_lower:lower,bit_upper:upper,integer_interval:[2,2],residual,method:"unbounded Nat via exact integer affine identities"},full_arity:16,new_scalar_arguments:9,reused_stronger_arguments:14,old_proof_replays:0,native:0,source_edits:0,audit_edits:0};
