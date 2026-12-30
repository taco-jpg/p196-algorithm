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


const checks=[],eq=(a,b,label)=>{if(JSON.stringify(a)!==JSON.stringify(b))throw Error(label);checks.push({label,pass:true});},ok=(v,label)=>{if(!v)throw Error(label);checks.push({label,pass:true});};
const s=input.raws.source,a=input.raws.audit,p=input.raws.parent,m=JSON.parse(input.raws.metadata),name="three_profile_next_column_bound",mod="P196.Direct196Nongrowth.ThreeProfileNextColumnBound";
for(const[k,v]of Object.entries(input.raws))eq(H.textPin(v),input.pins[k],"whole "+k);
eq(H.textPin(s).git_blob,"1d0b384d2ee872a4602e32e1aa273df64a869bc8","source frozen");
eq(H.textPin(a).git_blob,"73bd8e81717eb216afab1b21beae5fa0f5553914","audit frozen");
eq(H.textPin(p).git_blob,"b13f298acc765eb46ca97714cb43e608b5319561","parent frozen");
for(const n of["back_bit","nongrowing_balance","column_constraints"])eq(bareDecl(s,n),bareDecl(p,n),"literal "+n);
const sig=U.signature(s,name),as=U.signature(a,"audit_"+name),body=bareDecl(s,name);
eq(sig.names.length,18,"full18");eq(sig.source_type,as.source_type,"full audit type");eq(sig.source_type,m.complete_type,"metadata type");
const intended=[
["d u r","Nat → Nat"],["L j","Nat"],["hd","Admissible L d"],["hu","Admissible L u"],["hr","Admissible L r"],["hj","j<L"],["hDNG","carry d L=0"],["hUNG","carry u L=0"],["hDU","nextColumns d L j=u j"],["hUR","nextColumns u L j=r j"],["hDLow","carry d j=0"],["hULow","carry u j=0"],["hRLow","carry r j=1"],["hDBack","backCarry d L j=1"],["hNotBoth","¬(backCarry u L j=1 ∧ backCarry r L j=1)"]];
const groups=gs(sig);eq(groups.length,intended.length,"all binder groups");groups.forEach((g,j)=>{eq(g.names,intended[j][0].split(" "),"names"+j);eq(g.type.replace(/\s/g,""),intended[j][1].replace(/\s/g,""),"type"+j);});
const fields=flatten(tree(sig.returnType));eq(fields.length,3,"three top fields");eq(canon(fields[0]),canon("9≤d j"),"lower9");eq(canon(fields[1]),canon("d j≤17"),"upper17");
const branch=tree(fields[2]);eq(branch.op,"implies","conditional");eq(canon(branch.l.raw),canon("d j=17"),"D17 consequent premise");
const expected=["backCarry d L (j+1)=0","u j=14","carry d (j+1)=1","carry u (j+1)=1","backCarry u L j=1","backCarry r L j=0","r j=8+backCarry u L (j+1)","carry r (j+1)=backCarry u L (j+1)","backCarry u L (j+1)+backCarry r L (j+1)≤1","8≤r j","r j≤9"];
const actual=flatten(branch.r);eq(actual.length,11,"eleven fields");actual.forEach((f,j)=>eq(canon(f),canon(expected[j]),"field"+j));
const calls=[["hDC","column_constraints",["d","L","j","hd","hj"]],["hUC","column_constraints",["u","L","j","hu","hj"]],["hRC","column_constraints",["r","L","j","hr","hj"]],["eD","nongrowing_balance",["d","L","j","hd","hj","hDNG"]],["eU","nongrowing_balance",["u","L","j","hu","hj","hUNG"]]];
let argc=0;for(const[out,fn,args]of calls){const marker="  have "+out+" := "+fn+" ",i=body.indexOf(marker);ok(i>=0,"call"+out);const got=terms(body.slice(i+marker.length,body.indexOf("\n",i)));eq(got.length,U.signature(s,fn).names.length,"arity"+out);got.forEach((v,j)=>eq(v,args[j],"operand"+out+"."+j));argc+=got.length;}eq(argc,27,"all27");
const am="  exact "+mod+"."+name;eq(terms(a.slice(a.indexOf(am)+am.length,a.indexOf("\n\n#print"))),sig.names,"all18 audit operands");
ok(body.includes("rw [hDU] at eD")&&body.includes("rw [hUR] at eU"),"both SAME rewrites");
ok(body.includes("exact hNotBoth ⟨hUBack,hRBack⟩"),"forbidden pair contradiction");
ok(body.includes("refine ⟨hLower,hUpper,?_⟩\n  intro hSeventeen"),"D17 stays conditional");
eq(body.slice(body.lastIndexOf("  exact ⟨")).replace(/\s/g,""),"exact ⟨hDNextBack,hUFourteen,hDNextLow,hUNextLow,hUBack,hRBack,hRProfile,hRNextLow,hNextBackSum,(by omega),hRSmall⟩".replace(/\s/g,""),"all11 proofs");
for(const[label,raw]of[["source",s],["audit",a]]){ok(!/\b(?:sorry|admit|axiom|unsafe|native_decide)\b/.test(raw.replace(/\/-[\s\S]*?-\//g,"")),"no holes"+label);eq([...raw.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),[mod+"."+name],"query"+label);ok(raw.includes("open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization"),"opens"+label);}
eq([...s.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]),[name],"sole public");eq([...s.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.Foundations.LychrelDigitSums"],"Foundation only");eq([...a.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[mod],"audit import");

const C=n=>clean({$:n}),V=n=>({[n]:1}),add=(...xs)=>xs.reduce(plus,{}),sub=(a,b)=>plus(a,scale(b,-1)),ranges={a:[0,1],b:[0,1],c:[0,1]},steps=[];
function interval(p){let lo=p.$||0,hi=lo;for(const[k,v]of Object.entries(p)){if(k==="$")continue;const z=ranges[k];if(!z)throw Error("unknown scalar "+k);lo+=v*(v<0?z[1]:z[0]);hi+=v*(v<0?z[0]:z[1]);}return[lo,hi];}
function quotient(label,p,n){const[lo,hi]=interval(p);eq([Math.max(0,Math.ceil((lo-9)/10)),Math.floor(hi/10)],[n,n],"quotient "+label);steps.push({label,numerator:p,interval:[lo,hi],carry:n});return C(n);}
const lower=add(form(ast("10≤D+a")),form(ast("a≤1")));eq(lower,clean({D:1,$:-9}),"D>=9 exact certificate");
const CD18=quotient("D18.lower",C(18),1),U18=sub(add(C(36),V("a")),scale(add(CD18,C(1)),10));eq(U18,clean({$:16,a:1}),"D18 U identity");
const CU18=quotient("D18.Ulower",U18,1),BU18=quotient("D18.Uback",add(U18,V("b")),1),R18=sub(add(scale(U18,2),V("b")),scale(add(CU18,BU18),10));eq(R18,clean({$:12,a:2,b:1}),"D18 R identity");
const BR18=quotient("D18.Rback",add(R18,V("c")),1);eq([BU18,BR18],[C(1),C(1)],"D18 forbidden pair");
const CD17=quotient("D17.lower",C(17),1),U17=sub(add(C(34),V("a")),scale(add(CD17,C(1)),10));eq(U17,clean({$:14,a:1}),"D17 U identity");
const CU17=quotient("D17.Ulower",U17,1),BU17=quotient("D17.Uback",add(U17,V("b")),1);eq(BU17,C(1),"D17 Uback1 forces Rback0 via not-both");
const R17=sub(add(scale(U17,2),V("b")),scale(add(CU17,BU17),10));eq(R17,clean({$:8,a:2,b:1}),"D17 R identity");
const residual=sub(C(9),add(R17,V("c")));eq(residual,clean({$:1,a:-2,b:-1,c:-1}),"Rback0 residual");
const aUpper=add(residual,V("b"),V("c"));eq(aUpper,clean({$:1,a:-2}),"2a<=1 from nonnegative b,c");eq(Math.floor(1/2),0,"a=0 by Nat");
const Ufixed=clean(Object.fromEntries(Object.entries(U17).filter(([k])=>k!=="a"))),Rfixed=clean(Object.fromEntries(Object.entries(R17).filter(([k])=>k!=="a")));
eq(Ufixed,C(14),"U14");eq(Rfixed,clean({$:8,b:1}),"R8+b");
const nextConstraint=sub(C(9),add(Rfixed,V("c")));eq(nextConstraint,form(ast("b+c≤1")),"following sum<=1");
const lowerRound=add(form(ast("9+b≤10*k+9")),scale(form(ast("b≤1")),9)),upperRound=add(form(ast("10*k≤9+b")),scale(V("b"),9));
eq(lowerRound,clean({$:9,k:10,b:-10}),"integer lower k-b certificate");eq(upperRound,clean({$:9,b:10,k:-10}),"integer upper k-b certificate");eq(Math.ceil(-9/10),0,"rounding gives k=b");
eq(interval(Rfixed),[8,9],"R range");eq(steps.length,7,"seven quotient certificates");
eq(canon(U.signature(s,"nongrowing_balance").returnType),canon("nextColumns q L i+10*(carry q (i+1)+backCarry q L i)=2*q i+carry q i+backCarry q L (i+1)"),"literal NG formula");
const cp=flatten(tree(U.signature(s,"column_constraints").returnType));
for(const[j,t]of[[5,"10*carry q (i+1)≤q i+carry q i"],[6,"q i+carry q i≤10*carry q (i+1)+9"],[7,"10*backCarry q L i≤q i+backCarry q L (i+1)"],[8,"q i+backCarry q L (i+1)≤10*backCarry q L i+9"]])eq(canon(cp[j]),canon(t),"literal scalar inlet"+j);
const findings=["Full18 caller type is exact; D17 is a returned conditional, not an added premise.","Three literal helpers reused;five calls27 operands and18 audit operands checked.","D>=9 comes from reflected-one and next-bit bound.","D18 forces both forbidden reflected carries through unbounded quotient certificates.","D17 gives next D bit zero from2a<=1, then U14/R8+b.","Two exact integral-rounding certificates force the following R lower carry equal to b.","All11 correlated fields retain b+c<=1 without fixing the remaining bits.","No future guard, finite enumeration, actual196 occurrence, whole-case closure or native execution."];
return{schema:"p196-three-profile-next-column-author-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",source:H.textPin(s),audit:H.textPin(a),checks,check_count:checks.length,findings,finding_count:findings.length,full_arity:18,conditional_fields:11,helper_calls:5,helper_arguments:27,scalar_certificate:{free_bits:ranges,lower,D18:{U18,R18,BU18,BR18},D17:{U17,R17,residual,aUpper,Ufixed,Rfixed,nextConstraint,lowerRound,upperRound},quotient_steps:steps,method:"unbounded Nat affine identities plus exact integral rounding; no enumeration"},source_edits:0,audit_edits:0,native:0,old_proof_replays:0};
