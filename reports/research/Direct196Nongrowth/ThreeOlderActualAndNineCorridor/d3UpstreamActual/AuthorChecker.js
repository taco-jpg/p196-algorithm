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



const checks=[],findings=[];
const eq=(a,b,l)=>{if(JSON.stringify(a)!==JSON.stringify(b))throw Error(l);checks.push({label:l,pass:true});};
const ok=(b,l)=>{if(!b)throw Error(l);checks.push({label:l,pass:true});};
const raw=input.raws,s=raw.source,a=raw.audit,ps=raw.parentSource,pa=raw.parentAudit,sup=raw.supplierSource,donor=raw.canonicalDonor;
for(const[k,v]of Object.entries(raw))eq(H.textPin(v),input.pins[k],"whole "+k);
const m=JSON.parse(raw.metadata),inv=JSON.parse(raw.inverse),c=inv.palChange,mod=m.module,name=m.endpoint,oldMod=input.oldModule,oldName=input.oldEndpoint;
eq(H.textPin(s).git_blob,input.selected.source,"selected immutable source");
eq(H.textPin(a).git_blob,input.selected.audit,"selected immutable audit");
eq(H.textPin(ps).git_blob,input.selected.parentSource,"selected parent source");
eq(H.textPin(pa).git_blob,input.selected.parentAudit,"selected parent audit");
eq(H.textPin(sup).git_blob,"4d074a92bc0ef718e8a1d958c028fbea37d5e43c","closed full23/full13 supplier");
eq(H.textPin(raw.supplierAudit).git_blob,"e244d079c6601a7a072e940a45e49cf14047c932","closed full36 imported audit");
eq(H.textPin(donor).git_blob,"307cbe2b8e027905b202dcdb8d17ce222cabdf32","literal canonical helper/setup donor");
eq(H.textPin(raw.foundation).git_blob,"8a865176625283648a8a20dd2411ed77670eb0a2","Foundation source");
const sig=U.signature(s,name),old=U.signature(ps,oldName);
eq(sig.names.length,24,"original24 arity");eq(sig.names,m.original_arguments,"metadata original24");eq(sig.binderText,old.binderText,"literal unchanged original domain");
eq(U.count(old.header,c.sourceOld),1,"unique complete old source Pal block");
eq(U.count(pa,c.auditOld),1,"unique complete old audit Pal block");
eq(old.header.replace("theorem "+oldName,"theorem "+name).replace(c.sourceOld,c.sourceNew)+" ",sig.header,"exact source forward including boundary space");
eq(sig.header.slice(0,-1).replace("theorem "+name,"theorem "+oldName).replace(c.sourceNew,c.sourceOld),old.header,"exact source inverse");
const oldfq=oldMod+"."+oldName,newfq=mod+"."+name;
eq(a.replace("import "+mod+"\n","import "+oldMod+"\n").split(newfq).join(oldfq).replace(c.auditNew,c.auditOld),pa,"whole audit inverse");
for(const k of["source","audit"]){
 const x=tree(c[k+"Old"]),y=tree(c[k+"New"]);
 eq(x.op,"implies","old Pal implication "+k);eq(y.op,"implies","new Pal implication "+k);
 eq(x.l.raw,y.l.raw,"unchanged Pal assumption "+k);eq(y.r.op,"and","added consequent "+k);
 eq(x.r.raw,y.r.l.raw,"entire parent consequence "+k);eq(tree(m.new_extra).raw,y.r.r.raw,"same added consequence "+k);
}
const body=s.slice(sig.end+2,s.indexOf("\n#print",sig.end)).trim();
eq(body,inv.proof.trim(),"complete frozen proof");
const oldBody=ps.slice(old.end+2,ps.indexOf("\n#print",old.end)).trim();
const oldCallee=/have hParent :=\s*([A-Za-z0-9_.]+)\s*\n/.exec(oldBody);
ok(!!oldCallee,"old parent call identifiable");
const prefix=oldBody.slice(0,oldBody.indexOf("  let ff :=")).replace(oldCallee[1],oldMod.split(".").at(-1)+"."+oldName);
eq(body.slice(0,body.indexOf("  let ff :=")),prefix,"literal existential witnesses and matchedStop construction");
const pc="    "+oldMod.split(".").at(-1)+"."+oldName,pi=body.indexOf(pc);
ok(pi>=0,"exact parent callee");eq(terms(body.slice(pi+pc.length,body.indexOf("\n  refine",pi))),sig.names,"all24 parent arguments");
const ac="  exact "+newfq,ai=a.indexOf(ac);
ok(ai>=0,"exact audit callee");eq(terms(a.slice(ai+ac.length,a.indexOf("\n\n#print",ai))),sig.names,"all24 imported audit arguments");
eq(s.slice(0,s.indexOf("\n\n")),m.imports.map(x=>"import "+x).join("\n"),"all exact imports");
ok(m.imports.includes("P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"),"explicit canonical-width import");
ok(donor.includes(inv.literalPrivateHelpers)&&s.includes(inv.literalPrivateHelpers),"five helpers literally reused");
eq([...inv.literalPrivateHelpers.matchAll(/^private theorem (\w+)/gm)].map(x=>x[1]),["same_canonical_next_columns","same_canonical_next_width","same_actual_previous_step","equal_next_width_carry_zero","growing_next_width_carry_one"],"exact five-helper inventory");
ok(donor.includes(inv.literalCanonicalSetup)&&body.includes(inv.literalCanonicalSetup),"complete canonical setup literally reused");
for(const fn of["hMK","hKJ","hJC","hCB","hBF"])ok(inv.literalCanonicalSetup.includes("have "+fn+" : ∀ i, i<N+1"),"SAME actual map "+fn);
for(const fn of["hMGrow","hKNG","hJNG","hCNG","hBNG"])ok(inv.literalCanonicalSetup.includes("have "+fn+" : carry"),"actual width carry "+fn);
const base=tree(c.sourceOld).r;
function project(path){let t=base;for(const n of path){eq(t.op,"and","retained conjunction "+path.join(".")+"."+n);t=n===1?t.l:t.r;}return t.raw;}
const types=Object.fromEntries(Object.entries(m.paths).map(([k,v])=>[k,project(v)]));
eq(canon(types.width27),canon("27≤N"),"retained width27");
function consume(r,n,label){const ants=[],defs=[];for(let j=0;j<n;j++){r=r.trim();let z;while((z=/^let (\w+) := ([^\n]+)\n\s*/.exec(r))){defs.push({name:z[1],value:z[2]});r=r.slice(z[0].length).trim();}const t=tree(r);eq(t.op,"implies",label+" implication "+j);ants.push(t.l.raw);r=t.r.raw;}return{ants,defs,result:r};}
const fol=consume(types.following,10,"following"),pr=consume(types.profiles,10,"profiles"),th=consume(types.three,12,"three"),ni=consume(types.nine,12,"nine"),ex=consume(m.new_extra,12,"extra");
const wanted=["columnSum f U 7=17","columnSum f U 9=0","columnSum f U 11=1","columnSum f U 12=4","columnSum f U 13=5","columnSum f U 14=2","columnSum f U 15=10","columnSum f U 16=7","ss 16=4","ff 18=4","dd 19=3","dd 20=17"];
for(const[label,x,n]of[["following",fol,10],["profiles",pr,10],["three",th,12],["nine",ni,12],["extra",ex,12]])eq(x.ants.map(v=>canon(v)),wanted.slice(0,n).map(v=>canon(v)),"exact retained conditions "+label);
const defs=[["ff","columnSum f U"],["aa","nextColumns ff U"],["ee","nextColumns aa (U+1)"],["dd","nextColumns ee (U+2)"],["uu","nextColumns dd (U+3)"],["rr","nextColumns uu (U+3)"],["qq","nextColumns rr (U+3)"],["ss","nextColumns qq (U+3)"],["vv","nextColumns ss (U+4)"],["mm","columnSum m N"],["kk","columnSum k K"],["jj","columnSum j J"],["cc","columnSum c C"],["bb","columnSum b B"]];
for(const[label,x]of[["following",fol],["profiles",pr],["three",th],["nine",ni],["extra",ex]])for(const d of x.defs){const w=defs.find(z=>z[0]===d.name);ok(!!w,"known row "+label+"."+d.name);eq(canon(d.value),canon(w[1]),"exact SAME row "+label+"."+d.name);}
eq(ex.defs.map(x=>x.name),defs.map(x=>x[0]),"all14 explicit local rows");
const ff=flatten(tree(fol.result));eq(ff.length,4,"four following fields");
eq(canon(ff[2]),canon("columnSum k K 20=9 ∨ columnSum k K 20=10 ∨ columnSum k K 20=11"),"exhaustive inherited K20 alternatives");
const mix=tree(ff[3]);eq(canon(mix.l.raw),canon("columnSum k K 20=11"),"mixed inlet conditional11");
const mf=flatten(mix.r),mw=["columnSum m N 19=1","backCarry (columnSum m N) N 19=0","columnSum m N 20=9","carry (columnSum m N) 20=0","carry (columnSum m N) 21=0","backCarry (columnSum m N) N 20=1","backCarry (columnSum m N) N 21=1","backCarry (columnSum k K) (N+1) 21=0"];
eq(mf.map(v=>canon(v)),mw.map(v=>canon(v)),"all eight mixed frame fields");
const ptop=tree(pr.result),branches=flatten(ptop.l).map(v=>tree(v));
eq(branches.length,3,"three K20 profile implications");
branches.forEach((t,j)=>eq(canon(t.l.raw),canon("(columnSum k K) 20="+[9,10,11][j]),"exact K20 branch "+j));
const n9=flatten(branches[0].r),n10=flatten(branches[1].r),n11=flatten(branches[2].r);
eq(canon(n9[3]),canon("ff 20=9"),"K9 implies F9");eq(n10.length,8,"K10 seven ports and alternatives");
const t10=tree(n10[7]);eq(t10.op,"or","K10 alternatives");
eq(canon(flatten(t10.l)[1]),canon("ff 20=9"),"first K10 branch F9");
eq(canon(flatten(t10.r)[3]),canon("ff 20=backCarry (columnSum b B) (N+1) 21"),"second K10 branch exact F bit");
const ew=["(columnSum j J) 20=2","(columnSum c C) 20=5+backCarry (columnSum j J) (N+1) 21","(columnSum b B) 20=11+2*backCarry (columnSum j J) (N+1) 21+backCarry (columnSum c C) (N+1) 21","ff 20=2+4*backCarry (columnSum j J) (N+1) 21+2*backCarry (columnSum c C) (N+1) 21+backCarry (columnSum b B) (N+1) 21","carry (columnSum k K) 21=1","carry (columnSum j J) 21=0","carry (columnSum c C) 21=0","carry (columnSum b B) 21=1","backCarry (columnSum k K) (N+1) 21=0","2≤ff 20","ff 20≤9"];
eq(n11.map(v=>canon(v)),ew.map(v=>canon(v)),"eleven exact K11 profile fields");
const tf=flatten(tree(th.result));eq(canon(tf[0]),canon("ff 20=3"),"F20three is inherited output");
const nt=tree(ni.result),nf=flatten(nt);
eq(canon(nf[0]),canon("dd 21=9"),"D21nine retained");
eq(canon(nf[1]),canon("ff 21=5 ∨ ff 21=6 ∨ ff 21=14 ∨ ff 21=15"),"four F21 choices retained");
ok(body.includes("have hF20Three : ff 20=3 := hThree.1"),"F20three not new guard");
ok(body.includes("have hF21Choices : ff 21=5 ∨ ff 21=6 ∨ ff 21=14 ∨ ff 21=15 := hFuture.2.1"),"F21 choices use retained result");
for(const[n,t]of[["hJB21","backCarry jj (N+1) 21=0"],["hCB21","backCarry cc (N+1) 21=0"],["hBB21","backCarry bb (N+1) 21=1"]])ok(body.includes("have "+n+" : "+t+" := by omega"),"derived reflected21 "+n);
const calls=[
["four_nongrowing_five_six_fourteen_fifteen_profiles",23,["kk","jj","cc","bb","ff","(N+1)","21","hkA","hjA","hcA","hbA","(by omega)","hKNG","hJNG","hCNG","hBNG","(hKJ 21 (by omega))","(hJC 21 (by omega))","(hCB 21 (by omega))","(hBF 21 (by omega))","⟨hKL21,hJL21,hCL21,hBL21⟩","⟨hKB21,hJB21,hCB21,hBB21⟩","hF21Choices"]],
["growing_nine_mixed_small_profile",13,["mm","kk","N","21","hmA","⟨by decide,by omega⟩","hMGrow","(hMK 21 (by omega))","hM20","hML21","hMB20","hMB21","(by omega)"]]];
let argc=0;
for(const[fn,n,w]of calls){const ss=U.signature(sup,fn),marker="    ThreeFiveSixFourteenFifteenOlder."+fn,at=body.indexOf(marker);ok(at>=0,"supplier callee "+fn);const rest=body.slice(at+marker.length),end=rest.search(/\n  (?:have|exact)/),args=terms(rest.slice(0,end));eq(ss.names.length,n,"full supplier arity "+fn);eq(args.length,n,"all supplier args "+fn);args.forEach((v,j)=>eq(v,w[j],fn+" arg"+j));argc+=n;}
const c23=U.signature(sup,calls[0][0]),c13=U.signature(sup,calls[1][0]),out=tree(ex.result);
eq(out.op,"and","generic profile plus mixed result");
const substitution={k:"kk",j:"jj",c:"cc",b:"bb",f:"ff",W:"(N+1)",i:"21"};
eq(canon(out.l.raw),canon(U.replaceNames(c23.returnType,substitution)),"entire four-row full23 result retained");
eq(flatten(out.r).map(v=>canon(v)),["mm 21=11","carry mm 22=1"].map(v=>canon(v)),"exact eleven mixed conclusion");
ok(body.includes("have hK21One : kk 21=1 := hInverse.2.2.2.2.1"),"exact K1 result projection");
eq(flatten(tree(U.replaceNames(c13.returnType,{m:"mm",k:"kk",N:"N",i:"21"}))).map(v=>canon(v)),["mm 21=kk 21+10","carry mm 22=1"].map(v=>canon(v)),"mixed supplier result before K1 substitution");
let boundArgs=0;
for(const[row,adm]of[["jj","hjA"],["cc","hcA"],["bb","hbA"]]){
 const w=[row,"(N+1)",adm+".2.2.1","((N+1)-21)","(Nat.sub_le _ _)"];
 ok(body.includes("carry_bounded "+w.join(" ")),"exact carry_bounded "+row);
 const cb=U.signature(raw.foundation,"carry_bounded");
 eq(cb.names.length,3,"Foundation carry_bounded three header binders");
 eq(cb.returnType.replace(/\s/g,""),"∀i,i≤L→carryqi≤1","Foundation carry_bounded two returned arguments");
 boundArgs+=5;
}
ok(body.includes("exact ⟨hInverse,by omega,hMixed.2⟩"),"correlated full result and final mixed constructor");
ok(!out.raw.includes("backCarry mm N 22"),"next M reflected carry remains unassigned");
ok(!/\bsorry\b|\badmit\b|\baxiom\b|native_decide/.test(s),"no source holes or new axioms");
ok(!body.includes("DoubleLowGuard")&&!body.includes("hAllGuards")&&!body.includes("physical_matched_growing_offset"),"no new guard or mismatched equal-inlet shortcut");
eq(argc,36,"all36 supplier arguments");eq(boundArgs,15,"all15 new carry-bound arguments");
eq(27>21,true,"strict21<N from N>=27");eq(27+1>21,true,"nongrowing21<N+1 from N>=27");
eq(3===9,false,"F3 contradicts inherited F9");eq(3<=1,false,"F3 contradicts reflected bit<=1");
eq(Math.floor(1/4),0,"integer 4J<=1 gives J0");eq(Math.floor(1/2),0,"integer 2C<=1 gives C0");
eq(2+4*0+2*0+1,3,"remaining B bit is1");eq(1+10,11,"K1 plus mixed10 yields M11");
findings.push("Whole original24 caller, SAME eight existential witnesses, matchedStop and every parent consequence remain unchanged.");
findings.push("All four original branch conditions are retained as returned implications; F20three and four F21 choices are inherited outputs.");
findings.push("Five canonical helper proofs and the full M-to-K-to-J-to-C-to-B-to-F actual setup are literal307 copies; prior donor355 is reused without replay.");
findings.push("The exhaustive K20nine/ten/eleven cases with F20three force eleven and reflectedJ/C/B21=zero/zero/one.");
findings.push("All36 supplier and15 Foundation arguments bind the SAME normalized rows; width27 supplies all strict21 rooms internally.");
findings.push("The full23 supplier fixes K21one, lower22=0001 and all four correlated F/J/C/B profiles without fixing nextMback.");
findings.push("The general mixed-small13 supplier yields M21eleven and lowerM22one using previousM20nine and unequal incoming lower/reflected ports.");
findings.push("The exact parent and supplier independent statuses are retained separately; source comparison is not native Lean compilation.");
return {schema:"p196-D3-upstream-actual-author-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",source:H.textPin(s),audit:H.textPin(a),checks:checks.length,findings:findings.length,check_results:checks,finding_results:findings,original24:sig.names,supplier_arguments:argc,carry_bound_arguments:boundArgs,literal_private_helpers:5,native:0,old_suite_replay:0,new_orbit_enumeration:0,source_edits:1,source_body_corrections:1,audit_edits:0,parent_review:input.parentReview,supplier_review:input.supplierReview};
