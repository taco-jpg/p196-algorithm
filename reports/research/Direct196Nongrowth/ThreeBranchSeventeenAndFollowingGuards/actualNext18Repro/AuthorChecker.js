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


const checks=[],eq=(a,b,l)=>{if(JSON.stringify(a)!==JSON.stringify(b))throw Error(l);checks.push({label:l,pass:true});},ok=(v,l)=>{if(!v)throw Error(l);checks.push({label:l,pass:true});},compact=s=>s.replace(/\s/g,"");
const s=input.raws.source,a=input.raws.audit,ps=input.raws.parentSource,pa=input.raws.parentAudit,sup=input.raws.supplierSource,m=JSON.parse(input.raws.metadata),inv=JSON.parse(input.raws.inverse),oldName=input.oldEndpoint,name=m.endpoint,mod=m.module,oldMod=input.oldModule,c=inv.palChange;
for(const[k,v]of Object.entries(input.raws))eq(H.textPin(v),input.pins[k],"whole "+k);
eq(H.textPin(s).git_blob,"3a48d6019253dca83af18a8ac7c4947133930ab2","first actual source");
eq(H.textPin(a).git_blob,"8b0f842ca39bc440d200d1b672774500ec871679","first actual audit");
eq(H.textPin(ps).git_blob,"1e0072dfb9b053379dfc080f62509219341b5a72","whole guarded parent");
eq(H.textPin(pa).git_blob,"e6bd2f4845ddd82edb100d394beb813e42496673","whole parent audit");
eq(H.textPin(sup).git_blob,"1d0b384d2ee872a4602e32e1aa273df64a869bc8","full18 supplier");
const sig=U.signature(s,name),old=U.signature(ps,oldName),body=s.slice(sig.end+2,s.indexOf("\n#print",sig.end)).trim();
eq(sig.names.length,24,"original24");eq(sig.binderText,old.binderText,"literal full original domain");eq(sig.names,m.original_arguments,"metadata original24");
eq(U.count(old.header,c.sourceOld),1,"unique source parent block");eq(U.count(pa,c.auditOld),1,"unique audit parent block");
eq(old.header.replace("theorem "+oldName,"theorem "+name).replace(c.sourceOld,c.sourceNew)+" ",sig.header,"whole source forward including exact boundary space");
eq(sig.header.slice(0,-1).replace("theorem "+name,"theorem "+oldName).replace(c.sourceNew,c.sourceOld),old.header,"whole source inverse removing exact boundary space");
const oldfq=oldMod+"."+oldName,newfq=mod+"."+name;
eq(a.replace("import "+mod+"\n","import "+oldMod+"\n").split(newfq).join(oldfq).replace(c.auditNew,c.auditOld),pa,"whole audit inverse");
for(const k of["source","audit"]){const x=tree(c[k+"Old"]),y=tree(c[k+"New"]);eq(x.op,"implies","old Pal"+k);eq(y.op,"implies","new Pal"+k);eq(x.l.raw,y.l.raw,"same Pal assumption"+k);eq(y.r.op,"and","added conclusion conjunction"+k);eq(x.r.raw,y.r.l.raw,"complete inherited conclusion"+k);eq(tree(m.new_extra).raw,y.r.r.raw,"same extra actual conclusion"+k);}
const oldBody=ps.slice(old.end+2,ps.indexOf("\n#print",old.end)).trim();
const prefix=oldBody.slice(0,oldBody.indexOf("  change ss 16=4")).replace("ActualElevenOlderThirdSeventeenOneFiveTwoSevenFourThreeNotFour.actual196_older_third_seventeen_one_five_two_seven_four_three_not_four","ActualElevenOlderThirdSeventeenOneFiveTwoSevenFourThreeGuarded.actual196_older_third_seventeen_one_five_two_seven_four_three_guarded");
eq(body.slice(0,body.indexOf("  change ss 16=4")),prefix,"same entire existential witness and stop construction");
ok(ps.includes("∃ (j k m w : Nat → Nat) (J K N Q : Nat),"),"same eight existential witnesses");
ok(ps.includes("J=N+1 ∧ K=N+1 ∧ C=N+1 ∧ B=N+1 ∧ U=N+1 ∧ L=N+4"),"retained exact witness width equations");
const parentCall="    "+oldMod.split(".").at(-1)+"."+oldName;
const cp=body.indexOf(parentCall);ok(cp>=0,"current parent call");const callEnd=body.indexOf("\n  refine",cp);eq(terms(body.slice(cp+parentCall.length,callEnd)),sig.names,"all24 parent call operands");
const auditMarker="  exact "+newfq;const ap=a.indexOf(auditMarker);ok(ap>=0,"new audit callee");eq(terms(a.slice(ap+auditMarker.length,a.indexOf("\n\n#print",ap))),sig.names,"all24 audit operands");
const parentTree=tree(c.sourceOld).r;
function project(path){let t=parentTree;for(const n of path.split(".").filter(Boolean)){eq(t.op,"and","projection conjunction"+path+"."+n);t=n==="1"?t.l:t.r;}return t.raw;}
const types={width:project(m.paths.hN27),ports:project(m.paths.hPorts),inlet:project(m.paths.hInlet),general:project(".2")};eq(canon(types.width),canon("27≤N"),"exact inherited width27");
function consume(raw,n,label){const ants=[],defs=[];for(let k=0;k<n;k++){raw=raw.trim();let z;while((z=/^let (\w+) := ([^\n]+)\n\s*/.exec(raw))){defs.push({name:z[1],value:z[2]});raw=raw.slice(z[0].length).trim();}const t=tree(raw);eq(t.op,"implies",label+" implication"+k);ants.push(t.l.raw);raw=t.r.raw;}return{ants,defs,result:raw};}
const general=consume(types.general,11,"general"),ports=consume(types.ports,10,"ports"),inlet=consume(types.inlet,10,"inlet"),extra=consume(m.new_extra,11,"new");
const common=["columnSum f U 7=17","columnSum f U 9=0","columnSum f U 11=1","columnSum f U 12=4","columnSum f U 13=5","columnSum f U 14=2","columnSum f U 15=10","columnSum f U 16=7","ss 16=4","ff 18=4","dd 19=3"];
for(const[label,x,n]of[["general",general,11],["ports",ports,10],["inlet",inlet,10],["extra",extra,11]]){eq(x.ants.map(x=>canon(x)),common.slice(0,n).map(x=>canon(x)),"exact existing conditions "+label);}
const expectedDefs=[["ff","columnSum f U"],["aa","nextColumns ff U"],["ee","nextColumns aa (U+1)"],["dd","nextColumns ee (U+2)"],["uu","nextColumns dd (U+3)"],["rr","nextColumns uu (U+3)"],["qq","nextColumns rr (U+3)"],["ss","nextColumns qq (U+3)"],["vv","nextColumns ss (U+4)"]];
for(const[label,x]of[["general",general],["ports",ports],["inlet",inlet],["extra",extra]])for(const d of x.defs){const z=expectedDefs.find(e=>e[0]===d.name);ok(!!z,"known SAME row "+label+"."+d.name);eq(canon(d.value),canon(z[1]),"exact SAME row "+label+"."+d.name);}
eq(general.defs,extra.defs,"complete nine-row frame retained");
const gf=flatten(tree(general.result)),profile=flatten(tree(gf[0])),ifr=flatten(tree(inlet.result).l);
eq(profile.length,23,"complete inherited free-port profile");eq(ifr.length,19,"complete inherited admissibility/nongrowth frame");
const bindings={hDL20:profile[12],hUL20:profile[15],hRL20:profile[18],hDNG:ifr[4],hUNG:ifr[5],hDA:ifr[10],hUA:ifr[11],hRA:ifr[12]};
for(const[k,t]of Object.entries({hDL20:"carry dd 20=0",hUL20:"carry uu 20=0",hRL20:"carry rr 20=1",hDNG:"carry dd (U+3)=0",hUNG:"carry uu (U+3)=0",hDA:"Admissible (U+3) dd",hUA:"Admissible (U+3) uu",hRA:"Admissible (U+3) rr"}))eq(canon(bindings[k]),canon(t),"exact supplier inlet "+k);
const p0=tree(tree(ports.result).l.raw);eq(canon(p0.l.raw),canon("dd 19=3"),"old ports use same D3");const pfields=flatten(p0.r);eq(canon(pfields[0]),canon("backCarry dd (U+3) 20=1"),"old D20 reflected-one port");
eq(canon(gf[2]),canon("backCarry uu (U+3) 20=0 ∨ backCarry rr (U+3) 20=0"),"exact zero-bit disjunction");

const gm=/  obtain ⟨(_hU18[\s\S]*?)⟩ := hGeneral\.1/.exec(body),im=/  obtain ⟨(_hIter[\s\S]*?)⟩ := hInlet\.1/.exec(body);
ok(!!gm&&!!im,"actual tuple destructuring present");
const gnames=gm[1].split(",").map(x=>x.trim()),inames=im[1].split(",").map(x=>x.trim());eq(gnames.length,23,"all23 profile fields destructured");eq(inames.length,19,"all19 frame fields destructured");
for(const[k,j]of Object.entries({hDL20:12,hUL20:15,hRL20:18}))eq(gnames[j],k,"correct profile named proof"+k);
for(const[k,j]of Object.entries({hDNG:4,hUNG:5,hDA:10,hUA:11,hRA:12}))eq(inames[j],k,"correct frame named proof"+k);
const supplierName="three_profile_next_column_bound",ss=U.signature(sup,supplierName),cm="  exact ThreeProfileNextColumnBound."+supplierName,ci=body.indexOf(cm);ok(ci>=0,"new supplier exact call");
const args=terms(body.slice(ci+cm.length)),expectedArgs=["dd","uu","rr","(U+3)","20","hDA","hUA","hRA","(by omega)","hDNG","hUNG","rfl","rfl","hDL20","hUL20","hRL20","hDB20","hNotBoth"];
eq(args.length,ss.names.length,"all supplier operands");eq(args.length,18,"supplier full18");args.forEach((v,j)=>eq(v,expectedArgs[j],"supplier operand"+j));
eq(canon(U.replaceNames(ss.returnType,{d:"dd",u:"uu",r:"rr",L:"(U+3)",j:"20"})),canon(extra.result),"whole new conclusion equals full18 substituted return");
ok(body.includes("have hNotBoth : ¬(backCarry uu (U+3) 20=1 ∧ backCarry rr (U+3) 20=1) := by\n    intro hBoth\n    rcases hGeneral.2.2 with hUZero | hRZero <;> omega"),"not-both proof uses exact inherited zero disjunction");
ok(body.includes("have hDB20 : backCarry dd (U+3) 20=1 := (hPorts.1 hDThree).1"),"exact reflected-port proof");
const room=plus(plus(form(ast("27≤N")),form(ast("U=N+1"))),{$:10});eq(room,form(ast("21≤U+3")),"internal j20 room certificate");
const stdArgs=["hF17","hF9","hF11One","hF12Four","hF13Five","hF14Two","hF15Ten","hF16Seven","hSFour","hF18Four"];
for(const[n,path,count]of[["hGeneral",".2",11],["hPorts",m.paths.hPorts,10],["hInlet",m.paths.hInlet,10]]){
 const key="  have "+n+" := hExisting"+path,p=body.indexOf(key);ok(p>=0,"projection application"+n);
 const tail=body.slice(p+key.length),stop=tail.search(/\n  (?:obtain|have|exact|refine)/);if(stop<0)throw Error("application boundary");
 eq(terms(tail.slice(0,stop)),count===11?[...stdArgs,"hDThree"]:stdArgs,"all inherited conditional arguments"+n);
}
for(const[label,raw]of[["source",s],["audit",a]]){ok(!/\b(?:sorry|admit|axiom|unsafe|native_decide)\b/.test(raw.replace(/\/-[\s\S]*?-\//g,"")),"no holes"+label);eq([...raw.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),[label==="source"?name:newfq],"one exact axiom query"+label);}
eq([...s.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[oldMod,"P196.Direct196Nongrowth.ThreeProfileNextColumnBound"],"exact two source imports");eq([...a.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[mod],"sole audit import");
eq([...s.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]),[name],"sole public");ok(!/^private (?:theorem|def)/m.test(s),"no copied private proof");ok(!body.includes("DoubleLowGuard"),"no new guard application");
const findings=["Full original24 domain, SAME8 witnesses and matchedStop construction are literal.","Complete parent Palindrome consequent remains the first conjunct; no historical branch result is dropped.","The new D3 implication keeps all existing eleven antecedents and the same nine let-defined rows.","All23 general profile fields and19 admissibility/nongrowth fields are interpreted at their exact projection indices.","The three lower20 proofs are the original0/0/1 fields; reflectedD20one comes from the retained D3 port implication.","The forbidden pair is derived from the parent's Uback20zero-or-Rback20zero disjunction.","The new supplier receives all18 explicit inputs, and its complete substituted result is exactly the new consequent.","The only room obligation20<U+3 is internal to27<=N and U=N+1; no caller premise is added.","Source and full audit forward/inverse preserve the whole parent; audit supplies all24 original arguments.","No old scalar suite, new guard, native stage, actual196 membership or global P196 closure is asserted."];
return{schema:"p196-actual-D3-next18-author-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",source:H.textPin(s),audit:H.textPin(a),checks,check_count:checks.length,findings,finding_count:findings.length,original_arity:24,new_supplier_arguments:18,inherited_conditional_arguments:31,original_parent_arguments:24,full_audit_arguments:24,profile_fields:23,frame_fields:19,paths:m.paths,inlets:bindings,source_and_audit_inverse:true,internal_room_certificate:room,source_edits:0,audit_edits:0,native:0,old_proof_replays:0,dependencies:{parent:input.parentReview,supplier:input.supplierReview}};
