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


const I=typeof input==="string"?JSON.parse(input):input,checks=[],findings=[],callRecords=[],argRecords=[],projectionRecords=[],simpRecords=[],finalRecords=[];
function ok(label,v,detail){if(!v)throw Error("future peer "+label);checks.push({label,status:"PASS",...(detail===undefined?{}:{detail})});}
const S=I.raws.source,A=I.raws.audit,M=JSON.parse(I.raws.metadata),BI=JSON.parse(I.raws.selected_build_input),oldBI=JSON.parse(I.raws.build_input),current=I.raws.current32,root54=I.raws.root54,d12=I.raws.d12;
for(const[k,v]of Object.entries(I.raws))ok("whole input "+k,U.json(H.textPin(v))===U.json(I.pins[k]));
ok("exact three imports",JSON.stringify([...S.matchAll(/^import (.+)$/gm)].map(x=>x[1]))===JSON.stringify(I.expected.imports));
ok("public declaration set",JSON.stringify([...S.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]))===JSON.stringify(I.expected.names));
ok("selected source and audit pins",U.json(M.source)===U.json(I.pins.source)&&U.json(M.audit)===U.json(I.pins.audit));
ok("current32 selected identity",M.dependencies.current32===I.pins.current32.git_blob&&M.dependencies.current32==="292f578b3b64a7a825f45ca85ba78b4a588f4b6e");
ok("rejected current32 preserved",M.dependencies.rejected_current32_R0==="a90dc1aa73ac48292cb24ea88f4c714dd65162c0");
ok("original pending placeholder retained",oldBI.dependency_pins.current32==="CORRECTED_SOURCE_PENDING");
ok("selected build input exact narrow dependency change",U.json({...oldBI,dependency_pins:{...oldBI.dependency_pins,current32:M.dependencies.current32},scope:"Conditional current profile obstruction; actual original24 inlet and native compilation remain separate. Current32 private helper correction preserves the full32/11 interface."})===U.json(BI));
ok("new source scalar matches frozen input",bareDecl(S,"eighteen_nongrowing_ports")===BI.scalar.trim());
const sigs=I.expected.names.map((n,i)=>{
 const s=U.signature(S,n),a=U.signature(A,"audit_"+n);
 ok(n+" full arity",s.names.length===I.expected.arities[i]&&M.publics[i].arity===s.names.length);
 ok(n+" complete literal imported audit",s.source_type.replace(/\s/g,"")===a.source_type.replace(/\s/g,""));
 ok(n+" complete metadata",M.publics[i].header===s.header&&JSON.stringify(M.publics[i].arguments)===JSON.stringify(s.names)&&M.publics[i].return_type===s.returnType);
 ok(n+" full imported application",A.includes("exact "+M.module+"."+n+" "+s.names.join(" ")));
 ok(n+" frozen author header and proof",bareDecl(S,n)===(BI.publics[i].header.trim()+"\n"+BI.publics[i].body.trimEnd()).trim());
 return s;
});


ok("full88 total",sigs.reduce((n,s)=>n+s.names.length,0)===88);
ok("source0 axiom queries",[...S.matchAll(/^#print axioms /gm)].length===0);
ok("audit3 qualified axiom queries",JSON.stringify([...A.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]))===JSON.stringify(I.expected.names.map(n=>M.module+"."+n)));
ok("no untrusted proof placeholders",!/\b(sorry|admit|axiom|unsafe|native_decide|sorryAx)\b/.test(S));
for(const n of I.expected.root54_copies)ok("literal Root54 "+n,bareDecl(S,n)===bareDecl(root54,n));
for(const n of I.expected.d12_copies){
 const a=bareDecl(S,n),b=bareDecl(d12,n),vis=n==="two_nongrowing_zero_zero_zero_small";
 ok("literal D12 "+n,a===(vis?"private "+b:b),{visibility_only_private:vis});
}
ok("current32 type unchanged from rejectedR0",U.signature(current,"matched_eight_current_ports").source_type===U.signature(I.raws.current32_r0,"matched_eight_current_ports").source_type);
ok("independent scope excludes current32 mathematics",I.activity.current32_math_review===0&&I.current32_status.independent==="EXTERNAL_387_PASS597_PLUS20"&&I.current32_status.author_checks===186);
const CP=JSON.parse(I.raws.current32_peer_binding);
ok("separate current32 peer597 receipt",CP.checks===597&&CP.findings===20&&CP.report.git_blob==="491af7e07601cee80aa8b2e46e29760043edf615"&&CP.replayed===false);
const ls=U.signature(S,"eighteen_nongrowing_ports"),lg=gs(ls),vars=lg.filter(g=>g.type==="Nat").flatMap(g=>g.names),hyps=Object.fromEntries(lg.filter(g=>g.type!=="Nat").map(g=>[g.names[0],ast(g.type)]));
ok("only new four-Nat scalar",JSON.stringify(vars)===JSON.stringify(["q","rn","rb","rbn"]));
const certificates={
 q:plus(plus(scale(form(hyps._hEq),-1),form(hyps._hRBN)),{rn:10,rb:10}),
 rn:form(hyps._hLo),rb:form(hyps._hRB),rbn:form(hyps._hRBN)
};
const wanted={q:{$:38,q:-1},rn:{$:19,rn:-10},rb:{$:1,rb:-1},rbn:{$:1,rbn:-1}};
for(const v of vars)ok("all-Nat scalar bound "+v,U.json(clean(certificates[v]))===U.json(clean(wanted[v])));
const rows=[];let tested=0;
for(let q=0;q<=38;q++)for(let rn=0;rn<=1;rn++)for(let rb=0;rb<=1;rb++)for(let rbn=0;rbn<=1;rbn++){
 const env={q,rn,rb,rbn};tested++;if(Object.values(hyps).every(h=>value(h,env))){ok("new scalar true row "+JSON.stringify(env),value(ast(ls.returnType),env));rows.push(env);}
}
ok("complete two scalar ports",JSON.stringify(rows)===JSON.stringify([{q:17,rn:1,rb:1,rbn:0},{q:18,rn:1,rb:1,rbn:1}]));
ok("312 complete bounded valuations",tested===312);
const authorLinear=JSON.parse(I.raws.linear_report);
ok("saved author linear receipt only",authorLinear.status==="PASS_EXACT_INTEGER_IMPLICATION_CHECKS_NOT_NATIVE"&&authorLinear.checks.length===42&&authorLinear.checks.every(x=>x.pass===true)&&authorLinear.counterexample_clauses===40);


const contracts={};
for(const m of S.matchAll(/^(?:private )?theorem (\w+)/gm))contracts[m[1]]=U.signature(S,m[1]);
contracts["P196.Direct196Nongrowth.SevenThreeForwardObstruction.growing_matched_three_output_lower"]=U.signature(root54,"growing_matched_three_output_lower");
contracts["P196.Direct196Nongrowth.SevenFourTwelveObstruction.guard_one_excludes_seven_eight_seventeen"]=U.signature(d12,"guard_one_excludes_seven_eight_seventeen");
contracts["P196.Direct196Nongrowth.MatchedEightCurrentPorts.matched_eight_current_ports"]=U.signature(current,"matched_eight_current_ports");
for(let p=0;p<sigs.length;p++){
 const name=I.expected.names[p],sig=sigs[p],decl=bareDecl(S,name),ds=U.signature(decl,name),body=decl.slice(ds.end+5),ctx={},local=[];
 for(const g of gs(sig))for(const n of g.names)ctx[n]=g.type;
 for(const [n,c]of Object.entries(contracts)){
  const re=new RegExp("\\b"+n.replace(/\./g,"\\.")+"\\b","g");let m;
  while((m=re.exec(body))){
   const args=terms(body.slice(m.index+n.length),c.names.length);
   ok(name+" full application "+n+" @"+m.index,args.length===c.names.length&&!args.some(x=>/^(have|exact|rcases|end)$/.test(x)));
   const map=Object.fromEntries(c.names.map((n,j)=>[n,args[j]])),result=U.replaceNames(c.returnType,map);
   const rec={public:name,callee:n,position:m.index,arguments:args,result};
   local.push(rec);callRecords.push(rec);
   const head=/have\s+([A-Za-z0-9_']+)\s*:=\s*$/.exec(body.slice(0,m.index));
   if(head)ctx[head[1]]=result;
  }
 }
 for(const m of body.matchAll(/have\s+([A-Za-z0-9_']+)\s*:(?!=)\s*((?:(?!:=)[\s\S])*?)\s*:=/g))ctx[m[1]]=m[2].trim();
 function get(term){
  const parts=term.split("."),base=parts.shift();if(!(base in ctx))throw Error(name+" unknown type "+term);
  let type=ctx[base];
  for(const part of parts){const t=tree(type);if(t.op!=="and"||!["1","2"].includes(part))throw Error("projection "+term+" on "+type);type=(part==="1"?t.l:t.r).raw;}
  if(parts.length)projectionRecords.push({public:name,term,type});
  return type;
 }
 for(const m of body.matchAll(/rcases\s+([A-Za-z0-9_']+)\s+with\s+⟨([^⟩]+)⟩/g)){
  const names=m[2].split(",").map(x=>x.trim()),fields=flatten(tree(get(m[1])));
  ok(name+" exact tuple destructure "+m[1],names.length===fields.length);names.forEach((n,i)=>ctx[n]=fields[i]);
 }


 if(p===1){
  const choices=flatten(tree(get("rRow.2.2.1")),"or");
  ok("two precise Q branches",choices.length===2&&body.includes("rcases rRow.2.2.1 with hSeventeen | hEighteen"));
  ctx.hSeventeen=choices[0];ctx.hEighteen=choices[1];
 }
 const rw=/rw \[([^\]]*)\] at eQ/.exec(body),qRewriteRefs=rw?rw[1].split(",").map(s=>s.trim()):[];
 const qRewrites=qRewriteRefs.map(get);
 if(p===1)ok("exact six growing Q rewrites",JSON.stringify(qRewriteRefs)===JSON.stringify(["hQS","hQPrevious","hQLow","hQBackPrevious","hQNext","hQBack"]));
 function natTerm(t){
  if(t.n!==undefined)return true;
  if(t.v!==undefined)return ctx[t.v]?.trim()==="Nat";
  if(["+","-","*"].includes(t.op))return natTerm(t.l)&&natTerm(t.r);
  if(t.op==="app"){
   const args=[];let f=t;while(f.op==="app"){args.unshift(f.r);f=f.l;}
   if(f.v&&ctx[f.v]&&canon(ctx[f.v])===canon("Nat → Nat"))return args.length===1&&natTerm(args[0]);
   const arity={carry:2,backCarry:3,nextColumns:3}[f.v];
   return !!arity&&args.length===arity&&args[0].v&&canon(ctx[args[0].v]||"False")===canon("Nat → Nat")&&args.slice(1).every(natTerm);
  }
  return false;
 }
 function simpCheck(expected,proof,label){
  const m=/^by\s+simpa only \[([^\]]*)\] using ([A-Za-z0-9_'.]+)\s*$/.exec(proof.trim());if(!m)throw Error("unsupported proof "+proof);
  const refs=m[1].split(",").map(s=>s.trim()),equations=[];
  for(const ref of refs){if(ref.startsWith("Nat.")){ok(label+" allowed normalization "+ref,["Nat.add_sub_cancel","Nat.mul_zero","Nat.add_zero","Nat.zero_add","Nat.mul_one"].includes(ref));}else equations.push(get(ref));}
  const original=get(m[2]),all=[...(m[2]==="eQ"?qRewrites:[]),...equations];
  ok(label+" exact typed simp",canon(expected,all)===canon(original,all));
  simpRecords.push({public:name,label,target:expected,source:m[2],source_type:original,rewrites:all,normalizations:refs.filter(x=>x.startsWith("Nat."))});
 }
 function checkTerm(expected,arg,label){
  arg=strip(arg);expected=strip(expected);
  if(arg.startsWith("⟨")&&arg.endsWith("⟩")){
   const parts=arg.slice(1,-1).split(",").map(s=>s.trim()),fields=flatten(tree(expected));
   ok(label+" complete tuple",parts.length===fields.length);
   parts.forEach((x,i)=>checkTerm(fields[i],x,label+"."+i));return;
  }
  if(arg.startsWith("by ")){simpCheck(expected,arg,label);return;}
  if(canon(expected)===canon("Nat")){ok(label+" Nat expression",natTerm(ast(arg)));argRecords.push({public:name,label,argument:arg,expected,actual:"Nat"});return;}
  const actual=get(arg);ok(label+" exact argument type",canon(expected)===canon(actual));
  argRecords.push({public:name,label,argument:arg,expected,actual});
 }
 for(const c of local){
  const sig=contracts[c.callee],map=Object.fromEntries(sig.names.map((n,j)=>[n,c.arguments[j]]));
  for(const g of gs(sig))for(const n of g.names)checkTerm(U.replaceNames(g.type,map),map[n],c.callee+"."+n);
 }


 for(const m of body.matchAll(/have\s+([A-Za-z0-9_']+)\s*:(?!=)\s*((?:(?!:=)[\s\S])*?)\s*:= by\s*\n\s*simpa only \[([^\]]*)\] using ([A-Za-z0-9_'.]+)/g))simpCheck(m[2].trim(),"by simpa only ["+m[3]+"] using "+m[4],m[1]);
 if(p===0){
  ok("next-column positive room source",body.includes("have hi0 : 0<i+1 := by omega"));
  ok("next-column target room exact",body.includes("have hDNextRoom : i+1<L+1 := Nat.lt_trans hRoom (Nat.lt_succ_self L)"));
  const large=ast(get("hLarge")),small=ast(get("hSmall"));
  ok("SAME next-column inequality clash",large.op==="≤"&&small.op==="≤"&&canon("2")===JSON.stringify(norm(large.l))&&JSON.stringify(norm(large.r))===JSON.stringify(norm(small.l))&&JSON.stringify(norm(small.r))===canon("1"));
  ok("closed two-versus-one contradiction",body.includes("exact (by decide : ¬ (2≤(1 : Nat))) (Nat.le_trans hLarge hSmall)")&&!(2<=1));
  finalRecords.push({public:name,lower:get("hLarge"),upper:get("hSmall"),result:"False"});
 }
 if(p===1){
  ok("Q17 first branch exact",body.includes("· exact hSeventeen")&&canon(get("hSeventeen"))===canon(ctx.hQSeventeen));
  const excluded=ast(get("hExcluded.2.2")),seventeen=ast(get("hSSeventeen"));
  ok("S17 branch uses SAME exclusion",excluded.op==="≠"&&seventeen.op==="="&&JSON.stringify(norm(excluded.l))===JSON.stringify(norm(seventeen.l))&&JSON.stringify(norm(excluded.r))===JSON.stringify(norm(seventeen.r)));
  ok("Q18 branch closes through actual S17",body.includes("exact False.elim (hExcluded.2.2 hSSeventeen)"));
  const m=/\n  exact ⟨([^⟩]+)⟩\s*$/.exec(body);if(!m)throw Error("guard final tuple");
  const args=m[1].split(",").map(x=>x.trim()),fields=flatten(tree(sig.returnType));
  ok("all five current-guard result fields",args.length===5&&fields.length===5);
  args.forEach((x,i)=>{checkTerm(fields[i],x,"guard final."+i);finalRecords.push({public:name,argument:x,expected:fields[i],actual:get(x)});});
  ok("unconstrained final guard inlet",sig.names.includes("z")&&!sig.names.includes("hs")&&!body.includes("hNextGuard"));
 }
 if(p===2){
  const last=local.slice().sort((a,b)=>a.position-b.position).at(-1);
  ok("aggregate closes with full20 SAME future maps",last.callee==="growing_three_and_zero_back_next_impossible"&&canon(last.result)===canon("False"));
  ok("aggregate current32 call is unique",local.filter(x=>x.callee.endsWith(".matched_eight_current_ports")).length===1);
  ok("aggregate preserves three distinct following maps",["hEDNext","hDUNext","hURNext"].every(n=>sig.names.includes(n)));
  ok("aggregate strict room follows existing i<N",body.includes("have hRoom := narrow_index_room i N hi"));
  finalRecords.push({public:name,callee:last.callee,result:last.result,arguments:last.arguments});
 }
}
const fullApplications=callRecords.filter(c=>[
 "P196.Direct196Nongrowth.SevenThreeForwardObstruction.growing_matched_three_output_lower",
 "two_nongrowing_zero_zero_zero_small",
 "P196.Direct196Nongrowth.SevenFourTwelveObstruction.guard_one_excludes_seven_eight_seventeen",
 "P196.Direct196Nongrowth.MatchedEightCurrentPorts.matched_eight_current_ports",
 "eighteen_seventeen_guard_current_ports","growing_three_and_zero_back_next_impossible"].includes(c.callee));
ok("six complete main applications",fullApplications.length===6&&fullApplications.reduce((n,c)=>n+c.arguments.length,0)===102);


findings.push(
"Exact full20/21/47 signatures and all88 imported-audit arguments; the source itself has zero axiom queries and the imported audit has three.",
"All three source imports are exact named modules. Current32 is bound to corrected292f and its unchanged11-field result.",
"The original pending dependency label and rejected a90dc source are preserved as history; selected metadata9532 binds292f.",
"Current32 mathematics is not re-reviewed by its author here; Verification387's separate597+20 receipt is bound without replay.",
"Four physical helper bodies are literal Root54 copies; seven D12 private helpers and its existing public upper lemma body are preserved.",
"The copied D12 upper lemma has only an explicit private visibility prefix; its statement and proof are unchanged.",
"Only the new four-Nat eighteen_nongrowing_ports arithmetic is independently recomputed.",
"Exact affine certificates bound every Nat variable and justify all312 complete local assignments; only q17/18 with rn=rb=1 remain.",
"Saved Root scalar42/40 and source-author74 are retained without execution.",
"Full20 aligns e at i with its own next index i+1, deriving the exact matched-three lower bound2 and the copied upper bound1 on the SAME d.",
"No extra next-column room premise is inferred: the original i+1<L is retained explicitly in full20.",
"Full21 uses the SAME current S guard with lowerS1 and arbitrary reflected inlet and z; no following S guard or admissibility of S is added.",
"The Q18 alternative gives S17 and is rejected through the existing guard theorem; Q17 gives afterR0 and S16.",
"Every full/private application argument, typed simpa, rewritten growing-Q equation and tuple projection is checked against its source type.",
"Full47 preserves all three next maps and derives required room from i<N using the literal index helper.",
"Full47 invokes corrected current32 exactly once, then full21 and full20 on the SAME e/d/u/r/q/s.",
"No source or audit correction is requested; native compilation and actual196 attachment remain outside this review.",
"All complete inputs and checker code are preserved before execution. Old mathematical suites, author builders, linear producers and graph/census tools are not replayed.",
"Necessary generic conditional contradictions do not assert actual orbit realization or a global P196 result.",
"Reviewer construction history is retained independently from unchanged candidate bytes."
);
return U.json({schema:"matched-eight-future-independent-review-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",source:I.pins.source,audit:I.pins.audit,metadata:I.pins.metadata,checks:checks.length,findings:findings.length,check_results:checks,findings_detail:findings,arities:[20,21,47],source_queries:0,audit_queries:3,new_scalar:{statement:ls.source_type,complete_bound_certificates:certificates,complete_valuations:tested,satisfying_rows:rows},calls:callRecords,argument_types:argRecords,projections:projectionRecords,typed_simp:simpRecords,final_checks:finalRecords,main_calls:fullApplications,current32_status:I.current32_status,reused:I.reused,author_reports_executed:false,source_corrections:0,audit_corrections:0,reviewer_assembly_history:I.assembly_history,reviewer_execution_history:I.execution_history,activity:I.activity});
