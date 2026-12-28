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
function ok(name,v,detail){if(!v)throw Error("upstream independent: "+name);checks.push({name,status:"PASS",...(detail===undefined?{}:{detail})});}
const S=I.raws.source,A=I.raws.audit,O=I.raws.audit_original,compact=s=>s.replace(/\s/g,""),M=JSON.parse(I.raws.metadata_original),repro=JSON.parse(I.raws.author_reproduction);
for(const[k,r]of Object.entries(I.raws))ok("complete input pin "+k,U.json(H.textPin(r))===U.json(I.pins[k]));
ok("current exact source",I.pins.source.git_blob==="a33e0885ad2f20c63360039cbe437ea8dc246bcf");
ok("current exact corrected audit",I.pins.audit.git_blob==="29058e79f607b8f199653e88a661620e657aefb2");
ok("original audit retained",I.pins.audit_original.git_blob==="e9682b9de1b2f0cc077d58d7003ffac652066813");
ok("exact audit-only three separator inverse",U.count(A," := by\n")===3&&A.split(" := by\n").join("")===O);
ok("audit-only byte delta21",I.pins.audit.bytes-I.pins.audit_original.bytes===21);
ok("source/audit author reproduction pins",repro.source.git_blob===I.pins.source.git_blob&&repro.audit.git_blob===I.pins.audit.git_blob);
ok("Foundation-only import",JSON.stringify([...S.matchAll(/^import (.+)$/gm)].map(x=>x[1]))===JSON.stringify(["P196.Foundations.LychrelDigitSums"]));
ok("correct Foundation source",I.pins.foundation.git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2");
ok("correct lexical scopes",S.includes("open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization")&&!/open P196\.(DecimalDigits|FoldedDecimal|DecimalZeroGap)/.test(S+A));
ok("all expected public names",JSON.stringify([...S.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]))===JSON.stringify(I.publics.map(x=>x.name)));
ok("no holes, unavailable tactic or new axiom",!/\bsorry\b|\badmit\b|\bby_contra\b|\bnative_decide\b|^\s*axiom\b/m.test(S+A));
ok("explicit source-only status",S.includes("SOURCE_ONLY_UNCOMPILED")&&M.status==="SOURCE_ONLY_UNCOMPILED"&&M.native_calls===0);
const auditStarts=[...A.matchAll(/^example\b/gm)].map(x=>x.index),publicSigs=[];
ok("three complete imported examples",auditStarts.length===3);
for(let n=0;n<I.publics.length;n++){
 const p=I.publics[n],sg=U.signature(S,p.name),scope=A.slice(auditStarts[n],auditStarts[n+1]??A.length),ag=U.signature(scope,"","example");
 publicSigs.push(sg);
 ok(p.name+" full arity/names",sg.names.length===p.arity&&JSON.stringify(sg.names)===JSON.stringify(p.args));
 ok(p.name+" exact conclusion",compact(sg.returnType)===compact(p.result));
 ok(p.name+" original header preserved",compact(M.publics[n].header)===compact(sg.header));
 ok(p.name+" imported complete type",compact(ag.source_type)===compact(sg.source_type));
 ok(p.name+" imported complete application",scope.includes("exact P196.Direct196Nongrowth.SevenThreeForwardObstruction."+p.name+" "+p.args.join(" ")));
}
ok("total54 explicit arguments",publicSigs.reduce((n,s)=>n+s.names.length,0)===54);
ok("source three queries",JSON.stringify([...S.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]))===JSON.stringify(I.publics.map(x=>x.name)));
ok("audit three fully qualified queries",JSON.stringify([...A.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]))===JSON.stringify(I.publics.map(x=>"P196.Direct196Nongrowth.SevenThreeForwardObstruction."+x.name)));
for(const n of I.helpers){
 ok("literal baeb helper "+n,U.decl(S,n)===U.decl(I.raws.helper_parent,n));
 ok("literal previously reviewed helper "+n,U.decl(S,n)===U.decl(I.raws.reused_source,n));
}
const prev=JSON.parse(I.raws.reused_report);
ok("prior167/18 review exact",I.pins.reused_report.git_blob==="d06bd729b445f520c52847ca69979b0025fd6e4c"&&prev.checks===167&&prev.findings===18);
const CM=JSON.parse(I.raws.metadata_current),AL=JSON.parse(I.raws.author_linear),AE=JSON.parse(I.raws.author_execution);
ok("Root current metadata whole body verified",I.transport.root_metadata.body_status==="WHOLE_READBACK_VERIFIED_AFTER_ROOT_RECOVERY"&&I.pins.metadata_current.git_blob==="29d8cdd83147b77b439f9d3782cfd82428627382");
ok("current metadata exact source/audit",U.json(CM.source)===U.json(I.pins.source)&&U.json(CM.audit)===U.json(I.pins.audit));
ok("current metadata public headers/counts",CM.publics.length===3&&CM.publics.every((p,n)=>p.arity===I.publics[n].arity&&compact(p.header)===compact(publicSigs[n].header)&&JSON.stringify(p.names)===JSON.stringify(publicSigs[n].names)));
ok("saved author linear report custody only",AL.checks.length===118&&AL.implications===8&&AL.counterexample_clauses===108&&AL.checks.every(x=>x.pass===true)&&I.activity.author_linear===0);
ok("saved author source preflight custody only",AE.author.checks===133&&AE.author.projections===47&&AE.source_corrections===0&&AE.audit_corrections===1&&I.activity.author_checker===0);
ok("recovered metadata projection not mislabeled",I.transport.prior_transport.projection_not_root_metadata===true&&I.pins.metadata_projection.git_blob!==I.pins.metadata_current.git_blob);
function info(name){const sig=U.signature(S,name),g=groups(sig);return{sig,names:g.filter(x=>x.type==="Nat").flatMap(x=>x.names),hyps:Object.fromEntries(g.filter(x=>x.type!=="Nat").map(x=>[x.names[0],{type:x.type,ast:expr(x.type)}])),result:expr(sig.returnType)};}
function form(a){if(a.op==="=")return diff(a);if(a.op==="≤")return add(affine(a.r),scale(affine(a.l),-1));throw Error("not a linear premise");}
function combination(z,terms){
 let sum={};for(const[h,w]of Object.entries(terms)){
  if(h.startsWith("Nat:")){const v=h.slice(4);if(w<0||!z.names.includes(v))throw Error("invalid Nat multiplier");sum=add(sum,{[v]:w});}
  else{if(!z.hyps[h]||(z.hyps[h].ast.op!=="="&&w<0))throw Error("invalid premise multiplier");sum=add(sum,scale(form(z.hyps[h].ast),w));}
 }return clean(sum);
}
const scalarRecords=[];
for(const c of I.scalar_domains){
 const z=info(c.name),bounds={};
 ok(c.name+" exact Nat variables",JSON.stringify(z.names)===JSON.stringify(Object.keys(c.bounds)));
 for(const[v,cert]of Object.entries(c.bounds)){
  const derived=combination(z,cert.terms),target=clean({$:cert.numerator,[v]:-cert.denominator});
  ok(c.name+" universal domain certificate "+v,U.json(derived)===U.json(target)&&cert.denominator>0&&Math.floor(cert.numerator/cert.denominator)===cert.upper,{certificate:cert,derived});
  bounds[v]=cert.upper;
 }
 let tested=0;const rows=[];
 function walk(p,v){if(p===z.names.length){tested++;if(Object.values(z.hyps).every(h=>ev(h.ast,v))){if(!ev(z.result,v))throw Error("counterexample "+c.name+" "+JSON.stringify(v));rows.push({...v});}return;}const name=z.names[p];for(let x=0;x<=bounds[name];x++)walk(p+1,{...v,[name]:x});}
 walk(0,{});
 ok(c.name+" all source-bounded cases",rows.length>0,{tested,satisfying:rows.length});
 scalarRecords.push({name:c.name,source_type:z.sig.source_type,bounds,complete_certificates:c.bounds,tested,satisfying_rows:rows});
}
const unboundedInfo=info(I.unbounded.name),derived=combination(unboundedInfo,I.unbounded.terms),target=clean(I.unbounded.target);
ok("matched-three universal affine certificate",U.json(derived)===U.json(target)&&U.json(form(unboundedInfo.result))===U.json(target));
ok("no hidden M or reflected-after bound",!Object.values(unboundedInfo.hyps).some(x=>x.type.includes("mb≤")||x.type.includes("m≤")));
ok("unbounded mb retained by positive Nat coefficient",I.unbounded.terms["Nat:mb"]===1);
const unboundedRecord={name:I.unbounded.name,source_type:unboundedInfo.sig.source_type,terms:I.unbounded.terms,nonnegative_linear_form:derived,holds_for_all_Nat_inputs:true,finite_enumeration:false};
ok("A following reflected value is not silently a bit",I.scalar_domains.find(x=>x.name==="four_previous_a_seven").bounds.abn.upper===7&&!Object.values(info("four_previous_a_seven").hyps).some(x=>x.ast.op==="≤"&&x.ast.l.v==="abn"&&x.ast.r.n===1));


const contracts={};
for(const m of S.matchAll(/^private theorem (\w+)/gm))contracts[m[1]]=U.signature(S,m[1]);
const callRecords=[],projectionRecords=[],proofTypeRecords=[],simpRecords=[],finalRecords=[];
const pointFrames=[
 {functions:{q:"L",w:"L"},frame:{L_q:"h",Prev_q:"3+9*h",BPrev_q:"h",Out_q:"Val_w"}},
 {functions:{k:"N",j:"N",c:"N",b:"N",f:"N"},frame:{L_k:0,L_j:1,L_c:1,L_b:0,B_k:0,B_j:0,B_c:0,B_b:0,Out_k:"Val_j",Out_j:"Val_c",Out_c:"Val_b",Out_b:"Val_f"}},
 {functions:{f:"N",a:"(N+1)",e:"(N+2)",d:"(N+3)"},frame:{L_f:0,L_a:0,L_e:1,Prev_f:3,Prev_a:4,Prev_e:12,BPrev_f:0,BPrev_a:0,BPrev_e:1,Out_f:"Val_a",Out_a:"Val_e",Out_e:"Val_d"}}
];
function flatten(t){const a=[];while(t.op==="and"){a.push(t.l.raw);t=t.r;}a.push(t.raw);return a;}
for(let p=0;p<I.publics.length;p++){
 const pub=I.publics[p],sg=publicSigs[p],decl=U.decl(S,pub.name),ds=U.signature(decl,pub.name),body=decl.slice(ds.end+5),ctx={},localCalls=[];
 for(const g of groups(sg))for(const n of g.names)ctx[n]=g.type;
 for(const m of body.matchAll(/rcases\s+([A-Za-z0-9_']+)\s+with\s+⟨([^⟩]+)⟩/g)){
  const names=m[2].split(",").map(x=>x.trim()),fields=flatten(tree(ctx[m[1]]));
  ok(pub.name+" complete destructuring "+m[1],names.length===fields.length);
  names.forEach((n,i)=>ctx[n]=fields[i]);
 }
 for(const[name,c]of Object.entries(contracts)){
  const re=new RegExp("\\b"+name+"\\b","g");let m;
  while((m=re.exec(body))){
   const args=parseTerms(body.slice(m.index+name.length),c.names.length);
   ok(pub.name+" complete call "+name+" @"+m.index,args.length===c.names.length&&!args.some(x=>/^(have|exact|rcases|refine|end)$/.test(x)));
   const rec={public:pub.name,callee:name,position:m.index,arguments:args,expected_arguments:c.names};localCalls.push(rec);callRecords.push(rec);
   const lm=/have\s+([A-Za-z0-9_']+)\s*:=\s*$/.exec(body.slice(0,m.index));
   if(lm)ctx[lm[1]]=U.replaceNames(c.returnType,Object.fromEntries(c.names.map((n,k)=>[n,args[k]])));
  }
 }
 for(const m of body.matchAll(/have\s+([A-Za-z0-9_']+)\s*:(?!=)\s*((?:(?!:=)[\s\S])*?)\s*:=/g))ctx[m[1]]=m[2].trim();
 function project(text){
  const m=/^([A-Za-z0-9_']+)((?:\.[12])*)$/.exec(text);if(!m||!(m[1]in ctx))throw Error("unbound proof "+pub.name+" "+text);
  let t=tree(ctx[m[1]]);for(const z of m[2].split(".").filter(Boolean)){if(t.op!=="and")throw Error("invalid conjunction projection "+text);t=z==="1"?t.l:t.r;}return t.raw;
 }
 for(const m of body.matchAll(/\b([A-Za-z0-9_']+)((?:\.[12])+)/g))projectionRecords.push({public:pub.name,expression:m[0],type:project(m[0])});
 const spec=pointFrames[p],frame=Object.fromEntries(Object.entries(spec.frame).map(([k,v])=>[k,typeof v==="number"?{n:v}:expr(v)]));
 function atomize(t){
  t=compact(t);const replacements=[];
  for(const[q,w]of Object.entries(spec.functions))replacements.push(
   ["backCarry"+q+w+"(i+1)","BNext_"+q],["backCarry"+q+w+"(i-1)","BPrev_"+q],["backCarry"+q+w+"i","B_"+q],
   ["carry"+q+"(i+1)","LNext_"+q],["carry"+q+"i","L_"+q],["nextColumns"+q+w+"i","Out_"+q],
   [q+"(i-1)","Prev_"+q],[q+"i","Val_"+q]);
  replacements.sort((a,b)=>b[0].length-a[0].length);
  for(const[a,b]of replacements)t=t.split(a).join(b);return t;
 }
 function simplify(t){
  if(t.n!==undefined)return t;if(t.v!==undefined)return frame[t.v]||t;
  const l=simplify(t.l),r=simplify(t.r);
  if(l.n!==undefined&&r.n!==undefined&&["+","*","-"].includes(t.op))return{n:ev({...t,l,r},{})};
  if(t.op==="+"&&l.n===0)return r;if(t.op==="+"&&r.n===0)return l;
  if(t.op==="*"&&(l.n===0||r.n===0))return{n:0};
  if(t.op==="*"&&l.n===1)return r;if(t.op==="*"&&r.n===1)return l;
  return{op:t.op,l,r};
 }
 const canon=s=>U.json(simplify(expr(atomize(s))));
 for(const c of localCalls.filter(x=>I.scalar_domains.some(y=>y.name===x.callee)||x.callee===I.unbounded.name)){
  const sig=contracts[c.callee],map=Object.fromEntries(sig.names.map((n,i)=>[n,c.arguments[i]]));
  for(const g of groups(sig).filter(g=>g.type!=="Nat"))for(const n of g.names){
   const expected=U.replaceNames(g.type,map),actual=project(map[n]);
   ok(pub.name+" exact scalar argument "+c.callee+"."+n,canon(expected)===canon(actual));
   proofTypeRecords.push({public:pub.name,callee:c.callee,binder:n,argument:map[n],expected,actual});
  }
 }
 for(const m of body.matchAll(/have\s+([A-Za-z0-9_']+)\s*:(?!=)\s*((?:(?!:=)[\s\S])*?)\s*:= by\s*\n\s*simpa only \[([^\]]*)\] using ([A-Za-z0-9_'.]+)/g)){
  const expected=m[2].trim(),actual=project(m[4]);
  ok(pub.name+" exact typed simpa "+m[1],canon(expected)===canon(actual));
  simpRecords.push({public:pub.name,name:m[1],target:expected,source:m[4],source_type:actual,simplifications:m[3].split(",").map(x=>x.trim())});
 }
 ok(pub.name+" no broad public omega",!/\bomega\b/.test(body));
 if(p===0){
  const c=localCalls.find(x=>x.callee===I.unbounded.name),rt=U.replaceNames(contracts[c.callee].returnType,Object.fromEntries(contracts[c.callee].names.map((n,j)=>[n,c.arguments[j]])));
  ok(pub.name+" final exact scalar result",canon(rt)===canon(sg.returnType));
  finalRecords.push({public:pub.name,proof:c.callee,type:rt});
 }else if(p===1){
  ok(pub.name+" final exact result",/exact bRow\.2\.2\s*$/.test(body)&&canon(project("bRow.2.2"))===canon(sg.returnType));
  finalRecords.push({public:pub.name,proof:"bRow.2.2",type:project("bRow.2.2")});
 }else{
  const m=/exact\s+⟨([\s\S]*?)⟩\s*$/.exec(body);ok(pub.name+" explicit final tuple",m!==null);
  const args=m[1].split(",").map(x=>x.trim()),fields=flatten(tree(sg.returnType));
  ok(pub.name+" all nine correlated fields",args.length===9&&fields.length===9);
  args.forEach((a,j)=>{ok(pub.name+" final field "+(j+1),canon(project(a))===canon(fields[j]));finalRecords.push({public:pub.name,field:j+1,proof:a,type:project(a),expected:fields[j]});});
 }
}
ok("all24 private physical/scalar applications",callRecords.length===24,{count:callRecords.length});
ok("all50 conjunction projections including room",projectionRecords.length===50,{count:projectionRecords.length});
ok("all eight distinct scalar contracts applied",new Set(proofTypeRecords.map(x=>x.callee)).size===8);
ok("full10 h bound is internally derived",U.decl(S,I.publics[0].name).includes("have hH : h≤1 := by")&&!publicSigs[0].names.includes("hH")&&!publicSigs[0].source_type.includes("Admissible L w"));
ok("full23 only current room",publicSigs[1].source_type.includes("(hi : i<N)")&&!publicSigs[1].source_type.includes("0<i")&&!publicSigs[1].source_type.includes("i+1<N")&&!publicSigs[1].source_type.includes("Admissible N f"));
ok("full21 current widths and admissibilities preserved",publicSigs[2].source_type.includes("Admissible N f")&&publicSigs[2].source_type.includes("Admissible (N+1) a")&&publicSigs[2].source_type.includes("Admissible (N+2) e")&&!publicSigs[2].source_type.includes("Admissible (N+3) d"));
ok("full21 derived i<N+1 and i<N+2",S.includes("have hiA : i<N+1 := Nat.lt_trans hi (Nat.lt_succ_self N)")&&S.includes("have hiE : i<N+2 := Nat.lt_trans hiA (Nat.lt_succ_self (N+1))"));
ok("eight SAME map rewrite bridges literal",[
 "rw [hMap,hPrev,hLow,hPrevBack] at hEq","rw [hKJ,hKL,hKB] at eK","rw [hJC,hJL,hJB] at eJ",
 "rw [hCB,hCL,hCBk] at eC","rw [hBF,hBL,hBB] at eB",
 "rw [hFA,hFP,hFL,hFBP] at eF","rw [hAE,hAP,hAL,hABP] at eA","rw [hED,hEP,hEL,hEBP] at eE"
].every(x=>S.includes(x)));
ok("no palindrome/current guard or actual orbit premises",publicSigs.every(x=>!/Palindrome|DoubleLowGuard|orbit196|Canonical/.test(x.source_type)));
ok("after-carries stay unconstrained in public domains",publicSigs.every(x=>!groups(x).filter(g=>!["Nat","Nat → Nat"].includes(g.type)).some(g=>/backCarry[\s\S]*\(i\+1\)/.test(g.type))));
ok("candidate source preserved against both original custody channels",I.raws.source===loadFreeOriginalSource(I.raws.source_transfer));
function loadFreeOriginalSource(raw){const v=JSON.parse(raw);for(const k of ["source_raw","source"]){if(typeof v[k]==="string"&&v[k].startsWith("import "))return v[k];if(v[k]&&typeof v[k].raw==="string")return v[k].raw;}throw Error("original transfer source schema");}
ok("old producers and suites remain unexecuted",I.activity.native===0&&I.activity.host===0&&I.activity.author_builder===0&&I.activity.author_checker===0&&I.activity.author_linear===0&&I.activity.old_suite===0&&I.activity.old_census===0);
findings.push(
"The three public endpoints retain exactly10/23/21 arguments, with no new guard, orbit, realization or domain premise.",
"The source imports only the accepted Foundation module. Four complete physical helper declarations are literal baeb and Root36 copies; the prior167/18 review is reused without replay.",
"Seven new scalar contracts are independently checked on complete finite domains certified by nonnegative affine combinations of their actual source premises.",
"The matched-three lower bound is independently proved by an all-Nat affine certificate. The current M value and reflected bit are not silently bounded for this private implication.",
"The A-following reflected variable in four_previous_a_seven is checked through its full implied range0..7; it is not incorrectly restricted to a bit.",
"The full10 endpoint derives h≤1 from the actual carry and combines the growing balance with the matched previous3+9h frame to force output≥2.",
"The full23 endpoint uses four SAME nongrowing maps, current lower0110 and reflected0000. Its staged implications force J4/9, C9, B9 and F18.",
"The full23 current-index domain is i<N only; no positivity or strict next-column condition is added.",
"The full21 endpoint keeps source widthsN,N+1,N+2, derives the two needed current-index bounds, and uses exactly the previous3/4/12, lower001, previous-back001 frame.",
"The three growing maps force A12,E7,D10 and all six stated current-reflected/next-low carry fields, without D admissibility.",
"Every private call, scalar proof argument and conjunction projection is checked against its instantiated source type.",
"Typed simp bridges preserve the SAME actual maps and carry substitutions. The public proofs avoid a broad omega step.",
"All complete final result fields are checked against their proof projections, including the nine-field full21 tuple.",
"The selected imported audit applies all54 arguments across its three examples and contains three fully qualified axiom queries; the source contains three queries.",
"The original malformed audit is preserved. The current audit differs only by three missing ':= by' separators, exactly21 bytes, with source and theorem types unchanged.",
"The previously unavailable complete Root metadata and saved scalar report were whole-read after Root confirmed Git recovery; the earlier reviewer-created metadata projection remains explicitly distinct.",
"The saved author133/47 preflight and118/8/108 scalar report are bound as custody evidence only. Neither author checker nor earlier mathematics is rerun.",
"This is an independent source/API/arithmetic review, not Lean compilation or kernel validation. All candidate claims remain SOURCE_ONLY_UNCOMPILED."
);
return U.json({
 schema:"p196-seven-three-forward-independent-review-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",
 source:I.pins.source,audit:I.pins.audit,metadata:I.pins.metadata_current,checks:checks.length,findings:findings.length,
 check_results:checks,findings_detail:findings,public_arities:I.publics.map(x=>x.arity),source_axiom_reports:3,audit_axiom_reports:3,
 scalar_contracts:scalarRecords,unbounded_scalar_certificate:unboundedRecord,
 call_records:callRecords,projection_records:projectionRecords,scalar_argument_types:proofTypeRecords,typed_simp_records:simpRecords,final_fields:finalRecords,
 helper_reuse:{report:I.pins.reused_report,reproduction:I.pins.reused_reproduction,checks:167,findings:18,replayed:false},
 preserved_author_audit_repair:{original:I.pins.audit_original,current:I.pins.audit,correction:I.pins.correction,insertions:3,bytes:21,source_corrections:0},
 saved_author_evidence:{preflight:I.pins.author_execution,linear_report:I.pins.author_linear,replayed:false},
 candidate_source_corrections:0,candidate_audit_corrections:0,reviewer_corrections:[{"kind":"REVIEWER_ONLY_TOKEN_CLASSIFICATION_CORRECTION","previous_checker":{"bytes":30020,"sha256":"8d4b1c524efb78aa0adf8a23d0ba4fbc2b8b697b5eb250655f0b6bafb2a1acd2","git_blob":"26de3e92b2893d087749e80330e72987020fb9c2"},"failure":{"bytes":617,"sha256":"c897f784d1dc4898dad8329e0d77ebc9e10c838fb92703c83d1008f20766edfa","git_blob":"af00ba3070df000f805626993d01e1239047dd1a"},"detail":"A substring test for abn≤1 incorrectly matched the prefix of the actual inequality a+abn≤10*ab+9. The selected check inspects the parsed complete inequality token structure. The full certified range remains abn=0..7; no source, audit, input or scalar mathematics changes.","source_corrections":0,"audit_corrections":0,"native_calls":0},{"kind":"REVIEWER_ONLY_TYPED_HAVE_BOUNDARY_CORRECTION","previous_checker":{"bytes":30783,"sha256":"c36c9675a7fb17340c0daebbba9f454ebf42e35f8dba87cc1fabb2e7d56a4774","git_blob":"ef5e773ba54828d2244381a9d29ba820eca9e6ae"},"failure":{"bytes":602,"sha256":"20276daa4c284a8571a34a1a0b265e2498aafb27a885d72b46924df0fe4d7eab","git_blob":"bf57afecac29179f39f87d42ea72f5fe5618076a"},"detail":"The typed-have scanner required ':= by' and spanned the two direct Nat.lt_trans assignments, swallowing the later fLo declaration. The selected context scanner stops at the first ':=' for every typed declaration, and the simp scanner forbids an intervening ':='. Candidate source, audit, input and mathematics are unchanged.","source_corrections":0,"audit_corrections":0,"native_calls":0}],activity:I.activity,transport:I.transport
});
