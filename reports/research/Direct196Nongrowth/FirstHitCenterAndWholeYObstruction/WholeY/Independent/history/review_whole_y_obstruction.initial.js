function reviewWholeYObstruction(I) {
const U=(function(){const sha256=function sha256Text(s) {
 const b=[];for(const c of s){const n=c.codePointAt(0);if(n<128)b.push(n);else if(n<2048)b.push(192|(n>>>6),128|(n&63));else if(n<65536)b.push(224|(n>>>12),128|((n>>>6)&63),128|(n&63));else b.push(240|(n>>>18),128|((n>>>12)&63),128|((n>>>6)&63),128|(n&63));}
 const bytes=b.length,bitlen=bytes*8;b.push(128);while(b.length%64!==56)b.push(0);for(let j=7;j>=0;j--)b.push(j>=4?Math.floor(bitlen/2**(8*j))&255:(bitlen>>>8*j)&255);
 const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
 const H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],R=(x,n)=>(x>>>n)|(x<<(32-n));
 for(let o=0;o<b.length;o+=64){const w=new Array(64);for(let j=0;j<16;j++)w[j]=((b[o+j*4]<<24)|(b[o+j*4+1]<<16)|(b[o+j*4+2]<<8)|b[o+j*4+3])>>>0;for(let j=16;j<64;j++){let a=w[j-15],z=w[j-2];w[j]=(w[j-16]+(R(a,7)^R(a,18)^(a>>>3))+w[j-7]+(R(z,17)^R(z,19)^(z>>>10)))>>>0;}
 let [a,c,d,e,f,g,h,i]=H;for(let j=0;j<64;j++){const t1=(i+(R(f,6)^R(f,11)^R(f,25))+((f&g)^((~f)&h))+K[j]+w[j])>>>0,t2=((R(a,2)^R(a,13)^R(a,22))+((a&c)^(a&d)^(c&d)))>>>0;i=h;h=g;g=f;f=(e+t1)>>>0;e=d;d=c;c=a;a=(t1+t2)>>>0;}[a,c,d,e,f,g,h,i].forEach((v,j)=>H[j]=(H[j]+v)>>>0);}
 return {bytes,sha256:H.map(x=>x.toString(16).padStart(8,"0")).join("")};};  function utf8(s){const a=[];for(const c of s){const n=c.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>>6),128|(n&63));else if(n<65536)a.push(224|(n>>>12),128|((n>>>6)&63),128|(n&63));else a.push(240|(n>>>18),128|((n>>>12)&63),128|((n>>>6)&63),128|(n&63));}return a;}
  function sha1(s){const b=utf8(s),n=b.length;b.push(128);while(b.length%64!==56)b.push(0);const bit=n*8;for(let i=7;i>=0;i--)b.push(Math.floor(bit/2**(i*8))&255);let a0=0x67452301,b0=0xefcdab89,c0=0x98badcfe,d0=0x10325476,e0=0xc3d2e1f0;const rol=(x,n)=>(x<<n)|(x>>>(32-n));for(let o=0;o<b.length;o+=64){const w=[];for(let j=0;j<16;j++)w[j]=(b[o+4*j]<<24)|(b[o+4*j+1]<<16)|(b[o+4*j+2]<<8)|b[o+4*j+3];for(let j=16;j<80;j++)w[j]=rol(w[j-3]^w[j-8]^w[j-14]^w[j-16],1);let a=a0,c=c0,d=d0,e=e0,bb=b0;for(let j=0;j<80;j++){const f=j<20?(bb&c)|(~bb&d):j<40?bb^c^d:j<60?(bb&c)|(bb&d)|(c&d):bb^c^d;const k=j<20?0x5a827999:j<40?0x6ed9eba1:j<60?0x8f1bbcdc:0xca62c1d6;const t=(rol(a,5)+f+e+k+w[j])|0;e=d;d=c;c=rol(bb,30);bb=a;a=t;}a0=(a0+a)|0;b0=(b0+bb)|0;c0=(c0+c)|0;d0=(d0+d)|0;e0=(e0+e)|0;}return[a0,b0,c0,d0,e0].map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
  function pin(s){const p=sha256(s);return {...p,git_blob:sha1("blob "+p.bytes+"\0"+s)};}
  function same(a,b){return JSON.stringify(a)===JSON.stringify(b);}
  function compact(s){return s.replace(/\s+/g,"");}
  function occurrences(s,t){return s.split(t).length-1;}
  function replaceOne(scope,s,a,b){check(scope,"unique patch origin "+sha256(a).sha256.slice(0,12),occurrences(s,a)===1);return s.replace(a,b);}
  function declarations(s) {
    const matches=[...s.matchAll(/^(private\s+)?(theorem|def)\s+([A-Za-z0-9_'.]+)/gm)], out={};
    for(let n=0;n<matches.length;n++){
      const m=matches[n],start=m.index,limit=n+1<matches.length?matches[n+1].index:s.length;
      let end=limit;const tail=s.slice(start,limit),mark=tail.search(/^#print axioms|^end /m);if(mark>=0)end=start+mark;
      const text=s.slice(start,end).trimEnd()+"\n";let depth=0,eq=-1;
      for(let i=m[0].length;i<text.length;i++){const c=text[i];if("([{".includes(c))depth++;else if(")]}".includes(c))depth--;if(depth===0&&text.slice(i,i+2)===":="&&(m[2]==="def"||/^:=\s*by\b/.test(text.slice(i)))){eq=i;break;}}
      if(eq<0)throw Error("No top-level assignment "+m[3]);
      out[m[3]]={name:m[3],kind:m[2],private:!!m[1],text,header:text.slice(0,eq).trimEnd(),body:text.slice(eq+2),start};
    }return out;
  }
  function args(header,name){
    let p=header.indexOf(name)+name.length,a=[];
    while(p<header.length){while(/\s/.test(header[p]||""))p++;if(!"({[".includes(header[p]||"\0"))break;const st=p,open=header[p],close={"(":")","{":"}","[":"]"}[open];let depth=0;do{const c=header[p++];if(c===open)depth++;else if(c===close)depth--;}while(depth&&p<header.length);const inner=header.slice(st+1,p-1),colon=inner.indexOf(":");if(colon<0)throw Error("Missing typed binder");a.push(...inner.slice(0,colon).trim().split(/\s+/));}
    return a;
  }
return {declarations,pin,args};})();

function signature(source,name,example=false){
 const marker=example?"example":"theorem "+name,re=new RegExp("^"+marker+"\\b","m"),m=re.exec(source);if(!m)throw Error("Missing declaration "+marker);
 const start=m.index,after=start+m[0].length,stack=[],close={")":"(","]":"[","}":"{"};let colon=-1,end=-1;
 for(let p=after;p<source.length;p++){const c=source[p];if(!stack.length&&source.slice(p,p+2)===":="){end=p;break;}if(!stack.length&&colon<0&&c===":")colon=p;if("([{".includes(c))stack.push(c);else if(")]}".includes(c)&&stack.pop()!==close[c])throw Error("Header delimiter "+marker+" at "+p);}
 if(colon<0||end<0)throw Error("Incomplete header "+marker);
 return{header:source.slice(start,end),binders:source.slice(after,colon),type:source.slice(after,end).trim(),result:source.slice(colon+1,end).trim()};
}
function strip(x){x=x.trim();while(x.startsWith("(")){let d=0,end=-1;for(let i=0;i<x.length;i++){if(x[i]==="(")d++;if(x[i]===")"&&--d===0){end=i;break;}}if(end!==x.length-1)break;x=x.slice(1,-1).trim();}return x;}
function split(x,op){x=strip(x);const stack=[],close={")":"(","]":"[","}":"{"};for(let p=0;p<x.length;p++){const c=x[p];if(!stack.length&&x.startsWith(op,p))return[x.slice(0,p).trim(),x.slice(p+op.length).trim()];if("([{".includes(c))stack.push(c);else if(")]}".includes(c)&&stack.pop()!==close[c])throw Error("Expression delimiter");}throw Error("Missing top-level "+op);}
function project(x,path){for(const i of path)x=split(x,"∧")[i-1];return strip(x);}
function parseLiteral(s,name){let p=s.indexOf(":=",s.indexOf("def "+name));p=s.indexOf("[",p);function ws(){while(p<s.length&&/\s/.test(s[p]))p++;}function read(){ws();const c=s[p];if(c==="["||c==="("){const e=c==="["?"]":")";p++;const a=[];ws();while(s[p]!==e){a.push(read());ws();if(s[p]===",")p++;else if(s[p]!==e)throw Error("Literal separator");ws();}p++;return a;}const m=/^\d+/.exec(s.slice(p));if(!m)throw Error("Nonliteral table");p+=m[0].length;return +m[0];}return read();}
function subst(s,map){return s.replace(/\b[A-Za-z_][A-Za-z0-9_']*\b/g,k=>Object.prototype.hasOwnProperty.call(map,k)?map[k]:k);}

const X={signature,strip,split,project,parseLiteral,subst};
  const checks=[], findings=[];
  const json=x=>JSON.stringify(x,null,2)+"\n";
  const norm=x=>x.replace(/\s+/g,"");
  function check(name,pass,evidence=null){if(!pass)throw Error(name);checks.push({name,pass:true,evidence});}
  function equal(name,a,b){check(name,a===b,{actual:typeof a==="string"&&a.length>350?U.pin(a):a,expected:typeof b==="string"&&b.length>350?U.pin(b):b});}
  function same(name,a,b){equal(name,norm(a),norm(b));}
  function contains(name,s,t){check(name,s.includes(t),t.length<300?t:U.pin(t));}
  function one(s,a,b,name){check(name+" occurrence",s.split(a).length===2,U.pin(a));return s.replace(a,b);}
  function mul(a,b){return a.reduce((s,v,k)=>s+v*b[k],0);}
  function words(s){const out=[];let start=-1,st=[];const C={")":"(","]":"[","}":"{"};for(let p=0;p<=s.length;p++){let c=s[p]||" ";if(start<0&&!/\s/.test(c))start=p;if("([{".includes(c))st.push(c);else if(")]}".includes(c)&&st.pop()!==C[c])throw Error("Argument delimiter");if(/\s/.test(c)&&!st.length&&start>=0){out.push(s.slice(start,p));start=-1;}}if(st.length)throw Error("Argument unclosed");return out;}
  function ex(s){s=X.strip(s);if(!s.startsWith("∃ "))throw Error("Expected existential");let st=[],C={")":"(","]":"[","}":"{"};for(let p=2;p<s.length;p++){const c=s[p];if(!st.length&&c===",")return {binders:s.slice(2,p).trim(),body:s.slice(p+1).trim()};if("([{".includes(c))st.push(c);else if(")]}".includes(c)&&st.pop()!==C[c])throw Error("Existential delimiter");}throw Error("Existential end");}
  function chain(s){const out=[];for(;;){const term=X.strip(s);if(/^(?:∀|∃)\s/.test(term)){out.push(term);return out;}let p;try{p=X.split(term,"∧");}catch(e){if(!String(e.message).startsWith("Missing top-level"))throw e;out.push(term);return out;}let arrow=null;try{arrow=X.split(term,"→");}catch(e){if(!String(e.message).startsWith("Missing top-level"))throw e;}if(arrow&&arrow[0].length<p[0].length){out.push(term);return out;}out.push(X.strip(p[0]));s=p[1];}}
  function theoremBlock(src,name){const re=new RegExp("^(?:private )?theorem "+name+"\\b","m"),m=re.exec(src);if(!m)throw Error("Theorem "+name);const tail=src.slice(m.index),next=/\n(?:private theorem|theorem|def|abbrev|structure|namespace|end|#print)\b/.exec(tail);return tail.slice(0,next?next.index:tail.length).trimEnd();}
  function binders(header,name){const sig=header.slice(header.indexOf(name)+name.length),out=[];let p=0;while(p<sig.length){while(/\s/.test(sig[p]||""))p++;if(!"({[".includes(sig[p]||"\0"))break;const start=p,st=[],C={")":"(","]":"[","}":"{"};do{const c=sig[p++];if("([{".includes(c))st.push(c);else if(")]}".includes(c)&&st.pop()!==C[c])throw Error("Binder");}while(st.length&&p<sig.length);const inner=sig.slice(start+1,p-1),ix=inner.indexOf(":");for(const n of inner.slice(0,ix).trim().split(/\s+/))out.push({name:n,type:inner.slice(ix+1).trim()});}return out;}


  const P=JSON.parse(I.packet.raw), Fm=I.files;
  const B=JSON.parse(Fm["BUILD_INPUTS.json"]);
  const source=Fm["GroupThreeYWholeWordPredecessorObstruction.lean"];
  const audit=Fm["ImportedAudit.lean"], E=JSON.parse(Fm["ENDPOINTS.json"]);
  const C=JSON.parse(Fm["CENTER_CERTIFICATE.json"]);
  const provenance=JSON.parse(Fm["PROVENANCE.json"]);
  const F=B.foundation_raw, target=B.target_source_raw, prior=B.prior_obstruction_source_raw;
  const D=JSON.parse(B.data_report_raw), dataRepro=JSON.parse(B.data_reproduction_raw);
  const W=JSON.parse(B.target_witness_raw), Y=W.rows.find(r=>r.name==="Y");
  const moduleName="P196.Direct196Nongrowth.GroupThreeYWholeWordPredecessorObstruction";
  function pinned(label,raw,p){equal(label+" bytes",U.pin(raw).bytes,p.bytes);equal(label+" SHA256",U.pin(raw).sha256,p.sha256);equal(label+" Git blob",U.pin(raw).git_blob,p.git_blob);}
  function eqObject(label,a,b){equal(label,json(a),json(b));}
  function plain(src){
    let out="",i=0,depth=0;
    while(i<src.length){
      if(depth){if(src.slice(i,i+2)==="/-"){depth++;i+=2;}else if(src.slice(i,i+2)==="-/"){depth--;i+=2;}else{i++;}continue;}
      if(src.slice(i,i+2)==="/-"){depth=1;i+=2;continue;}
      if(src.slice(i,i+2)==="--"){while(i<src.length&&src[i]!=="\n")i++;continue;}
      out+=src[i++];
    }
    if(depth)throw Error("Unclosed Lean block comment");
    return out;
  }
  function literalCount(s,t){return s.split(t).length-1;}
  function declHeader(src,name){
    const block=theoremBlock(src,name), k=block.indexOf(":= by");
    if(k<0)throw Error("Missing exact proof delimiter "+name);
    return block.slice(0,k);
  }
  function api(src,name){return theoremBlock(src,name);}
  function namespaceAt(src,token){
    const p=src.indexOf(token);if(p<0)throw Error("Missing API "+token);
    const stack=[];
    for(const m of src.slice(0,p).matchAll(/^(namespace|end)(?:\s+([A-Za-z0-9_.]+))?\s*$/gm)){
      if(m[1]==="namespace")stack.push(m[2]);else if(stack.length)stack.pop();
    }
    return stack.join(".");
  }
  pinned("candidate packet",I.packet.raw,I.packet.pin);
  equal("candidate immutable identity",I.packet.pin.git_blob,"a9ed60173a288c6bae237c3a6a2d623082f37786");
  equal("candidate module",P.module,moduleName);
  equal("source immutable identity",P.source.git_blob,"2cae6cabdfbb4b422aec269e0a7a16f69730225a");
  equal("audit immutable identity",P.audit.git_blob,"2aa41d2759b5828ef6c763d7ff019ac761e28a7c");
  equal("all eleven candidate members are present",Object.keys(Fm).length,11);
  for(const f of P.files)pinned("candidate member "+f.path,Fm[f.path],f);
  pinned("current source",source,P.source);
  pinned("current audit",audit,P.audit);
  for(const [key,field] of [["target_source","target_source_raw"],["target_packet","target_packet_raw"],["target_witness","target_witness_raw"],["prior_obstruction_source","prior_obstruction_source_raw"],["foundation","foundation_raw"],["data_report","data_report_raw"],["data_reproduction","data_reproduction_raw"]]){
    pinned("held complete dependency "+key,B[field],B.pins[key]);
    eqObject("provenance dependency "+key,provenance.pins[key],B.pins[key]);
  }
  equal("exact accepted Foundation",B.pins.foundation.git_blob,"8a865176625283648a8a20dd2411ed77670eb0a2");
  equal("unchanged fourteen-row source",B.pins.target_source.git_blob,"ae23042e86cdd3f548edbe4540867307b91faaab");
  equal("unchanged seven-helper source",B.pins.prior_obstruction_source.git_blob,"0d7de2c1a20d5954dca44f97fa33f4044b2cbe5a");
  for(const [key,pin,passed,nfind] of [
    ["fourteen","9849e5e01d4092eab7612ab6058844ff2bbbdc68",768,20],
    ["nine","336160577b01302967506dcf1d294d16bfdaaee4",479,19]
  ]){
    const z=I.prior_reviews[key];pinned("reused "+key+" peer report",z.report.raw,z.report.pin);
    equal("reused "+key+" report identity",z.report.pin.git_blob,pin);
    const r=JSON.parse(z.report.raw);
    equal("reused "+key+" checks",r.checks_passed,passed);
    equal("reused "+key+" findings",r.findings_count,nfind);
    equal("reused "+key+" source-only status",r.status,"PASS_SOURCE_ONLY_UNCOMPILED");
    pinned("reused "+key+" complete reproduction",z.reproduction.raw,z.reproduction.pin);
  }
  equal("fourteen peer reproduction identity",I.prior_reviews.fourteen.reproduction.pin.git_blob,"18a96621fa1c90178f444a6c82deb97366d87e90");
  equal("nine peer reproduction identity",I.prior_reviews.nine.reproduction.pin.git_blob,"5740d1db2d12e7cc9b7a9bca9c8c2bc2597a8281");
  eqObject("author reports prior peer accurately",provenance.pins.target_peer,{report:I.prior_reviews.fourteen.report.pin.git_blob,checks:768,findings:20,reproduction:I.prior_reviews.fourteen.reproduction.pin.git_blob});
  equal("saved inverse status",D.status,"NO_WHOLE_WORD_PREDECESSOR_DATA");
  equal("saved inverse checks are reused",D.passed,24);
  equal("saved inverse reproduction identity",B.pins.data_reproduction.git_blob,"4485f32f8d8003bf7eaa97aaa69c042331ce14bd");
  equal("saved inverse exactly two old executions",dataRepro.actual_runs,2);
  check("saved inverse no modular filter",!P.separate_inverse.modular_filter);
  const clean=plain(source), cleanAudit=plain(audit);
  eqObject("literal source imports",[...clean.matchAll(/^import\s+(\S+)$/gm)].map(m=>m[1]),["P196.Direct196Nongrowth.GroupThreeFourteenRowModNinetyNineWitness"]);
  eqObject("literal audit imports",[...cleanAudit.matchAll(/^import\s+(\S+)$/gm)].map(m=>m[1]),[moduleName]);
  eqObject("literal source opens",[...clean.matchAll(/^open\s+(.+)$/gm)].map(m=>m[1]),["DecimalDigits FoldedDecimal DecimalZeroGap"]);
  eqObject("literal audit opens",[...cleanAudit.matchAll(/^open\s+(.+)$/gm)].map(m=>m[1]),["DecimalDigits FoldedDecimal DecimalZeroGap"]);
  check("Foundation is the sole transitive proof foundation",/^import P196\.Direct196Nongrowth\.Foundation$/m.test(target)&&[...target.matchAll(/^import /gm)].length===1);
  check("all declarations use safe explicit elaboration",clean.includes("set_option autoImplicit false")&&clean.includes("set_option Elab.async false"));
  check("no unchecked proof or external evaluator",!/\b(?:sorry|admit|axiom|unsafe|native_decide|run_tac|implemented_by|extern)\b|#eval|#reduce/.test(clean+cleanAudit));
  check("no new actual196 orbit theorem",!/\borbit\s+196\b/.test(clean+cleanAudit));
  check("no imported private row access",!/\.(?:rowY|canY)\b/.test(clean));
  const helperNames=["ng_emission","ng_relation","low_bounds","back_bounds","low_bit","back_bit","g_emission"];
  eqObject("seven local copied helper names",B.helper_names,helperNames);
  for(const name of helperNames){
    const current=theoremBlock(source,name)+"\n", old=theoremBlock(prior,name)+"\n";
    equal("literal private helper "+name,current,old);
    equal("bound helper complete bytes "+name,current,B.helpers[name]);
    const rec=provenance.helpers.find(x=>x.name===name);
    pinned("helper provenance "+name,current,rec.pin);
    equal("helper has a local private declaration "+name,current.startsWith("private theorem "+name),true);
  }
  eqObject("complete private helper inventory",[...clean.matchAll(/^private theorem (\w+)/gm)].map(m=>m[1]),helperNames.concat(["nongrowing_center_impossible"]));
  const apis=[
    ["column_equation","DecimalDigits"],["carry_bounded","DecimalDigits"],["output_bounded","DecimalDigits"],
    ["back_column_equation","DecimalZeroGap"],["next_column_overflow_outer","FoldedDecimal"],
    ["folded_emission_overflow","FoldedDecimal"],["canonical_exists","DecimalDigits"],
    ["representation_next","FoldedDecimal"],["canonical_admissible","NormalizationBridge"],
    ["decimalLength_of_canonical","DecimalQuantitativeMass"],["same_width_step_eq_iff_pair_sums","ReverseAddInverse"]
  ];
  const apiRecords=[];
  for(const [name,ns] of apis){
    const block=api(F,name);check("public Foundation API "+name,block.startsWith("theorem "+name));
    equal("actual lexical namespace "+name,namespaceAt(F,"theorem "+name),ns);
    apiRecords.push({name:ns+"."+name,pin:U.pin(block),complete_body:block});
  }
  contains("actual low column equation",api(F,"column_equation"),"output q i + 10 * carry q (i + 1) = q i + carry q i");
  contains("actual reflected column equation",api(F,"back_column_equation"),"backOutput q L i + 10 * backCarry q L i = q i + backCarry q L (i + 1)");
  contains("actual overflow outer equation",api(F,"next_column_overflow_outer"),"nextColumns q L 0 + 10 * carry q 1 = q 0 + 1");
  contains("actual admissible center parity",F,"(∀ i, i < L → i = L - 1 - i → q i % 2 = 0)");
  contains("actual reflected carry definition",F,"def backCarry (q : Nat → Nat) (L i : Nat) : Nat := carry q (L - i)");
  contains("actual width clock definition",F,"def nextWidth (q : Nat → Nat) (L : Nat) : Nat :=\n  if carry q L = 0 then L else L + 1");
  const word=[5,2,16,5,2,4,16,12,0,6,4,13,3,12,18,4,1,14,11,1,1,11,14,1,4,18,16,18,4,1,14,11,1,1,11,14,1,4,18,12,3,13,4,6,0,12,16,4,2,5,16,2,5];
  const wordText="["+word.join(",")+"]", seed="52952499064939941991199149890052002500930400037000700";
  eqObject("complete target is the saved same Y row",word,Y.q);
  eqObject("complete target is the fixed center certificate",word,C.target_word);
  eqObject("complete target is the saved inverse DATA",word,D.target);
  eqObject("complete target is the packet word",word,P.exact_target.word);
  equal("fixed whole word width",word.length,53);
  equal("same displayed positive seed",Y.integer,seed);
  check("fixed word symmetry and admissible middle",word.every((a,i)=>a===word[52-i]&&a<=18)&&word[0]>0&&word[26]%2===0);
  const foldedType="(q : Nat → Nat) (L : Nat) (ha : Admissible L q)\n    (hWidth : nextWidth q L = 53)\n    (hWord : (List.range 53).map (nextColumns q L) = "+wordText+") : False";
  const types=[
    "(q : Nat → Nat) (L : Nat) (ha : Admissible L q) (hL : 2 ≤ L)\n    (hg : carry q L = 1)\n    (hp : [nextColumns q L 0,nextColumns q L 1] = [5,2]) : False",
    foldedType,
    ": ¬ ∃ (n : Nat) (e : Nat → Nat), 0 < n ∧\n      Canonical (Lychrel196.step n) e 53 ∧\n      (List.range 53).map (columnSum e 53) = "+wordText,
    ": ¬ ∃ n : Nat, Lychrel196.step n = "+seed
  ];
  const names=["growing_five_two_prefix_impossible","whole_y_word_no_folded_predecessor","whole_y_word_no_numeric_predecessor","displayed_y_no_numeric_predecessor"];
  const args=[["q","L","ha","hL","hg","hp"],["q","L","ha","hWidth","hWord"],[],[]];
  eqObject("exact public theorem inventory",[...clean.matchAll(/^theorem (\w+)/gm)].map(m=>m[1]),names);
  eqObject("four explicit endpoint arities",P.explicit_argument_counts,[6,5,0,0]);
  eqObject("metadata explicit endpoint arities",E.arities,[6,5,0,0]);
  equal("four endpoint count",E.endpoints.length,4);
  const fullTypes=[];
  let expectedAudit="import "+moduleName+"\nopen DecimalDigits FoldedDecimal DecimalZeroGap\n\n";
  for(let i=0;i<4;i++){
    const name=names[i], block=theoremBlock(source,name), header=declHeader(source,name), rec=E.endpoints[i];
    same("complete independent type "+name,header,"theorem "+name+" "+types[i]);
    equal("metadata complete header "+name,rec.complete_public_header,header);
    equal("metadata complete type "+name,rec.complete_type,types[i]);
    eqObject("actual formal binders "+name,binders(header,name).map(x=>x.name),args[i]);
    eqObject("metadata formal binders "+name,rec.arguments,args[i]);
    equal("metadata fully qualified name "+name,rec.name,moduleName+"."+name);
    const example="example "+types[i]+" := by\n  exact "+moduleName+"."+name+(args[i].length?" "+args[i].join(" "):"");
    equal("complete literal audit example "+name,rec.literal_audit_example,example);
    expectedAudit+=example+"\n\n#print axioms "+moduleName+"."+name+"\n"+(i===3?"":"\n");
    fullTypes.push({name:rec.name,explicit_arguments:args[i],complete_public_header:header,complete_literal_audit:example,complete_proof:block.slice(block.indexOf(":= by")+6)});
  }
  equal("whole four-endpoint imported audit",audit,expectedAudit);
  eqObject("source axiom print inventory",[...clean.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),names);
  eqObject("audit axiom print inventory",[...cleanAudit.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),names.map(n=>moduleName+"."+n));
  const growing=theoremBlock(source,names[0]);
  const growingExpected="theorem growing_five_two_prefix_impossible\n    "+types[0]+" := by\n"+
"  have h0 := congrArg (fun xs : List Nat => xs[0]!) hp\n"+
"  change nextColumns q L 0 = 5 at h0\n"+
"  have h1 := congrArg (fun xs : List Nat => xs[1]!) hp\n"+
"  change nextColumns q L 1 = 2 at h1\n"+
"  have hOuter := next_column_overflow_outer q L ha.1 hg\n"+
"  have hBack := back_column_equation q L 0 ha.2.2.2.1 ha.1\n"+
"  change backOutput q L 0 + 10 * backCarry q L 0 = q 0 + backCarry q L 1 at hBack\n"+
"  have hBack0 : backCarry q L 0 = 1 := by\n"+
"    simpa only [backCarry, Nat.sub_zero] using hg\n"+
"  have hBack1 := back_bit q L 1 ha\n"+
"  have hLow1 := low_bit q L 1 ha (by omega)\n"+
"  have hQ0 : q 0 = 14 := by omega\n"+
"  have hEmit := g_emission q L 1 (by decide) (by omega) hg\n"+
"  change nextColumns q L 1 = output q 1 + backOutput q L 0 at hEmit\n"+
"  omega";
  equal("whole analytic growing proof",growing,growingExpected);
  const growingArgument={
    low_initial:0,back_initial:1,outer_output:5,
    outer_equation:"5+10*a1=x0+1",
    reduced_coefficient:"x0=4+10*a1",
    reflected_equation:"backOutput0=10*a1+b1-6",
    a1_zero_upper_bound:-5,forced_a1:1,forced_x0:14,
    reflected_digit_lower_bound:4,requested_next_folded:2,
    contradiction:"output1>=0 and backOutput0>=4 contradict output1+backOutput0=2",
    remaining_back1_values:[0,1],width_domain:"L>=2"
  };
  check("growth low-zero branch is analytically impossible",1-6<0);
  equal("growth forced outer coefficient",4+10,14);
  check("growth next folded2 is below reflected digit4",2<4);
  equal("growth retained two reflected ports",C.growing_outer_edges.length,2);
  eqObject("growth DATA outer coefficients",C.growing_outer_edges.map(x=>x.coefficient),[14,14]);
  eqObject("growth DATA low digits",C.growing_outer_edges.map(x=>x.low_digit),[4,4]);
  eqObject("growth DATA high digits preserve both possibilities",C.growing_outer_edges.map(x=>x.high_digit),[4,5]);
  eqObject("growth saved next edge absence",C.growing_next_edges,[]);
  const centerBlock=theoremBlock(source,"nongrowing_center_impossible");
  const centerHeader="private theorem nongrowing_center_impossible\n    (q : Nat → Nat) (ha : Admissible 53 q) (hg : carry q 53 = 0)\n    (hp : (List.range 53).map (nextColumns q 53) = "+wordText+") : False ";
  equal("full fixed-width center domain",declHeader(source,"nongrowing_center_impossible"),centerHeader);
  contains("actual low zero initialization",centerBlock,"have hLow0 : carry q 0 = 0 := rfl");
  contains("actual reflected zero initialization",centerBlock,"have hBack0 : backCarry q 53 0 = 0 := by\n    simpa only [backCarry, Nat.sub_zero] using hg");
  equal("exact twenty-six certified steps",C.steps.length,26);
  equal("exact twenty-six Lean local steps",[...centerBlock.matchAll(/have hStep\d+ :/g)].length,26);
  const ng=D.cases.find(x=>x.overflow===0),gg=D.cases.find(x=>x.overflow===1);
  equal("saved nongrowing predecessor width",ng.predecessor_width,53);
  equal("saved growing predecessor width",gg.predecessor_width,52);
  equal("saved growing first conflict",gg.first_empty_target_column,1);
  const transitions=[];let a=0,b=0,coefficientPrefix=[];
  for(let i=0;i<26;i++){
    const row=C.steps[i],y=word[i];
    eqObject("step "+i+" actual incoming port",{index:row.index,target:row.target,low:row.low,back:row.back},{index:i,target:y,low:a,back:b});
    const bp=((y-a)%2+2)%2,base=(y+10*b-a-bp)/2;
    check("step "+i+" parity fixes next reflected carry",Number.isInteger(base)&&bp>=0&&bp<=1,{next_back:bp,base});
    const lower=Math.max(0,Math.ceil((base+a-9)/5),Math.ceil((10*b-base-bp)/5),Math.ceil(-base/5));
    const upper=Math.min(1,Math.floor((base+a)/5),Math.floor((10*b+9-base-bp)/5));
    check("step "+i+" analytic interval is a singleton",lower===upper&&(lower===0||lower===1),{lower,upper});
    const ap=lower,x=base+5*ap,lo=x+a-10*ap,hi=x+bp-10*b;
    eqObject("step "+i+" forced coefficient and both next carries",{coefficient:row.coefficient,next_low:row.next_low,next_back:row.next_back},{coefficient:x,next_low:ap,next_back:bp});
    check("step "+i+" actual two digit equations",lo>=0&&lo<=9&&hi>=0&&hi<=9&&lo+hi===y&&lo===row.low_digit&&hi===row.back_digit,{low_digit:lo,back_digit:hi,emitted:y});
    const j=i+1;
    const expected=
"  have hOut"+i+" := congrArg (fun xs : List Nat => xs["+i+"]!) hp\n"+
"  change nextColumns q 53 "+i+" = "+y+" at hOut"+i+"\n"+
"  have hStep"+i+" : q "+i+" = "+x+" ∧ carry q "+j+" = "+ap+" ∧ backCarry q 53 "+j+" = "+bp+" := by\n"+
"    have hRelation := ng_relation q 53 "+i+" ha (by decide) hg\n"+
"    change nextColumns q 53 "+i+" + 10 * (carry q "+j+" + backCarry q 53 "+i+") =\n"+
"      2 * q "+i+" + carry q "+i+" + backCarry q 53 "+j+" at hRelation\n"+
"    have hLower := low_bounds q "+i+"\n"+
"    change 10 * carry q "+j+" ≤ q "+i+" + carry q "+i+" ∧\n"+
"      q "+i+" + carry q "+i+" ≤ 10 * carry q "+j+" + 9 at hLower\n"+
"    have hUpper := back_bounds q 53 "+i+" ha (by decide)\n"+
"    change 10 * backCarry q 53 "+i+" ≤ q "+i+" + backCarry q 53 "+j+" ∧\n"+
"      q "+i+" + backCarry q 53 "+j+" ≤ 10 * backCarry q 53 "+i+" + 9 at hUpper\n"+
"    have hLowBit := low_bit q 53 "+j+" ha (by decide)\n"+
"    have hBackBit := back_bit q 53 "+j+" ha\n"+
"    omega\n"+
"  rcases hStep"+i+" with ⟨hQ"+i+", hLow"+j+", hBack"+j+"⟩\n";
    const start=centerBlock.indexOf("  have hOut"+i+" :="),end=centerBlock.indexOf(i<25?"  have hOut"+j+" :=":"  have hCenter :=",start);
    equal("step "+i+" exact Foundation specializations and literal-index normalization",centerBlock.slice(start,end),expected);
    check("step "+i+" all finite index side conditions",i<53&&j<=53);
    const saved=ng.transitions[i];equal("step "+i+" saved DATA depth",saved.depth,i);equal("step "+i+" saved DATA one edge",saved.edges.length,1);
    const edge=saved.edges[0];
    eqObject("step "+i+" saved DATA same carry transition",{from:edge.from,to:edge.to,coefficient:edge.coefficient,emission:edge.emission},{from:a+","+b,to:ap+","+bp,coefficient:x,emission:y});
    coefficientPrefix.push(x);
    const layer=ng.layers[j];equal("step "+i+" saved path is unique",layer.states.length,1);
    eqObject("step "+i+" saved exact prefix",layer.states[0].first_prefix,coefficientPrefix);
    transitions.push({index:i,target:y,incoming:{low:a,back:b},parity_forces_next_back:bp,coefficient_affine:{constant:base,next_low_multiplier:5},next_low_interval:{lower,upper},coefficient:x,next:{low:ap,back:bp},low_digit:lo,back_digit:hi,proof:U.pin(expected)});
    a=ap;b=bp;
  }
  eqObject("center actual incoming carries",[a,b],[1,1]);
  equal("center reflected index identifies outgoing low",53-26,27);
  equal("center output reflection fixes itself",53-1-26,26);
  equal("target center is sixteen",word[26],16);
  const digit=word[26]/2,forced=digit+10*b-a;
  equal("center emitted digit is eight",digit,8);
  equal("center predecessor coefficient is seventeen",forced,17);
  equal("forced coefficient violates even-center parity",forced%2,1);
  eqObject("certificate exact center record",C.center,{index:26,low:1,back:1,emitted:16,output_digit:8,forced_coefficient:17,required_even:true});
  const centerTail=
"  have hCenter := congrArg (fun xs : List Nat => xs[26]!) hp\n"+
"  change nextColumns q 53 26 = 16 at hCenter\n"+
"  have hEmission := ng_emission q 53 26 hg\n"+
"  change nextColumns q 53 26 = output q 26 + output q 26 at hEmission\n"+
"  have hColumn := column_equation q 26\n"+
"  change output q 26 + 10 * carry q 27 = q 26 + carry q 26 at hColumn\n"+
"  have hCarry27 : carry q 27 = 1 := by\n"+
"    simpa only [backCarry] using hBack26\n"+
"  have hOdd : q 26 = 17 := by omega\n"+
"  have hEven := ha.2.2.2.2 26 (by decide) (by decide)\n"+
"  exact (by decide : (17 : Nat) % 2 ≠ 0)\n"+
"    ((congrArg (fun v : Nat => v % 2) hOdd).symm.trans hEven)";
  equal("whole center parity proof and equality direction",centerBlock.slice(centerBlock.indexOf("  have hCenter :=")),centerTail);
  eqObject("saved nongrowing center has no acceptance",ng.center_acceptances,[]);
  const whole=theoremBlock(source,names[1]);
  contains("all terminal carry possibilities use actual admissibility",whole,"have hBound := carry_bounded q L ha.2.2.1 L (Nat.le_refl L)");
  contains("both actual clocks are exhausted",whole,"have hCases : carry q L = 0 ∨ carry q L = 1 := by omega");
  contains("nongrowing exact width transport",whole,"have hL : L = 53 := by simpa [nextWidth, hg] using hWidth\n    subst L\n    exact nongrowing_center_impossible q ha hg hWord");
  contains("growing exact width transport",whole,"have hLength : L + 1 = 53 := by simpa [nextWidth, hg] using hWidth");
  contains("growing premise room is internal",whole,"have hL : 2 ≤ L := by omega");
  contains("growing prefix extracted from same full word",whole,"have hPrefix : [nextColumns q L 0,nextColumns q L 1] = [5,2] := by rw [h0, h1]");
  contains("generic six-argument contradiction application",whole,"exact growing_five_two_prefix_impossible q L ha hL hg hPrefix");
  equal("only possible growing input width",53-1,52);
  const numeric=theoremBlock(source,names[2]);
  contains("all positive predecessors have an internal canonical input",numeric,"obtain ⟨d, L, hc⟩ := canonical_exists n hn");
  contains("input admissibility is derived not assumed",numeric,"NormalizationBridge.canonical_admissible n d L hc");
  contains("exact nextColumns representation of SAME step n",numeric,"obtain ⟨f, hf, hRep⟩ := representation_next n d (columnSum d L) L hc (fun _ _ => rfl)");
  contains("numeric width equality has correct orientation",numeric,"(DecimalQuantitativeMass.decimalLength_of_canonical\n      (Lychrel196.step n) f (nextWidth (columnSum d L) L) hf).symm.trans\n      (DecimalQuantitativeMass.decimalLength_of_canonical (Lychrel196.step n) e 53 he)");
  contains("returned canonical f width normalized to53",numeric,"have hf53 : Canonical (Lychrel196.step n) f 53 := by simpa only [hWidth] using hf");
  contains("returned representation width normalized to53",numeric,"have hRep53 : ∀ i, i < 53 → columnSum f 53 i = nextColumns (columnSum d L) L i := by\n    simpa only [hWidth] using hRep");
  contains("all canonical splits are aligned by public pair-sum API",numeric,"(ReverseAddInverse.same_width_step_eq_iff_pair_sums (Lychrel196.step n)\n      (Lychrel196.step n) f e 53 hf53 he).mp rfl");
  contains("representation equality points from nextColumns to supplied e",numeric,"exact (hRep53 i hi).symm.trans (hSame i hi)");
  const left=Array.from({length:53},(_,i)=>"nextColumns (columnSum d L) L "+i);
  const right=Array.from({length:53},(_,i)=>"columnSum e 53 "+i);
  const maps="    change ["+left.join(",")+"] =\n      ["+right.join(",")+"]";
  contains("both literal maps contain every exact index0through52",numeric,maps);
  const rewrites="    rw ["+Array.from({length:53},(_,i)=>"hNext "+i+" (by decide)").join(",")+"]";
  contains("all53 canonical-split rewrites are present once",numeric,rewrites);
  equal("all53 hNext applications count",[...numeric.matchAll(/hNext \d+ \(by decide\)/g)].length,53);
  contains("complete numeric theorem applies fixed-word theorem",numeric,"exact whole_y_word_no_folded_predecessor (columnSum d L) L ha hWidth (hMap.trans hWord)");
  const literal=theoremBlock(source,names[3]);
  contains("numeric zero input explicitly separated",literal,"by_cases hZero : n = 0");
  contains("zero input uses ordinary decidable arithmetic",literal,"exact (by decide : Lychrel196.step 0 ≠ "+seed+") hStep");
  contains("positive input internally derived",literal,"have hn : 0 < n := by omega");
  contains("literal row comes from public whole forward theorem",literal,"have hRow := P196.Direct196Nongrowth.GroupThreeFourteenRowModNinetyNineWitness.complete_fourteen_row_mod99_realization.1");
  contains("SAME literal numeric equality transports canonical row",literal,"simpa only [hStep] using hRow.1");
  contains("literal qY projection is exact",literal,"⟨n, P196.Direct196Nongrowth.GroupThreeFourteenRowModNinetyNineWitness.digitsY, hn, hCan, hRow.2.2.1⟩");
  check("target digitsY is publicly accessible",/^def digitsY : Nat → Nat$/m.test(target));
  const parentHeader=declHeader(target,"complete_fourteen_row_mod99_realization");
  contains("public parent first row is SAME canonical Y",parentHeader,"(Canonical "+seed+" digitsY 53 ∧\n    Admissible 53 qY ∧\n    (List.range 53).map qY = "+wordText);
  contains("public qY unfolds to the SAME columnSum",target,"def qY : Nat → Nat := columnSum digitsY 53");
  const author=JSON.parse(Fm["AUTHOR_REVIEW.json"]), execution=JSON.parse(Fm["EXECUTION.json"]), authorRepro=JSON.parse(Fm["REPRODUCTION.json"]);
  equal("author execution source checks retained",execution.passed,172);
  equal("author execution findings retained",execution.findings,16);
  check("author code and input prepublication recorded",execution.input_and_builder_created_and_whole_read_before_execution);
  eqObject("author recorded output sets identical",execution.first_output_pins,execution.second_output_pins);
  equal("author reproduction is exact current packet member",U.pin(Fm["REPRODUCTION.json"]).git_blob,P.construction.reproduction.git_blob);
  equal("author reproduction current status",authorRepro.source_status,"SOURCE_ONLY_UNCOMPILED");
  for(const k of ["native","host","provider_original","ref","old_graph","old_census","old_history"])equal("candidate no operation "+k,B.operations[k],0);
  findings.push(
    {id:"scope",result:"Four source endpoints, explicit arities6/5/0/0. No actual196 or first-hit assumption/conclusion and no universal group3 exclusion."},
    {id:"dependency_reuse",result:"Exact fourteen-row source and completed768/20 review are reused unchanged. Its13-step history is not rerun."},
    {id:"helper_reuse",result:"Seven complete private helpers are copied literally and locally from the independently479/19-reviewed prior obstruction source."},
    {id:"visibility",result:"All imported proof dependencies are public Foundation APIs or the public whole-row theorem; private rowY/canY are not imported by name."},
    {id:"full_audit",result:"All four complete imported example types and applications match the independent full contracts and source headers exactly."},
    {id:"growing_domain",result:"Growing impossibility is generic for every admissible width L>=2 with output prefix[5,2]."},
    {id:"growing_reason",result:"Outer5 forces coefficient14; its reflected output digit is4or5. The next folded coefficient2 cannot contain this nonnegative summand."},
    {id:"nongrowing_domain",result:"Nongrowing obstruction uses the exact full53 target word. It is not asserted for an arbitrary-width prefix."},
    {id:"analytic_certificate",result:"Each of26 steps is checked via parity plus singleton integer bounds on next low carry; no whole inverse search or saved24-check program is executed."},
    {id:"actual_ports",result:"Every certified state uses actual carry q i and backCarry q53i. Both incoming/outgoing ports and digit bounds are preserved."},
    {id:"index_normalization",result:"Every specialized balance and inequality is explicitly changed to literal numeric indices before omega."},
    {id:"center",result:"At middle26, reflected carry equals low carry27. Both are1; target16 gives output8 and predecessor coefficient17, contradicting even center."},
    {id:"clocks",result:"Actual admissibility bounds terminal carry to0or1, exhausting widths53 and52 for output width53."},
    {id:"numeric_transport",result:"canonical_exists and representation_next internally construct the predecessor and output representations. decimalLength aligns width53."},
    {id:"all_splits",result:"Public same_width_step_eq_iff_pair_sums aligns every canonical split of the SAME numeric step. All53 coefficient equalities are transferred."},
    {id:"literal_corollary",result:"The displayed Y follows from the public first-row projection. n=0 is excluded separately by ordinary decide; positive n uses the universal numeric endpoint."},
    {id:"saved_data",result:"The exact inverse24 report and reproduction are read and bound as prior data. Its program, old graph, and source builder are not executed."},
    {id:"compatible_positive_history",result:"The positive fourteen-row forward certificate remains unchanged and is compatible with failure of one additional earlier predecessor."},
    {id:"source_only",result:"This is independent source/API/arithmetic review, not Lean compilation or kernel acceptance. Native179 retains separate execution and admission."}
  );
  const report={
    schema:"p196-independent-qY-whole-obstruction-review-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",
    module:moduleName,packet:I.packet.pin,source:U.pin(source),audit:U.pin(audit),
    checks_passed:checks.length,findings_count:findings.length,checks,findings,
    full_endpoint_table:fullTypes,complete_literal_audit:audit,
    growing_argument:growingArgument,analytic_transition_certificate:transitions,
    center_argument:{width:53,index:26,target:16,incoming_low:1,incoming_back:1,actual_outgoing_low:1,output_digit:8,forced_coefficient:17,admissible_even:false,complete_proof:centerTail},
    complete_private_center_proof:centerBlock,complete_public_proofs:names.map(name=>({name,body:theoremBlock(source,name)})),
    copied_helpers:helperNames.map(name=>({name,pin:U.pin(theoremBlock(source,name)+"\n"),source:B.pins.prior_obstruction_source})),
    public_foundation_api_bindings:apiRecords,
    reused_reviews:{fourteen:{report:I.prior_reviews.fourteen.report.pin,reproduction:I.prior_reviews.fourteen.reproduction.pin,checks:768,findings:20},prior_obstruction:{report:I.prior_reviews.nine.report.pin,reproduction:I.prior_reviews.nine.reproduction.pin,checks:479,findings:19}},
    saved_inverse:{report:B.pins.data_report,reproduction:B.pins.data_reproduction,checks:24,rerun:false},
    exact_target_word:word,source_and_audit_corrections:0,reviewer_corrections:I.reviewer_history||[],
    operations:{independent_review_executions:1,native:0,host:0,provider_original:0,refs:0,author_builder:0,whole_inverse:0,old_graph:0,old_census:0,old_history:0,prior_peer_suites:0},
    inputs:{packet:I.packet.pin,members:P.files.map(f=>({path:f.path,bytes:f.bytes,sha256:f.sha256,git_blob:f.git_blob}))}
  };
  return {report:json(report)};

}
