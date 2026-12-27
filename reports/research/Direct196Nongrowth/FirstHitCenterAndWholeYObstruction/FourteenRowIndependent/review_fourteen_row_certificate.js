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

function reviewFourteenRowCertificate(input) {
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


  const files=new Map(input.files.map(f=>[f.path,f]));
  const get=p=>{if(!files.has(p))throw Error("Missing complete input "+p);return files.get(p).raw;};
  const pins={};
  for(const f of input.files){const p=U.pin(f.raw);equal("whole input bytes "+f.path,p.bytes,f.pin.bytes);equal("whole input SHA256 "+f.path,p.sha256,f.pin.sha256);equal("whole input Git blob "+f.path,p.git_blob,f.pin.git_blob);pins[f.path]=p;}
  equal("unique input paths",files.size,input.files.length);
  const packetRaw=get("SOURCE_PACKET.json"),packet=JSON.parse(packetRaw);
  equal("immutable candidate packet",U.pin(packetRaw).git_blob,"e20711ff805c634e023b70006e28a3d57d458bbd");
  equal("candidate packet full SHA256",U.pin(packetRaw).sha256,"cc8bb253d1ad42b70ff021a23b76b2ca46f2cdd201fc266cd5bba5d8013f76e7");
  equal("candidate historical status preserved",packet.status,"SOURCE_ONLY_UNCOMPILED_INDEPENDENT_REVIEW_PENDING");
  equal("candidate complete member count",packet.files.length,13);
  const pinOnly=p=>({bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob});
  for(const f of packet.files)equal("candidate member binding "+f.path,json(pins[f.path]),json(pinOnly(f)));
  for(const path of ["search/REPORT.json","search/REPRODUCTION.json"]){
    const f=packet.separate_search.files.find(x=>x.path===path);
    equal("saved DATA member binding "+path,json(pins[path]),json(pinOnly(f)));
  }
  const sourcePath="GroupThreeFourteenRowModNinetyNineWitness.lean";
  const src=get(sourcePath),audit=get("ImportedAudit.lean"),ep=JSON.parse(get("ENDPOINTS.json"));
  const R=JSON.parse(get("EXACT_WITNESS.json")),saved=JSON.parse(get("search/REPORT.json"));
  const authorInput=JSON.parse(get("BUILD_INPUTS.json")),foundation=authorInput.foundation_raw;
  const provenance=JSON.parse(get("PROVENANCE.json")),author=JSON.parse(get("AUTHOR_REVIEW.json"));
  const history=JSON.parse(get("AUTHOR_HISTORY.json")),authorExecution=JSON.parse(get("EXECUTION.json"));
  const authorRepro=JSON.parse(get("REPRODUCTION.json"));
  const moduleName="P196.Direct196Nongrowth.GroupThreeFourteenRowModNinetyNineWitness";
  const names=["Y","X","W","V","S","M","K","J","C","B","F","A","E","D"];
  const publicNames=["positive_mod99_thirteen_step_history","complete_fourteen_row_mod99_realization","exact_predecessor_and_group_three_center_exit"];
  const foundationPin={bytes:218799,sha256:"ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57",git_blob:"8a865176625283648a8a20dd2411ed77670eb0a2"};
  equal("complete exact accepted Foundation embedded",json(U.pin(foundation)),json(foundationPin));
  equal("Foundation source provenance",json(packet.source_provenance.foundation),json(foundationPin));
  equal("author input same DATA report raw",authorInput.data_report_raw,get("search/REPORT.json"));
  equal("author input same DATA reproduction raw",authorInput.data_reproduction_raw,get("search/REPRODUCTION.json"));
  equal("author input complete prior certificate provenance only",json(U.pin(authorInput.prior_certificate_source_raw)),json(packet.source_provenance.prior_certificate));
  equal("public source pin",json(U.pin(src)),json(packet.source));
  equal("public audit pin",json(U.pin(audit)),json(packet.audit));
  equal("public endpoint metadata pin",json(U.pin(get("ENDPOINTS.json"))),json(packet.endpoint_metadata));
  equal("module identity",packet.module,moduleName);
  equal("metadata module identity",ep.module,moduleName);
  equal("metadata full endpoint count",ep.full_endpoints,3);
  equal("metadata zero explicit callers",json(ep.explicit_argument_counts),json([0,0,0]));
  equal("metadata source binding",json(ep.source),json(packet.source));
  equal("metadata audit binding",json(ep.audit),json(packet.audit));
  equal("source only literal import",json([...src.matchAll(/^import (.+)$/gm)].map(m=>m[1])),json(["P196.Foundations.LychrelDigitSums"]));
  equal("packet only literal import",json(packet.literal_imports),json(["P196.Foundations.LychrelDigitSums"]));
  equal("source local options",json([...src.matchAll(/^set_option (.+)$/gm)].map(m=>m[1])),json(["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"]));
  contains("source lexical carry scopes",src,"open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap");
  contains("source module namespace",src,"namespace "+moduleName);
  const clean=src.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
  check("ordinary checked proof terms only",!/\b(?:sorry|admit|native_decide|axiom|unsafe|implemented_by|extern|sorryAx)\b/.test(clean));
  check("no public parameter section or axiom injection",!/^ *(?:variable|parameter|parameters|axiom|opaque|noncomputable)\b/m.test(clean));
  equal("exact three public theorems",json([...clean.matchAll(/^theorem (\w+)/gm)].map(m=>m[1])),json(publicNames));
  contains("explicit finite scope",src,"No actual196 occurrence, exact actual time, arbitrary-width existence or\nfurther predecessor of Y is asserted.");
  equal("author source checks retained",author.passed,163);
  equal("author source findings retained",author.findings_count,18);
  equal("author code was saved before original execution",authorExecution.input_and_current_builder_created_and_whole_read_before_execution,true);
  equal("author two DATA output sets recorded",authorExecution.actual_executions,2);
  equal("author whole output identity recorded",json(authorExecution.first_outputs),json(authorExecution.second_outputs));
  equal("author source status remains uncompiled",authorExecution.source_status,"SOURCE_ONLY_UNCOMPILED");
  for(const f of authorRepro.expected_outputs)equal("author output provenance "+f.path,json(pinOnly(f)),json(pins[f.path]));
  equal("author builder provenance",json(pinOnly(authorRepro.builder)),json(pins["build_source.js"]));
  equal("author complete input provenance",json(pinOnly(authorRepro.input)),json(pins["BUILD_INPUTS.json"]));
  equal("author correction is key-only inverse",
    get("history/build_source_before_signature_key.js").replace("signatures[i].binders.length===0","signatures[i].names.length===0"),get("build_source.js"));
  equal("author old key occurs exactly once",get("history/build_source_before_signature_key.js").split("signatures[i].binders.length===0").length,2);
  equal("author correction no source template edits",history.source_template_changes,0);
  equal("author correction no audit template edits",history.audit_template_changes,0);
  equal("author history no native failure",history.native_failure,false);
  equal("recorded source corrections zero",packet.construction.source_or_audit_corrections,0);
  for(const k of ["actual196_reachability","arbitrary_width_existence","predecessor_of_Y_asserted","full_graph_exhaustion"])equal("scope remains bounded "+k,packet.scope[k],false);
  for(const k of ["native","host","provider_original","ref","old_graph_census","old_rank_replay","old_history_replay","old_author_builder_replay"])equal("candidate operation qualification "+k,packet.scope[k],0);
  equal("saved DATA exact fixed witness count",saved.witnesses.length,1);
  equal("entire chosen witness is saved DATA object",json(R),json(saved.witnesses[0]));
  equal("saved DATA result status",saved.status,"EXPLICIT_FOURTEEN_ROW_MOD99_HISTORY");
  equal("saved search retained separately without execution",saved.passed,246);
  equal("fixed row order",json(R.rows.map(r=>r.name)),json(names));
  equal("fixed row count",R.rows.length,14);
  equal("fixed numeric step count",R.steps.length,13);
  equal("fixed seed identity",R.rows[0].integer,"52952499064939941991199149890052002500930400037000700");
  equal("fixed X identity",R.rows[1].integer,"53652572065343842511224159784251122415924346136426625");
  equal("fixed current identity",R.rows[13].integer,"1069250270000000000000000000736999999999999999999972942970");
  const apis=[
    ["DecimalDigits.Canonical","def Canonical (n : Nat) (d : Nat → Nat) (L : Nat) : Prop :=\n  0 < L ∧ (∀ i, i < L → d i ≤ 9) ∧ 0 < d (L - 1) ∧ value d L = n"],
    ["DecimalDigits.value","def value (d : Nat → Nat) : Nat → Nat\n  | 0 => 0\n  | L + 1 => value d L + d L * 10 ^ L"],
    ["DecimalDigits.reflected","def reflected (d : Nat → Nat) (L : Nat) (i : Nat) : Nat :=\n  d (L - 1 - i)"],
    ["DecimalDigits.columnSum","def columnSum (d : Nat → Nat) (L : Nat) (i : Nat) : Nat :=\n  d i + reflected d L i"],
    ["DecimalDigits.carry","def carry (q : Nat → Nat) : Nat → Nat\n  | 0 => 0\n  | i + 1 => (q i + carry q i) / 10"],
    ["DecimalDigits.output","def output (q : Nat → Nat) (i : Nat) : Nat :=\n  (q i + carry q i) % 10"],
    ["DecimalZeroGap.backCarry","def backCarry (q : Nat → Nat) (L i : Nat) : Nat := carry q (L - i)"],
    ["FoldedDecimal.nextWidth","def nextWidth (q : Nat → Nat) (L : Nat) : Nat :=\n  if carry q L = 0 then L else L + 1"],
    ["DecimalDigits.extended","def extended (q : Nat → Nat) (L i : Nat) : Nat :=\n  if i < L then output q i else carry q L"],
    ["FoldedDecimal.nextColumns","def nextColumns (q : Nat → Nat) (L : Nat) (i : Nat) : Nat :=\n  if carry q L = 0 then columnSum (output q) L i\n  else columnSum (extended q L) (L + 1) i"],
    ["FoldedDecimal.Admissible","def Admissible (L : Nat) (q : Nat → Nat) : Prop :=\n  0 < L ∧ 0 < q 0 ∧ (∀ i, i < L → q i ≤ 18) ∧\n  (∀ i, i < L → q i = q (L - 1 - i)) ∧\n  (∀ i, i < L → i = L - 1 - i → q i % 2 = 0)"],
    ["Lychrel196.orbit","def orbit (n : Nat) : Nat → Nat\n  | 0 => n\n  | k + 1 => step (orbit n k)"],
    ["NormalizationBridge.canonical_admissible","theorem canonical_admissible (n : Nat) (d : Nat → Nat) (L : Nat)\n    (hc : Canonical n d L) : Admissible L (columnSum d L) := by\n  refine ⟨hc.1, ?_, columnSum_bounded d L hc.2.1, columnSum_symmetric d L, ?_⟩\n  · have hl := hc.2.2.1\n    simp only [columnSum, reflected, Nat.sub_zero]\n    omega\n  · intro i hi heq\n    simp only [columnSum, reflected, ← heq]\n    omega"],
    ["FoldedDecimal.step_eq_word_value","theorem step_eq_word_value (n : Nat) (d q : Nat → Nat) (L : Nat)\n    (hcan : Canonical n d L)\n    (hrep : ∀ i, i < L → columnSum d L i = q i) :\n    Lychrel196.step n = value q L := by\n  rcases hcan with ⟨hL, hd, hlead, hn⟩\n  rw [← hn, step_value d L hd (Or.inr hlead), value_output]\n  exact value_congr (columnSum d L) q L hrep"]
  ];
  for(const [name,body] of apis){
    contains("exact public Foundation API "+name,foundation,body);
    check("no private API assumption "+name,!body.startsWith("private "));
  }
  const marks=[...src.matchAll(/^(?:private )?(?:def|theorem) (\w+)\b/gm)],dec=new Map();
  for(let i=0;i<marks.length;i++){
    const end=i+1<marks.length?marks[i+1].index:src.indexOf("\n#print",marks[i].index);
    dec.set(marks[i][1],src.slice(marks[i].index,end<0?src.length:end).trim());
  }
  function declaration(n){if(!dec.has(n))throw Error("Missing declaration "+n);return dec.get(n);}
  function type(n){const s=declaration(n),end=s.indexOf(" := by");if(end<0)throw Error("Missing proof terminator "+n);return s.slice(s.indexOf(":")+1,end).trim();}
  function body(n){const s=declaration(n),at=s.indexOf(" := by");if(at<0)throw Error("Missing proof "+n);return s.slice(at+6).trim();}
  const array=xs=>"["+xs.join(",")+"]";
  function value(ds){let v=0n,p=1n;for(const d of ds){v+=BigInt(d)*p;p*=10n;}return v;}
  function rowType(r){
    const n=r.name,L=r.width,z=r.integer;
    return "Canonical "+z+" digits"+n+" "+L+" ∧\n    Admissible "+L+" q"+n+" ∧\n    "+
      "(List.range "+L+").map q"+n+" = "+array(r.q)+" ∧\n    "+
      "(List.range "+(L+1)+").map (carry q"+n+") = "+array(r.carry)+" ∧\n    "+
      "(List.range "+(L+1)+").map (fun i => backCarry q"+n+" "+L+" i) = "+array(r.back)+" ∧\n    "+
      z+" % 3 = "+r.residues.mod3+" ∧ "+z+" % 9 = "+r.residues.mod9+" ∧\n    "+
      z+" % 11 = 0 ∧ "+z+" % 99 = "+r.residues.mod99+" ∧\n    "+
      "DecimalDigits.value q"+n+" "+L+" % 11 = 0 ∧\n    "+
      "DecimalDigits.value q"+n+" "+L+" % 99 = "+r.folded_value_residue;
  }
  const derived=[],integers=R.rows.map(r=>r.integer);
  for(let index=0;index<14;index++){
    const r=R.rows[index],n=r.name,L=r.width,z=BigInt(r.integer);
    const cases=[...declaration("digits"+n).matchAll(/^\s*\| (\d+) => (\d+)$/gm)].map(m=>[Number(m[1]),Number(m[2])]);
    equal(n+" all consecutive explicit digit cases",json(cases.map(x=>x[0])),json(Array.from({length:L},(_,i)=>i)));
    const digits=cases.map(x=>x[1]);
    equal(n+" every source digit matches fixed witness",json(digits),json(r.digits));
    equal(n+" zero default outside width",declaration("digits"+n).split("| _ => 0").length,2);
    check(n+" positive width and leading digit",L>0&&digits[L-1]>0,{width:L,leading:digits[L-1]});
    check(n+" all canonical digits bounded",digits.every(d=>Number.isInteger(d)&&0<=d&&d<=9));
    equal(n+" independently reconstructed value",value(digits).toString(),r.integer);
    equal(n+" exact decimal width",r.integer.length,L);
    equal(n+" explicit little-endian digits",digits.join(""),r.integer.split("").reverse().join(""));
    const q=digits.map((d,i)=>d+digits[L-1-i]),carry=[0];
    for(const x of q)carry.push(Math.floor((x+carry[carry.length-1])/10));
    const back=carry.slice().reverse(),output=q.map((x,i)=>(x+carry[i])%10);
    const residues={mod3:Number(z%3n),mod9:Number(z%9n),mod11:Number(z%11n),mod99:Number(z%99n)};
    const reverse=BigInt(r.integer.split("").reverse().join("")).toString();
    equal(n+" all actual folded columns",json(q),json(r.q));
    equal(n+" all actual low carries",json(carry),json(r.carry));
    equal(n+" all actual output digits",json(output),json(r.output));
    equal(n+" actual growth bit",carry[L],r.grow);
    check(n+" positive bounded folded coefficients",q[0]>0&&q.every(x=>x<=18));
    check(n+" full reflection symmetry",q.every((x,i)=>x===q[L-1-i]));
    check(n+" even central coefficient if present",L%2===0||q[(L-1)/2]%2===0);
    check(n+" every carry is zero or one",carry.every(x=>x===0||x===1));
    equal(n+" folded value equals direct reverse-add",value(q).toString(),(z+BigInt(reverse)).toString());
    equal(n+" output normalization preserves exact value",(value(output)+BigInt(carry[L])*10n**BigInt(L)).toString(),value(q).toString());
    equal(n+" all four fixed integer residues",json(residues),json(r.residues));
    equal(n+" all folded values zero modulo11",Number(value(q)%11n),0);
    equal(n+" exact folded value modulo99",Number(value(q)%99n),r.folded_value_residue);
    equal(n+" finite mod9 doubling",residues.mod9,Number((8n*2n**BigInt(index))%9n));
    equal(n+" finite mod99 doubling",residues.mod99,Number((44n*2n**BigInt(index))%99n));
    check(n+" integer nonzero modulo3",residues.mod3!==0);
    equal(n+" necessary late phase metadata only",r.necessary_late_time_mod6,(index+5)%6);
    same(n+" public folded definition",declaration("q"+n),"def q"+n+" : Nat → Nat := columnSum digits"+n+" "+L);
    same(n+" complete Canonical proof",
      declaration("can"+n),"private theorem can"+n+" : Canonical "+r.integer+" digits"+n+" "+L+" := by\n"+
      "  refine ⟨by decide, ?_, by decide, by decide⟩\n"+
      "  have hDigits : ∀ i : Fin "+L+", digits"+n+" i ≤ 9 := by decide\n"+
      "  intro i hi\n  exact hDigits ⟨i, hi⟩");
    const computed={...r,back,reverse,folded_value:value(q).toString()};
    same(n+" whole eleven-field row contract",type("row"+n),rowType(computed));
    equal(n+" row exact conjunction count",chain(type("row"+n)).length,11);
    same(n+" row exact local proof and public admissibility application",body("row"+n),
      "exact ⟨can"+n+", NormalizationBridge.canonical_admissible "+r.integer+" digits"+n+" "+L+" can"+n+", "+Array(9).fill("by decide").join(", ")+"⟩");
    derived.push(computed);
  }
  equal("all fixed width values",json(derived.map(r=>r.width)),json([53,53,54,54,54,54,55,55,55,55,55,56,57,58]));
  equal("all thirteen actual clocks",derived.slice(0,13).map(r=>r.grow).join(""),"0100010000111");
  equal("saved witness clock exact",json(R.clock),json(derived.slice(0,13).map(r=>r.grow)));
  equal("all14 mod99 values",json(derived.map(r=>r.residues.mod99)),json([44,88,77,55,11,22,44,88,77,55,11,22,44,88]));
  equal("all14 mod3 values",json(derived.map(r=>r.residues.mod3)),json([2,1,2,1,2,1,2,1,2,1,2,1,2,1]));
  const forwardMaps=[];
  for(let i=0;i<13;i++){
    const r=derived[i],n=derived[i+1],s=R.steps[i];
    equal("step "+i+" complete exact numeric record",json(s),json({from:r.name,to:n.name,n:r.integer,reversed:r.reverse,next:n.integer}));
    equal("step "+i+" direct independent reverse-add",(BigInt(r.integer)+BigInt(r.reverse)).toString(),n.integer);
    equal("step "+i+" actual width transport",n.width,r.width+r.grow);
    const digits=r.output.concat(r.grow?[r.grow]:[]);
    equal("step "+i+" entire normalized digit row",json(digits),json(n.digits));
    const nextColumns=digits.map((x,j)=>x+digits[digits.length-1-j]);
    equal("step "+i+" entire actual nextColumns row",json(nextColumns),json(n.q));
    same("step "+i+" literal public Foundation proof",declaration("step"+r.name),
      "private theorem step"+r.name+" : Lychrel196.step "+r.integer+" = "+n.integer+" := by\n"+
      "  exact (FoldedDecimal.step_eq_word_value "+r.integer+" digits"+r.name+" q"+r.name+" "+r.width+"\n"+
      "    can"+r.name+" (fun _ _ => rfl)).trans (by decide)");
    forwardMaps.push({from:r.name,to:n.name,width:r.width,next_width:n.width,grow:r.grow,nextColumns});
  }
  const seed=integers[0];
  same("orbit base has same fixed seed",declaration("orbit_0"),"private theorem orbit_0 : orbit "+seed+" 0 = "+seed+" := by rfl");
  for(let i=1;i<14;i++)same("orbit "+i+" literal same-seed transport",declaration("orbit_"+i),
    "private theorem orbit_"+i+" : orbit "+seed+" "+i+" = "+integers[i]+" := by\n"+
    "  change Lychrel196.step (orbit "+seed+" "+(i-1)+") = "+integers[i]+"\n"+
    "  exact (congrArg Lychrel196.step orbit_"+(i-1)+").trans step"+names[i-1]);
  const modularType="∀ k, k ≤ 13 → orbit "+seed+" k % 3 ≠ 0 ∧\n"+
    "      orbit "+seed+" k % 9 = (8 * 2^k) % 9 ∧\n"+
    "      orbit "+seed+" k % 11 = 0 ∧\n"+
    "      orbit "+seed+" k % 99 = (44 * 2^k) % 99";
  same("entire bounded modular trace contract",type("finite_modular_trace"),modularType);
  const expectedModular="intro k hk\n  have hCases : "+integers.map((_,i)=>"k = "+i).join(" ∨ ")+" := by omega\n"+
    "  rcases hCases with "+Array(14).fill("rfl").join(" | ")+"\n"+
    integers.map((z,i)=>"  · exact ⟨(fun h => (by decide : "+z+" % 3 ≠ 0)\n"+
      "      ((congrArg (fun n : Nat => n % 3) orbit_"+i+").symm.trans h)),\n"+
      "      (congrArg (fun n : Nat => n % 9) orbit_"+i+").trans (by decide),\n"+
      "      (congrArg (fun n : Nat => n % 11) orbit_"+i+").trans (by decide),\n"+
      "      (congrArg (fun n : Nat => n % 99) orbit_"+i+").trans (by decide)⟩").join("\n");
  same("all14 bounded modular proof branches",body("finite_modular_trace"),expectedModular);
  const expectedHistory="0 < "+seed+" ∧ "+seed+" ≠ 196 ∧\n"+
    "    "+seed+" % 3 = 2 ∧ "+seed+" % 9 = 8 ∧\n"+
    "    "+seed+" % 11 = 0 ∧ "+seed+" % 99 = 44 ∧\n"+
    "    ("+integers.map((z,i)=>"orbit "+seed+" "+i+" = "+z).join(" ∧\n      ")+") ∧\n"+
    "    ("+modularType+")";
  same("complete public same-seed history statement",type(publicNames[0]),expectedHistory);
  same("complete public history proof",body(publicNames[0]),"exact ⟨"+Array(6).fill("by decide").join(", ")+", ⟨"+integers.map((_,i)=>"orbit_"+i).join(", ")+"⟩, finite_modular_trace⟩");
  same("complete public fourteen-row realization statement",type(publicNames[1]),derived.map(r=>"("+rowType(r)+")").join(" ∧\n    "));
  same("complete public realization proof preserves14 row witnesses",body(publicNames[1]),"exact ⟨"+names.map(n=>"row"+n).join(", ")+"⟩");
  const byName=Object.fromEntries(derived.map(r=>[r.name,r]));
  const prefixes={Y:[5,2,16,5,2,4,16,12,0],X:[10,5,12,11,4,9,13,5,1],W:[1,6,8,5,6,14],V:[2,12,16,10,13,8],S:[5,5,14,2,7,17],M:[10,11,8,5,15,15],K:[1,3,10,13,11,12,9],J:[2,7,1,8,4,5,9],C:[4,14,2,16,8,11,9],B:[9,8,6,12,18,2,9],F:[18,16,13,5,17,6,9],D:[1,7,15,11,6,14,2,9,16,9,9,9]};
  const centerItems=["nextWidth qY 53 = 53","(List.range 53).map (nextColumns qY 53) = "+array(byName.X.q),"(∀ i, i < 53 → nextColumns qY 53 i = qX i)"];
  for(const [n,xs] of Object.entries(prefixes)){
    equal("whole retained prefix "+n,json(byName[n].q.slice(0,xs.length)),json(xs));
    centerItems.push("(List.range "+xs.length+").map q"+n+" = "+array(xs));
  }
  centerItems.push("["+derived.slice(0,13).map(r=>"carry q"+r.name+" "+r.width).join(",")+"] = "+array(derived.slice(0,13).map(r=>r.grow)));
  for(const [n,i,v] of [["M",6,12],["M",7,15],["F",5,6],["K",5,12],["D",5,14]]){
    equal("guard q"+n+" "+i,byName[n].q[i],v);centerItems.push("q"+n+" "+i+" = "+v);
  }
  centerItems.push("(∀ i, 7 ≤ i → i < 27 → qK i = 9)","qK 27 ≠ 9");
  check("every earlier K in [7,27) is nine",byName.K.q.slice(7,27).every(v=>v===9),byName.K.q.slice(7,27));
  equal("first K non-nine from7 is samecut27",byName.K.q.findIndex((v,i)=>i>=7&&v!==9),27);
  for(const [n,v] of [["K",6],["J",14],["C",8],["B",18],["F",16]]){
    equal("samecut27 exact "+n+" port",byName[n].q[27],v);centerItems.push("q"+n+" 27 = "+v);
  }
  for(const i of [26,27]){equal("matched M coefficient at "+i,byName.M.q[i],12);centerItems.push("qM "+i+" = 12");}
  for(const i of [27,28]){equal("matched M low carry at "+i,byName.M.carry[i],1);centerItems.push("carry qM "+i+" = 1");}
  equal("actual reflected M carry at center",byName.M.back[27],1);
  equal("M width equals twice SAMEcut",byName.M.width,54);
  equal("samecut is exact M half-width",2*27,byName.M.width);
  equal("K width has odd center27",byName.K.width,2*27+1);
  check("strict inherited room",27<54-5);
  centerItems.push("backCarry qM 54 27 = 1","2*27 = 54","27 < 54-5",seed+" % 99 = 44",integers[1]+" % 99 = 88",integers[13]+" % 99 = 88");
  same("complete public predecessor and center contract",type(publicNames[2]),centerItems.join(" ∧\n    "));
  equal("center full public conjunction count",chain(type(publicNames[2])).length,38);
  const centerProof="have hYX : ∀ i, i < 53 → nextColumns qY 53 i = qX i := by\n"+
    "    have hFinite : ∀ i : Fin 53, nextColumns qY 53 i.val = qX i.val := by decide\n"+
    "    intro i hi\n    exact hFinite ⟨i, hi⟩\n"+
    "  have hBefore : ∀ i, 7 ≤ i → i < 27 → qK i = 9 := by\n"+
    "    have hFinite : ∀ i : Fin 27, 7 ≤ i.val → qK i.val = 9 := by decide\n"+
    "    intro i hLow hHigh\n    exact hFinite ⟨i, hHigh⟩ hLow\n"+
    "  exact ⟨"+centerItems.map((_,i)=>i===2?"hYX":i===21?"hBefore":"by decide").join(", ")+"⟩";
  same("complete finite Y map and strict earlier-interval proof",body(publicNames[2]),centerProof);
  equal("Y to X is genuinely nongrowing",byName.Y.grow,0);
  equal("Y to X complete nextColumns",json(forwardMaps[0].nextColumns),json(byName.X.q));
  equal("X new ninth coefficient is1",byName.X.q[8],1);
  check("fixed excluded zero-ending prefix is not reused",json(byName.X.q.slice(0,9))!==json([10,5,12,11,4,9,13,5,0]));
  equal("new width53 X differs from excluded width29 word",byName.X.width,53);
  const headerTable=[];
  for(let i=0;i<3;i++){
    const n=publicNames[i],e=ep.endpoints[i],decl=declaration(n),head=decl.slice(0,decl.indexOf(":=")),fullType=type(n);
    equal("ordered complete endpoint name "+n,e.name,moduleName+"."+n);
    equal("zero explicit public callers "+n,binders(head,n).length,0);
    equal("metadata zero explicit public count "+n,e.argument_count,0);
    equal("metadata no hidden binders "+n,json(e.arguments),json([]));
    equal("entire public header metadata "+n,e.complete_public_header,head);
    equal("entire public type metadata "+n,e.complete_type,fullType);
    const literal="example :\n    "+fullType+" := by\n  exact "+moduleName+"."+n;
    equal("complete imported literal example metadata "+n,e.literal_audit_example,literal);
    contains("complete imported literal example present "+n,audit,literal);
    contains("source axiom query "+n,src,"#print axioms "+n);
    contains("imported axiom query "+n,audit,"#print axioms "+moduleName+"."+n);
    headerTable.push({name:moduleName+"."+n,explicit_arguments:0,complete_public_header:head,complete_type:fullType,literal_imported_audit:literal});
  }
  const auditPrefix="import "+moduleName+"\nopen Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap\nopen "+moduleName+"\n\n";
  const expectedAudit=auditPrefix+headerTable.map(h=>h.literal_imported_audit+"\n\n#print axioms "+h.name).join("\n\n")+"\n";
  equal("whole imported audit exact reconstruction",audit,expectedAudit);
  equal("complete local declaration inventory",json([...dec.keys()]),json(names.flatMap(n=>["digits"+n,"q"+n,"can"+n,"row"+n]).concat(names.slice(0,13).map(n=>"step"+n),integers.map((_,i)=>"orbit_"+i),["finite_modular_trace"],publicNames)));
  const privateNames=[...clean.matchAll(/^private theorem (\w+)/gm)].map(m=>m[1]);
  equal("complete private inventory locally declared",json(privateNames),json(names.flatMap(n=>["can"+n,"row"+n]).concat(names.slice(0,13).map(n=>"step"+n),integers.map((_,i)=>"orbit_"+i),["finite_modular_trace"])));
  check("all imported full statements use public definitions",headerTable.every(h=>privateNames.every(n=>!new RegExp("\\b"+n+"\\b").test(h.complete_type))));
  check("no positive actual196 orbit premise or conclusion",!/\borbit\s+196\b/.test(clean));
  check("no arbitrary input or predecessor-of-Y statement",headerTable.every(h=>!/\bCanonical \(orbit 196|\b∃\s+.*Canonical|\b∀\s+(?:n|Y|X|L)\b/.test(h.complete_type)));
  equal("metadata SAME seed",ep.seed,seed);
  equal("metadata exact rows",ep.rows,14);
  equal("metadata exact steps",ep.steps,13);
  equal("metadata SAME N",ep.N,54);
  equal("metadata SAME first exit",ep.first_K_non_nine,27);
  equal("metadata current width",ep.current_width,58);
  equal("actual time remains unbound",ep.actual_time_unbound,true);
  findings.push(
    {id:"scope",finding:"Three zero-caller endpoints certify a single positive finite history beginning at the explicit Y integer. They make no claim of occurrence in orbit196, an exact actual time, a predecessor of Y, or arbitrary-width existence."},
    {id:"saved_data",finding:"The complete fixed witness object, fourteen rows, thirteen step records and selected path metadata match saved DATA report51e60 exactly. No search, inverse solver, saved graph producer or author builder was executed."},
    {id:"canonical",finding:"Each explicit digit function is checked independently for width, positive leading digit, digit bounds and exact decimal value. The bounded Fin proof matches every field of the public Canonical definition."},
    {id:"admissible",finding:"Every q is the actual columnSum of the same digits and width. Public canonical_admissible is correctly applied; positivity, coefficient bounds, reflection symmetry and even middle coefficients also agree with independent arithmetic."},
    {id:"carries",finding:"Every lower carry and output digit is recomputed from the recurrence. Every full reflected-carry list uses carry at width minus index, including both endpoints."},
    {id:"reverse_add",finding:"Thirteen BigInt reversals and exact additions reproduce all successive integers. The entire normalized digit rows, folded values and nextColumns rows agree for every adjacent pair."},
    {id:"step_api",finding:"Each private numeric-step lemma invokes the exact public FoldedDecimal.step_eq_word_value with its own canonical digits. Its representation equality is definitional; the remaining arithmetic is ordinary decide."},
    {id:"orbit",finding:"The fourteen orbit equalities retain one seed and consecutive times0 through13, with each successor proved by congrArg step of the previous equality."},
    {id:"modular",finding:"The complete finite mod99 trace begins44,88,77,55,11,22 and continues the doubling cycle. All fourteen integers and folded values are zero modulo11; each integer is nonzero modulo3. The source proves the bounded mod3/9/11/99 formula for every k<=13."},
    {id:"time_scope",finding:"The saved necessary phase Y-time mod6=5 is retained as metadata only. The public fixed-seed statements do not identify any time in the196 orbit."},
    {id:"clock",finding:"The complete thirteen-edge clock is0100010000111. The first edge Y to X is nongrowing at width53; the final current width is58."},
    {id:"predecessor",finding:"The public predecessor result contains both the complete53-entry nextColumns list and the bounded pointwise equality to the same qX. The new X prefix has ninth entry1, distinct from the previously excluded zero-ending prefix."},
    {id:"prefixes",finding:"All group-three retained prefixes and guards are literal slices of the complete rows, including M6=12, M7=15, F5=6, K5=12 and current D5=14."},
    {id:"first_exit",finding:"Every K coefficient from index7 through26 is nine. The same first non-nine cut27 has K/J/C/B/F tuple6/14/8/18/16."},
    {id:"center",finding:"The center equality remains explicit: M width54 equals twice cut27; K width55 has its center there. M26=M27=12, low M27=M28=1 and reflected M27=1 are checked directly."},
    {id:"audit",finding:"All three complete public types and literal imported examples reconstruct the entire audit exactly. The metadata retains the complete headers, including every finite list and interval guard."},
    {id:"visibility",finding:"The only proof import is the exact Foundation source. Digit and q definitions are public; private canonical, row, step and orbit lemmas are local and do not appear in imported audit types."},
    {id:"proof_method",finding:"The source uses ordinary decide for fixed arithmetic plus one bounded omega split for the14 time cases. It contains no sorry, admit, native_decide, extra axiom or unsafe declaration."},
    {id:"history",finding:"The author-only pre-execution .binders-to-.names key correction is retained with its exact inverse. No candidate source or audit correction was made by this independent review."},
    {id:"native_pending",finding:"This report is source/API/specification and fixed-data verification only. No Lean compile, object replay, imported-audit execution, provider-original intake, host process or ref change occurred."}
  );
  const report={schema:"p196-independent-fourteen-row-finite-certificate-review-v1",
    status:"PASS_SOURCE_ONLY_UNCOMPILED",candidate:U.pin(packetRaw),module:moduleName,
    source:U.pin(src),audit:U.pin(audit),foundation:foundationPin,checks_passed:checks.length,findings_count:findings.length,
    checks,findings,full_endpoint_table:headerTable,independently_recomputed_rows:derived,
    complete_forward_maps:forwardMaps,exact_complete_audit:audit,public_foundation_apis:apis.map(([name,body])=>({name,body})),
    inputs:pins,source_corrections:[],reviewer_corrections:input.reviewer_corrections||[],
    execution:{cloud_data_only:true,native:0,host:0,provider_original:0,ref:0,search:0,graph_producer:0,inverse_solver:0,author_builder:0,old_certificate_replay:0}};
  return{report:json(report)};
}
