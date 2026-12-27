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


function reviewActualStrictMidpoint(input) {
  const checks=[], findings=[];
  const json=x=>JSON.stringify(x,null,2)+"\n";
  const norm=x=>x.replace(/\s+/g,"");
  function check(name,pass,evidence=null){if(!pass)throw Error(name);checks.push({name,pass:true,evidence});}
  function equal(name,a,b){check(name,a===b,{actual:typeof a==="string"&&a.length>350?U.pin(a):a,expected:typeof b==="string"&&b.length>350?U.pin(b):b});}
  function same(name,a,b){equal(name,norm(X.strip(a)),norm(X.strip(b)));}
  function exactPin(name,raw,pin){const got=U.pin(raw);for(const k of ["bytes","sha256","git_blob"])equal(name+" "+k,got[k],pin[k]);return got;}
  function contains(name,s,t){check(name,s.includes(t),t.length<400?t:U.pin(t));}
  function onlyOnce(name,s,t){equal(name,s.split(t).length-1,1);}
  function words(s){const out=[];let start=-1,st=[];const C={")":"(","]":"[","}":"{"};for(let p=0;p<=s.length;p++){let c=s[p]||" ";if(start<0&&!/\s/.test(c))start=p;if("([{".includes(c))st.push(c);else if(")]}".includes(c)&&st.pop()!==C[c])throw Error("Argument delimiter");if(/\s/.test(c)&&!st.length&&start>=0){out.push(s.slice(start,p));start=-1;}}if(st.length)throw Error("Argument unclosed");return out;}
  function ex(s){s=X.strip(s);if(!s.startsWith("∃ "))throw Error("Expected existential");let st=[],C={")":"(","]":"[","}":"{"};for(let p=2;p<s.length;p++){const c=s[p];if(!st.length&&c===",")return{binders:s.slice(2,p).trim(),body:s.slice(p+1).trim()};if("([{".includes(c))st.push(c);else if(")]}".includes(c)&&st.pop()!==C[c])throw Error("Existential delimiter");}throw Error("Existential end");}
  function chain(s){const out=[];for(;;){const term=X.strip(s);if(/^(?:∀|∃)\s/.test(term)){out.push(term);return out;}let p;try{p=X.split(term,"∧");}catch(e){if(!String(e.message).startsWith("Missing top-level"))throw e;out.push(term);return out;}let arrow=null;try{arrow=X.split(term,"→");}catch(e){if(!String(e.message).startsWith("Missing top-level"))throw e;}if(arrow&&arrow[0].length<p[0].length){out.push(term);return out;}out.push(X.strip(p[0]));s=p[1];}}
  function arrows(s,n){const out=[];for(let i=0;i<n;i++){const p=X.split(s,"→");out.push(p[0]);s=p[1];}return{guards:out,tail:s};}
  function binders(header,name){const sig=header.slice(header.indexOf(name)+name.length),out=[];let p=0;while(p<sig.length){while(/\s/.test(sig[p]||""))p++;if(!"({[".includes(sig[p]||"\0"))break;const start=p,st=[],C={")":"(","]":"[","}":"{"};do{const c=sig[p++];if("([{".includes(c))st.push(c);else if(")]}".includes(c)&&st.pop()!==C[c])throw Error("Binder");}while(st.length&&p<sig.length);const inner=sig.slice(start+1,p-1),ix=inner.indexOf(":");for(const n of inner.slice(0,ix).trim().split(/\s+/))out.push({name:n,type:inner.slice(ix+1).trim()});}return out;}
  function parse(raw){return JSON.parse(raw);}
  const packet=parse(input.packet.raw);
  exactPin("Candidate packet",input.packet.raw,input.packet.pin);
  equal("Fixed candidate packet identity",input.packet.pin.git_blob,"4a20c0ca9a4a4e450301a4baf749198515fdb458");
  equal("Packet has eleven complete members",Object.keys(packet.files).length,11);
  equal("Input has exactly packet members",Object.keys(input.files).sort().join("|"),Object.keys(packet.files).sort().join("|"));
  for(const [name,pin] of Object.entries(packet.files))exactPin("Whole member "+name,input.files[name],pin);
  const source=input.files["ActualElevenOlderThirdStrictMidpoint.lean.txt"];
  const audit=input.files["ImportedAudit.lean.txt"];
  equal("Fixed new source",U.pin(source).git_blob,"9f983e9dc9c5a1dfc77a53e146b5bce93f0f30c7");
  equal("Fixed new full audit",U.pin(audit).git_blob,"0955d3b0cfc6b90d05f463b12d47b83b69561f17");
  const bi=parse(input.files["BUILD_INPUTS.json"]),ai=parse(input.files["AUTHOR_INPUTS.json"]);
  const delta=parse(input.files["EXACT_INVERSE.json"]),meta=parse(input.files["ENDPOINTS.json"]);
  const deps=bi.dependencies;
  const fixedDeps={
    shape_source:"5c7b38e4531d447e6881f51605143fc7181abff8",
    shape_audit:"39576fb82dea483156d7829eedf4c9c5ee9d6b50",
    consumer_source:"e32813bd5c57f6135566199f23527dee68cf25a5",
    consumer_audit:"24413162e5ebbdd52e29b1dc904cfde01eddc693"
  };
  for(const [name,id] of Object.entries(fixedDeps)){exactPin("Dependency "+name,deps[name].raw,deps[name].pin);equal("Exact dependency "+name,deps[name].pin.git_blob,id);}
  for(const [name,entry] of Object.entries(input.reused))exactPin("Reused authority "+name,entry.raw,entry.pin);
  const shapeReview=parse(input.reused.shape_report.raw),consumerReview=parse(input.reused.consumer_report.raw);
  equal("Reused shape review identity",input.reused.shape_report.pin.git_blob,"7908949acb75591e5ce7a41eedbad677fda02c41");
  equal("Reused consumer review identity",input.reused.consumer_report.pin.git_blob,"a7771edeee148bad9db0ae01f45c3af3ca0b929e");
  equal("Shape checks reused without replay",shapeReview.checks_passed,227);
  equal("Shape findings reused",shapeReview.findings_count,18);
  equal("Consumer checks reused without replay",consumerReview.checks_count,108);
  equal("Consumer findings reused",consumerReview.findings_count,12);
  equal("Consumer review selects public source",consumerReview.source.git_blob,fixedDeps.consumer_source);
  equal("Consumer review selects full audit",consumerReview.audit.git_blob,fixedDeps.consumer_audit);
  equal("Shape later peer binding",ai.later_peer_binding.shape_report,input.reused.shape_report.pin.git_blob);
  check("Earlier peer-pending author label retained",bi.reviews.shape.independent_review.includes("currently reviewing"));
  check("Later peer binding explicitly later",ai.later_peer_binding.received_after_build_input_freeze===true&&ai.later_peer_binding.earlier_build_input_pending_label_preserved===true);
  equal("Consumer source repair remains historical",consumerReview.original_blocker.source.git_blob,"529c1b30107cf798abbe69434e317c2d05e37e64");
  equal("Current Foundation import selection",input.current_uniform.source.git_blob,"4a2326e2e4e784e724c4b5688ea2e4adccf5381d");
  equal("Current uniform audit identity unchanged",input.current_uniform.audit,"1b7359bcc99fff345b52769e8be652fa9a78ce39");
  contains("Current import repair independent receipt",input.reused.import_repair_report.raw,input.current_uniform.source.git_blob);
  const name="actual196_older_third_first_hit_strict_midpoint",parentName="actual196_older_third_centered_f_shape";
  const module="P196.Direct196Nongrowth.ActualElevenOlderThirdStrictMidpoint";
  const current=X.signature(source,name),parent=X.signature(deps.shape_source.raw,parentName);
  const aud=X.signature(audit,"",true),parentAud=X.signature(deps.shape_audit.raw,"",true);
  const consumerName="actual_centered_first_hit_impossible";
  const consumer=X.signature(deps.consumer_source.raw,consumerName),consumerAud=X.signature(deps.consumer_audit.raw,"",true);
  const originalNames=["t","c","b","f","a","e","d","C","B","U","V","W","L","r","hc","hb","hf","ha","he","hd","hL","hr0","hr1","hcurrent"];
  equal("One public declaration",(source.match(/^theorem /gm)||[]).length,1);
  equal("Explicit original twenty-four arguments",U.args(current.header,name).join("|"),originalNames.join("|"));
  equal("Original domain byte-exact",current.binders,parent.binders);
  equal("Full audit domain byte-exact",aud.binders,current.binders);
  equal("Full audit complete result byte-exact",aud.result,current.result);
  equal("Parent full audit result retained",parentAud.result,parent.result);
  equal("Metadata complete header",meta.endpoints[0].complete_header,current.header.trimEnd());
  equal("Metadata public arity",meta.endpoints[0].arguments,24);
  equal("Metadata qualified name",meta.endpoints[0].name,module+"."+name);
  const typed=binders(current.header,name);
  const expectedTypes=[
    "Nat",...Array(6).fill("Nat → Nat"),...Array(7).fill("Nat"),
    "Canonical (orbit 196 (t-5)) c C","Canonical (orbit 196 (t-4)) b B",
    "Canonical (orbit 196 (t-3)) f U","Canonical (orbit 196 (t-2)) a V",
    "Canonical (orbit 196 (t-1)) e W","Canonical (orbit 196 t) d L",
    "6 ≤ L","5 ≤ r","r ≤ 8",
    "[columnSum d L 0,columnSum d L 1,columnSum d L 2,columnSum d L 3,columnSum d L 4]=[1,7,15,11,r]"
  ];
  for(let i=0;i<typed.length;i++)same("Original argument "+typed[i].name,typed[i].type,expectedTypes[i]);
  equal("Inverse records full actual parent",delta.old_result,parent.result);
  equal("Inverse records full current result",delta.new_result,current.result);
  onlyOnce("Exactly one inserted conditional conjunct",current.result,delta.exact_inserted_conjunct);
  equal("Whole result inverse is literal parent",current.result.replace(delta.exact_inserted_conjunct,""),parent.result);
  equal("No new premise in domain",current.binders.includes("FullProfiledRun"),false);
  const outer=arrows(current.result,3),oldOuter=arrows(parent.result,3);
  const guardExpected=["r=6","columnSum d L 5=14","wordPrefix (columnSum c C) 5=[4,14,2,16,8]"];
  for(let i=0;i<3;i++){same("Outer guard "+i,outer.guards[i],guardExpected[i]);equal("Outer guard retained "+i,outer.guards[i],oldOuter.guards[i]);}
  const tuple=ex(outer.tail),oldTuple=ex(oldOuter.tail);
  equal("Same eight existential binders",tuple.binders,oldTuple.binders);
  same("Exact row and width witnesses",tuple.binders,"(j k m w : Nat → Nat) (J K N Q : Nat)");
  const fields=chain(tuple.body),oldFields=chain(oldTuple.body);
  equal("Outer result has twelve fields",fields.length,12);
  equal("Parent outer result has twelve fields",oldFields.length,12);
  for(let i=0;i<11;i++)equal("Whole retained outer field "+i,fields[i],oldFields[i]);
  const extra=arrows(fields[11],3),oldExtra=arrows(oldFields[11],3);
  const extraExpected=["columnSum m N 1=11","wordPrefix (columnSum w Q) 6=[1,6,8,5,6,14]","columnSum f U 5=6"];
  for(let i=0;i<3;i++){same("Actual branch guard "+i,extra.guards[i],extraExpected[i]);equal("Actual branch guard retained "+i,extra.guards[i],oldExtra.guards[i]);}
  const stop=ex(extra.tail),oldStop=ex(oldExtra.tail);
  equal("Same first-exit existential",stop.binders,"cut");
  equal("Parent stop name unchanged",stop.binders,oldStop.binders);
  const sf=chain(stop.body),osf=chain(oldStop.body);
  equal("Seven current stop fields",sf.length,7);
  equal("Six original stop fields",osf.length,6);
  for(let i=0;i<6;i++)equal("Whole original stop field "+i,sf[i],osf[i]);
  same("Cut still beyond six",sf[0],"7≤cut");
  same("Original strict right room",sf[1],"cut<N-5");
  same("Same K first departure",sf[2],"columnSum k K cut≠9");
  same("Complete earlier nine interval",sf[3],"∀ i,7≤i→i<cut→columnSum k K i=9");
  same("Original all-parity weak midpoint",sf[4],"2*cut≤N");
  same("Strictness conditional on supplied terminal frame",sf[6],"110≤t+6 → ∀ (terminal s : Nat → Nat) (Z : Nat), FullProfiledRun (t+6) Z 3 terminal s → 2*cut<N");
  const centerArrow=X.split(sf[5],"→"),center=chain(centerArrow[1]);
  same("Center antecedent retained",centerArrow[0],"N=2*cut");
  equal("Whole center has thirteen fields",center.length,13);
  const centerExpected=[
    "U=2*cut+1","L=2*cut+4","Canonical (orbit 196 (t-3)) f (2*cut+1)",
    "Admissible (2*cut+1) (columnSum f U)","columnSum f U 0=18",
    "columnSum f U 1=16","columnSum f U 2=13","columnSum f U 3=5",
    "columnSum f U 4=17","columnSum f U 5=6",
    "∀ i,6≤i→i<cut→columnSum f U i=9","columnSum f U cut=16",
    "110≤t+6→14≤cut"
  ];
  for(let i=0;i<center.length;i++)same("Center actual field "+i,center[i],centerExpected[i]);

  const expectedImports=[
    "P196.Direct196Nongrowth.ActualElevenOlderThirdCenteredShape",
    "P196.Direct196Nongrowth.CenteredFirstHitExclusion"
  ];
  equal("Only two exact public provider imports",source.split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7)).join("|"),expectedImports.join("|"));
  contains("Shape namespace public declaration",deps.shape_source.raw,"namespace "+expectedImports[0]+"\n");
  contains("Consumer namespace public declaration",deps.consumer_source.raw,"namespace "+expectedImports[1]+"\n");
  check("Shape endpoint is public",/^theorem actual196_older_third_centered_f_shape\b/m.test(deps.shape_source.raw));
  check("Exclusion endpoint is public",/^theorem actual_centered_first_hit_impossible\b/m.test(deps.consumer_source.raw));
  contains("FullProfiledRun lexical scope in new source",source,"open Direct196Nongrowth.FullProfiledFrontier\n");
  contains("FullProfiledRun lexical scope in new audit",audit,"open Direct196Nongrowth.FullProfiledFrontier\n");
  contains("P196 provider namespace visible",source,"open P196.Direct196Nongrowth\n");
  contains("No inferred undeclared public arguments",source,"set_option autoImplicit false\n");
  check("No new local or imported private helper call",!source.includes("private ")&&!source.includes("same_actual_adjacent_columns"));
  check("No trust shortcut or extra axiom",!/\b(?:sorry|admit|native_decide|unsafe|axiom)\b/.test(source+"\n"+audit));
  equal("One original parent call",(source.match(/ActualElevenOlderThirdCenteredShape\.actual196_older_third_centered_f_shape/g)||[]).length,1);
  equal("One reviewed exclusion call",(source.match(/CenteredFirstHitExclusion\.actual_centered_first_hit_impossible/g)||[]).length,1);
  const parentCall=/ActualElevenOlderThirdCenteredShape\.actual196_older_third_centered_f_shape\s+([\s\S]*?)\n  intro hr6/.exec(source);
  check("Exact public parent call located",!!parentCall);
  equal("All twenty-four parent arguments retain order",words(parentCall[1]).join("|"),originalNames.join("|"));
  contains("Original outer guards supplied directly",source,"hOld hr6 hD5 hThird");
  contains("All original witnesses extracted once",source,"obtain ⟨j,k,m,w,J,K,N,Q,hj,hk,hm,hw,hJN,hKN,hCN,hBN,hUN,hLN,hFPrefix,hExtra⟩ :=");
  contains("The identical witnesses and all fields returned",source,"refine ⟨j,k,m,w,J,K,N,Q,hj,hk,hm,hw,hJN,hKN,hCN,hBN,hUN,hLN,hFPrefix,?_⟩");
  contains("Same three actual branch guards",source,"intro hM11 hGroup hF6\n");
  contains("Parent branch uses same guards",source,"hExtra hM11 hGroup hF6");
  contains("Same first-exit witness extracted",source,"obtain ⟨cut,hCut7,hCutRight,hKNotNine,hKNine,hMid,hCenterSupply⟩ :=");
  contains("All original stop fields returned before addition",source,"refine ⟨cut,hCut7,hCutRight,hKNotNine,hKNine,hMid,hCenterSupply,?_⟩");
  contains("Terminal frame is introduced only after retained result",source,"intro hLate terminal s Z hRun\n  by_cases hStrict : 2*cut<N");
  contains("Interior branch returned literally",source,"· exact hStrict\n");
  contains("Only remaining case is exact midpoint",source,"· have hAtCenter : N=2*cut := by omega\n");
  const arithmetic={
    variables:["constant","cut","N"],
    inherited_nonnegative:[0,-2,1],
    negated_strict_nonnegative:[0,2,-1],
    sum:[0,0,0],
    equality:"N=2*cut",
    argument:"Nat total order converts not(2*cut<N) to N≤2*cut; together with 2*cut≤N, antisymmetry gives N=2*cut for every Nat cut and N."
  };
  for(let i=0;i<3;i++)equal("Unbounded center antisymmetry coefficient "+i,arithmetic.inherited_nonnegative[i]+arithmetic.negated_strict_nonnegative[i],0);
  contains("Center supply called on same equality",source,"hCenterSupply hAtCenter\n");
  contains("Center fields extracted in exact order",source,"obtain ⟨hUCenter,_hLCenter,hfCenter,_hfAdm,\n      hF0,hF1,hF2,hF3,hF4,hF5,hNine,hCenter,_hCutLower⟩ :=");
  const cb=binders(consumer.header,consumerName);
  equal("Reviewed consumer explicit seventeen arguments",cb.length,17);
  equal("Reviewed consumer conclusion False",consumer.result,"False");
  same("Consumer full audit matches full public type",consumerAud.type,consumer.type);
  const use=/CenteredFirstHitExclusion\.actual_centered_first_hit_impossible\s+([\s\S]*?)\)\s*\n\n#print/.exec(source);
  check("Complete seventeen-argument consumer call located",!!use);
  const args=words(use[1]);
  const expectedArgs=["t","cut","Z","f","terminal","s","hLate","hfCenter","hRun","h0","h1","h2","h3","h4","h5","hNineCenter","hCenterValue"];
  equal("Exact consumer call order",args.join("|"),expectedArgs.join("|"));
  const actualTypes={
    t:"Nat",cut:"Nat",Z:"Nat",f:"Nat → Nat",terminal:"Nat → Nat",s:"Nat → Nat",
    hLate:"110≤t+6",hfCenter:center[2],
    hRun:"FullProfiledRun (t+6) Z 3 terminal s"
  };
  for(const n of ["h0","h1","h2","h3","h4","h5","hNineCenter","hCenterValue"]){
    const m=new RegExp("\\bhave "+n+"\\s*:\\s*([\\s\\S]*?)\\s*:=\\s*by").exec(source);
    check("Explicit local type "+n+" located",!!m);actualTypes[n]=m[1];
  }
  const callMap=Object.fromEntries(cb.map((x,i)=>[x.name,args[i]]));
  const instantiated=cb.map((x,i)=>({provider_argument:x.name,actual:args[i],expected_type:X.subst(x.type,callMap),actual_type:actualTypes[args[i]]}));
  for(const row of instantiated)same("Public consumer argument type "+row.provider_argument,row.actual_type,row.expected_type);
  for(let i=0;i<4;i++){
    same("Prefix "+i+" same original F width rewrite",actualTypes["h"+i],X.subst(center[4+i],{U:"(2*cut+1)"}));
    contains("Prefix "+i+" only rewrites actual U",source,"have h"+i+" : columnSum f (2*cut+1) "+i+"="+[18,16,13,5][i]+" := by\n      simpa only [hUCenter] using hF"+i);
  }
  same("F4 right disjunct uses exact old seventeen",X.split(actualTypes.h4,"∨")[1],X.subst(center[8],{U:"(2*cut+1)"}));
  same("F5 left disjunct uses exact old six",X.split(actualTypes.h5,"∨")[0],X.subst(center[9],{U:"(2*cut+1)"}));
  contains("F4 uses Or.inr without reclassification",source,"exact Or.inr (by simpa only [hUCenter] using hF4)");
  contains("F5 uses Or.inl without asserting fifteen",source,"exact Or.inl (by simpa only [hUCenter] using hF5)");
  same("Whole earlier F interval is retained under width equality",actualTypes.hNineCenter,X.subst(center[10],{U:"(2*cut+1)"}));
  same("Same F center value under width equality",actualTypes.hCenterValue,X.subst(center[11],{U:"(2*cut+1)"}));
  contains("Full earlier interval has only width rewrite",source,"simpa only [hUCenter] using hNine");
  contains("Center has only width rewrite",source,"simpa only [hUCenter] using hCenter");
  contains("False elimination returns strictness",source,"exact False.elim\n      (CenteredFirstHitExclusion.actual_centered_first_hit_impossible");
  equal("No same-row canonical re-choice in proof",(source.match(/\bhave\s+\w+\s*:\s*Canonical/g)||[]).length,0);
  equal("No new existential choice tactic",(source.match(/\b(?:choose|Classical\.choose)\b/g)||[]).length,0);
  const proofStart=source.indexOf("theorem "+name)+current.header.length;
  const proof=source.slice(proofStart,source.indexOf("\n#print axioms",proofStart)).trimEnd();
  const expectedProof=":= by\n"+
"  have hOld :=\n"+
"    ActualElevenOlderThirdCenteredShape.actual196_older_third_centered_f_shape\n"+
"      t c b f a e d C B U V W L r hc hb hf ha he hd hL hr0 hr1 hcurrent\n"+
"  intro hr6 hD5 hThird\n"+
"  obtain ⟨j,k,m,w,J,K,N,Q,hj,hk,hm,hw,hJN,hKN,hCN,hBN,hUN,hLN,hFPrefix,hExtra⟩ :=\n"+
"    hOld hr6 hD5 hThird\n"+
"  refine ⟨j,k,m,w,J,K,N,Q,hj,hk,hm,hw,hJN,hKN,hCN,hBN,hUN,hLN,hFPrefix,?_⟩\n"+
"  intro hM11 hGroup hF6\n"+
"  obtain ⟨cut,hCut7,hCutRight,hKNotNine,hKNine,hMid,hCenterSupply⟩ :=\n"+
"    hExtra hM11 hGroup hF6\n"+
"  refine ⟨cut,hCut7,hCutRight,hKNotNine,hKNine,hMid,hCenterSupply,?_⟩\n"+
"  intro hLate terminal s Z hRun\n"+
"  by_cases hStrict : 2*cut<N\n"+
"  · exact hStrict\n"+
"  · have hAtCenter : N=2*cut := by omega\n"+
"    obtain ⟨hUCenter,_hLCenter,hfCenter,_hfAdm,\n"+
"      hF0,hF1,hF2,hF3,hF4,hF5,hNine,hCenter,_hCutLower⟩ :=\n"+
"        hCenterSupply hAtCenter\n"+
"    have h0 : columnSum f (2*cut+1) 0=18 := by\n"+
"      simpa only [hUCenter] using hF0\n"+
"    have h1 : columnSum f (2*cut+1) 1=16 := by\n"+
"      simpa only [hUCenter] using hF1\n"+
"    have h2 : columnSum f (2*cut+1) 2=13 := by\n"+
"      simpa only [hUCenter] using hF2\n"+
"    have h3 : columnSum f (2*cut+1) 3=5 := by\n"+
"      simpa only [hUCenter] using hF3\n"+
"    have h4 : columnSum f (2*cut+1) 4=8 ∨ columnSum f (2*cut+1) 4=17 := by\n"+
"      exact Or.inr (by simpa only [hUCenter] using hF4)\n"+
"    have h5 : columnSum f (2*cut+1) 5=6 ∨ columnSum f (2*cut+1) 5=15 := by\n"+
"      exact Or.inl (by simpa only [hUCenter] using hF5)\n"+
"    have hNineCenter :\n"+
"        ∀ i, 6≤i → i<cut → columnSum f (2*cut+1) i=9 := by\n"+
"      simpa only [hUCenter] using hNine\n"+
"    have hCenterValue : columnSum f (2*cut+1) cut=16 := by\n"+
"      simpa only [hUCenter] using hCenter\n"+
"    exact False.elim\n"+
"      (CenteredFirstHitExclusion.actual_centered_first_hit_impossible\n"+
"        t cut Z f terminal s hLate hfCenter hRun\n"+
"        h0 h1 h2 h3 h4 h5 hNineCenter hCenterValue)";
  equal("Complete new proof reviewed literally",proof,expectedProof);
  equal("Complete author proof fragment is same held body",bi.fragments.proof.trim(),proof);
  equal("One complete literal imported audit",(audit.match(/^example\b/gm)||[]).length,1);
  contains("Audit imports the current module",audit,"import "+module+"\n");
  contains("Audit checks the complete public theorem",audit,"#check @"+module+"."+name+"\n");
  contains("Audit prints the complete public theorem",audit,"#print "+module+"."+name+"\n");
  contains("Audit requests theorem axioms",audit,"#print axioms "+module+"."+name+"\n");
  const auditCall=audit.slice(audit.indexOf("  exact "+module+"."+name)+("  exact "+module+"."+name).length).trim();
  equal("Audit supplies all original twenty-four arguments",words(auditCall).join("|"),originalNames.join("|"));
  check("Uncompiled status is explicit",packet.status==="SOURCE_ONLY_UNCOMPILED"&&meta.status==="SOURCE_ONLY_UNCOMPILED");
  equal("Packet makes no native claim",packet.custody.native_claim,false);
  equal("Author build was not reexecuted",input.operations.author_builder,0);
  equal("Old shape and consumer suites were not reexecuted",input.operations.old_review_suites,0);
  equal("No native execution",input.operations.native,0);
  equal("No host execution",input.operations.host,0);
  findings.push(
    "The original twenty-four caller arguments are byte-identical to the independently reviewed centered-shape parent.",
    "Deleting exactly the appended terminal-frame implication recovers the whole parent result, including every row, width, prefix, first-exit field and equality consequence.",
    "The new theorem invokes its parent once and returns the same j, k, m, w, J, K, N, Q and cut; no canonical row or first-exit witness is selected again.",
    "All original actual branch guards remain: r=6, D5=14, the third C prefix, M1=11, the group3 W prefix and F5=6.",
    "Strictness is conditional on 110≤t+6 and an independently supplied FullProfiledRun at time t+6 of length three. The theorem does not construct that selected frame.",
    "The terminal width Z is the width argument to the full17 exclusion consumer, while the original current D width L remains unchanged in the retained parent result.",
    "If 2*cut<N already holds it is returned unchanged. Otherwise the retained 2*cut≤N and Nat antisymmetry force exact equality N=2*cut without sampling or a parity assumption.",
    "The equality branch uses the original hCenterSupply at that same cut and the same actual f. Its canonical time remains t−3.",
    "All eight F prefix/interval/center arguments are transported only through U=2*cut+1. F4=17 and F5=6 select the appropriate existing disjunction arms.",
    "The full17 public consumer is applied exactly once with all seventeen arguments in order; every instantiated hypothesis is checked against its complete header.",
    "Both imported provider endpoints are public and directly imported. The new proof uses no private helper from another module.",
    "The complete imported audit repeats the full twenty-four-argument contract and result literally and supplies all original arguments explicitly.",
    "The original shape227+18 and consumer108+12 reviews are reused as immutable evidence, without replaying their proof suites, tables, uniform profile producer or census.",
    "The historical shape-peer-pending label remains unchanged in the frozen builder input; the later genuine shape227 receipt is separately bound.",
    "The earlier uniform Foundation alias import issue is separately resolved by the genuine import-only review121+14 and current source4a2326e2; no old native object or new native status is inferred here.",
    "The result excludes midpoint equality only under the displayed terminal-frame guards. It neither excludes the strictly interior branch nor proves an unconditional current-six or global first-hit contradiction.",
    "No source, audit or caller correction was required in this focused review. All new source and dependent theorem applications remain uncompiled."
  );
  const report={
    schema:"p196-actual-strict-midpoint-independent-review-v1",
    status:"PASS_SOURCE_ONLY_UNCOMPILED",
    checks_passed:checks.length,findings_count:findings.length,
    candidate:{packet:U.pin(input.packet.raw),source:U.pin(source),audit:U.pin(audit),author_reproduction:U.pin(input.files["REPRODUCTION.json"])},
    complete_public_header:current.header.trimEnd(),
    complete_imported_audit:audit,
    original24:typed,
    whole_parent_inverse:{removed:delta.exact_inserted_conjunct,old_result:parent.result,current_result:current.result},
    retained_outer_fields:fields.slice(0,11),
    unchanged_first_exit_fields:osf,
    complete_center_fields:center,
    added_conditional:sf[6],
    same_witnesses:{rows:["j","k","m","w"],widths:["J","K","N","Q"],cut:"cut",original_f:"f",original_current_width:"L",terminal_width:"Z"},
    unbounded_arithmetic:arithmetic,
    complete_consumer_header:consumer.header.trimEnd(),
    exact_consumer_application:instantiated,
    complete_new_proof:proof,
    reused_authorities:Object.fromEntries(Object.entries(input.reused).map(([k,v])=>[k,v.pin])),
    current_uniform_import_selection:input.current_uniform,
    checks,findings,
    reviewer_history:input.reviewer_history,
    operations:input.operations,
    qualification:"Independent source/API/composition and literal-contract review. No Lean compilation, kernel replay, runtime binding, imported native audit, provider-original read or acceptance was performed."
  };
  return {report:json(report)};
}
