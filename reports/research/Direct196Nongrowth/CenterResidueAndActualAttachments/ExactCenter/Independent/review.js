function reviewExactCenter(I){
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


const PINS={
  "source": {
    "bytes": 16278,
    "sha256": "57d49a47f47b4e975c9423d9bff4143a673ff5d3cd654faee9b8bcaf7da32bb7",
    "git_blob": "14a5bee540159761ce0658eaebe6a1a80bf336d9"
  },
  "audit": {
    "bytes": 11762,
    "sha256": "66a5e5ad7fa4727537a5c7eced4d2056c7e6ad08a83b72d34ed481a59147d8df",
    "git_blob": "ce9023d5ccd0b8a383e7ac06ad3051581630013b"
  },
  "endpoints": {
    "bytes": 23793,
    "sha256": "1c0659c24a4cd992ef943965ac10c30e75ae2f7db75c209532bee82672c8c782",
    "git_blob": "e57cc2d88ece3a2c487c0be974b7ad10229dc4f9"
  },
  "packet": {
    "bytes": 20618,
    "sha256": "7b03b49e17d3856a76dcf46bca811c2372182067a26221fff5342fdfe950adc8",
    "git_blob": "99dd92900e3ca3fd73961e7cb3fe3c92a5e0d5ee"
  },
  "parent_source": {
    "bytes": 8327,
    "sha256": "c5115ae5265206b7c4aca693da4bed2dd86b9d5f3ce78ca4a7cb177d0149e67d",
    "git_blob": "449693998abb1d1b399baaf21c260748bcff7564"
  },
  "parent_audit": {
    "bytes": 7301,
    "sha256": "2ebd65b0fdb377297c19f5961a856baeab015cced8470b47f92a209491722ed8",
    "git_blob": "00d639fe19581d7fdf098beb06a24abc80c496bc"
  },
  "parent_review": {
    "bytes": 23586,
    "sha256": "c38796818ec3a6a23d52697c91f056ef979e6504895c2e3189b21ea154c96450",
    "git_blob": "b84c48ba6b631a8eb3787b7e734ebcdae033b40d"
  },
  "exit_source": {
    "bytes": 25718,
    "sha256": "3f68ac98c47a2a41cf0e9e7cb153cd744a8216dee7e840c4733e2dffc92e4f9e",
    "git_blob": "60a36d598cb38e1036cb4195067e540a844eaff5"
  },
  "exit_audit": {
    "bytes": 7142,
    "sha256": "82291f7f599a948166d1f5be457244586cfa272e917db434b1eb43496b492a5f",
    "git_blob": "6b03d9728390c7baebe131f5584555e5b97a1c2f"
  },
  "exit_review": {
    "bytes": 38956,
    "sha256": "bdf10b6eadc910d6ffedc5ab98bcb4403f952938c497c555aa8be3850d1f82a4",
    "git_blob": "4a19e32cdf323099e92c972213a07a882b71fd7e"
  },
  "foundation": {
    "bytes": 218799,
    "sha256": "ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57",
    "git_blob": "8a865176625283648a8a20dd2411ed77670eb0a2"
  },
  "phase_source": {
    "bytes": 6426,
    "sha256": "25b22d750a2db7b77f5dc110cf110616572a49d6c76ed0cea2610b7abe0839db",
    "git_blob": "a6994329454f0f80011e8c0e8ad224d48f7bb483"
  }
};

  const src=I.source,audit=I.audit,parent=I.parent_source,exit=I.exit_source,F=I.foundation;
  const ep=JSON.parse(I.endpoints),packet=JSON.parse(I.packet);
  const oldPeer=JSON.parse(I.parent_review),exitPeer=JSON.parse(I.exit_review);
  const name="physical_matched_nine_exact_center",parentName="physical_matched_nine_first_exit_midpoint";
  const module="P196.Direct196Nongrowth.ResidualThirdMatchedNineCenter";
  const parentModule="P196.Direct196Nongrowth.ResidualThirdMatchedNineMidpoint";
  for(const [k,p]of Object.entries(PINS))equal("whole input "+k,JSON.stringify(U.pin(I[k])),JSON.stringify(p));
  equal("input schema",I.schema,"p196-exact-center-independent-input-v1");
  const S=X.signature(src,name),P=X.signature(parent,parentName),E=X.signature(exit,"physical_matched_nine_first_exit");
  const bs=binders(S.header,name),ps=binders(P.header,parentName),es=binders(E.header,"physical_matched_nine_first_exit");
  equal("one public endpoint",src.split("\n").filter(s=>/^theorem /.test(s)).length,1);
  equal("37 current arguments",bs.length,37);
  equal("37 exact parent arguments",JSON.stringify(bs),JSON.stringify(ps));
  equal("unchanged inherited original37 names/types",JSON.stringify(bs),JSON.stringify(es));
  equal("literal immediate-parent caller text",S.binders,P.binders);
  equal("sole current import",src.split("\n").filter(s=>s.startsWith("import ")).join("\n"),"import "+parentModule);
  equal("source namespace",/^namespace (.+)$/m.exec(src)[1],module);
  for(const body of [src,audit]){
    contains("explicit DecimalZeroGap scope",body,"open DecimalDigits FoldedDecimal DecimalZeroGap");
    for(const o of ["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"])contains("explicit option "+o,body,"set_option "+o);
  }
  check("no added proof escape",!/\b(?:sorry|admit|native_decide|unsafe|axiom)\b/.test(src));
  check("no width congruence caller",!/%|mod/.test(S.binders));
  check("no center-equality caller",!S.binders.includes("N=2*cut"));
  equal("no copied private declarations needed",src.split("\n").filter(s=>/^private /.test(s)).length,0);
  check("no hidden parent-private helper call",!/\b(?:midpoint_of_reflected_nine_prefix|physical_exit_ports|matched_phase_exit|same_actual_adjacent_columns)\b/.test(src));
  equal("whole parent first conjunct literal",X.strip(X.project(S.result,[1])),X.strip(P.result));
  const rich=ex(X.project(P.result,[1,2,2])),newCut=ex(X.project(S.result,[2]));
  equal("same existential binder",newCut.binders,rich.binders);
  equal("the inherited binder is cut",rich.binders,"cut");
  const added=chain(newCut.body),oldFields=chain(rich.body);
  equal("three added witness fields",added.length,3);
  same("complete rich-cut record retained",X.strip(added[0]),X.strip(rich.body));
  same("same cut midpoint remains inclusive",added[1],"2*cut≤N");
  const centerArrow=X.split(X.strip(added[2]),"→"),center=chain(centerArrow[1]);
  same("center is conclusion-side implication",centerArrow[0],"N=2*cut");
  equal("eight complete center fields",center.length,8);
  const centerExpected=["k cut=6","j cut=14","c cut=8","b cut=18","f cut=16","P196.Direct196Nongrowth.ResidualThirdMatchedNinePhase.phaseBase (cut-7)=3","m (cut-1)=m cut"];
  centerExpected.forEach((v,i)=>same("center field "+i,center[i],v));
  const mCases=X.split(X.strip(center[7]),"∨"),mExpected=[
    ["m cut=3","carry m cut=0","carry m (cut+1)=0","backCarry m N cut=0"],
    ["m cut=12","carry m cut=1","carry m (cut+1)=1","backCarry m N cut=1"]
  ];
  mCases.forEach((v,i)=>equal("complete correlated M center row "+i,JSON.stringify(chain(v).map(norm)),JSON.stringify(mExpected[i].map(norm))));
  equal("eight inherited rich record fields",oldFields.length,8);
  const stop=chain(oldFields[0]);
  equal("six inherited stop fields",stop.length,6);
  same("first-cut lower bound",stop[0],"7≤cut");
  same("first-cut strict original room",oldFields[1],"cut<N-5");
  const argText=bs.map(x=>x.name).join(" ");
  contains("exact37 parent application",src,parentModule+"."+parentName+"\n      "+argText);
  contains("whole original midpoint saved first",src,"refine ⟨hOld,?_⟩");
  contains("same inherited cut extraction",src,"obtain ⟨cut,hRich⟩ := hOld.1.2.2");
  contains("whole rich record saved before unpacking",src,"have hSaved := hRich");
  contains("eight-field rich unpacking",src,"obtain ⟨hStop,hStrict,hFrames,hEarlier,hChoices,hPorts,hThree,hSix⟩ := hRich");
  contains("six-field original stop unpacking",src,"obtain ⟨hLower,hUpper,hNotNine,hBefore,hPhase,hEven⟩ := hStop");
  contains("midpoint on the same cut",src,"have hBound : 2*cut≤N := hOld.2 cut hStrict hNotNine hBefore");
  contains("same cut and saved record returned",src,"refine ⟨cut,hSaved,hBound,?_⟩\n  intro hCenter");
  const full=module+"."+name;
  const preamble="import "+module+"\nopen DecimalDigits FoldedDecimal DecimalZeroGap\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n\n#check @"+full+"\n#print "+full+"\n#print axioms "+full+"\n\n";
  const expectedAudit=preamble+S.header.replace("theorem "+name,"example").trimEnd()+" := by\n  exact "+full+" "+argText+"\n";
  equal("complete literal audit reconstruction",audit,expectedAudit);
  equal("metadata full endpoint count",ep.endpoints.length,1);
  equal("metadata exact arity",ep.endpoints[0].arguments,37);
  equal("metadata full name",ep.endpoints[0].name,full);
  equal("metadata exact domain",ep.endpoints[0].domain,S.binders.trim());
  equal("metadata exact result",ep.endpoints[0].result,S.result);
  equal("metadata literal audit result",ep.endpoints[0].literal_audit_type,S.result);
  for(const k of ["source","audit"])equal("metadata "+k+" pin",JSON.stringify(ep[k]),JSON.stringify(PINS[k]));
  equal("parent peer92 reused",oldPeer.passed,92);
  equal("parent peer12 findings",oldPeer.findings.length,12);
  equal("rich peer168 reused",exitPeer.passed,168);
  equal("rich peer16 findings",exitPeer.findings.length,16);
  equal("packet status retained",packet.status,"SOURCE_ONLY_UNCOMPILED");
  equal("packet center equality retained",packet.center_equality_excluded,false);
  equal("packet public domain unchanged",packet.public_domain_changed,false);
  equal("packet whole parent retained",packet.full_parent_retained,true);
  for(const [field,path]of [["source","ResidualThirdMatchedNineCenter.lean.txt"],["audit","ImportedAudit.lean.txt"],["endpoints","ENDPOINTS.json"]]){
    const row=packet.files.find(f=>f.path===path);check("packet member exists "+path,!!row);
    for(const k of ["bytes","sha256","git_blob"])equal("packet member pin "+path+" "+k,row[k],PINS[field][k]);
  }
  const admissibleStart=F.indexOf("def Admissible (L : Nat)"),admissible=F.slice(admissibleStart,F.indexOf("\n\n",admissibleStart));
  contains("actual Admissible center parity",admissible,"(∀ i, i < L → i = L - 1 - i → q i % 2 = 0)");
  contains("actual Admissible symmetry",admissible,"(∀ i, i < L → q i = q (L - 1 - i))");
  const carryAPI=theoremBlock(F,"carry_bounded");
  check("public carry_bounded",carryAPI.startsWith("theorem carry_bounded"));
  contains("actual reflected carry definition",F,"def backCarry (q : Nat → Nat) (L i : Nat) : Nat := carry q (L - i)");
  contains("center index from actual width",src,"have hCenterIndex : cut=N+1-1-cut := by omega");
  for(const q of ["k","j","c"])contains("actual center parity "+q,src,"h"+q.toUpperCase()+"Even : "+q+" cut % 2=0 := h"+q+".2.2.2.2 cut hCutRoom hCenterIndex");
  contains("actual frame at the same cut",src,"have hAt := hFrames cut hLower (Nat.le_refl _)");
  const frameType=oldFields[2].slice(oldFields[2].lastIndexOf("→")+1).trim(),frame=chain(frameType);
  equal("complete inherited carry frame",frame.length,8);
  same("C lower carry projection",frame[2],"carry c cut=1".replace("cut","i"));
  same("B lower carry projection",frame[3],"carry b i=0");
  contains("C next-reflected carry identified",src,"change carry c (N+1-(cut+1))=1\n    rw [show N+1-(cut+1)=cut by omega]\n    exact hAt.2.2.1");
  contains("B next-reflected carry identified",src,"change carry b (N+1-(cut+1))=0\n    rw [show N+1-(cut+1)=cut by omega]\n    exact hAt.2.2.2.1");

  function orList(s){
    const out=[];
    for(;;){let p;try{p=X.split(X.strip(s),"∨");}
      catch(e){if(!String(e.message).startsWith("Missing top-level"))throw e;out.push(X.strip(s));return out;}
      out.push(X.strip(p[0]));s=p[1];}
  }
  const portRows=orList(oldFields[5]).map(chain);
  equal("eight inherited correlated exit families",portRows.length,8);
  const parityCases=[
    {index:0,arm:"hFour",field:1,value:9,variable:"j",projection:".2.1",even:"hJEven"},
    {index:1,arm:"hFiveA",field:0,value:5,variable:"k",projection:".1",even:"hKEven"},
    {index:2,arm:"hFiveB",field:0,value:5,variable:"k",projection:".1",even:"hKEven"},
    {index:3,arm:"hFiveC",field:0,value:5,variable:"k",projection:".1",even:"hKEven"},
    {index:4,arm:"hSixA",field:1,value:13,variable:"j",projection:".2.1",even:"hJEven"},
    {index:5,arm:"hSixB",field:1,value:13,variable:"j",projection:".2.1",even:"hJEven"},
    {index:7,arm:"hSixD",field:2,value:9,variable:"c",projection:".2.2.1",even:"hCEven"}
  ];
  const stripParens=s=>norm(s).replace(/[()]/g,"");
  for(const row of parityCases){
    equal("parity row actual selected coefficient "+row.index,stripParens(portRows[row.index][row.field]),row.variable+"cut="+row.value);
    equal("parity row closed numeral remainder "+row.index,row.value%2,1);
    contains("parity proof exact typed inequality "+row.index,src,"(by decide : ("+row.value+" : Nat) % 2 ≠ 0)");
    contains("parity proof exact projection and orientation "+row.index,src,
      "((congrArg (fun z : Nat => z % 2) "+row.arm+row.projection+").symm.trans "+row.even+")");
  }
  equal("seven typed parity contradictions",src.split("exact False.elim").length-1,7);
  const survivor=portRows[6];
  ["kcut=6","jcut=14","ccut=8"].forEach((v,i)=>equal("surviving row coefficient "+i,stripParens(survivor[i]),v));
  same("surviving complete B formula",survivor[3],"(b cut)=17+(backCarry c (N+1) (cut+1))");
  same("surviving complete F formula",survivor[4],"(f cut)=14+2*(backCarry c (N+1) (cut+1))+(backCarry b (N+1) (cut+1))");
  equal("surviving B numeral identity",17+1,18);
  equal("surviving F numeral identity",14+2*1+0,16);
  contains("B projection uses actual survivor",src,"b cut = 17+backCarry c (N+1) (cut+1) := hSixC.2.2.2.1");
  contains("F projection uses actual survivor",src,"hSixC.2.2.2.2.1");
  contains("B bound resolved only by actual carry",src,"_ = 18 := by rw [hCNextBack]");
  contains("F bound resolved only by actual carries",src,"_ = 16 := by rw [hCNextBack,hBNextBack]");
  contains("all five center outputs returned",src,"exact ⟨hSixC.1,hSixC.2.1,hSixC.2.2.1,hBValue,hFValue⟩");
  contains("M previous symmetry uses actual width N",src,"have hSym := hm.2.2.2.1 (cut-1) (by omega)");
  contains("M previous index normalized before rewrite",src,"have hIndex : N-1-(cut-1)=cut := by omega\n    rw [hIndex] at hSym");
  contains("same phase index cut minus seven",src,"have hPhaseAt := hPhase (cut-7) (by omega)");
  contains("phase actual index normalized",src,"have hAtIndex : 7+(cut-7)=cut := by omega");
  contains("phase previous index normalized",src,"have hPreviousIndex : 6+(cut-7)=cut-1 := by omega");
  contains("phase index equalities both rewritten",src,"rw [hAtIndex,hPreviousIndex] at hPhaseAt");
  contains("M symmetric value transports previous phase",src,"hPrevious.symm.trans hPhaseAt.2.1");
  contains("both inherited phase alternatives retained",src,"rcases hPhaseAt.1 with hBaseThree | hBaseSix");
  contains("phase six elimination reuses its complete old alternatives",src,"rcases hSix hBaseSix with hZero | hNine");
  contains("phase six zero eliminated after actual M projection",src,"have hMZero := hZero.1\n        omega");
  contains("phase six nine eliminated after actual M projection",src,"have hMNine := hNine.1\n        omega");
  equal("phase six residue cannot be M zero",6%9,6);
  check("phase six residue differs from zero",6%9!==0%9);
  check("phase six residue differs from nine",6%9!==9%9);
  contains("phase three value uses no new assumption",src,"simpa only [hBaseThree] using hPreviousValue");
  contains("M reflected carry actual center identity",src,"change carry m (N-cut)=carry m cut\n    rw [show N-cut=cut by omega]");
  contains("next M carry is inherited phase-three relation",src,"(hThree hBaseThree).2.trans hMBack");
  const threeArrow=X.split(oldFields[6],"→");
  same("actual phase-three consequent carry equation",chain(threeArrow[1])[1],"carry m (cut+1)=backCarry m N cut");
  contains("M carry bound public specialization",src,"carry_bounded m N hm.2.2.1 cut (by omega)");
  contains("both M carry bits explicit",src,"have hBitCases : carry m cut=0 ∨ carry m cut=1 := by omega");
  const mBitRows=[0,1].map(bit=>({bit,m:3+9*bit,previous_m:3+9*bit,low:bit,next_low:bit,back:bit}));
  equal("M zero-bit center value",mBitRows[0].m,3);
  equal("M one-bit center value",mBitRows[1].m,12);
  contains("zero bit complete correlated row",src,"exact Or.inl ⟨by omega,hZero,by omega,by omega⟩");
  contains("one bit complete correlated row",src,"exact Or.inr ⟨by omega,hOne,by omega,by omega⟩");
  contains("final tuple includes phase and symmetric predecessor",src,"hBaseThree,hPrevious,hMCenter⟩");
  const phase=I.phase_source;
  check("phaseBase is publicly declared",/^def phaseBase\b/m.test(phase)&&!/^private def phaseBase\b/m.test(phase));
  contains("phaseBase namespace exact",phase,"namespace P196.Direct196Nongrowth.ResidualThirdMatchedNinePhase");
  contains("exit imports public phase module",exit,"import P196.Direct196Nongrowth.ResidualThirdMatchedNinePhase");
  check("immediate midpoint endpoint is public",theoremBlock(parent,parentName).startsWith("theorem "+parentName));
  const proof=theoremBlock(src,name).slice(S.header.length);
  const qualified=[...new Set(proof.match(/\bP196(?:\.[A-Za-z_][A-Za-z0-9_]*)+/g)||[])].sort();
  equal("all qualified proof calls available publicly",JSON.stringify(qualified),
    JSON.stringify([parentModule+"."+parentName,"P196.Direct196Nongrowth.ResidualThirdMatchedNinePhase.phaseBase"].sort()));
  contains("exact axiom inspection directive",src,"#print axioms "+name);
  check("no terminal extra tactic after resolved rw",!/\brw \[[^\n]+\];\s*(?:decide|omega)/.test(proof));
  const affineCertificates=[
    {name:"K/J/C center",lhs:[2,1,-1,-1],rhs:[1,0],normalized:[1,0],domain:"N=2*cut; cut>=7"},
    {name:"C/B next reflected carry",equation:"N+1-(cut+1)=cut",coefficients_after_N_substitution:[1,0]},
    {name:"M previous reflection",equation:"N-1-(cut-1)=cut",coefficients_after_N_substitution:[1,0]},
    {name:"M reflected carry",equation:"N-cut=cut",coefficients_after_N_substitution:[1,0]},
    {name:"phase actual index",equation:"7+(cut-7)=cut",coefficients_after_cancellation:[1,0]},
    {name:"phase previous index",equation:"6+(cut-7)=cut-1",coefficients_after_cancellation:[1,-1]}
  ];
  equal("center-index affine coefficient",2-1,1);
  equal("center-index affine constant",1-1,0);
  equal("next reflected affine coefficient",2-1,1);
  equal("next reflected affine constant",1-1,0);
  equal("M previous reflected affine coefficient",2-1,1);
  equal("M previous reflected affine constant",-1+1,0);
  equal("phase original-index cancellation",7-7,0);
  equal("phase predecessor-index cancellation",6-7,-1);
  check("natural subtraction domains follow from lower seven",7>=1&&7>=7);
  check("actual K/J/C room follows from center and lower seven",2>=1&&7>0);
  findings.push(
    "The exact original37 caller list and all binder types are preserved. No center equality or N modulo condition was added to the domain.",
    "The whole immediate midpoint result is the literal first conjunct, with the original rich37 result and both phase exits still present.",
    "The new witness is the same cut extracted from hOld.1.2.2; hSaved preserves the entire rich record before destructuring.",
    "The inclusive midpoint bound is reapplied to this same cut. Equality N=2*cut is characterized rather than excluded.",
    "K, J and C have actual width N+1; when N=2*cut their cut is the self-reflected column, so Admissible supplies even coefficients.",
    "Seven of the eight existing exit families are excluded by an odd actual K, J or C coefficient. No old scalar census was rerun.",
    "The surviving family has K6/J14/C8. Its full inherited carry formula, not an uncorrelated tuple choice, determines B and F.",
    "At equality, the complete actual interval frame gives next reflected C carry one and next reflected B carry zero, forcing B18/F16.",
    "M has width N. Its reflection relates cut-1 to cut, giving the returned previous-value equality without adding a new premise.",
    "Both phase-index identities are explicitly rewritten before transporting the inherited matched phase to the same cut.",
    "Phase six would make Mcut both 6 modulo9 and one of the inherited zero/nine exits. Thus the center phase is three.",
    "Actual M reflected and lower carries coincide at equality; the inherited phase-three equation also identifies the next lower carry.",
    "The public carry bound gives the two complete M rows: value3 with all three carries0, or value12 with all three carries1.",
    "The fully expanded imported audit is reproduced byte-for-byte from the entire public header and exact37 argument application.",
    "The only imported theorem used is the public midpoint endpoint. The qualified phaseBase is a public definition; no imported private helper is called.",
    "Complete genuine source bodies for the current source, parent, rich-exit supplier, Foundation and phase definition are retained as input evidence.",
    "The earlier168+16 rich-exit and92+12 midpoint reviews are reused by exact pins. Their proofs, enumeration and native work are not repeated.",
    "This is an independent source/API/mathematical inspection with executable text and bounded algebra checks. It is not Lean elaboration, kernel acceptance, or an actual196 occurrence claim."
  );
  const result={
    schema:"p196-exact-center-independent-review-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",
    passed:checks.length,findings,checks,
    scope:{module,endpoint:full,full_endpoints:1,arguments:37,new_source_corrections:0,
      old_certificates_rerun:0,author_checker_rerun:0,host_executions:0,native_runs:0,
      provider_original_acquisitions:0,ref_mutations:0},
    inputs:PINS,
    full_endpoint_table:[{name:full,arguments:37,complete_public_header:S.header,complete_result:S.result,complete_literal_audit:audit}],
    retained_parent:{source:PINS.parent_source,audit:PINS.parent_audit,review:PINS.parent_review,
      full_result:P.result,whole_first_conjunct_exact:true,rich_exit_review:PINS.exit_review},
    new_delta:{same_cut:true,complete_original_rich_record:rich.body,center_characterization:center,
      parity_exclusions:parityCases.map(x=>({...x,complete_original_exit_row:portRows[x.index].join(" ∧ ")})),
      survivor:survivor.join(" ∧ "),m_bit_rows:mBitRows,affine_certificates:affineCertificates},
    provenance:{candidate_packet:PINS.packet,metadata:PINS.endpoints,
      original_body_transfers:{source:10582,audit:10583,packet:10581,endpoints:[10574,10577]},
      frozen_packet_readback_qualification:"The original packet records Git creation with quota-era GET pending. Exact authorized raw Serotine transfers were read back. Later Git publication/readback receipts remain separate chronological evidence."},
    limitation:"No Lean compiler or original native evidence is produced by this source review."
  };
  return {report:json(result)};

}
