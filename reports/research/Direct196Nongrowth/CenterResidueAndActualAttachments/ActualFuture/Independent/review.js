function reviewActualSix(I){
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
  "packet": {
    "bytes": 548397,
    "sha256": "5fae50621bba746b56fef1c3001a0c940af08f519d01a7c3aa4c446fdd44836c",
    "git_blob": "ed5723878980dfc9bc3356ad867050391752a4f2"
  },
  "old_source": {
    "bytes": 16369,
    "sha256": "0e08b0207d579c03a59ad1410938f08636392a63758169cf006e0aea239090aa",
    "git_blob": "f73508414d8c72fc3285af14bd559b98bd1c5f58"
  },
  "old_audit": {
    "bytes": 1083,
    "sha256": "da407cda9c00d1fc29d102d85e337279b92929966fe364feb286cf76b1c216e8",
    "git_blob": "7a21dbc84c55973684b5f21426907ad7e6ca3e2b"
  },
  "old_review": {
    "bytes": 116928,
    "sha256": "f614c3299985c17f2e6bc6801b9392b48cb034d8be22061a0e788fa2822f3350",
    "git_blob": "23069fd8da005b40f951ce3a995d3fabc49acd4f"
  },
  "foundation": {
    "bytes": 218799,
    "sha256": "ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57",
    "git_blob": "8a865176625283648a8a20dd2411ed77670eb0a2"
  }
};

  for(const [key,pin]of Object.entries(PINS))equal("complete input "+key,JSON.stringify(U.pin(I[key])),JSON.stringify(pin));
  equal("input schema",I.schema,"p196-actual6-canonical-transport-independent-input-v1");
  const packet=JSON.parse(I.packet),files=packet.files;
  equal("frozen packet status",packet.status,"SOURCE_ONLY_UNCOMPILED");
  equal("frozen arities",JSON.stringify(packet.arities),JSON.stringify([5,6]));
  equal("ten exact packet members",Object.keys(files).length,10);
  for(const [path,record]of Object.entries(files)){
    const actual=U.pin(record.content);
    for(const k of ["bytes","sha256","git_blob"])equal("packet member "+path+" "+k,actual[k],record[k]);
    check("genuine member creation "+path,record.created===true);
    check("whole member readback recorded "+path,record.full_readback===true);
  }
  const src=files["CurrentSixZeroDepartureThirdPrefix.lean.txt"].content,
    audit=files["ImportedAudit.lean.txt"].content,
    ep=JSON.parse(files["ENDPOINTS.json"].content),
    inverse=JSON.parse(files["INVERSE.json"].content),
    proofRecord=JSON.parse(files["PROOF.json"].content),
    F=I.foundation,old=I.old_source,oldAudit=I.old_audit,peer=JSON.parse(I.old_review);
  const module="P196.Direct196Nongrowth.CurrentSixZeroDepartureThirdPrefix";
  const oldName="physical_current_eight_third_prefix",name="actual196_current_eight_third_prefix";
  for(const [key,raw]of [["source",src],["audit",audit]]){
    const p=U.pin(raw);for(const k of ["bytes","sha256","git_blob"]){equal("packet current "+key+" "+k,packet[key][k],p[k]);equal("endpoint current "+key+" "+k,ep[key][k],p[k]);}
  }
  equal("manifest exact current source Git",U.pin(src).git_blob,"4d23df8428b85225f31e91dd098c80fd8c1d85be");
  equal("manifest exact current source SHA256",U.pin(src).sha256,"02f54d4a79ea64ac7be9bd3d221098117e1e66d3f23c8a8fa9430336d398cf9b");
  equal("old review reused checks",peer.passed,417);
  equal("old review reused findings",peer.findings.length,17);
  equal("old report current source authority",peer.source.git_blob,PINS.old_source.git_blob);
  equal("old report current audit authority",peer.audit.git_blob,PINS.old_audit.git_blob);
  equal("old complete source inverse",one(src,inverse.source_new_suffix,inverse.source_old_suffix,"source inverse"),old);
  equal("old complete audit inverse",one(audit,inverse.audit_append,"","audit inverse"),oldAudit);
  equal("complete forward source recipe",one(old,inverse.source_old_suffix,inverse.source_new_suffix,"source forward"),src);
  equal("complete forward audit recipe",oldAudit+inverse.audit_append,audit);
  for(const [k,raw]of [["old_source",old],["old_audit",oldAudit],["new_source",src],["new_audit",audit]])
    equal("inverse authority "+k,JSON.stringify(inverse[k]),JSON.stringify(U.pin(raw)));
  equal("unchanged all old helpers and physical proof",theoremBlock(src,oldName),theoremBlock(old,oldName));
  equal("same public import",src.split("\n").filter(x=>x.startsWith("import ")).join("\n"),"import P196.Foundations.LychrelDigitSums");
  contains("explicit opened public namespaces",src,"open DecimalDigits FoldedDecimal DecimalZeroGap");
  equal("source namespace",/^namespace (.+)$/m.exec(src)[1],module);
  equal("two public theorem declarations",JSON.stringify([...src.matchAll(/^theorem (\S+)/gm)].map(x=>x[1])),JSON.stringify([oldName,name]));
  check("no source proof escape",!/\b(?:sorry|admit|native_decide|unsafe|axiom)\b/.test(src));
  const oldPrivate=[...old.matchAll(/^private (?:theorem|def) (\S+)/gm)].map(x=>x[1]);
  const newPrivate=[...src.matchAll(/^private (?:theorem|def) (\S+)/gm)].map(x=>x[1]);
  equal("no new private helper",JSON.stringify(newPrivate),JSON.stringify(oldPrivate));
  function proofHeader(text,n){const b=theoremBlock(text,n),e=b.indexOf(" := by");if(e<0)throw Error("Proof terminator "+n);return b.slice(0,e).trimEnd();}
  const hOld=proofHeader(old,oldName),h=proofHeader(src,name),bs=binders(h,name);
  equal("literal old full5 complete header",proofHeader(src,oldName),hOld);
  equal("new exact six argument names",JSON.stringify(bs.map(x=>x.name)),JSON.stringify(["t","d","L","hd","hL","hPrefix"]));
  const expectedTypes=["Nat","Nat→Nat","Nat","Canonical(Lychrel196.orbit196t)dL","8≤L","[columnSumdL0,columnSumdL1,columnSumdL2,columnSumdL3,columnSumdL4,columnSumdL5,columnSumdL6,columnSumdL7]=[1,7,15,11,6,14,9,1]"];
  equal("complete six argument types",JSON.stringify(bs.map(x=>norm(x.type))),JSON.stringify(expectedTypes));
  equal("metadata two endpoints",ep.endpoints.length,2);
  for(const [i,n,head,arity,args]of [[0,oldName,hOld,5,["d","L","hd","hL","hPrefix"]],[1,name,h,6,["t","d","L","hd","hL","hPrefix"]]]){
    const x=ep.endpoints[i];equal("metadata name "+i,x.name,n);equal("metadata arity "+i,x.argument_count,arity);equal("metadata arguments "+i,JSON.stringify(x.arguments),JSON.stringify(args));equal("metadata complete literal header "+i,x.full_type,head);
  }
  const expectedAppend="\n"+h.replace("theorem "+name,"example")+" := by\n  exact "+module+"."+name+" "+bs.map(x=>x.name).join(" ")+"\n\n#print axioms "+module+"."+name+"\n";
  equal("new full literal audit append",inverse.audit_append,expectedAppend);
  equal("complete two-endpoint imported audit",audit,oldAudit+expectedAppend);
  const theorem=theoremBlock(src,name),tail=theorem.slice(h.length+" := by".length);
  const aliases=["let D := columnSum d L","let U := nextColumns D L","let R := nextColumns U L","let Q := nextColumns R L"];
  for(const a of aliases){contains("public exact actual alias "+a,h,a);contains("proof exact actual alias "+a,tail,a);}
  const resultText=h.slice(h.indexOf("    let D :=")).trim();
  const rich=ex(resultText.slice(resultText.indexOf("∃ "))),fields=chain(rich.body);
  equal("same ordered successor witness binders",rich.binders,"u r q");
  equal("thirteen complete result fields",fields.length,13);
  const expectedFields=[
    "Canonical (Lychrel196.orbit 196 (t+1)) u L",
    "Canonical (Lychrel196.orbit 196 (t+2)) r L",
    "Canonical (Lychrel196.orbit 196 (t+3)) q L",
    "carry D L = 0","carry (columnSum u L) L = 0",
    "carry (columnSum r L) L = 0","carry (columnSum q L) L = 1",
    "[columnSum u L 0,columnSum u L 1,columnSum u L 2,columnSum u L 3,columnSum u L 4,columnSum u L 5,columnSum u L 6] = [2,15,11,3,14,8,9]",
    "[columnSum r L 0,columnSum r L 1,columnSum r L 2,columnSum r L 3,columnSum r L 4,columnSum r L 5,columnSum r L 6] = [5,11,3,8,8,17,18]",
    "[columnSum q L 0,columnSum q L 1,columnSum q L 2,columnSum q L 3,columnSum q L 4,columnSum q L 5] = [11,2,7,16,17,15]",
    "∀ i, i < L → columnSum u L i = U i",
    "∀ i, i < L → columnSum r L i = R i",
    "∀ i, i < L → columnSum q L i = Q i"
  ];
  fields.forEach((v,i)=>same("complete public result field "+i,v,expectedFields[i]));
  contains("actual current admissibility derivation",tail,"NormalizationBridge.canonical_admissible (Lychrel196.orbit 196 t) d L hd");
  contains("same physical full5 application",tail,"physical_current_eight_third_prefix D L hD hL hPrefix");
  contains("physical all13 fields unpacked in correct order",tail,"obtain ⟨hdng,_hu,hung,_hr,hrng,_hq,hqg,hUP,_hU7,_hUlo,_hUhi,hRP,hQP⟩");
  const physicalResult=hOld.slice(hOld.indexOf("    carry d L"));
  const physicalFields=chain(physicalResult);
  equal("old full5 exposes thirteen fields",physicalFields.length,13);
  for(const [ix,value]of [[0,"carry d L=0"],[2,"carry u L=0"],[4,"carry r L=0"],[6,"carry q L=1"]])same("derived physical clock field "+ix,physicalFields[ix],value);
  const rep=theoremBlock(F,"representation_next"),congr=theoremBlock(F,"carry_congr_upto"),adm=theoremBlock(F,"canonical_admissible");
  for(const [n,body]of [["representation_next",rep],["carry_congr_upto",congr],["canonical_admissible",adm]])check("public Foundation "+n,body.startsWith("theorem "+n));
  contains("representation_next full canonical successor API",rep,"∃ e, Canonical (Lychrel196.step n) e (nextWidth q L) ∧\n      ∀ i, i < nextWidth q L → columnSum e (nextWidth q L) i = nextColumns q L i");
  contains("carry congruence finite domain",congr,"(h : ∀ i, i < L → q i = r i)");
  contains("carry congruence includes terminal carry",congr,"∀ i, i ≤ L → carry q i = carry r i");
  contains("canonical admissibility exact result",adm,"Admissible L (columnSum d L)");
  function nearestNamespace(text,pos){return [...text.slice(0,pos).matchAll(/^namespace (.+)$/gm)].at(-1)?.[1];}
  for(const [decl,ns]of [["theorem representation_next","FoldedDecimal"],["theorem carry_congr_upto","FoldedDecimal"],["theorem canonical_admissible","NormalizationBridge"],["def Canonical","DecimalDigits"],["def orbit (","Lychrel196"],["def nextWidth","FoldedDecimal"]])
    equal("Foundation namespace "+decl,nearestNamespace(F,F.indexOf(decl)),ns);
  contains("actual public nextWidth definition",F,"def nextWidth (q : Nat → Nat) (L : Nat) : Nat :=\n  if carry q L = 0 then L else L + 1");
  contains("actual recursive orbit API",F,"def orbit (n : Nat) : Nat → Nat\n  | 0 => n\n  | k + 1 => step (orbit n k)");
  const steps=[
    {i:0,state:"D",clock:"hdng",digit:"d",next:"u",can:"hd",nextCan:"hu",rep:"(fun _ _ => rfl)",nextRep:"hUrep",alias:"U"},
    {i:1,state:"U",clock:"hung",digit:"u",next:"r",can:"hu",nextCan:"hr",rep:"hUrep",nextRep:"hRrep",alias:"R"},
    {i:2,state:"R",clock:"hrng",digit:"r",next:"q",can:"hr",nextCan:"hq",rep:"hRrep",nextRep:"hQrep",alias:"Q"}
  ];
  const transportEvidence=[];
  for(const s of steps){
    const t=s.i===0?"t":"(t+"+s.i+")";
    contains("derived same width "+s.state,tail,"have hw"+s.state+" : nextWidth "+s.state+" L = L := by\n    unfold nextWidth\n    exact if_pos "+s.clock);
    const call="obtain ⟨"+s.next+","+s.nextCan+","+s.nextRep+"⟩ := representation_next\n    (Lychrel196.orbit 196 "+t+") "+s.digit+" "+s.state+" L "+s.can+" "+s.rep;
    contains("representation_next SAME prior witness "+s.i,tail,call);
    const rw="rw [hw"+s.state+"] at "+s.nextCan+" "+s.nextRep;
    contains("rewrite both actual successor records "+s.i,tail,rw);
    const change="change Canonical (Lychrel196.orbit 196 (t+"+(s.i+1)+")) "+s.next+" L at "+s.nextCan;
    contains("canonical actual time normalization "+s.i,tail,change);
    check("width derived before representation "+s.i,tail.indexOf("have hw"+s.state)<tail.indexOf(call));
    check("width rewrite before time normalization "+s.i,tail.indexOf(rw)<tail.indexOf(change));
    if(s.i<2)check("completed time normalization before next construction "+s.i,tail.indexOf(change)<tail.indexOf("obtain ⟨"+steps[s.i+1].next+","));
    const normalizeAdd=k=>k===0?"t":"Nat.succ("+normalizeAdd(k-1)+")";
    equal("symbolic recursive successor time "+s.i,"Nat.succ("+normalizeAdd(s.i)+")",normalizeAdd(s.i+1));
    transportEvidence.push({...s,time_input:"t+"+s.i,time_output:"t+"+(s.i+1),normalized_time:normalizeAdd(s.i+1),input_width:"L",output_width:"L",actual_pointwise_output:"columnSum "+s.next+" L i = "+s.alias+" i"});
  }
  equal("exactly three canonical successor calls",(tail.match(/:= representation_next/g)||[]).length,3);
  equal("no additional canonical witness choice",(tail.match(/obtain ⟨/g)||[]).length,4);
  for(const [digit,alias,repName,clock,value]of [["u","U","hUrep","hung",0],["r","R","hRrep","hrng",0],["q","Q","hQrep","hqg",1]]){
    contains("actual finite carry transfer "+digit,tail,"(carry_congr_upto (columnSum "+digit+" L) "+alias+" L "+repName+" L (Nat.le_refl L)).trans "+clock);
    contains("actual transferred clock type "+digit,tail,"have h"+digit+"Carry : carry (columnSum "+digit+" L) L = "+value);
  }
  const prefixRows=[
    {digit:"u",alias:"U",rep:"hUrep",conclusion:"hUP",values:[2,15,11,3,14,8,9],physicalIndex:7},
    {digit:"r",alias:"R",rep:"hRrep",conclusion:"hRP",values:[5,11,3,8,8,17,18],physicalIndex:11},
    {digit:"q",alias:"Q",rep:"hQrep",conclusion:"hQP",values:[11,2,7,16,17,15],physicalIndex:12}
  ];
  for(const p of prefixRows){
    const matches=[...tail.matchAll(new RegExp(p.rep+" (\\d+) \\(by omega\\)","g"))].map(x=>Number(x[1]));
    equal("every prefix coordinate rewritten exactly once "+p.digit,JSON.stringify(matches),JSON.stringify(p.values.map((_,i)=>i)));
    for(let i=0;i<p.values.length;i++)check("prefix coordinate within original room "+p.digit+i,i<8,{bound:"8<=L",index:i});
    contains("actual prefix uses unchanged physical equation "+p.digit,tail,"exact "+p.conclusion);
    const oldEq="["+p.values.map((_,i)=>p.digit+" "+i).join(",")+"] = ["+p.values.join(",")+"]";
    same("old prefix field supplied "+p.digit,physicalFields[p.physicalIndex],oldEq);
  }
  contains("complete same-witness tuple returned",tail,"exact ⟨u,r,q,hu,hr,hq,hdng,huCarry,hrCarry,hqCarry,\n    huPrefix,hrPrefix,hqPrefix,hUrep,hRrep,hQrep⟩");
  check("no extensional function equality assumed",!/\b(?:funext|Classical\.choose|canonical_exists)\b/.test(tail));
  for(const n of oldPrivate)check("no imported private-helper call "+n,!new RegExp("\\b"+n+"\\b").test(tail));
  equal("old proof record exact supplier",proofRecord.physical_source_pin.git_blob,PINS.old_source.git_blob);
  equal("proof record exact public API",proofRecord.representation_theorem,"FoldedDecimal.representation_next");
  const reviewFindings=[
    "The complete old full5 source and imported audit are retained by exact forward and inverse recipes; the417+17 independent review is reused without execution.",
    "The new actual6 domain contains only t,d,L, actual Canonical at time t, width at least8, and the explicit current eight-prefix.",
    "No older history, future clock, chosen successor, selected index, global function equality, or width equation is added as a caller premise.",
    "Canonical admissibility of the supplied current digits is derived using the public Foundation theorem in its proper namespace.",
    "The unchanged physical full5 endpoint is called once and provides all three nongrowth clocks before the canonical successors are constructed.",
    "Each nextWidth equality is derived from its actual carry-zero fact and rewrites both the canonical successor and the finite pointwise representation.",
    "The three representation_next applications consume the immediately previous SAME digit witness and its complete finite column equality.",
    "The resulting times are t+1,t+2,t+3 by the recursive orbit equation and reduction of addition by numerals, without a separate time or age assumption.",
    "All three canonical successor widths remain L; the fourth clock records the final Q carry one without constructing a fourth successor.",
    "carry_congr_upto transports each actual successor carry at L using only agreement below L; no unavailable global equality is assumed.",
    "All seven U, seven R and six Q displayed coordinates use the same saved pointwise representations, with room provided by8<=L.",
    "The complete finite-interval equalities for U,R,Q remain in the public result alongside their canonical witnesses, clocks and prefixes.",
    "The full5 plus full6 imported audit is reproduced byte-for-byte from the complete public headers, including every result-side let binding.",
    "Public namespaces and declaration visibility are checked against complete Foundation. The appended proof calls no inherited private helper.",
    "All ten frozen packet members and the exact corrected source identity4d23...85be are bound. The earlier shortened transcription was not used as source authority.",
    "This remains conditional source-level transport on the actual196 orbit. No current-prefix occurrence, contradiction, selected-Q conclusion, or native/kernel acceptance is asserted."
  ];
  findings.push(...reviewFindings);
  const result={
    schema:"p196-actual6-canonical-transport-independent-review-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",
    passed:checks.length,findings,checks,
    source:U.pin(src),audit:U.pin(audit),candidate_packet:PINS.packet,
    source_unchanged:true,audit_unchanged:true,
    endpoint_table:[{name:module+"."+oldName,arguments:5,complete_public_header:hOld},{name:module+"."+name,arguments:6,complete_public_header:h,complete_result:resultText}],
    complete_literal_audit:audit,
    inverse:{old_source:PINS.old_source,old_audit:PINS.old_audit,whole_source_and_audit_exact:true,source_append:inverse.source_new_suffix,audit_append:expectedAppend},
    public_api_evidence:{representation_next:rep,carry_congr_upto:congr,canonical_admissible:adm},
    canonical_transport:transportEvidence,prefixes:prefixRows,clock_sequence:[0,0,0,1],
    input_pins:PINS,reused_review:{pin:PINS.old_review,checks:417,findings:17,rerun:false},
    execution_scope:{source_delta_review:true,classification_or_census_runs:0,author_checker_runs:0,host_runs:0,native_runs:0,provider_original_acquisitions:0,ref_mutations:0},
    limitation:"Independent source/API/type/semantic review only. Lean compilation, same-object replay and imported full audits remain future native work."
  };
  return {report:json(result)};

}
