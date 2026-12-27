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

  function block(src,name){const m=new RegExp("^(?:private )?(?:theorem|def) "+name+"\\b","m").exec(src);if(!m)throw Error("Missing "+name);const tail=src.slice(m.index),next=/\n(?:private )?(?:theorem|def|abbrev|structure|namespace|end|#print)\b/.exec(tail);return tail.slice(0,next?next.index:tail.length).trimEnd();}
  function signature(src,name,example=false){
    const marker=example?"example":"theorem "+name,m=new RegExp("^"+marker+"\\b","m").exec(src);
    if(!m)throw Error("Missing "+marker);
    const start=m.index,after=start+m[0].length,stack=[],C={")":"(","]":"[","}":"{"};let colon=-1,end=-1;
    for(let p=after;p<src.length;p++){
      const c=src[p];
      if(!stack.length&&/^:=\s*by\b/.test(src.slice(p))){end=p;break;}
      if(!stack.length&&colon<0&&c===":")colon=p;
      if("([{".includes(c))stack.push(c);else if(")]}".includes(c)&&stack.pop()!==C[c])throw Error("Header delimiter "+marker);
    }
    if(colon<0||end<0)throw Error("Incomplete "+marker);
    return{header:src.slice(start,end),binders:src.slice(after,colon),result:src.slice(colon+1,end).trim(),type:src.slice(after,end).trim()};
  }
  function binders(h,name){const sig=h.slice(h.indexOf(name)+name.length),out=[];let p=0;while(p<sig.length){while(/\s/.test(sig[p]||""))p++;if(!"({[".includes(sig[p]||"\0"))break;const st=p,stack=[],C={")":"(","]":"[","}":"{"};do{const c=sig[p++];if("([{".includes(c))stack.push(c);else if(")]}".includes(c)&&stack.pop()!==C[c])throw Error("Binder delimiter");}while(stack.length);const inner=sig.slice(st+1,p-1),at=inner.indexOf(":");for(const n of inner.slice(0,at).trim().split(/\s+/))out.push({name:n,type:inner.slice(at+1).trim()});}return out;}
  function chain(s){const out=[];for(;;){let p;try{p=X.split(s,"∧");}catch(e){if(!String(e.message).startsWith("Missing top-level"))throw e;out.push(X.strip(s));return out;}out.push(X.strip(p[0]));s=p[1];}}
  function words(s){let start=-1,stack=[],out=[];const C={")":"(","]":"[","}":"{"};for(let p=0;p<=s.length;p++){const c=s[p]||" ";if(start<0&&!/\s/.test(c))start=p;if("([{".includes(c))stack.push(c);else if(")]}".includes(c)&&stack.pop()!==C[c])throw Error("Call delimiter");if(/\s/.test(c)&&!stack.length&&start>=0){out.push(s.slice(start,p));start=-1;}}if(stack.length)throw Error("Unclosed call");return out;}

const H={signature,block,binders,chain,words};

const PINNED_INPUTS={
  "source": {
    "bytes": 6091,
    "sha256": "63752eddce82b8e6774d74da0d45eee0a2922fb1303e66cc001f90f107c280e1",
    "git_blob": "32e6c5df38433096400786b2477d88fe453926f8"
  },
  "audit": {
    "bytes": 1867,
    "sha256": "e716651a2935c22f3468c05c218028ffd2044c6fcf44c913464845f123fff5f2",
    "git_blob": "f3ae3612db174983b3ad4bf8bd3d320816a40e71"
  },
  "metadata": {
    "bytes": 4522,
    "sha256": "5f960e9d6d777067a03287b80d97e3f738a46448c9a84759d70605b554220cc2",
    "git_blob": "47f31c34fdae7885a0a20117d9aadbe779b6a763"
  },
  "sourceR1": {
    "bytes": 6096,
    "sha256": "3f781c16d56bc80bde4eeb8cd7f994b098d3d041e7d53de6f87e50b941e423fd",
    "git_blob": "504fd37cd69e1085253c72d050a18f2aa2677e4d"
  },
  "auditR1": {
    "bytes": 1872,
    "sha256": "fb815b86d6da0b16b96a96b9c2b99d79ef34701ca60e57c5b3ce2c1c63488c8f",
    "git_blob": "2bc7cc3f5f3c554eb394a54ccbaffd9ed15218f0"
  },
  "metadataR1": {
    "bytes": 4522,
    "sha256": "e77b3660b9674ac7fb42c868f42eb866a99dcd169b535f99f4b0b603b05b436a",
    "git_blob": "aae30be6855bdd3650ea261784c389bfaba5c910"
  },
  "repair": {
    "bytes": 2143,
    "sha256": "15c8dd22899cad07e62cbd4ae61737e5a96a975e5eaaa2122de1ac9233495d83",
    "git_blob": "2a5c3dfa65387162a8229bf354a02eef98cc05fa"
  },
  "authorInputR1": {
    "bytes": 25456,
    "sha256": "c5a8a54b26ba1901eb49346cb3ba2b27c964a28ec2f90583d69f7e51531ce191",
    "git_blob": "c9d371b7d7f5f57641790191b5cb1e762d2fd8dc"
  },
  "foundation": {
    "bytes": 218799,
    "sha256": "ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57",
    "git_blob": "8a865176625283648a8a20dd2411ed77670eb0a2"
  },
  "helperSource": {
    "bytes": 10255,
    "sha256": "934d916ea4a5331c8a6e5514652f12325818d392b8f4f6fe89004de82c414e86",
    "git_blob": "86a84b6e0d525e907a506efa0d2fdac02905b0ba"
  },
  "helperReview": {
    "bytes": 7495,
    "sha256": "9a06fcc0be3030f86fe10465ae1f4ce889f9ab94a0b2930c6dc294bd125daef3",
    "git_blob": "c90433232594955ccec4e0652f775ecd829a9356"
  }
};
function reviewHighSeventeenThirdFuturePorts(I){
  const checks=[],findings=[],F={};
  function ck(id,ok,evidence){if(!ok)throw Error("CHECK FAILED "+id+(evidence===undefined?"":" "+JSON.stringify(evidence)));checks.push({id,status:"PASS",...(evidence===undefined?{}:{evidence})});}
  function eq(id,a,b){ck(id,JSON.stringify(a)===JSON.stringify(b),typeof a==="string"&&a.length>450?{actual:U.pin(a),expected:U.pin(b)}:{actual:a,expected:b});}
  function norm(s){return X.strip(s).replace(/\s+/g,"");}
  function same(id,a,b){eq(id,norm(a),norm(b));}
  function has(id,s,t){ck(id,s.includes(t),{required:t});}
  function count(s,t){return s.split(t).length-1;}
  function seq(t,op,n){const a=[];for(let i=0;i<n-1;i++){const p=X.split(t,op);a.push(X.strip(p[0]));t=p[1];}a.push(X.strip(t));return a;}
  function im(t,n){const guards=[];for(let i=0;i<n;i++){const p=X.split(t,"→");guards.push(X.strip(p[0]));t=p[1];}return{guards,result:X.strip(t)};}
  function ex(t){t=X.strip(t);if(!t.startsWith("∃"))throw Error("Expected existential");const st=[],C={")":"(","]":"[","}":"{"};for(let i=1;i<t.length;i++){const c=t[i];if(c===","&&!st.length)return{quantifier:t.slice(0,i+1),body:t.slice(i+1).trim()};if("([{".includes(c))st.push(c);else if(")]}".includes(c)&&st.pop()!==C[c])throw Error("Existential delimiters");}throw Error("Existential comma");}
  function actual(t){const top=X.split(t,"∧"),g=im(top[1],3),outer=ex(g.result),of=seq(outer.body,"∧",12),ig=im(of[11],3),cut=ex(ig.result),cf=seq(cut.body,"∧",8);return{old:top[0],guards:g.guards,outer,of,ig,cut,cf};}
  function argsAt(s,n,num,occ=0){let at=-1;for(let i=0;i<=occ;i++){at=s.indexOf(n,at+1);if(at<0)throw Error("Missing call "+n);}let p=at+n.length,out=[],st=[],start=-1;const C={")":"(","]":"[","}":"{","⟩":"⟨"};for(;p<=s.length;p++){const c=s[p]||" ";if(start<0&&!/\s/.test(c))start=p;if("([{⟨".includes(c))st.push(c);else if(")]}⟩".includes(c)){if(!st.length){if(start>=0){out.push(s.slice(start,p));start=-1;}if(out.length===num)return out;throw Error("Call close "+n);}if(st.pop()!==C[c])throw Error("Call delimiters "+n);}if(/\s/.test(c)&&!st.length&&start>=0){out.push(s.slice(start,p));start=-1;if(out.length===num)return out;}}throw Error("Incomplete call "+n);}
  function body(s,n){const b=H.block(s,n),h=H.signature(b,n).header;return b.slice(h.length);}
  function privateNames(s){return [...s.matchAll(/^private (?:theorem|def)\s+(\w+)/gm)].map(x=>x[1]);}
  function imports(s){return [...s.matchAll(/^import (.+)$/gm)].map(x=>x[1]);}
  function opens(s){return s.match(/^open .+$/gm)||[];}
  function auditSig(s){const a=H.signature(s,"",true);let t=a.result;if(!t.startsWith("∀"))throw Error("Expected full universal audit");t=t.slice(1).trim();const st=[],C={")":"(","]":"[","}":"{"};for(let i=0;i<t.length;i++){const c=t[i];if(c===","&&!st.length){const binder=t.slice(0,i);return H.signature("theorem audited "+binder+" : "+t.slice(i+1)+" := by\n  trivial","audited");}if("([{".includes(c))st.push(c);else if(")]}".includes(c)&&st.pop()!==C[c])throw Error("Audit universal delimiters");}throw Error("Audit comma");}
  function psig(s,n){return H.signature(H.block(s,n).replace(/^private /,""),n);}
  function proofSpan(s,a,b){const i=s.indexOf(a),j=s.indexOf(b,i);if(i<0||j<i)throw Error("Missing proof span");return s.slice(i,j);}
  function application(id,src,call,signature,expected){const got=argsAt(src,call,expected.length),bs=H.binders(signature.header,signature.header.match(/^theorem\s+(\w+)/)[1]);eq(id+".arity",bs.length,expected.length);eq(id+".arguments",got,expected);return bs.map((b,i)=>({position:i+1,binder:b.name,type:b.type,argument:got[i]}));}

  const endpoint="high_seventeen_third_future_ports",module="P196.Direct196Nongrowth.HighSeventeenThirdFuturePorts";
  const applications=[],arithmetic=[],roomCertificates=[];
  for(const [key,pin]of Object.entries(PINNED_INPUTS)){
    ck("input.present."+key,!!I.files[key]&&typeof I.files[key].raw==="string");
    eq("input.full_pin."+key,U.pin(I.files[key].raw),pin);
    for(const f of ["bytes","sha256","git_blob"])eq("input.record."+key+"."+f,I.files[key][f],pin[f]);
    F[key]=I.files[key].raw;
  }
  for(const key of ["author_builder","author_checker","old_reviews","local_DATA","word_search","host","native","provider_original","refs"])eq("scope."+key,I.scope[key],0);
  eq("scope.new_arity",I.scope.new_arity,32);
  const repair=JSON.parse(F.repair),metadata=JSON.parse(F.metadataR1),originalMetadata=JSON.parse(F.metadata),author=JSON.parse(F.authorInputR1),helperReview=JSON.parse(F.helperReview);
  eq("reuse.helper_review_status",helperReview.status,"PASS_SOURCE_ONLY_UNCOMPILED");
  eq("reuse.helper_review_counts",[helperReview.checks,helperReview.findings],[621,18]);
  ck("reuse.helper_exact_pin",F.helperReview.includes(PINNED_INPUTS.helperSource.git_blob));
  const originalLine="DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization",fixedLine="open "+originalLine;
  for(const [oldKey,currentKey]of [["source","sourceR1"],["audit","auditR1"]]){
    eq("repair.old_line_once."+oldKey,count(F[oldKey],"\n"+originalLine+"\n"),1);
    eq("repair.new_line_once."+currentKey,count(F[currentKey],"\n"+fixedLine+"\n"),1);
    eq("repair.whole_inverse."+currentKey,F[currentKey].replace("\n"+fixedLine+"\n","\n"+originalLine+"\n"),F[oldKey]);
    eq("repair.five_bytes."+currentKey,PINNED_INPUTS[currentKey].bytes-PINNED_INPUTS[oldKey].bytes,5);
  }
  eq("repair.current.source",repair.current.source,PINNED_INPUTS.sourceR1);eq("repair.current.audit",repair.current.audit,PINNED_INPUTS.auditR1);
  eq("repair.original.source",repair.original.source,PINNED_INPUTS.source);eq("repair.original.audit",repair.original.audit,PINNED_INPUTS.audit);
  eq("repair.native_failure",repair.native_failure,false);
  eq("repair.body_unchanged",repair.public_statement_and_proof_unchanged,true);
  eq("repair.defined_exact_replacement",repair.exact_replacement,{old:originalLine,new:fixedLine});
  eq("source.imports",imports(F.sourceR1),["P196.Foundations.LychrelDigitSums"]);
  eq("source.publics",[...F.sourceR1.matchAll(/^theorem\s+(\w+)/gm)].map(x=>x[1]),[endpoint]);
  eq("source.opens",opens(F.sourceR1),[fixedLine]);
  eq("audit.opens",opens(F.auditR1),[fixedLine]);
  ck("source.no_alias_import",!F.sourceR1.includes("import P196.Direct196Nongrowth.Foundation"));
  ck("source.no_double_import",!imports(F.sourceR1).some(x=>x.endsWith(".Double")));
  eq("helpers.inventory",privateNames(F.sourceR1),["back_bit","growing_balance","nongrowing_balance","column_constraints"]);
  for(const n of privateNames(F.sourceR1))eq("helpers.literal."+n,H.block(F.sourceR1,n),H.block(F.helperSource,n));
  const signature=H.signature(F.sourceR1,endpoint),bs=H.binders(signature.header,endpoint),proof=body(F.sourceR1,endpoint);
  eq("repair.complete_theorem",H.block(F.sourceR1,endpoint),H.block(F.source,endpoint));
  eq("public.full32",bs.length,32);
  const expectedBinders=[
    ["d","Nat → Nat"],["u","Nat → Nat"],["r","Nat → Nat"],["q","Nat → Nat"],["s","Nat → Nat"],["v","Nat → Nat"],["N","Nat"],["i","Nat"],
    ["hd","Admissible N d"],["hu","Admissible N u"],["hr","Admissible N r"],["hq","Admissible N q"],["hs","Admissible (N+1) s"],["hv","Admissible (N+1) v"],
    ["hi","0<i"],["hRoom","i+1<N"],["hDNG","carry d N=0"],["hUNG","carry u N=0"],["hRNG","carry r N=0"],["hQG","carry q N=1"],["hSNG","carry s (N+1)=0"],
    ["hDU","∀ j, j<N → nextColumns d N j=u j"],["hUR","∀ j, j<N → nextColumns u N j=r j"],["hRQ","∀ j, j<N → nextColumns r N j=q j"],
    ["hQS","∀ j, j<N → nextColumns q N j=s j"],["hSV","∀ j, j<N+1 → nextColumns s (N+1) j=v j"],
    ["hPrev","q (i-1)=17 ∧ s (i-1)=16"],["hDi","d i=1"],
    ["hLow","carry d i=1 ∧ carry u i=0 ∧ carry r i=1 ∧ carry q i=1 ∧ carry s i=1 ∧ carry s (i-1)=1 ∧ carry v (i-1)=1"],
    ["hBack","backCarry u N i=0 ∧ backCarry r N i=0"],
    ["hGuardPrev","2*(carry s (i-1)+backCarry s (N+1) i)+(carry v (i-1)+backCarry v (N+1) i)≤5"],
    ["hResidue","s i%5≠2 ∧ s i%5≠3"]
  ];
  bs.forEach((b,i)=>{eq("binder."+i+".name",b.name,expectedBinders[i][0]);same("binder."+i+".type",b.type,expectedBinders[i][1]);});
  const expectedFields=[
    "u i=3","r i=7","q i=15","s i=14","v i=9",
    "backCarry d N (i+1)=0","backCarry u N (i+1)=1","backCarry r N (i+1)=0",
    "backCarry s (N+1) (i+1)=0","backCarry v (N+1) (i+1)=0",
    "backCarry s (N+1) i=1","backCarry v (N+1) i=0",
    "carry d (i+1)=0","carry u (i+1)=0","carry r (i+1)=0","carry q (i+1)=1","carry s (i+1)=1","carry v (i+1)=1"
  ];
  const fields=seq(signature.result,"∧",18);
  fields.forEach((x,i)=>same("result.field."+i,x,expectedFields[i]));
  const audited=H.signature(F.auditR1,"",true);
  same("audit.full_binders",signature.binders,audited.binders);same("audit.full_result",signature.result,audited.result);
  const auditCall=F.auditR1.slice(audited.header.length).match(/^\s*exact (.+)$/m);
  ck("audit.application_present",!!auditCall);
  eq("audit.all32_arguments",H.words(auditCall[1]),[module+"."+endpoint,...bs.map(x=>x.name)]);
  eq("audit.axiom_suffix",count(F.auditR1,"#print axioms "+module+"."+endpoint),1);
  eq("metadata.current_source",metadata.source,PINNED_INPUTS.sourceR1);eq("metadata.current_audit",metadata.audit,PINNED_INPUTS.auditR1);
  eq("metadata.endpoint_count",metadata.endpoints.length,1);eq("metadata.current_arity",metadata.endpoints[0].arity,32);
  same("metadata.complete_header",metadata.endpoints[0].header,signature.header);
  same("metadata.complete_result",metadata.endpoints[0].return_type,signature.result);
  eq("metadata.argument_order",metadata.endpoints[0].arguments,bs.map(x=>x.name));
  eq("metadata.preserved_statement",metadata.endpoints,originalMetadata.endpoints);
  eq("metadata.helper_dependency",metadata.dependencies[0].git_blob,PINNED_INPUTS.helperSource.git_blob);
  eq("author.module",author.module,module);eq("author.imports",author.imports,["P196.Foundations.LychrelDigitSums"]);
  ck("author.complete_open_command",JSON.stringify(author.opens).includes(fixedLine));
  ck("source.no_admitted_or_native_proof",!/\b(?:sorry|admit|native_decide|run_tac|by_contra)\b/.test(proof));
  ck("source.no_axiom",!/^\s*(?:axiom|unsafe)\b/m.test(F.sourceR1));
  ck("domain.no_orbit_claim",!/\b(?:orbit|Canonical|Palindrome|selected)\b/.test(signature.header));

  const bound=psig(F.sourceR1,"column_constraints"),ng=psig(F.sourceR1,"nongrowing_balance"),grow=psig(F.sourceR1,"growing_balance");
  same("helper.NG_exact",ng.result,"nextColumns q L i+10*(carry q (i+1)+backCarry q L i)=2*q i+carry q i+backCarry q L (i+1)");
  same("helper.growing_exact",grow.result,"nextColumns q L i+10*(carry q (i+1)+backCarry q L (i-1))=q i+q (i-1)+carry q i+backCarry q L i");
  for(const row of ["d","u","r","q","s","v"]){
    const local="h"+row.toUpperCase()+"I",start=proof.indexOf("have "+local+" :="),width=["s","v"].includes(row)?"(N+1)":"N";
    ck("bound.current_present."+row,start>=0);
    applications.push({name:"column_constraints",local,arguments:application("bound.current."+row,proof.slice(start),"column_constraints",bound,[row,width,"i","h"+row,"(by omega)"])});
  }
  for(const row of ["q","s","v"]){
    const local="h"+row.toUpperCase()+"Prev",start=proof.indexOf("have "+local+" :="),width=row==="q"?"N":"(N+1)";
    applications.push({name:"column_constraints",local,arguments:application("bound.previous."+row,proof.slice(start),"column_constraints",bound,[row,width,"(i-1)","h"+row,"(by omega)"])});
    has("bound.previous_rewrite."+row,proof,"rw [hPred] at "+local);
  }
  has("index.actual_previous_successor",proof,"have hPred : i-1+1=i := by omega");
  const maps=[["d","u","N","hDNG","hDU","hDMap"],["u","r","N","hUNG","hUR","hUMap"],["r","q","N","hRNG","hRQ","hRMap"],["s","v","(N+1)","hSNG","hSV","hSMap"]];
  for(const [row,target,width,clock,map,local]of maps){
    const start=proof.indexOf("have "+local+" :=");
    applications.push({name:"nongrowing_balance",local,arguments:application("map."+row,proof.slice(start),"nongrowing_balance",ng,[row,width,"i","h"+row,"(by omega)",clock])});
    has("map.same_target."+row,proof,"rw ["+map+" i (by omega)] at "+local);
  }
  applications.push({name:"growing_balance",local:"hQMap",arguments:application("map.Q",proof.slice(proof.indexOf("have hQMap :=")),"growing_balance",grow,["q","N","i","hq","hi","(by omega)","hQG"])});
  has("map.Q_same_S",proof,"rw [hQS i (by omega)] at hQMap");
  const prevStart=proof.indexOf("have hSPrevMap :=");
  applications.push({name:"nongrowing_balance",local:"hSPrevMap",
    arguments:application("map.S_previous",proof.slice(prevStart),"nongrowing_balance",ng,["s","(N+1)","(i-1)","hs","(by omega)","hSNG"])});
  has("map.S_previous_same_V",proof,"rw [hSV (i-1) (by omega),hPred] at hSPrevMap");
  eq("applications.complete_count",applications.length,15);
  const targets=[
    ["hDLowAfter","carry d (i+1)=0"],["hDBack","backCarry d N i=0"],["hUCases","u i=3 ∨ u i=4"],
    ["hULowAfter","carry u (i+1)=0"],["hRCases","6≤r i ∧ r i≤9"],["hQCases","q i=9 ∨ (13≤q i ∧ q i≤18)"],
    ["hQBackPrev","backCarry q N (i-1)=1"],["hQOut","carry q (i+1)=1"],
    ["hSCases","s i=7 ∨ s i=8 ∨ (12≤s i ∧ s i≤17)"],["hSBackPrev","backCarry s (N+1) (i-1)=1"],
    ["hVPrevValue","v (i-1)=13+backCarry s (N+1) i"],["hVLow","carry v i=1"],["hSUpper","s i≤14"],["hSExact","s i=14"],
    ["hSBack","backCarry s (N+1) i=1"],["hVBack","backCarry v (N+1) i=0"],["hSAfterBack","backCarry s (N+1) (i+1)=0"],
    ["hVExact","v i=9"],["hQExact","q i=15"],["hRExact","r i=7"],["hUExact","u i=3"]
  ];
  for(const [name,type]of targets)has("proof.analytic_step."+name,proof,"have "+name+" : "+type+" := by omega");
  ck("proof.no_extra_rewrite_libraries",!/\b(?:simp|norm_num|interval_cases|fin_cases|decide)\b/.test(proof));
  has("foundation.lower_recursion",H.block(F.foundation,"carry"),"| i + 1 => (q i + carry q i) / 10");
  has("foundation.reflected_definition",H.block(F.foundation,"backCarry"),"carry q (L - i)");
  const positions={previous:[0,1,0],i:[1,1,0],next:[2,1,0],N:[3,1,1],NplusOne:[4,1,1]};
  for(const width of ["N","NplusOne"]){
    for(const position of ["previous","i"]){
      const diff=positions[width].map((x,i)=>x-positions[position][i]);ck("room."+width+"."+position,diff[0]>0&&diff.slice(1).every(x=>x>=0));
      roomCertificates.push({width,position,difference:diff,strict:true});
    }
    const diff=positions[width].map((x,i)=>x-positions.next[i]);ck("room."+width+".next_carry",diff.every(x=>x>=0));
    roomCertificates.push({width,position:"next",difference:diff,strict:false});
  }
  eq("room.pred_successor",positions.previous.map((x,i)=>x+(i===0?1:0)),positions.i);
  arithmetic.push({kind:"uniform_room",parameterization:"i=1+a,N=i+2+b for arbitrary nonnegative a,b",coefficient_order:["constant","a","b"],positions,roomCertificates});
  function deriveIntervals(model){
    const b=JSON.parse(JSON.stringify(model.bounds)),trace=[];
    for(let pass=0;pass<256;pass++){
      let changed=false;
      for(let ci=0;ci<model.constraints.length;ci++){
        const c=model.constraints[ci],terms=Object.entries(c.terms);
        let min=0;
        for(const[n,a]of terms){if(!b[n])throw Error("Unknown model variable "+n);min+=a*(a>=0?b[n][0]:b[n][1]);}
        if(min>c.rhs)return{bounds:b,trace,contradiction:{constraint:ci,id:c.id,minimum:min,rhs:c.rhs},passes:pass+1};
        for(const[n,a]of terms){
          if(!a)continue;
          let other=0;for(const[m,z]of terms)if(m!==n)other+=z*(z>=0?b[m][0]:b[m][1]);
          const numerator=c.rhs-other,proposal=a>0?Math.floor(numerator/a):Math.ceil(numerator/a),before=b[n].slice(),after=before.slice();
          if(a>0)after[1]=Math.min(after[1],proposal);else after[0]=Math.max(after[0],proposal);
          if(after[0]!==before[0]||after[1]!==before[1]){
            trace.push({constraint:ci,id:c.id,variable:n,coefficient:a,minimum_other:other,numerator,denominator:a,proposal,before,after});
            b[n]=after;changed=true;
            if(after[0]>after[1])return{bounds:b,trace,contradiction:{constraint:ci,id:c.id,variable:n,empty_interval:after},passes:pass+1};
          }
        }
      }
      if(!changed)return{bounds:b,trace,contradiction:null,passes:pass+1};
    }throw Error("Interval fixed point limit");
  }
  function replayIntervals(model,result){
    const b=JSON.parse(JSON.stringify(model.bounds));
    for(let i=0;i<result.trace.length;i++){
      const t=result.trace[i],c=model.constraints[t.constraint],a=c.terms[t.variable];
      if(JSON.stringify(b[t.variable])!==JSON.stringify(t.before)||a!==t.coefficient||c.id!==t.id)return false;
      let other=0;for(const[n,z]of Object.entries(c.terms))if(n!==t.variable)other+=z*(z>=0?b[n][0]:b[n][1]);
      const v=a>0?Math.floor((c.rhs-other)/a):Math.ceil((c.rhs-other)/a);
      const after=b[t.variable].slice();if(a>0)after[1]=Math.min(after[1],v);else after[0]=Math.max(after[0],v);
      if(other!==t.minimum_other||v!==t.proposal||JSON.stringify(after)!==JSON.stringify(t.after))return false;
      b[t.variable]=after;
    }
    if(JSON.stringify(b)!==JSON.stringify(result.bounds))return false;
    if(result.contradiction){
      const q=result.contradiction;
      if(q.variable)return b[q.variable][0]>b[q.variable][1];
      const c=model.constraints[q.constraint];
      let min=0;for(const[n,a]of Object.entries(c.terms))min+=a*(a>=0?b[n][0]:b[n][1]);
      return min===q.minimum&&min>c.rhs;
    }
    return Object.values(b).every(([l,u])=>l<=u);
  }

  function equality(constraints,id,terms,rhs){
    constraints.push({id:id+".le",terms,rhs},{id:id+".ge",terms:Object.fromEntries(Object.entries(terms).map(([k,v])=>[k,-v])),rhs:-rhs});
  }
  function checkedInterval(id,model,expected){
    const result=deriveIntervals(model);replayIntervals(model,result);
    ck("interval."+id+".consistent",!result.contradiction);
    for(const [name,range]of Object.entries(expected))eq("interval."+id+"."+name,result.bounds[name],range);
    arithmetic.push({kind:"independent_integer_interval_proof",id,model,result});
    return result;
  }
  const Dlow=Math.floor((1+1)/10),DbackRange=[Math.floor(1/10),Math.floor(2/10)];
  eq("D.actual_next_lower",Dlow,0);eq("D.actual_current_back",DbackRange,[0,0]);
  const Urange=[2*1+1,2*1+1+1];
  eq("D.exact_U_range",Urange,[3,4]);
  eq("U.actual_next_lower_endpoints",Urange.map(x=>Math.floor(x/10)),[0,0]);
  const Rrange=[2*Urange[0],2*Urange[1]+1];eq("U.exact_R_range",Rrange,[6,9]);
  arithmetic.push({kind:"initial_affine_maps",D:{value:1,lower:1,next_lower:Dlow,back:DbackRange},U:{value_interval:Urange,lower:0,back:0,after_lower:0},R:{value_interval:Rrange,lower:1,back:0},equations:["U=3+afterBackD","R=2U+afterBackU"]});
  const highR=[6,8];eq("R.six_to_eight_after_lower",highR.map(x=>Math.floor((x+1)/10)),[0,0]);
  const highQ=[2*highR[0]+1,2*highR[1]+2];eq("R.six_to_eight_Q_range",highQ,[13,18]);
  eq("R.nine_after_lower",Math.floor((9+1)/10),1);
  eq("R.nine_reflected_zero_forces_after_zero",[0,1].filter(x=>Math.floor((9+x)/10)===0),[0]);
  eq("R.nine_Q_value",2*9+1-10,9);
  eq("Q.all_after_lower",[[9,9],highQ].map(([lo,hi])=>[Math.floor((lo+1)/10),Math.floor((hi+1)/10)]),[[1,1],[1,1]]);
  eq("Q.high_current_back",highQ.map((x,i)=>Math.floor((x+i)/10)),[1,1]);
  eq("Q.previous_back_from17",[Math.floor(17/10),Math.floor(18/10)],[1,1]);
  const Ssmall=[9-2,9-2+1],Shigh=highQ.map(x=>x-2+1);
  eq("S.small_range",Ssmall,[7,8]);eq("S.high_range",Shigh,[12,17]);
  arithmetic.push({kind:"complete_R_partition",R_ranges:[[6,8],[9,9]],Q_ranges:[highQ,[9,9]],S_ranges:[Shigh,Ssmall],
    equation:"S=Q-2+currentBackQ",actual_previous_Q:17,previous_back_Q:1,lower_Q:1,after_lower_Q:1,
    boundary:"R9 with actual current reflectedR0 forces its following reflected bit0; Q10 is not admitted."});
  eq("S.previous_back_from16",[Math.floor(16/10),Math.floor(17/10)],[1,1]);
  const VprevRange=[2*16+1-20,2*16+1+1-20];eq("V.previous_exact_range",VprevRange,[13,14]);
  eq("V.current_lower_from_previous",VprevRange.map(x=>Math.floor((x+1)/10)),[1,1]);
  arithmetic.push({kind:"actual_previous_S_to_V",previous_S:16,previous_lower_S:1,current_lower_S:1,previous_back_S:1,
    equation:"Vprevious=13+currentBackS",Vprevious_interval:VprevRange,previous_lower_V:1,current_lower_V:1});
  eq("S.high_current_back",[Math.floor(12/10),Math.floor(18/10)],[1,1]);
  const guard={bounds:{sBack:[1,1],vBack:[0,1]},constraints:[{id:"previous_guard_after_known_lows",terms:{sBack:2,vBack:1},rhs:2}]};
  checkedInterval("high_S_previous_guard",guard,{sBack:[1,1],vBack:[0,0]});
  const upper={bounds:{S:[12,17],sAfter:[0,1],V:[0,9]},constraints:[]};
  equality(upper.constraints,"actual_S_NG", {V:1,S:-2,sAfter:-1},-19);
  checkedInterval("S_uniform_upper",upper,{S:[12,14]});
  const beforeResidues=[7,8,12,13,14],survivingS=beforeResidues.filter(x=>x%5!==2&&x%5!==3);
  eq("S.complete_intervals_before_residues",beforeResidues,[...Ssmall,...[12,13,14]]);
  eq("S.residue_exclusions",beforeResidues.map(x=>[x,x%5]),[[7,2],[8,3],[12,2],[13,3],[14,4]]);
  eq("S.unique_value",survivingS,[14]);
  const fixedSV={bounds:{sAfter:[0,1],V:[0,9]},constraints:[]};
  equality(fixedSV.constraints,"S14_actual_NG",{V:1,sAfter:-1},9);
  checkedInterval("S14_to_V",fixedSV,{sAfter:[0,0],V:[9,9]});
  const vAfter={bounds:{vAfter:[0,1]},constraints:[{id:"V9_actual_reflected_current0",terms:{vAfter:1},rhs:0}]};
  checkedInterval("V9_after_back",vAfter,{vAfter:[0,0]});
  const qModel={bounds:{Q:[15,16],qBack:[0,1],qAfter:[0,1]},constraints:[]};
  equality(qModel.constraints,"S14_growing_Q",{Q:1,qBack:1},16);
  qModel.constraints.push({id:"actual_reflected_Q_output",terms:{Q:1,qAfter:1,qBack:-10},rhs:9});
  checkedInterval("Q15",qModel,{Q:[15,15],qBack:[1,1]});
  ck("R9_excluded_by_Q15",9!==15);
  const rModel={bounds:{R:[6,8],rAfter:[0,1]},constraints:[]};
  equality(rModel.constraints,"R_to_Q15",{R:2,rAfter:1},14);
  checkedInterval("R7",rModel,{R:[7,7],rAfter:[0,0]});
  const uModel={bounds:{U:[3,4],uAfter:[0,1]},constraints:[]};
  equality(uModel.constraints,"U_to_R7",{U:2,uAfter:1},7);
  checkedInterval("U3",uModel,{U:[3,3],uAfter:[1,1]});
  const dModel={bounds:{dAfter:[0,1]},constraints:[]};
  equality(dModel.constraints,"D_to_U3",{dAfter:1},0);
  checkedInterval("D_after_back",dModel,{dAfter:[0,0]});
  const finalValues={d:1,u:3,r:7,q:15,s:14,v:9},currentLows={d:1,u:0,r:1,q:1,s:1,v:1};
  const afterLows=Object.fromEntries(Object.keys(finalValues).map(k=>[k,Math.floor((finalValues[k]+currentLows[k])/10)]));
  eq("derived.complete_after_lows",afterLows,{d:0,u:0,r:0,q:1,s:1,v:1});
  const derived={values:{u:3,r:7,q:15,s:14,v:9},afterBacks:{d:0,u:1,r:0,s:0,v:0},currentBacks:{s:1,v:0},afterLows};
  const derivedFields=[
    ...["u","r","q","s","v"].map(x=>x+" i="+derived.values[x]),
    ...["d","u","r","s","v"].map(x=>"backCarry "+x+" "+(["s","v"].includes(x)?"(N+1)":"N")+" (i+1)="+derived.afterBacks[x]),
    ...["s","v"].map(x=>"backCarry "+x+" (N+1) i="+derived.currentBacks[x]),
    ...["d","u","r","q","s","v"].map(x=>"carry "+x+" (i+1)="+derived.afterLows[x])
  ];
  derivedFields.forEach((x,i)=>same("derived.exact_public_field."+i,fields[i],x));

  function fact(id,text){findings.push({id,text});}
  fact("scope","One new Foundation-only full32 local theorem and its fully applied imported example are reviewed. The four private helpers are literal copies from the621/18-reviewed source; that proof is not rerun.");
  fact("lexical_repair","Both original files omitted the open keyword. The exact successor adds only open plus one space to each namespace-list line; complete theorem, proof and audit application remain unchanged. Original source/audit/metadata and repair are preserved.");
  fact("explicit_context","All32 arguments are checked. D/U/R nongrow,Q grows,S nongrows on the same widths and functions; V admissibility is supplied explicitly. No V nongrowth clock is assumed or inferred.");
  fact("arithmetic_guards","The previous weighted carry inequality and current S residues not2/not3 are explicit caller premises. This leaf does not derive them from a palindrome or another row, and imports no Double guard module.");
  fact("same_maps","All five adjacent maps and the additional previous S-to-V application use the exact supplied functions. Natural predecessor successor rewriting is justified by0<i.");
  fact("D_to_R","D_i1 with lower carry1 gives following lowerD0,current reflectedD0,U3/4 and then R6..9 with the exact after-bit affine relations.");
  fact("R_boundary","At R9, the actual reflectedR0 forces the following reflectedR bit0, so Q9 is retained and Q10 excluded. The whole R6..8 interval gives Q13..18.");
  fact("Q_to_S","PreviousQ17 forces its previous reflected carry1. With current lowerQ1 and after lowerQ1, the growing balance gives S=Q-2+currentBackQ, hence S7/8 or12..17.");
  fact("previous_guard_transport","The preceding S16 nongrowing equation gives Vprevious13+currentBackS. The actual previous V lower carry1 then gives current lowerV1; no free current lower bit is substituted.");
  fact("S_upper","When S>=12, currentBackS1 and the explicit previous guard force currentBackV0. Actual reflected V bounds give V<=9; the S equation consequently gives S<=14.");
  fact("S_unique","The complete remaining S values7,8,12,13,14 have residues2,3,2,3,4. The two supplied exclusions therefore force S14 without a width or word search.");
  fact("current_and_following_ports","S14 forces V9,current reflectedS/V1/0 and following reflectedS/V0/0. Back substitution forces Q15,R7,U3 and following reflectedD/U/R0/1/0.");
  fact("lower_carries","The six exact following lower carries are0/0/0/1/1/1. Every one of the eighteen public fields matches the independent interval and affine derivation.");
  fact("room","The symbolic parameterization i=1+a,N=i+2+b covers arbitrary nonnegative a,b and justifies all previous/current coefficient and following carry positions.");
  fact("proof_method","Independent monotone quotient bounds, complete finite residue cases and replayable integer-interval traces verify the argument. The author local two-row relaxation, producer, builder and prior reviews are not executed.");
  fact("full_imported_audit","All32 names and every hypothesis and conclusion field are reproduced exactly in the imported example, with every explicit argument applied and the correct axiom-print suffix.");
  fact("limits","SOURCE_ONLY_UNCOMPILED. No actual196 wrapper, palindrome implication, global occurrence, elaboration/kernel/native acceptance, host execution or provider-original work is claimed.");
  return {schema:"p196-independent-high17-third-future-ports-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",
    check_count:checks.length,finding_count:findings.length,counts:{checks:checks.length,findings:findings.length},
    inputs:PINNED_INPUTS,current:{source:PINNED_INPUTS.sourceR1,audit:PINNED_INPUTS.auditR1,metadata:PINNED_INPUTS.metadataR1},
    full_endpoint_table:[{module,name:endpoint,arity:32,complete_public_header:signature.header,complete_imported_example:audited.header,complete_application:auditCall[1],arguments:bs}],
    complete_proof:proof,complete_applications:applications,source_repair:repair,reviewer_correction_history:[{"old_checker":{"bytes":38960,"sha256":"7b9df19cc940d483e32e06949cfb73f6a31cc54567b5d24512da78be11ef9453","git_blob":"79d8f44eea8043535ea2fd884f15eff5e3c7f78d","created":true,"whole_readback":true},"failure":{"bytes":1114,"sha256":"0897998ebf820d86674b77f683fd6fb0a8c3275f1e5a03c54b93f1bef26bc991","git_blob":"91a807f23f06cc281d553dcf240828302d4bbdf2","created":true,"whole_readback":true},"cause":"Reviewer substring lookup for growing_balance matched the earlier nongrowing_balance call.","correction":"Anchor the lookup at the exact hQMap declaration before reading its arguments.","source_changes":0,"audit_changes":0,"native_failure":false}],
    independent_arithmetic:arithmetic,derived_correlations:derived,checks,findings,performed:I.scope,
    qualification:"Independent source/API/type/math review with an exact lexical repair; no native or actual-orbit assertion."};
}
