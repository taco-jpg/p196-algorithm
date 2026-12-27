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
    "bytes": 19198,
    "sha256": "ca6874f68241612c310181b19298bcf25d5da897076447cae5ef4e74ddc355fa",
    "git_blob": "a15b98453f9303d33bbea5c3b0eab16cf9592e22"
  },
  "audit": {
    "bytes": 5010,
    "sha256": "77e92f6c2eb3b5b568f3ad5ffcb5e41cca4b05b3c7ac1b5530b45d89ae078c54",
    "git_blob": "aa36c6d1a93c65f3f84f19eaa4a8fda9b88ff1a2"
  },
  "metadata": {
    "bytes": 8812,
    "sha256": "63ded518c2fb21cba2f69cc9e074174275f9cafdfa50f7c81c00a8d83b449409",
    "git_blob": "2348fcf7ce3de7e3ff2a4d149340987d68b2a23d"
  },
  "authorInput": {
    "bytes": 31182,
    "sha256": "0e115fc21db4f0d8c3ba16a2951f652b4028c2b80782254f183158d2ff35f0f6",
    "git_blob": "183cc2aebea3bfb2fe2bf2f1b708ad679efd1f9f"
  },
  "originalSource": {
    "bytes": 19190,
    "sha256": "753098019a0fbf51804b4cd6a0f1ad56447f80140a9fa863314acb8fb6e74ec9",
    "git_blob": "a3d9bc3819fb5f47547dfcbd6b23ea0499ac2912"
  },
  "repair": {
    "bytes": 1596,
    "sha256": "6e1bcb76318cb5aeb191142cdcf9954f33843da6ac577f68e45b67d988312672",
    "git_blob": "47716f0dad5d874567bbc30ffaa0c4d4a5a04c36"
  },
  "dataCorrection": {
    "bytes": 1366,
    "sha256": "8afdeab3c9c98e7ba6e2f77bc67d253f8328a96c1e965d5955668e85cb41c033",
    "git_blob": "9b40a24ba68937a871d92223c6c4dec30f13e329"
  },
  "combinedAuthorRepro": {
    "bytes": 13123,
    "sha256": "4c7f3db786270f37cc72b5a89f03681ff54b3f8c5bcc90df47eb8693579021ca",
    "git_blob": "349d06cbb8fa9836cefd833845132493cad3b65d"
  },
  "parentSource": {
    "bytes": 10255,
    "sha256": "934d916ea4a5331c8a6e5514652f12325818d392b8f4f6fe89004de82c414e86",
    "git_blob": "86a84b6e0d525e907a506efa0d2fdac02905b0ba"
  },
  "parentAudit": {
    "bytes": 2447,
    "sha256": "e6141c7b158956ddfc825dad219e8ad512f84d79118879b84b3c09906f78c34d",
    "git_blob": "365d5418957274e0456122638387a14ace11165f"
  },
  "parentReview": {
    "bytes": 7495,
    "sha256": "9a06fcc0be3030f86fe10465ae1f4ce889f9ab94a0b2930c6dc294bd125daef3",
    "git_blob": "c90433232594955ccec4e0652f775ecd829a9356"
  },
  "foundation": {
    "bytes": 218799,
    "sha256": "ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57",
    "git_blob": "8a865176625283648a8a20dd2411ed77670eb0a2"
  }
};
function reviewHighSeventeenMatchedThirdColumn(I){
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

  const endpoint="high_seventeen_double_zero_matched_third_column",parentName="high_seventeen_double_zero_matched_two_column";
  const module="P196.Direct196Nongrowth.HighSeventeenDoubleZeroMatchedFollowing";
  const applications=[],specializations=[],arithmetic=[],roomCertificates=[];
  for(const [key,pin]of Object.entries(PINNED_INPUTS)){
    ck("input.present."+key,!!I.files[key]&&typeof I.files[key].raw==="string");
    eq("input.whole_pin."+key,U.pin(I.files[key].raw),pin);
    for(const field of ["bytes","sha256","git_blob"])eq("input.stored_pin."+key+"."+field,I.files[key][field],pin[field]);
    F[key]=I.files[key].raw;
  }
  const meta=JSON.parse(F.metadata),author=JSON.parse(F.authorInput),repair=JSON.parse(F.repair),dataHistory=JSON.parse(F.dataCorrection),reused=JSON.parse(F.parentReview),combined=JSON.parse(F.combinedAuthorRepro);
  eq("scope.arity",I.scope.new_arity,31);
  for(const key of ["author_builder","author_checker","old_reviews","local_producer","word_search","native","host","provider_original","refs"])eq("scope."+key,I.scope[key],0);
  eq("reuse.status",reused.status,"PASS_SOURCE_ONLY_UNCOMPILED");
  eq("reuse.counts",[reused.checks,reused.findings],[621,18]);
  ck("reuse.exact_source_binding",F.parentReview.includes(PINNED_INPUTS.parentSource.git_blob));
  ck("reuse.exact_audit_binding",F.parentReview.includes(PINNED_INPUTS.parentAudit.git_blob));
  eq("source.imports",imports(F.source),["P196.Foundations.LychrelDigitSums"]);
  eq("source.imports_unchanged",imports(F.source),imports(F.parentSource));
  eq("source.options_unchanged",F.source.match(/^set_option .+$/gm),F.parentSource.match(/^set_option .+$/gm));
  eq("source.opens_unchanged",opens(F.source),opens(F.parentSource));
  has("source.backcarry_scope",F.source,"DecimalZeroGap");
  eq("source.public_order",[...F.source.matchAll(/^theorem\s+(\w+)/gm)].map(x=>x[1]),[parentName,endpoint]);
  eq("source.private_inventory",privateNames(F.source),privateNames(F.parentSource));
  for(const n of privateNames(F.parentSource))eq("source.private_literal."+n,H.block(F.source,n),H.block(F.parentSource,n));
  eq("source.parent_declaration_literal",H.block(F.source,parentName),H.block(F.parentSource,parentName));
  const end="\nend "+module+"\n";ck("inverse.ends_parent",F.parentSource.endsWith(end));ck("inverse.ends_current",F.source.endsWith(end));
  const parentPrefix=F.parentSource.slice(0,-end.length);ck("inverse.whole_parent_prefix",F.source.startsWith(parentPrefix));
  const addition=F.source.slice(parentPrefix.length,-end.length),declaration=H.block(F.source,endpoint);
  eq("inverse.only_new_endpoint",addition.replace(declaration,"").replace("#print axioms "+endpoint,"").trim(),"");
  eq("inverse.whole_source",F.source.slice(0,parentPrefix.length)+end,F.parentSource);
  ck("inverse.literal_parent_audit",F.audit.startsWith(F.parentAudit));
  const oldLabel="⟨hFNine,hBI,hBNext,hBBack,hBranches⟩",newLabel="⟨hFNine,hBI,hBNextFourteen,hBBack,hBranches⟩";
  eq("repair.current_label_once",count(F.source,newLabel),1);
  eq("repair.exact_whole_inverse",F.source.replace(newLabel,oldLabel),F.originalSource);
  eq("repair.growth_bytes",PINNED_INPUTS.source.bytes-PINNED_INPUTS.originalSource.bytes,8);
  eq("repair.status",repair.status,"PREVENTIVE_SOURCE_CORRECTION_NOT_NATIVE_ERROR");
  eq("repair.current_source",repair.current.source,PINNED_INPUTS.source);
  eq("repair.old_source",repair.old.source,PINNED_INPUTS.originalSource);
  eq("repair.same_audit",repair.current.audit,repair.old.audit);
  eq("repair.exact_current_audit",repair.current.audit,PINNED_INPUTS.audit);
  eq("repair.public_statement_unchanged",repair.public_statement_and_audit_unchanged,true);
  const signature=H.signature(F.source,endpoint),prior=H.signature(F.parentSource,parentName),proof=body(F.source,endpoint);
  same("repair.public_header_literal",signature.header,H.signature(F.originalSource,endpoint).header);
  const bs=H.binders(signature.header,endpoint),pb=H.binders(prior.header,parentName);
  eq("public.full31",bs.length,31);eq("parent.full30",pb.length,30);
  for(let i=0;i<30;i++){
    eq("public.original_name."+i,bs[i].name,pb[i].name);
    same("public.original_type."+i,bs[i].type,i===14?"i+2<N":pb[i].type);
  }
  eq("public.new_binder_name",bs[30].name,"hThird");
  same("public.new_binder_type",bs[30].type,"f (i+2)=0 ∨ f (i+2)=1 ∨ f (i+2)=9");
  ck("public.no_canonical_claim",!/\b(?:Canonical|orbit|Palindrome)\b/.test(signature.header));
  const top=seq(signature.result,"∧",3);
  same("result.next_nine",top[0],"f (i+1)=9");same("result.third_nonzero",top[1],"f (i+2)=1 ∨ f (i+2)=9");
  const branches=seq(top[2],"∨",2),aFields=seq(branches[0],"∧",15),bFields=seq(branches[1],"∧",7);
  const expectedA=[
    "k i=13","f (i+2)=1","k (i+2)=9","j (i+2)=9","c (i+2)=9","b (i+2)=0","m (i+2)=8 ∨ m (i+2)=17",
    "carry k (i+2)=0","carry j (i+2)=1","carry c (i+2)=1","carry b (i+2)=1",
    "backCarry k (N+1) (i+3)=1","backCarry j (N+1) (i+3)=0","backCarry c (N+1) (i+3)=1","backCarry b (N+1) (i+3)=0"
  ];
  aFields.forEach((x,i)=>same("result.thirteen.field."+i,x,expectedA[i]));
  const expectedB=["k i=14","f (i+2)=9","carry k (i+2)=1","carry j (i+2)=0","carry c (i+2)=1","carry b (i+2)=1"];
  expectedB.forEach((x,i)=>same("result.fourteen.common."+i,bFields[i],x));
  const bBranches=seq(bFields[6],"∨",3),expectedRows=[
    {values:[9,0,1,4],m:[4,13],back:[1,1,1,0]},
    {values:[10,2,4,9],m:[5,14],back:[1,0,0,0]},
    {values:[11,4,9,9],m:[6,15],back:[1,1,0,0]}
  ];
  for(let i=0;i<3;i++){
    const fields=seq(bBranches[i],"∧",9),r=expectedRows[i];
    for(let j=0;j<4;j++)same("result.fourteen."+i+".value."+j,fields[j],["k","j","c","b"][j]+" (i+2)="+r.values[j]);
    same("result.fourteen."+i+".M",fields[4],"m (i+2)="+r.m[0]+" ∨ m (i+2)="+r.m[1]);
    for(let j=0;j<4;j++)same("result.fourteen."+i+".back."+j,fields[5+j],"backCarry "+["k","j","c","b"][j]+" (N+1) (i+3)="+r.back[j]);
  }
  const auditStarts=[...F.audit.matchAll(/^example\b/gm)].map(x=>x.index),auditRecords=[];
  eq("audit.full_example_count",auditStarts.length,2);
  for(const [i,n]of [parentName,endpoint].entries()){
    const raw=F.audit.slice(auditStarts[i],i+1<auditStarts.length?auditStarts[i+1]:F.audit.length);
    const hs=H.signature(F.source,n),ha=H.signature(raw,"",true),args=H.binders(hs.header,n);
    same("audit.full_binders."+n,hs.binders,ha.binders);same("audit.full_result."+n,hs.result,ha.result);
    const line=raw.slice(ha.header.length).match(/^\s*exact (.+)$/m);ck("audit.exact_line."+n,!!line);
    eq("audit.all_arguments."+n,H.words(line[1]),[module+"."+n,...args.map(x=>x.name)]);
    eq("audit.axiom_suffix."+n,count(raw,"#print axioms "+module+"."+n),1);
    auditRecords.push({module,name:n,arity:args.length,retained:i===0,complete_public_header:hs.header,complete_imported_example:ha.header,complete_application:line[1]});
  }
  eq("metadata.source",meta.source,PINNED_INPUTS.source);eq("metadata.audit",meta.audit,PINNED_INPUTS.audit);
  eq("metadata.module",meta.module,module);eq("metadata.endpoints",meta.endpoints.map(x=>[x.name,x.arity]),[[parentName,30],[endpoint,31]]);
  for(const n of [parentName,endpoint]){
    const m=meta.endpoints.find(x=>x.name===n),s=H.signature(F.source,n);
    same("metadata.complete_header."+n,m.header,s.header);
    same("metadata.complete_result."+n,m.return_type,s.result);
    eq("metadata.all_arguments."+n,m.arguments,H.binders(s.header,n).map(x=>x.name));
  }
  eq("author.current_source_declaration",author.declaration.trimEnd(),declaration);
  eq("author.exact_parent_source",author.parentSource.raw,F.parentSource);
  eq("author.exact_parent_audit",author.parentAudit.raw,F.parentAudit);
  eq("author.parent_source_pin",author.parentSource.pin,PINNED_INPUTS.parentSource);
  eq("author.parent_audit_pin",author.parentAudit.pin,PINNED_INPUTS.parentAudit);
  const expectedCall=pb.map(x=>x.name);expectedCall[14]="(by omega)";
  applications.push({name:parentName,arguments:application("parent.full30_application",proof,parentName,prior,expectedCall)});
  has("parent.nonshadowing_unpack",proof,newLabel);
  const parentTop=seq(prior.result,"∧",5);
  same("parent.Bnext_retained",parentTop[2],"b (i+1)=14");same("parent.Bthird_back_zero",parentTop[3],"backCarry b (N+1) (i+2)=0");
  eq("proof.bounds_hBNext_once",count(proof,"have hBNext := column_constraints"),1);
  eq("proof.Bequality_unique_name",count(proof,"hBNextFourteen"),1);
  ck("proof.no_unbound_or_native",!/\b(?:sorry|admit|native_decide|by_contra|run_tac)\b/.test(proof));

  function changeAt(s,name){
    const matches=[...s.matchAll(/\n  change ([\s\S]*?) at (\w+)\n/g)].filter(x=>x[2]===name);
    if(matches.length!==1)throw Error("Expected one change at "+name);
    return matches[0][1];
  }
  function boundType(q,L,p,n){
    return [
      q+" "+p+"≤18","carry "+q+" "+p+"≤1","carry "+q+" "+n+"≤1",
      "backCarry "+q+" "+L+" "+p+"≤1","backCarry "+q+" "+L+" "+n+"≤1",
      "10*carry "+q+" "+n+"≤"+q+" "+p+"+carry "+q+" "+p,
      q+" "+p+"+carry "+q+" "+p+"≤10*carry "+q+" "+n+"+9",
      "10*backCarry "+q+" "+L+" "+p+"≤"+q+" "+p+"+backCarry "+q+" "+L+" "+n,
      q+" "+p+"+backCarry "+q+" "+L+" "+n+"≤10*backCarry "+q+" "+L+" "+p+"+9"
    ].join(" ∧ ");
  }
  const boundSig=psig(F.source,"column_constraints"),growSig=psig(F.source,"growing_balance"),ngSig=psig(F.source,"nongrowing_balance");
  same("helper.complete_column_bounds",boundSig.result,boundType("q","L","i","(i+1)"));
  same("helper.growing_equation",growSig.result,
    "nextColumns q L i+10*(carry q (i+1)+backCarry q L (i-1))=q i+q (i-1)+carry q i+backCarry q L i");
  same("helper.nongrowing_equation",ngSig.result,
    "nextColumns q L i+10*(carry q (i+1)+backCarry q L i)=2*q i+carry q i+backCarry q L (i+1)");
  for(const row of ["m","k","j","c","b"]){
    const width=row==="m"?"N":"(N+1)",adm="h"+row;
    for(const [suffix,pos,next]of [["Next","(i+1)","(i+2)"],["Third","(i+2)","(i+3)"]]){
      const local="h"+row.toUpperCase()+suffix;
      const expected=boundType(row,width,pos,next),actual=changeAt(proof,local);
      same("indices."+local,actual,expected);
      const start=proof.indexOf("have "+local+" :=");
      ck("indices.call_present."+local,start>=0);
      applications.push({name:"column_constraints",local,
        arguments:application("bounds."+local,proof.slice(start),"column_constraints",boundSig,[row,width,pos,adm,"(by omega)"])});
      specializations.push({local,complete_explicit_type:actual,position:pos,next_carry_position:next});
    }
  }
  has("indices.exact_predecessor",proof,"have hPred : (i+2)-1=i+1 := by omega");
  applications.push({name:"growing_balance",local:"hMGrowThird",
    arguments:application("M.growing_third",proof,"growing_balance",growSig,["m","N","(i+2)","hm","(by omega)","hRoom","hMG"])});
  has("M.same_map_at_third",proof,"rw [hMK (i+2) hRoom,hPred] at hMGrowThird");
  const mEquation="k (i+2)+10*(carry m (i+3)+backCarry m N (i+1))=m (i+2)+m (i+1)+carry m (i+2)+backCarry m N (i+2)";
  same("M.literal_third_equation",changeAt(proof,"hMGrowThird"),mEquation);
  specializations.push({local:"hMGrowThird",complete_explicit_type:mEquation,position:"i+2",predecessor:"i+1",next_carry:"i+3"});
  for(const [row,target,map,clock]of [["k","j","hKJ","hKNG"],["j","c","hJC","hJNG"],["c","b","hCB","hCNG"],["b","f","hBF","hBNG"]]){
    const local="h"+row.toUpperCase()+"MapThird",start=proof.indexOf("have "+local+" :=");
    applications.push({name:"nongrowing_balance",local,
      arguments:application("NG."+row+".third",proof.slice(start),"nongrowing_balance",ngSig,[row,"(N+1)","(i+2)","h"+row,"(by omega)",clock])});
    has("NG."+row+".same_map",proof,"rw ["+map+" (i+2) (by omega)] at "+local);
    const expected=target+" (i+2)+10*(carry "+row+" (i+3)+backCarry "+row+" (N+1) (i+2))=2*"+row+" (i+2)+carry "+row+" (i+2)+backCarry "+row+" (N+1) (i+3)";
    same("NG."+row+".explicit_third_equation",changeAt(proof,local),expected);
    specializations.push({local,complete_explicit_type:expected,position:"i+2",next_carry:"i+3"});
  }
  eq("indices.complete_specialization_count",specializations.length,15);
  has("proof.common_B_low",proof,"have hBThirdLow : carry b (i+2)=1 := by omega");
  has("proof.zero_exclusion_target",proof,"have hFThirdNonzero : f (i+2)=1 ∨ f (i+2)=9 := by omega");
  has("proof.branch_split",proof,"rcases hBranches with hThirteen | hFourteen");
  has("proof.A_low_vector",proof,"carry k (i+2)=0 ∧ carry j (i+2)=1 ∧ carry c (i+2)=1");
  has("proof.B_low_vector",proof,"carry k (i+2)=1 ∧ carry j (i+2)=0 ∧ carry c (i+2)=1");
  has("proof.A_unique_third",proof,"have hKThirdNine : k (i+2)=9 := by omega");
  has("proof.B_three_thirds",proof,"have hKThirdCases : k (i+2)=9 ∨ k (i+2)=10 ∨ k (i+2)=11 := by omega");
  has("proof.B_complete_last_split",proof,"rcases hKThirdCases with hNine | hTen | hEleven <;> omega");
  const parentBranches=seq(parentTop[4],"∨",2);
  const profiles=[
    {id:"K13",initialK:13,p:1,previousValues:[8,18,16,14],previousLows:[1,0,1,1],thirdBacks:[1,0,1,0],thirdLows:[0,1,1,1],Mprevious:[1,10]},
    {id:"K14",initialK:14,p:5,previousValues:[13,8,17,14],previousLows:[1,1,0,1],thirdBacks:[1,0,0,0],thirdLows:[1,0,1,1],Mprevious:[5,14]}
  ];
  for(const [index,p]of profiles.entries()){
    const fields=seq(parentBranches[index],"∧",19);
    same("parent.profile."+p.id+".currentK",fields[0],"k i="+p.initialK);
    for(let j=0;j<3;j++)same("parent.profile."+p.id+".previous_value."+j,fields[4+j],["k","j","c"][j]+" (i+1)="+p.previousValues[j]);
    same("parent.profile."+p.id+".Mprevious",fields[7],"m (i+1)="+p.Mprevious[0]+" ∨ m (i+1)="+p.Mprevious[1]);
    for(let j=0;j<4;j++)same("parent.profile."+p.id+".previous_low."+j,fields[8+j],"carry "+["k","j","c","b"][j]+" (i+1)="+p.previousLows[j]);
    for(let j=0;j<3;j++)same("parent.profile."+p.id+".third_back."+j,fields[16+j],"backCarry "+["k","j","c"][j]+" (N+1) (i+2)="+p.thirdBacks[j]);
    for(let j=0;j<4;j++){
      const computed=Math.floor((p.previousValues[j]+p.previousLows[j])/10);
      eq("parent.profile."+p.id+".derived_third_low."+j,computed,p.thirdLows[j]);
    }
    arithmetic.push({kind:"retained_parent_contract_projection",profile:p,qualification:"Only the literal parent result is read. Its complete621/18 source proof is reused without execution."});
  }
  const positions={previous:[0,1,0],i:[1,1,0],next:[2,1,0],third:[3,1,0],after:[4,1,0],N:[4,1,1],NplusOne:[5,1,1]};
  for(const width of ["N","NplusOne"]){
    for(const position of ["next","third"]){
      const diff=positions[width].map((v,j)=>v-positions[position][j]);
      ck("room."+width+"."+position,diff[0]>0&&diff.slice(1).every(x=>x>=0));
      roomCertificates.push({width,position,difference:diff,strict:true});
    }
    const diff=positions[width].map((v,j)=>v-positions.after[j]);
    ck("room."+width+".after_carry",diff.every(x=>x>=0));
    roomCertificates.push({width,position:"after",difference:diff,strict:false});
  }
  ck("room.parent_weaker_room",positions.N[0]-positions.next[0]>=1);
  eq("room.previous_identity",positions.third.map((v,i)=>v-(i===0?1:0)),positions.next);
  arithmetic.push({kind:"uniform_room_parameterization",parameters:"i=1+s,N=i+3+r with nonnegative s,r",coefficient_order:["constant","s","r"],positions,certificates:roomCertificates});

  const inverseCache=new Map(),inverseProofs=[];
  function inverseColumn(output,low,back){
    const key=[output,low,back].join("/");
    if(inverseCache.has(key))return inverseCache.get(key);
    const proof={output,actual_lower:low,actual_reflected:back,
      equation:"output+10*(nextLow+back)=2*coefficient+low+afterBack",
      completeness:"The two actual remaining carries nextLow and afterBack each lie in {0,1}. All four possibilities are checked algebraically.",cases:[],solutions:[]};
    for(const nextLow of [0,1])for(const afterBack of [0,1]){
      const numerator=output+10*(nextLow+back)-low-afterBack;
      const coefficient=numerator/2;
      const failures=[];
      if(numerator%2!==0)failures.push("nonintegral coefficient");
      if(coefficient<0||coefficient>18)failures.push("outside admissible coefficient0..18");
      if(Number.isInteger(coefficient)&&coefficient>=0){
        if(Math.floor((coefficient+low)/10)!==nextLow)failures.push("actual lower recurrence");
        if(Math.floor((coefficient+afterBack)/10)!==back)failures.push("actual reflected recurrence");
      }
      const record={nextLow,afterBack,numerator,coefficient,failures,valid:failures.length===0};
      if(record.valid){
        eq("inverse."+key+"."+nextLow+afterBack+".balance",output+10*(nextLow+back),2*coefficient+low+afterBack);
        ck("inverse."+key+"."+nextLow+afterBack+".output_digit",coefficient+low-10*nextLow>=0&&coefficient+low-10*nextLow<=9);
        ck("inverse."+key+"."+nextLow+afterBack+".reflected_digit",coefficient+afterBack-10*back>=0&&coefficient+afterBack-10*back<=9);
        proof.solutions.push({coefficient,nextLow,afterBack});
      }else ck("inverse."+key+"."+nextLow+afterBack+".rejected",failures.length>0);
      proof.cases.push(record);
    }
    eq("inverse."+key+".complete_four_cases",proof.cases.map(x=>[x.nextLow,x.afterBack]),[[0,0],[0,1],[1,0],[1,1]]);
    inverseProofs.push(proof);inverseCache.set(key,proof.solutions);
    return proof.solutions;
  }
  const zeroInverse=inverseColumn(0,1,0);eq("common.Fthird_zero_impossible",zeroInverse,[]);
  const B1=inverseColumn(1,1,0),B9=inverseColumn(9,1,0);
  eq("common.Fthird_one_B",B1,[{coefficient:0,nextLow:0,afterBack:0}]);
  eq("common.Fthird_nine_B",B9,[{coefficient:4,nextLow:0,afterBack:0},{coefficient:9,nextLow:1,afterBack:0}]);
  const MFrames=[];
  for(const p of profiles){
    const frame={profile:p.id,p:p.p,previous_M:p.Mprevious,previous_cases:[]};
    for(const t of [0,1]){
      const previous=p.p+9*t;
      eq("M."+p.id+".previous_encoding."+t,previous,p.Mprevious[t]);
      const lowerQuotients=[Math.floor(previous/10),Math.floor((previous+1)/10)];
      eq("M."+p.id+".actual_current_lower."+t,lowerQuotients,[t,t]);
      eq("M."+p.id+".actual_previous_back."+t,lowerQuotients,[t,t]);
      frame.previous_cases.push({t,previous_M:previous,actual_current_lower:t,actual_previous_reflected:t,
        quotient_inputs:[previous,previous+1],
        lower_equation:"currentLow=floor((previousM+previousLow)/10)",
        reflected_equation:"previousBack=floor((previousM+currentBack)/10)"});
    }
    frame.cancelled_growing_equation="Mthird=Kthird-p+10*afterLowM-currentBackM";
    frame.actual_output_equation="outputMthird=Kthird-p-currentBackM+t";
    frame.necessary_K_upper=p.p+10;
    eq("M."+p.id+".cancellation_of_previous_bit",9+1-10,0);
    MFrames.push(frame);
  }
  function MConsequence(p,K){
    const G=K-p.p,minOutput=G-1,maxOutput=G+1;
    if(minOutput>9){
      ck("M.output_upper_excludes."+p.id+"."+K,minOutput>9);
      return{excluded:true,K,minimum_actual_output:minOutput,maximum_actual_output:maxOutput,
        reason:"For every currentBackM,t in{0,1}, actual outputMthird>=K-p-1>9."};
    }
    const cases=[],solutions=[];
    for(const afterLow of [0,1])for(const currentBack of [0,1]){
      const m=G+10*afterLow-currentBack,failures=[];
      if(m<0||m>18)failures.push("M coefficient outside0..18");
      const reflectedRange=[Math.floor(m/10),Math.floor((m+1)/10)];
      if(currentBack<reflectedRange[0]||currentBack>reflectedRange[1])failures.push("actual reflected quotient impossible for either afterBackM bit");
      const lowerRange=[Math.floor(m/10),Math.floor((m+1)/10)];
      if(afterLow<lowerRange[0]||afterLow>lowerRange[1])failures.push("actual lower quotient impossible for either t bit");
      const result={afterLow,currentBack,m,reflectedRange,lowerRange,failures};
      if(failures.length===0){
        eq("M."+p.id+"."+K+"."+afterLow+currentBack+".all_reflected_bits",reflectedRange,[currentBack,currentBack]);
        eq("M."+p.id+"."+K+"."+afterLow+currentBack+".both_previous_bits",lowerRange,[afterLow,afterLow]);
        const outRange=[m-10*afterLow,m+1-10*afterLow];
        ck("M."+p.id+"."+K+"."+afterLow+currentBack+".digit_bounds",outRange[0]>=0&&outRange[1]<=9);
        solutions.push(m);
      }else ck("M."+p.id+"."+K+"."+afterLow+currentBack+".excluded",failures.length>0);
      cases.push(result);
    }
    eq("M."+p.id+"."+K+".matched_two_values",solutions,[G,G+9]);
    return{excluded:false,K,p:p.p,cases,values:solutions,
      qualification:"Both previous-M branches and both unassigned afterBackM bits are retained whenever their actual recurrences permit them."};
  }
  const trees=[],candidates=[],survivors=[];
  for(const p of profiles)for(const fThird of [0,1,9]){
    const tree={profile:p.id,fThird,steps:[],leaves:[]};
    function walk(depth,output,chosen){
      if(depth===4){
        const ordered=chosen.slice().reverse(),values=ordered.map(x=>x.coefficient),afterBacks=ordered.map(x=>x.afterBack),afterLows=ordered.map(x=>x.nextLow);
        const m=MConsequence(p,values[0]),leaf={profile:p.id,initialK:p.initialK,fThird,values,thirdLows:p.thirdLows,afterBacks,afterLows,M:m};
        candidates.push(leaf);tree.leaves.push(leaf);
        if(!m.excluded)survivors.push({initialK:p.initialK,fThird,values,M:m.values,thirdLows:p.thirdLows,afterBacks});
        return;
      }
      const index=3-depth,solutions=inverseColumn(output,p.thirdLows[index],p.thirdBacks[index]);
      tree.steps.push({row:["k","j","c","b"][index],output,lower:p.thirdLows[index],reflected:p.thirdBacks[index],solutions});
      for(const s of solutions)walk(depth+1,s.coefficient,chosen.concat(s));
    }
    walk(0,fThird,[]);trees.push(tree);
  }
  eq("inversion.complete_root_cases",trees.map(x=>[x.profile,x.fThird]),[["K13",0],["K13",1],["K13",9],["K14",0],["K14",1],["K14",9]]);
  const expectedSurvivors=[
    {initialK:13,fThird:1,values:[9,9,9,0],M:[8,17],thirdLows:[0,1,1,1],afterBacks:[1,0,1,0]},
    {initialK:14,fThird:9,values:[9,0,1,4],M:[4,13],thirdLows:[1,0,1,1],afterBacks:[1,1,1,0]},
    {initialK:14,fThird:9,values:[10,2,4,9],M:[5,14],thirdLows:[1,0,1,1],afterBacks:[1,0,0,0]},
    {initialK:14,fThird:9,values:[11,4,9,9],M:[6,15],thirdLows:[1,0,1,1],afterBacks:[1,1,0,0]}
  ];
  eq("inversion.all_public_survivors",survivors,expectedSurvivors);
  eq("inversion.branch_A_unique",survivors.filter(x=>x.initialK===13).length,1);
  eq("inversion.branch_B_three",survivors.filter(x=>x.initialK===14).length,3);
  eq("inversion.all_NG_candidates",candidates.length,8);
  eq("inversion.M_output_rejections",candidates.filter(x=>x.M.excluded).map(x=>[x.initialK,x.fThird,x.values[0],x.M.minimum_actual_output]),[[13,1,12,10],[13,1,14,12],[13,9,12,10],[13,9,13,11]]);
  arithmetic.push({kind:"complete_symbolic_inverse_of_single_columns",inverseProofs,trees,candidates,survivors,
    completeness:"Each node solves one exact NG affine equation using its four possible remaining binary carries, then verifies the actual lower and reflected quotient equations. The only cross-row extension is the four stated SAME maps. M is constrained by the exact growing equation and actual digit bounds.",
    not_performed:"No author local32 enumeration, word/width search, prior621 review or native evaluation."});
  arithmetic.push({kind:"correct_actual_M_reflected_indices",MFrames,
    previous_index:"i+1",current_index:"i+2",after_index:"i+3",
    preserved_relation:"m(i+1)+backCarryM(i+2) determines backCarryM(i+1); m(i+2)+backCarryM(i+3) determines backCarryM(i+2)."});

  eq("data_history.status",dataHistory.status,"LOCAL_DATA_CORRECTION_ONLY_NOT_LEAN");
  eq("data_history.withdrawn",dataHistory.original.status,"WITHDRAWN_LOCAL_DATA_REFLECTED_INDEX_ERROR");
  ck("data_history.no_producer_in_inputs",!Object.values(PINNED_INPUTS).some(x=>[dataHistory.original.code.git_blob,dataHistory.current.code.git_blob].includes(x.git_blob)));
  eq("combined.status",combined.status,"SOURCE_ONLY_UNCOMPILED");
  for(const [path,key]of [["MatchedThird/Source.lean.txt","source"],["MatchedThird/ImportedAudit.lean.txt","audit"],["MatchedThird/ENDPOINTS.json","metadata"],["MatchedThird/BUILD_INPUTS.json","authorInput"]]){
    const entry=combined.files.find(x=>x.path===path);ck("combined.present."+key,!!entry);
    eq("combined.pin."+key,{bytes:entry.bytes,sha256:entry.sha256,git_blob:entry.git_blob},PINNED_INPUTS[key]);
  }
  eq("combined.historical_pending_label",combined.independent.new_consumers_and_third,"PENDING_387");
  const negativeEvidence=[
    ["stronger_interior_required",norm(bs[14].type)==="i+2<N"],
    ["third_lower_port_at_i2",expectedA.slice(7,11).every(x=>x.includes("(i+2)"))],
    ["third_reflected_port_at_i3",expectedA.slice(11).every(x=>x.includes("(i+3)"))],
    ["no_extra_actual_clock_or_time",!/\b(?:orbit|Canonical|Palindrome|selected)\b/.test(signature.header)],
    ["both_M_values_retained",expectedSurvivors.every(x=>x.M.length===2&&x.M[1]-x.M[0]===9)]
  ];
  for(const [id,ok]of negativeEvidence)ck("boundaries."+id,ok);
  function fact(id,text){findings.push({id,text});}
  fact("scope","One new full31 Foundation-only endpoint is reviewed; the complete full30 declaration and imported audit remain literal. The621/18 parent review is reused without execution.");
  fact("interface","The first30 binders are unchanged except the explicitly strengthened room i+2<N; the sole added binder is the third F coefficient0/1/9 disjunction. No actual196, canonical history or hidden cut premise appears.");
  fact("same_rows","The existing M-growing and four nongrowing maps act on the same supplied functions and widths at all three indices. The full30 call supplies the exact previous two-column profiles.");
  fact("normalization","All ten next/third column-constraint types and five third map equations explicitly normalize every carry atom to i+2 or i+3, with the growing predecessor index exactly i+1.");
  fact("name_repair","The exact8-byte preventive rename preserves b(i+1)=14 as hBNextFourteen before a separate hBNext bound declaration. The old source, unchanged public type and full audit are bound; no native failure is claimed.");
  fact("third_ports","The two parent profiles force lower-third ports0111 or1011 by the actual carry recurrence. Their reflected-third ports are1010 or1000, including the common actual B reflected bit0.");
  fact("zero_exclusion","With B-third lower1 and reflected0, the exact B-to-F equation has no solution at Fthird0. Fthird1 forces Bthird0; Fthird9 permits only Bthird4 or9, always with the following reflected B bit0.");
  fact("inverse_completeness","The independent argument solves each single-column affine inverse using the complete four actual remaining carry-bit cases. It checks both quotient recurrences, integrality and admissible coefficient bounds; it is not the author local32 producer.");
  fact("M_index_alignment","For Mprevious=p orp+9 with p1 or5, both current lowerM and previous reflectedM equal the same bit t. The reflected recurrence uses the correct previous/current/after indices.");
  fact("M_cancellation","The exact growing equation reduces to Mthird=Kthird-p+10*afterLowM-currentBackM and outputMthird=Kthird-p-currentBackM+t. This exposes the uniform digit upper bound without assuming a repeated old profile.");
  fact("thirteen_branch","In the K_i13 parent, four nongrowing candidate chains violate outputMthird<=9. The remaining chain has Fthird1 and K/J/C/Bthird9/9/9/0, with Mthird8/17 and the exact reflected-after tuple1010.");
  fact("fourteen_branch","In the K_i14 parent, Fthird1 is already impossible in the C-to-B equation. Fthird9 leaves exactly three correlated K/J/C/B profiles9/0/1/4,10/2/4/9 and11/4/9/9, with Mthird4/13,5/14 and6/15.");
  fact("all_correlations","Every returned lower and reflected port is checked against the independently derived chain. The two M alternatives in every branch remain; no unreturned free bit is assigned.");
  fact("uniform_room","The affine parameterization i=1+s,N=i+3+r proves all coefficient and carry bounds for arbitrary nonnegative s,r. The proof makes no selected-width or center assumption.");
  fact("full_audit","Both complete examples reproduce every public binder and result and explicitly apply all30 or31 header arguments, followed by the exact axiom-print suffix.");
  fact("history","The withdrawn local enumerator and its wrong reflected-index result remain identified in the correction record. Neither old nor corrected producer is included or executed as proof evidence.");
  fact("publication","Current source/audit/metadata/input pins match the frozen combined author reproduction. Its historical PENDING_387 label is preserved and this later independent receipt is separate.");
  fact("limits","This is independent source/API/math review only. No Lean elaboration, kernel acceptance, actual orbit realization, host/native/provider job or reference mutation is asserted.");
  return {schema:"p196-independent-high17-matched-third-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",
    check_count:checks.length,finding_count:findings.length,counts:{checks:checks.length,findings:findings.length},
    inputs:PINNED_INPUTS,current:{source:PINNED_INPUTS.source,audit:PINNED_INPUTS.audit},
    full_endpoint_table:auditRecords,complete_new_proof:proof,complete_added_source:addition,
    parent_inverse:{source:PINNED_INPUTS.parentSource,audit:PINNED_INPUTS.parentAudit,whole_source_inverse:true,whole_audit_prefix:true},
    source_rename_history:repair,local_DATA_history:dataHistory,complete_applications:applications,
    explicit_index_specializations:specializations,independent_arithmetic:arithmetic,
    derived_correlated_rows:survivors,checks,findings,performed:I.scope,
    qualification:"SOURCE_ONLY_UNCOMPILED. Full31 delta is independent; unchanged full30 proof, author producers and native execution are not replayed."};
}
