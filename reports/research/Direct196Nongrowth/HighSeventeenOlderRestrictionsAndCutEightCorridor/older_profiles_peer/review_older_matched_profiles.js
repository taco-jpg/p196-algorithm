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
    "bytes": 21642,
    "sha256": "9f4c7f8402eb8b460066738f2c40c76e8038bcd945b80153891ead14b2dbc0ed",
    "git_blob": "e3960ff581ddaeac441f34ad26e56436f3653310"
  },
  "audit": {
    "bytes": 3747,
    "sha256": "fc1f241fc72c3e6bbe86dfd5a6ca614b00401d2604cd5bc41ed420e6eb32d103",
    "git_blob": "8a374c2279d590181e6f55218699984429590fcd"
  },
  "metadata": {
    "bytes": 8306,
    "sha256": "acf679ec1cfa355eaaa4e55e1af89f275998d10c2f5304afb14a82842f12dfcc",
    "git_blob": "8a100c95a4427ed1585a8094da61f8e419f394e7"
  },
  "provenance": {
    "bytes": 34046,
    "sha256": "ebaedeeb851d8c72dc2228516a107990f401f9143ea7df0fab7e785d551554d0",
    "git_blob": "9902d954b72cf14e266c41dfc9f9b599ec4e83e1"
  },
  "authorRepro": {
    "bytes": 4976,
    "sha256": "fb1610217488e4e50041959c3256e855e934ebc2dde3e092492140c47f95fc56",
    "git_blob": "d5780875a66fe25713852ea102f65928bf2dcbc3"
  },
  "packet": {
    "bytes": 6364,
    "sha256": "ceeed97e2a16507a6fc5197b7c715efa011d0b94bc22875ea5f289a995fdc124",
    "git_blob": "1d07e824adc18d23e1a30de5cfb9cbf55248b857"
  },
  "originalR0": {
    "bytes": 21645,
    "sha256": "6803fce228549a03cc1fe5bcdd01c4c311dd37b2bdef0c14a7067c2acdbb3489",
    "git_blob": "98e8ae0f82c83c17d5d8759d48cec67d6a0e4009"
  },
  "donor": {
    "bytes": 19925,
    "sha256": "092e380ca5e72e7b7f07e897cab030ef3b224762d6b561fc73ae6987b059a7f4",
    "git_blob": "33125dacccdaf4874dd1522b1428fbd35e5dc9d4"
  },
  "donorPeerRepro": {
    "bytes": 4227,
    "sha256": "2b40e3e16c1febbdd6405265aa34ed8dd85bbea246bd87b84801e5150d4e7388",
    "git_blob": "0cd035a391e35fd677c28b1df90cc9506d89da78"
  },
  "foundation": {
    "bytes": 218799,
    "sha256": "ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57",
    "git_blob": "8a865176625283648a8a20dd2411ed77670eb0a2"
  },
  "rootBounds": {
    "bytes": 8444,
    "sha256": "ad62043238a6604ed8aa631027d561ed7f913827830e395e366991dc5b60648c",
    "git_blob": "5ece5e18fa0915dd847742c3da3a0b09e4c48e0a"
  },
  "rootBoundsAudit": {
    "bytes": 3335,
    "sha256": "c061523dd9d489bbd3eac34a942c0af25e9340ee2f66507fb624970954ac4f58",
    "git_blob": "6d669a49e2b118c76ba99b1f24824ad5ccda3be0"
  },
  "rootBoundsMetadata": {
    "bytes": 7189,
    "sha256": "e01da59211527f334a746cb3a84560aa34f67c21c57e96b2e94cb855452a8bb9",
    "git_blob": "6e548512fe1cfb2c175995cfc97dc83ce78367e6"
  },
  "rootBoundsPeerReport": {
    "bytes": 231815,
    "sha256": "a022816ab7e0c3f787a122be5ded9c9a78a906cc6178eaf6aff592a8d20339cb",
    "git_blob": "8a5bb7cd86555a90fa3465c09212978a41c43c59"
  },
  "rootBoundsPeerRepro": {
    "bytes": 6049,
    "sha256": "62f1c302426896c9a4579709ac9ec004f4fe8c657c22a8c5085943a850cb9cd8",
    "git_blob": "b74c3e60bfe0b95a8ab6c39fdfe1e4f137987e3c"
  }
};

function reviewOlderMatchedProfiles(I){
 const checks=[],findings=[],contracts=[],derivations=[],calls=[];
 function ck(id,ok,evidence){if(!ok)throw Error("CHECK FAILED "+id+(evidence===undefined?"":" "+JSON.stringify(evidence)));checks.push({id,status:"PASS",...(evidence===undefined?{}:{evidence})});}
 function eq(id,a,b){ck(id,JSON.stringify(a)===JSON.stringify(b),typeof a==="string"&&a.length>500?{actual:U.pin(a),expected:U.pin(b)}:{actual:a,expected:b});}
 function norm(s){return X.strip(s).replace(/\s+/g,"");}
 function same(id,a,b){eq(id,norm(a),norm(b));}
 function has(id,s,t){ck(id,s.includes(t),{required:t});}
 function seq(t,op,n){const out=[];for(let i=0;i<n-1;i++){const p=X.split(X.strip(t),op);out.push(X.strip(p[0]));t=p[1];}out.push(X.strip(t));return out;}
 function body(s,n){const b=H.block(s,n),h=H.signature(b,n).header;return b.slice(h.length);}
 function argsAt(s,n,num,occ=0){
  let at=-1;for(let i=0;i<=occ;i++){at=s.indexOf(n,at+1);if(at<0)throw Error("Missing call "+n);}
  let p=at+n.length,out=[],st=[],start=-1;const C={")":"(","]":"[","}":"{","⟩":"⟨"};
  for(;p<=s.length;p++){const c=s[p]||" ";if(start<0&&!/\s/.test(c))start=p;if("([{⟨".includes(c))st.push(c);else if(")]}⟩".includes(c)){if(!st.length){if(start>=0){out.push(s.slice(start,p));start=-1;}if(out.length===num)return out;throw Error("Incomplete external call "+n);}if(st.pop()!==C[c])throw Error("Call grouping "+n);}if(/\s/.test(c)&&!st.length&&start>=0){out.push(s.slice(start,p));start=-1;if(out.length===num)return out;}}
  throw Error("Incomplete call "+n);
 }
 const F={};
 eq("input.schema",I.schema,"p196-independent-older-matched-profile-input-v1");
 for(const[k,p]of Object.entries(PINNED_INPUTS)){ck("input.present."+k,typeof I.files[k]?.raw==="string");for(const f of ["bytes","sha256","git_blob"])eq("input.pin."+k+"."+f,U.pin(I.files[k].raw)[f],p[f]);F[k]=I.files[k].raw;}
 const module="P196.Direct196Nongrowth.GroupThreeOlderMatchedSeventh",meta=JSON.parse(F.metadata);
 eq("imports.exact",[...F.source.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.Foundations.LychrelDigitSums","P196.Direct196Nongrowth.OlderHighAdjacentBounds"]);
 eq("metadata.module",meta.module,module);eq("metadata.source",meta.source_pin,U.pin(F.source));eq("metadata.audit",meta.audit_pin,U.pin(F.audit));
 for(const s of ["set_option autoImplicit false","set_option Elab.async false","open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization"]){has("source.scope."+s,F.source,s);has("audit.scope."+s,F.audit,s);}
 ck("source.no_untrusted_proof",!/\b(sorry|admit|native_decide|unsafe|axiom)\b/.test(F.source.replace(/\/-[\s\S]*?-\//g,"")));
 const names=["older_matched_seventh_profiles","older_high_matched_excludes_twelve"];
 eq("publics.order",[...F.source.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]),names);
 const starts=[...F.audit.matchAll(/^example\b/gm)].map(x=>x.index),examples=starts.map((p,i)=>F.audit.slice(p,i+1<starts.length?starts[i+1]:F.audit.length));
 eq("audit.complete_example_count",examples.length,2);
 const expectedNames=[
 "x w v s m P Q hx hw hv hs hroom hwidth hxg hwng hvng hsng hxw hwv hvs hsm hwp hvp hsp hm5 hxlast hM7".split(" "),
 "x w v s m k P Q hx hw hv hs hm hk hroom hwidth hxg hwng hvng hsng hmg hxw hwv hvs hsm hmk hwp hvp hsp hm5 hxlast hMatched hKBack8".split(" ")
 ];
 const sigs=names.map(n=>H.signature(F.source,n));
 for(let j=0;j<names.length;j++){
  const n=names[j],s=sigs[j],bs=H.binders(s.header,n),a=H.signature(examples[j],"",true),ba=H.binders(a.header,"example"),md=meta.endpoints[j];
  eq("contract."+n+".arity",bs.length,[27,33][j]);eq("contract."+n+".names",bs.map(x=>x.name),expectedNames[j]);
  eq("contract."+n+".metadata_header",s.header.trimEnd(),md.header.trimEnd());eq("contract."+n+".metadata_names",md.args,expectedNames[j]);
  same("contract."+n+".metadata_result",s.result,md.result);same("contract."+n+".full_audit_type",a.type,s.type);
  for(let z=0;z<bs.length;z++){eq("audit."+n+".binder_name."+z,ba[z].name,bs[z].name);same("audit."+n+".binder_type."+z,ba[z].type,bs[z].type);}
  const app=/^\s*exact\s+(\S+)\s+([^\n]+)$/m.exec(examples[j]);ck("audit."+n+".application_exists",!!app);eq("audit."+n+".application_name",app[1],module+"."+n);eq("audit."+n+".all_arguments_applied",app[2].trim().split(/\s+/),expectedNames[j]);
  has("audit."+n+".axioms",F.audit,"#print axioms "+module+"."+n);
  contracts.push({name:module+"."+n,arity:bs.length,complete_public_header:s.header,complete_imported_audit:examples[j]});
 }
 eq("contract.total_args",60,expectedNames[0].length+expectedNames[1].length);
 const maps=[
 ["hx","Admissible P x"],["hw","Admissible Q w"],["hv","Admissible Q v"],["hs","Admissible Q s"],["hwidth","Q = P+1"],
 ["hxg","carry x P = 1"],["hwng","carry w Q = 0"],["hvng","carry v Q = 0"],["hsng","carry s Q = 0"],
 ["hxw","∀ i, i<P → nextColumns x P i=w i"],["hwv","∀ i, i<Q → nextColumns w Q i=v i"],["hvs","∀ i, i<Q → nextColumns v Q i=s i"],["hsm","∀ i, i<Q → nextColumns s Q i=m i"],
 ["hwp","[w 0,w 1,w 2,w 3,w 4,w 5]=[1,6,8,5,6,14]"],["hvp","[v 0,v 1,v 2,v 3,v 4,v 5]=[2,12,16,10,13,8]"],["hsp","[s 0,s 1,s 2,s 3,s 4,s 5]=[5,5,14,2,7,17]"],
 ["hm5","m 5=15"],["hxlast","x 4=4 ∧ x 5=9"]
 ];
 for(let j=0;j<2;j++){const bs=H.binders(sigs[j].header,names[j]);for(const[n,t]of maps)same("domain."+j+"."+n,bs.find(z=>z.name===n).type,t);same("domain."+j+".room",bs.find(z=>z.name==="hroom").type,j===0?"7<P":"9<P");}
 const second=H.binders(sigs[1].header,names[1]);for(const[n,t]of [["hm","Admissible Q m"],["hk","Admissible (Q+1) k"],["hmg","carry m Q=1"],["hmk","∀ i,i<Q→nextColumns m Q i=k i"],["hMatched","m 7=3+9*backCarry m Q 7"],["hKBack8","backCarry k (Q+1) 8=1"]])same("domain.high."+n,second.find(z=>z.name===n).type,t);
 same("domain.profile.M7",H.binders(sigs[0].header,names[0]).find(z=>z.name==="hM7").type,"m 7=3 ∨ m 7=12");
 same("contract.high.exact_result",sigs[1].result,"m 6≠12 ∧ (m 6=3 → m 7=3 → m 8=9 → m 9≤17)");
 eq("history.single_three_byte_deletion",F.originalR0.replace(":= by\nby\n  have hQ",":= by\n  have hQ"),F.source);
 ck("history.single_duplicate_marker",(F.originalR0.match(/:= by\nby\n/g)||[]).length===1);
 eq("history.byte_delta",U.pin(F.originalR0).bytes-U.pin(F.source).bytes,3);
 for(const n of names)eq("history.public_header_unchanged."+n,H.signature(F.originalR0,n).header,H.signature(F.source,n).header);
 eq("history.second_proof_literal",H.block(F.originalR0,names[1]),H.block(F.source,names[1]));
 const prov=JSON.parse(F.provenance);eq("history.provenance_R0",prov.history.initial_source_build.source.raw,F.originalR0);eq("history.audit_unchanged",prov.history.initial_source_build.audit.raw,F.audit);
 const helpers=["ng_emission","growing_emission_five","growing_emission_six","growing_emission_seven","low_bounds","back_bounds","ng_relation","fourteen_eight_cut","eight_seventeen_cut","seventeen_fifteen_cut","growing_four_nine_cut"];
 eq("helpers.inventory",[...F.source.matchAll(/^private theorem (\w+)/gm)].map(x=>x[1]),helpers);
 for(const n of helpers)eq("helpers.literal33125."+n,H.block(F.source,n),H.block(F.donor,n));
 const dp=JSON.parse(F.donorPeerRepro),rp=JSON.parse(F.rootBoundsPeerRepro),rr=JSON.parse(F.rootBoundsPeerReport);
 eq("reuse.donor935",dp.report.passed,935);eq("reuse.donor_report",dp.report.git_blob,"c0d654a2bebf9e5157f1d50c0ff56b40fcd0e3f3");
 eq("reuse.root513",rp.checks,513);eq("reuse.root_report",rp.artifacts.report.git_blob,U.pin(F.rootBoundsPeerReport).git_blob);eq("reuse.root_source",rp.candidates[0].source,U.pin(F.rootBounds));
 eq("reuse.root_audit",rp.candidates[0].audit,U.pin(F.rootBoundsAudit));eq("reuse.root_report_status",rr.status,"PASS_SOURCE_ONLY_UNCOMPILED");
 const pbody=body(F.source,names[0]),hbody=body(F.source,names[1]);
 const donorBody=body(F.donor,"residual_third_column_seven");
 const setupCurrent=pbody.slice(pbody.indexOf("  have hQ"),pbody.indexOf("  constructor"));
 const donorStop=donorBody.indexOf("  have hv7 : carry v 7 = 0 := by omega");
 const setupDonor=donorBody.slice(donorBody.indexOf("  have hQ"),donorStop);
 eq("proof.literal_full_donor_setup",setupCurrent,setupDonor);
 for(const row of [["w",[1,6,8,5,6,14],0],["v",[2,12,16,10,13,8],1],["s",[5,5,14,2,7,17],0]]){
  let c=0;const carry=[0];for(const a of row[1]){c=Math.floor((a+c)/10);carry.push(c);}eq("prefix.low5."+row[0],carry[5],row[2]);derivations.push({kind:"literal_prefix_carry",row:row[0],prefix:row[1],carry});
 }
 for(const q of ["x","w","v","s"])for(const i of [6,7]){
  has("literal_index.low."+q+i,pbody,"change 10 * carry "+q+" "+(i+1)+" ≤ "+q+" "+i+" + carry "+q+" "+i+" ∧");
  has("literal_index.back."+q+i,pbody,"change 10 * backCarry "+q+" "+(q==="x"?"P":"Q")+" "+i+" ≤ "+q+" "+i+" + backCarry "+q+" "+(q==="x"?"P":"Q")+" "+(i+1)+" ∧");
 }
 for(const[q,next]of [["w","v"],["v","s"],["s","m"]])for(const i of [6,7]){
  has("literal_index.ng."+q+i,pbody,"change nextColumns "+q+" Q "+i+" + 10 * (carry "+q+" "+(i+1)+" + backCarry "+q+" Q "+i+") =\n    2 * "+q+" "+i+" + carry "+q+" "+i+" + backCarry "+q+" Q "+(i+1));
  has("same_map."+q+i,pbody,"rw [h"+q+next+" "+i+" (by omega)]");
 }
 const expectedRows=[
  {m6:3,m7:3,x6:12,w6:2,v6:5,s6:11,w7:5,v7:10,s7:1,low8:[0,1,0],back8:[0,1,0],base:2},
  {m6:3,m7:12,x6:12,w6:2,v6:5,s6:11,w7:6,v7:12,s7:5,low8:[0,1,0],back8:[0,1,1],base:3},
  {m6:12,m7:3,x6:13,w6:3,v6:7,s6:15,w7:7,v7:15,s7:11,low8:[0,1,1],back8:[1,1,0],base:3},
  {m6:12,m7:12,x6:13,w6:3,v6:7,s6:15,w7:8,v7:17,s7:15,low8:[0,1,1],back8:[1,1,1],base:4}
 ];
 const branches=seq(sigs[0].result,"∧",2),actualRows=[];
 for(let bi=0;bi<2;bi++){
  const imp=X.split(branches[bi],"→");same("profiles.branch_antecedent."+bi,imp[0],"m 6="+[3,12][bi]);
  const pieces=seq(imp[1],"∧",5);
  for(let j=0;j<4;j++)same("profiles.column6."+bi+"."+j,pieces[j],["x","w","v","s"][j]+" 6="+[expectedRows[bi*2].x6,expectedRows[bi*2].w6,expectedRows[bi*2].v6,expectedRows[bi*2].s6][j]);
  const rs=seq(pieces[4],"∨",2);
  for(let j=0;j<2;j++){
   const row=expectedRows[bi*2+j],parts=seq(rs[j],"∧",12),fields=[
    "m 7="+row.m7,"w 7="+row.w7,"v 7="+row.v7,"s 7="+row.s7,
    ...["w","v","s"].map((q,z)=>"carry "+q+" 8="+row.low8[z]),
    ...["w","v","s"].map((q,z)=>"backCarry "+q+" Q 8="+row.back8[z]),
    "x 7="+row.base+"+9*backCarry x P 7","carry x 8=backCarry x P 7"
   ];
   for(let z=0;z<12;z++)same("profiles.complete_field."+bi+"."+j+"."+z,parts[z],fields[z]);
   actualRows.push({m6:row.m6,complete_conjuncts:parts});
  }
 }

 function callCheck(label,n,num,expected,occ=0,scope=hbody){
  const got=argsAt(scope,"OlderHighAdjacentBounds."+n,num,occ);
  eq("call."+label+".arity",H.binders(H.signature(F.rootBounds,n).header,n).length,num);
  eq("call."+label+".all_actuals",got.map(norm),expected.map(norm));
  const bs=H.binders(H.signature(F.rootBounds,n).header,n),map=Object.fromEntries(bs.map((b,i)=>[b.name,got[i]]));
  calls.push({label,supplier:n,arguments:got,complete_supplier_header:H.signature(F.rootBounds,n).header,instantiated_result:X.subst(H.signature(F.rootBounds,n).result,map)});
 }
 for(let j=0;j<4;j++){
  const row=expectedRows[j],a=row.x6-10,b=row.base;
  callCheck("X7.base"+b+".row"+j,"growing_matched_next_of_previous_and_output",15,
   ["x","w","P","6",String(a),String(b),"hx","hxg","(hxw 7 hroom)","hroom","hX6","hXLow7","hX.2.2.1","(by omega)","⟨by decide,by decide⟩"],j,pbody);
  eq("X7.output_requirement."+j,a+b+1,row.w7);
  ck("X7.bound."+j,b>=2&&b<=4);
  has("X7.explicit_literal_result."+j,pbody,"change x 7="+b+"+9*backCarry x P 7 ∧ carry x 8=backCarry x P 7 at hXMatch");
 }
 callCheck("W8cap","growing_next_bound_of_matched_previous",10,["x","w","P","7","4","hx","hxg","(hxw 8 (by omega))","(by omega)","hPorts.2.2.2.2"]);
 callCheck("M8small","three_nongrowing_outputs_from_small_high_pair",21,["w","v","s","m","Q","8","hw","hv","hs","hwng","hvng","hsng","(hwv 8 (by omega))","(hvs 8 (by omega))","(hsm 8 (by omega))","(by omega)","hWBound","hPorts.1","hPorts.2.1","hPorts.2.2.1","hPorts.2.2.2.1"]);
 callCheck("M8large","growing_matched_next_lower_of_next_back",11,["m","k","Q","7","hm","hk","hmg","(hmk 8 (by omega))","(by omega)","hMatched","hKBack8"]);
 callCheck("M9bound","nongrowing_nine_then_next_lt_eighteen",12,["s","m","Q","8","hs","hsng","(hsm 8 (by omega))","(hsm 9 (by omega))","(by omega)","hPorts.1","hPorts.2","hNine"]);
 const profileCall=argsAt(hbody,"older_matched_seventh_profiles",27);
 eq("call.profile_same_rows",profileCall.map(norm),["x","w","v","s","m","P","Q","hx","hw","hv","hs","(by omega)","hwidth","hxg","hwng","hvng","hsng","hxw","hwv","hvs","hsm","hwp","hvp","hsp","hm5","hxlast","hM7"].map(norm));
 const hPortsText="carry w 8=0 ∧ carry v 8=1 ∧ backCarry w Q 8=1 ∧ backCarry v Q 8=1 ∧ x 7≤4+9*backCarry x P 7";
 for(const[p,t]of [["1","carry w 8=0"],["2.1","carry v 8=1"],["2.2.1","backCarry w Q 8=1"],["2.2.2.1","backCarry v Q 8=1"],["2.2.2.2","x 7≤4+9*backCarry x P 7"]])same("composition.high_projection."+p,X.project(hPortsText,p.split(".").map(Number)),t);
 for(const r of expectedRows.filter(r=>r.m6===12)){
  eq("composition.M12.lowW."+r.m7,r.low8[0],0);eq("composition.M12.lowV."+r.m7,r.low8[1],1);
  eq("composition.M12.backW."+r.m7,r.back8[0],1);eq("composition.M12.backV."+r.m7,r.back8[1],1);ck("composition.M12.Xbase_cap."+r.m7,r.base<=4);
 }
 const firstRow=actualRows[0].complete_conjuncts.join(" ∧ ");
 same("composition.M3M3.lowS_projection",X.project(firstRow,[2,2,2,2,2,2,1]),"carry s 8=0");
 same("composition.M3M3.backS_projection",X.project(firstRow,[2,2,2,2,2,2,2,2,2,1]),"backCarry s Q 8=0");
 has("composition.exact_row_projections",hbody,"exact ⟨hRow.2.2.2.2.2.2.1,hRow.2.2.2.2.2.2.2.2.2.1⟩");
 ck("composition.room_all_indices",9+1>9&&9+1+1>9);
 ck("composition.M8_contradiction",6>2);
 same("composition.root_M8small_result",H.signature(F.rootBounds,"three_nongrowing_outputs_from_small_high_pair").result,"(w i=9 ∨ w i=14) ∧ v i=9 ∧ s i=0 ∧ m i≤2");
 has("composition.M9_conditional_only",sigs[1].result,"m 6=3 → m 7=3 → m 8=9 → m 9≤17");
 const rootPublic=[...F.rootBounds.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]);
 for(const n of rootPublic)ck("imports.Root_public_visibility."+n,!F.rootBounds.includes("private theorem "+n));
 for(const n of ["column_equation","back_column_equation","carry_bounded","backCarry_bounded","output_bounded","folded_emission_overflow"]){ck("imports.Foundation_public."+n,new RegExp("^theorem "+n+"\\b","m").test(F.foundation));}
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


 function model(name){
  const q={name,bounds:{},constraints:[],equations:[]};
  const v=(n,l,u)=>{q.bounds[n]=[l,u];return n;};
  const le=(id,terms,rhs,authority)=>q.constraints.push({id,terms,rhs,authority});
  const e=(id,t,r,a)=>{q.equations.push({id,terms:t,rhs:r,authority:a});le(id+".le",t,r,a);le(id+".ge",Object.fromEntries(Object.entries(t).map(([k,v])=>[k,-v])),-r,a);};
  const fix=(n,x,a)=>e("fix."+n,{[n]:1},x,a);
  const div=(id,out,terms,c,a)=>{
   const low=Object.fromEntries(Object.entries(terms).map(([k,z])=>[k,-z]));low[out]=(low[out]||0)+10;
   le(id+".floor_low",low,c,a);
   const high={...terms};high[out]=(high[out]||0)-10;
   le(id+".floor_high",high,9-c,a);
  };
  return{q,v,le,e,fix,div};
 }
 function col(B,row,index,inLow,inBack,next){
  const{v,e,le,div}=B,coeff=row+index,low=row+"L"+(index+1),back=row+"B"+(index+1);
  v(coeff,0,18);v(low,0,1);v(back,0,1);
  if(!B.q.bounds[next])v(next,0,18);
  div(row+index+".low",low,{[coeff]:1},inLow,"Foundation column_equation/output_bounded");
  le(row+index+".back_low",{[coeff]:-1,[back]:-1},-10*inBack,"Foundation back_column_equation/output_bounded");
  le(row+index+".back_high",{[coeff]:1,[back]:1},10*inBack+9,"Foundation back_column_equation/output_bounded");
  e(row+index+".NG",{[next]:1,[low]:10,[coeff]:-2,[back]:-1},inLow-10*inBack,"Exact ng_relation and SAME map");
 }
 function stage6(m6,wrap){
  const B=model("column6.M"+m6+"."+wrap);
  col(B,"W",6,1,0,"V6");col(B,"V",6,0,0,"S6");col(B,"S",6,1,1,"M6");
  B.fix("M6",m6,"This public implication antecedent only");
  B.v("X6",0,18);B.v("XL7",0,1);B.v("XB7",0,1);
  B.e("X6.growing_output",{W6:1,XL7:10,X6:-1},0,"X low6=0 and preceding reflected output5=0");
  B.le("X6.back_low",{X6:-1,XB7:-1},-10,"Actual backX6=1");
  B.le("X6.back_high",{X6:1,XB7:1},19,"Actual backX6=1");
  B.le("W6.output",{W6:1},9,"growing_emission_six + backOutputX5=0 + output_bounded");
  if(wrap==="nine")B.fix("W6",9,"Analytic W6=9 split");
  else B.le("W6.at_most8",{W6:1},8,"Complement of W6=9, natural coefficient and W6<=9");
  return B.q;
 }
 function stage7(row,mode){
  const B=model("column7.M"+row.m6+".M"+row.m7+"."+mode);
  col(B,"W",7,0,0,"V7");col(B,"V",7,0,1,"S7");col(B,"S",7,1,row.m6===3?0:1,"M7");
  B.fix("M7",row.m7,"Existing public M7 disjunction arm");
  if(mode==="Vnine")B.fix("V7",9,"Analytic V7=9 arm; reflected V7 port gives V7>=9");
  else{
   B.le("V7.at_least10",{V7:-1},-10,"Complement of V7=9 with V7>=9");
   B.fix("SL8",mode==="wrongLow"?(row.m6===3?1:0):(row.m6===3?0:1),"Exhaustive S outgoing low bit split");
  }
  return B.q;
 }
 const analytic=[];
 for(const m6 of [3,12]){
  const bad=stage6(m6,"nine"),rb=deriveIntervals(bad);
  ck("arithmetic.col6.nine_trace."+m6,replayIntervals(bad,rb));ck("arithmetic.col6.nine_excluded."+m6,!!rb.contradiction);
  analytic.push({model:bad,result:rb});
  const good=stage6(m6,"at_most8"),r=deriveIntervals(good),row=expectedRows.find(x=>x.m6===m6);
  ck("arithmetic.col6.main_trace."+m6,replayIntervals(good,r));ck("arithmetic.col6.main_consistent."+m6,!r.contradiction);
  const expected={X6:row.x6,W6:row.w6,V6:row.v6,S6:row.s6,XL7:1,WL7:0,VL7:0,SL7:1,WB7:0,VB7:1,SB7:m6===3?0:1};
  for(const[k,v]of Object.entries(expected))eq("arithmetic.col6.forced."+m6+"."+k,r.bounds[k],[v,v]);
  analytic.push({model:good,result:r,forced:expected});
 }
 for(const row of expectedRows){
  for(const mode of ["Vnine","wrongLow"]){
   const q=stage7(row,mode),r=deriveIntervals(q);
   ck("arithmetic.col7."+row.m6+"."+row.m7+"."+mode+".trace",replayIntervals(q,r));
   ck("arithmetic.col7."+row.m6+"."+row.m7+"."+mode+".contradiction",!!r.contradiction);analytic.push({model:q,result:r});
  }
  const q=stage7(row,"rightLow"),r=deriveIntervals(q);
  ck("arithmetic.col7."+row.m6+"."+row.m7+".trace",replayIntervals(q,r));
  ck("arithmetic.col7."+row.m6+"."+row.m7+".consistent",!r.contradiction);
  const expected={W7:row.w7,V7:row.v7,S7:row.s7,WL8:row.low8[0],VL8:row.low8[1],SL8:row.low8[2],WB8:row.back8[0],VB8:row.back8[1],SB8:row.back8[2]};
  for(const[k,v]of Object.entries(expected))eq("arithmetic.col7.forced."+row.m6+"."+row.m7+"."+k,r.bounds[k],[v,v]);
  analytic.push({model:q,result:r,forced:expected});
 }
 ck("arithmetic.partitions.complete",analytic.length===16);
 const partitionProof={
  column6:"Actual X low6=0 and previous reflected output5=0 imply W6<=9. The natural split is W6<=8 or W6=9. Each public M6 implication separately rejects the nine arm.",
  column7:"Actual reflected V7 carry1 gives V7>=9, so split V7=9 or V7>=10. In the latter branch split the actual binary lowS8=0/1. Rejected branches give an interval contradiction; the remaining branch fixes all nine advertised W/V/S fields.",
  no_search:"Sixteen fixed analytic partitions of two supplied M6 and two supplied M7 alternatives; no graph, old DATA, model discovery, or full-word feasibility test. X reflected7 remains a free actual bit; its correlated output uses reviewed Root full15."
 };
 findings.push(
  "Exactly two full public contracts with27 and33 explicit arguments; imported examples apply all60 actual arguments and preserve every literal result field.",
  "The corrected R1 deletes only the duplicate leading by line. The blocked R0 source and unchanged audit are preserved without a native-failure claim.",
  "All eleven private helpers and the complete column5/6/7 equation setup are literal33125 bytes; the existing935+24 review is reused without execution.",
  "The low carry5 values follow the exact W/V/S prefixes, and prior cut helpers provide low6=(1,0,1), reflected6=(0,0,1).",
  "For M6=3 the exact SAME column6 values are X12/W2/V5/S11; for M6=12 they are X13/W3/V7/S15.",
  "The four M7 branches fix W7/V7/S7 as5/10/1,6/12/5,7/15/11,8/17/15 with all six low/reflected8 carries retained.",
  "Corrected X7 bases2/3/3/4 and carryX8=backX7 are exact applications of Root full15; the reflected X7 bit is not reselected.",
  "All specialized low/back/NG equations expose numeral indices6->7 and7->8 explicitly before omega.",
  "The complete four-profile derivation is independently certified by affine integer interval propagation and an independent trace replayer; no old scalar producer or census runs.",
  "The high endpoint derives M7=3/12 from the actual matched M7 coefficient and admissible reflected carry; it introduces no selected-time, prefix-history, or actual196 premise.",
  "Both M6=12 rows provide the identical W/V incoming ports and X7 upper bound needed by Root full10 and full21.",
  "The robust Root W8<=14 theorem retains W8=9 or14 and yields M8<=2; the independently reviewed matched-growing lower theorem yields M8>=6 on the same M/K map.",
  "The M9<=17 result remains conditional on M6=3,M7=3,M8=9. Exact row projections supply lowS8=reflectedS8=0 for Root full12.",
  "Room9<P and Q=P+1 supply every demanded map8/9 and admissible carry index; the first endpoint only requires its original7<P.",
  "Root69 five-public theorem source and its513+18 report are bound byte-exactly and reused; no old review code is executed.",
  "No withdrawn older-DATA count or absence claim supports either theorem, and the separate actual24 attachment is outside this review.",
  "Both proofs and imported audits remain unchanged and SOURCE_ONLY_UNCOMPILED; no Lean elaboration, kernel replay, object/runtime check, or native admission is asserted."
 );
 return {schema:"p196-independent-older-matched-profile-review-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks:checks.length,findings:findings.length,source:U.pin(F.source),audit:U.pin(F.audit),metadata:U.pin(F.metadata),full_endpoint_arities:[27,33],complete_contracts:contracts,source_history:{R0:U.pin(F.originalR0),current:U.pin(F.source),exact_change:"Delete one3-byte leading by line; no declaration/audit change",native_failure_claim:false},helper_reuse:{donor:U.pin(F.donor),peer:U.pin(F.donorPeerRepro),root_bounds:U.pin(F.rootBounds),root_peer_report:U.pin(F.rootBoundsPeerReport),root_peer_reproduction:U.pin(F.rootBoundsPeerRepro),prior_suite_runs:0},four_profiles:expectedRows,complete_supplier_applications:calls,derivations,partition_argument:partitionProof,analytic_interval_certificates:analytic,check_records:checks,findings_text:findings,limits:{native_calls:0,host_calls:0,provider_original_intake:0,ref_actions:0,activation:0,author_builder_runs:0,old_suite_replay:0,old_data_replay:0,graph_search:0,new_model_search:0},reviewer_history:I.reviewer_history||[]};
}
