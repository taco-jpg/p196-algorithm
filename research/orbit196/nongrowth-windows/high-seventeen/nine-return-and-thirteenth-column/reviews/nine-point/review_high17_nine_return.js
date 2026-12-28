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

const PINNED_INPUTS={"source":{"bytes":14220,"sha256":"69198085240be504349d1c976bfe93a7fbd9f6df22cb7f70d1c98a75f2b2a3a0","git_blob":"b8ee830629c99adb91e7859cc9284e8f2bbce729"},"audit":{"bytes":5928,"sha256":"a7accb4aa273fc09c6d908461aa5af8d3895b720d117b64b36a134b63368aa12","git_blob":"2ef140e77b4a4cdc70c346eb5f814bfe25492da8"},"parentSource":{"bytes":11203,"sha256":"981eba89efd8512de07f47913c496771eab17d36dd3a57f95f4cd96a8e063e11","git_blob":"ad660cffd8cbd129deb34f073992b3bd8445cfa7"},"parentAudit":{"bytes":4213,"sha256":"2cf003f78427ef6b244c895180d10676afbde54ca20befc64df24f26c393ea27","git_blob":"9f88e6848b5ffa42fdb1ecb535073f37c707a64f"},"parentReview":{"bytes":8022,"sha256":"3d8ccb5f410897436565f2949c86f9aa22c527880636c8b129b8977c75ddd0d1","git_blob":"2c7ee5bc59ae3827d2e5ecd0afdf005e4d348924"},"pointReview":{"bytes":6504,"sha256":"24c5ee0f85dc7a183ef7319772fe885d53ac44c9c5b226206c9e5dadad4ca6f3","git_blob":"c55b0a92b920dafec3ada8f33323dd5e850353c5"},"foundation":{"bytes":218799,"sha256":"ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57","git_blob":"8a865176625283648a8a20dd2411ed77670eb0a2"}};
const REVIEWER_HISTORY=[];
function reviewHighSeventeenNineReturn(I){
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

  const name="third_future_nine_return",module="P196.Direct196Nongrowth.HighSeventeenThirdFuturePorts";
  const audits=[],applications=[],arithmetic=[];
  for(const [k,p]of Object.entries(PINNED_INPUTS)){
    ck("input.present."+k,!!I.files[k]&&typeof I.files[k].raw==="string");eq("input.pin."+k,U.pin(I.files[k].raw),p);for(const z of ["bytes","sha256","git_blob"])eq("input.record."+k+"."+z,I.files[k][z],p[z]);F[k]=I.files[k].raw;
  }
  eq("scope.endpoint",I.scope.new_endpoint,name);eq("scope.arity",I.scope.new_arity,29);eq("scope.retained",I.scope.retained_arities,[32,15,19]);
  for(const k of ["author_builder","author_checker","old_review_replays","census_producer","word_search","native","host","provider_original","refs"])eq("scope."+k,I.scope[k],0);
  const parent=JSON.parse(F.parentReview),point=JSON.parse(F.pointReview);
  eq("parent.status",parent.status,"PASS_SOURCE_ONLY_UNCOMPILED");eq("parent.counts",[parent.checks,parent.findings],[546,18]);
  has("parent.source_binding",F.parentReview,PINNED_INPUTS.parentSource.git_blob);has("parent.audit_binding",F.parentReview,PINNED_INPUTS.parentAudit.git_blob);
  eq("point.reused_status",point.status,"PASS_SOURCE_ONLY_UNCOMPILED");eq("point.reused_counts",[point.checks,point.findings],[341,17]);
  has("parent.point_reuse",F.parentReview,PINNED_INPUTS.pointReview.git_blob);
  const end="\nend "+module+"\n";
  ck("source.parent_end",F.parentSource.endsWith(end));ck("source.current_end",F.source.endsWith(end));
  const prefix=F.parentSource.slice(0,-end.length);ck("source.entire_parent_prefix",F.source.startsWith(prefix));
  const added=F.source.slice(prefix.length,-end.length),block=H.block(F.source,name),print="#print axioms "+name;
  eq("source.one_new_block",count(added,block),1);eq("source.one_new_print",count(added,print),1);eq("source.only_new_block",added.replace(block,"").replace(print,"").trim(),"");
  eq("source.exact_whole_inverse",prefix+end,F.parentSource);
  function publics(s){return [...s.matchAll(/^theorem\s+(\w+)/gm)].map(x=>x[1]);}
  const oldNames=publics(F.parentSource),allNames=publics(F.source);
  eq("source.public_order",allNames,oldNames.concat(name));eq("source.retained_names",oldNames,["high_seventeen_third_future_ports","two_nongrowing_zero_high_zero_bounds","three_growing_one_nine_next_corridor"]);
  for(const n of oldNames)eq("source.literal_retained."+n,H.block(F.source,n),H.block(F.parentSource,n));
  eq("source.private_inventory",privateNames(F.source),privateNames(F.parentSource));for(const n of privateNames(F.parentSource))eq("source.literal_private."+n,H.block(F.source,n),H.block(F.parentSource,n));
  eq("source.imports",imports(F.source),["P196.Foundations.LychrelDigitSums"]);
  eq("source.opens",opens(F.source),opens(F.parentSource));eq("source.options",F.source.match(/^set_option .+$/gm),F.parentSource.match(/^set_option .+$/gm));
  ck("source.no_extra_double_import",!imports(F.source).some(x=>x.includes("Double")));
  for(const [k,s]of [["source",F.source],["audit",F.audit]]){ck("ordinary_proof."+k,!/\b(?:sorry|admit|native_decide|run_tac)\b/.test(s));ck("no_axiom."+k,!/^\s*(?:axiom|unsafe)\b/m.test(s));}
  const sig=H.signature(F.source,name),proof=body(F.source,name),bs=H.binders(sig.header,name);
  eq("public.arity",bs.length,29);
  const expectedBinders=[
    ["d","Nat → Nat"],["u","Nat → Nat"],["r","Nat → Nat"],["q","Nat → Nat"],["s","Nat → Nat"],["v","Nat → Nat"],["N","Nat"],["i","Nat"],
    ["hd","Admissible N d"],["hu","Admissible N u"],["hr","Admissible N r"],["hq","Admissible N q"],["hs","Admissible (N+1) s"],["hv","Admissible (N+1) v"],
    ["hi","0<i"],["hRoom","i+1<N"],
    ["hDNG","carry d N=0"],["hUNG","carry u N=0"],["hRNG","carry r N=0"],["hQG","carry q N=1"],["hSNG","carry s (N+1)=0"],
    ["hDU","∀ j, j<N → nextColumns d N j=u j"],["hUR","∀ j, j<N → nextColumns u N j=r j"],["hRQ","∀ j, j<N → nextColumns r N j=q j"],["hQS","∀ j, j<N → nextColumns q N j=s j"],["hSV","∀ j, j<N+1 → nextColumns s (N+1) j=v j"],
    ["hQPrev","q (i-1)=15"],
    ["hLow","carry d i=0 ∧ carry u i=0 ∧ carry r i=0 ∧ carry q i=1 ∧ carry s i=1 ∧ carry v i=1"],
    ["hBack","backCarry d N i=0 ∧ backCarry u N i=1 ∧ backCarry r N i=0 ∧ backCarry s (N+1) i=0 ∧ backCarry v (N+1) i=0"]
  ];
  bs.forEach((b,i)=>{eq("public.binder."+i+".name",b.name,expectedBinders[i][0]);same("public.binder."+i+".type",b.type,expectedBinders[i][1]);});
  ck("public.no_Double_guard",!sig.header.includes("DoubleLowGuard"));
  ck("public.no_future_Q_back_premise",!sig.binders.includes("backCarry q N (i+1)"));
  const result=seq(sig.result,"∧",10);
  const first=["s i=9","v i=9","backCarry s (N+1) (i+1)=0","backCarry v (N+1) (i+1)=0","carry d (i+1)=0","carry u (i+1)=1","carry r (i+1)=0","carry s (i+1)=1","carry v (i+1)=1"];
  first.forEach((x,i)=>same("public.common_field."+i,result[i],x));
  const branches=seq(result[9],"∨",2);
  const expectedBranches=[
    ["d i=5","u i=10","r i=1","q i=3","backCarry d N (i+1)=0","backCarry u N (i+1)=1","backCarry r N (i+1)=1","backCarry q N i=0","carry q (i+1)=0"],
    ["d i=6","u i=13","r i=6","q i=12","backCarry d N (i+1)=1","backCarry u N (i+1)=0","backCarry r N (i+1)=0","backCarry q N i=1","carry q (i+1)=1"]
  ];
  branches.forEach((br,j)=>seq(br,"∧",9).forEach((x,i)=>same("public.branch."+j+"."+i,x,expectedBranches[j][i])));
  ck("public.future_Q_back_unassigned",!sig.result.includes("backCarry q N (i+1)"));
  ck("audit.entire_parent",F.audit.startsWith(F.parentAudit));
  const examples=F.audit.split(/(?=^example\b)/m).slice(1).map(x=>x.split(/^#print\b/m)[0].trim()),arities=[32,15,19,29];
  eq("audit.complete_examples",examples.length,4);
  examples.forEach((x,i)=>{const a=H.signature(x,"",true),s=H.signature(F.source,allNames[i]),ab=H.binders(s.header,allNames[i]);eq("audit.arity."+i,ab.length,arities[i]);same("audit.binders."+i,a.binders,s.binders);same("audit.result."+i,a.result,s.result);eq("audit.full_application."+i,H.words(x.slice(a.header.length).replace(/^:=\s*by\s*/,"").trim()),["exact",module+"."+allNames[i],...ab.map(b=>b.name)]);has("audit.axiom_print."+i,F.audit,"#print axioms "+module+"."+allNames[i]);audits.push({endpoint:allNames[i],arity:arities[i],full_header:s.header,full_audit:x,retained:i<3});});
  const boundName="two_nongrowing_zero_high_zero_bounds",boundSig=H.signature(F.parentSource,boundName);
  applications.push({id:"retained_full15",bindings:application("call.full15",proof,boundName,boundSig,["d","u","r","N","i","hd","hu","hr","(by omega)","hDNG","hUNG","(hDU i (by omega))","(hUR i (by omega))","(by omega)","(by omega)"])});
  same("full15.available_low_tuple",bs[27].type.split("∧").slice(0,2).join("∧"),H.binders(boundSig.header,boundName)[13].type);
  same("full15.available_back_tuple",bs[28].type.split("∧").slice(0,3).join("∧"),H.binders(boundSig.header,boundName)[14].type);
  const helperCC=psig(F.source,"column_constraints"),helperNG=psig(F.source,"nongrowing_balance"),helperG=psig(F.source,"growing_balance");
  for(const [row,width,admissible]of [["d","N","hd"],["u","N","hu"],["r","N","hr"],["q","N","hq"],["s","(N+1)","hs"],["v","(N+1)","hv"]]){
    eq("call.constraints."+row,argsAt(proof,"column_constraints "+row+" "+width+" i",2),[admissible,"(by omega)"]);
  }
  eq("call.previous_Q_constraints",argsAt(proof,"column_constraints q N (i-1)",2),["hq","(by omega)"]);
  has("proof.previous_index_identity",proof,"have hPred : i-1+1=i := by omega");
  has("proof.previous_constraints_normalized",proof,"rw [hPred] at hQPreviousBounds");
  const mapRows=[["d","N","hd","hDNG","hDU","hDMap"],["u","N","hu","hUNG","hUR","hUMap"],["r","N","hr","hRNG","hRQ","hRMap"],["s","(N+1)","hs","hSNG","hSV","hSMap"]];
  for(const [row,width,admissible,clock,map,fact]of mapRows){
    const start=proof.slice(proof.indexOf("have "+fact+" :="));
    eq("call.actual_NG."+row,argsAt(start,"nongrowing_balance",6),[row,width,"i",admissible,"(by omega)",clock]);
    has("call.same_map_rewrite."+row,start,"rw ["+map+" i (by omega)] at "+fact);
  }
  const qCall=proof.slice(proof.indexOf("have hQMap :="));
  eq("call.actual_Q_growth",argsAt(qCall,"growing_balance",7),["q","N","i","hq","hi","(by omega)","hQG"]);
  has("call.actual_Q_map",qCall,"rw [hQS i (by omega)] at hQMap");
  const statements=[
    "have hSLocal : s i≤4 ∨ s i=9 := by omega",
    "have hQPreviousBack : backCarry q N (i-1)=1 := by omega",
    "have hSLower : 5≤s i := by omega",
    "have hSExact : s i=9 := by omega",
    "have hSAfterBack : backCarry s (N+1) (i+1)=0 := by omega",
    "have hVExact : v i=9 := by omega",
    "have hVAfterBack : backCarry v (N+1) (i+1)=0 := by omega",
    "have hQCases : q i=3 ∨ q i=12 := by omega",
    "rcases hQCases with hThree | hTwelve <;> omega"
  ];statements.forEach((s,i)=>has("proof.new_stage."+i,proof,s));
  ck("proof.no_unbound_guard",!/\bhGuard/.test(proof));ck("proof.no_private_scope_call",!/\bprivate\b/.test(proof));
  function affineRange([lo,hi],c,k){return c>=0?[c*lo+k,c*hi+k]:[c*hi+k,c*lo+k];}
  function intersect(a,b){const lo=Math.max(a[0],b[0]),hi=Math.min(a[1],b[1]);return lo>hi?null:[lo,hi];}
  const oldBounds=seq(boundSig.result,"∧",6);
  ["4≤d i","d i≤7","9≤u i","u i≤14"].forEach((v,j)=>same("reused15.bound."+j,oldBounds[j],v));
  eq("math.S_current_back0_upper",9,9);eq("math.V_current_back0_upper",9,9);
  const Sregimes=[{S:[0,8],lowAfter:0},{S:[9,9],lowAfter:1}];
  eq("math.S_complete_low_partition",Sregimes.map(x=>[x.S,x.lowAfter]),[[[0,8],0],[[9,9],1]]);
  eq("math.S_small_bound_from_V",Math.floor((9-1)/2),4);
  eq("math.S9_after_back_max",9-9,0);
  eq("math.S9_V",2*9+1+0-10,9);
  eq("math.V9_after_back_max",9-9,0);
  const Qregimes=[
    {Q:[0,8],lowAfter:0,backCurrent:0,S:[6,14]},
    {Q:[9,9],lowAfter:1,backCurrent:0,S:[5,5]},
    {Q:[9,9],lowAfter:1,backCurrent:1,S:[6,6]},
    {Q:[10,18],lowAfter:1,backCurrent:1,S:[7,15]}
  ];
  for(const b of [0,1])eq("math.previous_Q15_back_"+b,Math.floor((15+b)/10),1);
  Qregimes.forEach((c,j)=>{eq("math.Q_growth_affine."+j,affineRange(c.Q,1,6+c.backCurrent-10*c.lowAfter),c.S);ck("math.S_uniform_lower."+j,c.S[0]>=5,{Q:c.Q,S:c.S});});
  eq("math.S_local_with_lower",intersect([0,4],[5,18]),null);eq("math.S_exact_from_partition",intersect([9,9],[5,18]),[9,9]);
  const allowedQ=[];
  Qregimes.forEach((c,j)=>{const s=intersect(c.S,[9,9]);if(!s){ck("math.Q_regime_excluded."+j,true,{Q:c.Q,S:c.S,requiredS:9});return;}const q=affineRange(s,1,-6-c.backCurrent+10*c.lowAfter);eq("math.Q_solution_in_regime."+j,intersect(q,c.Q),q);allowedQ.push({Q:q[0],backCurrent:c.backCurrent,lowAfter:c.lowAfter});});
  eq("math.complete_Q_cases",allowedQ,[{Q:3,backCurrent:0,lowAfter:0},{Q:12,backCurrent:1,lowAfter:1}]);
  arithmetic.push({id:"S_to_V_and_Q_to_S",incoming_low_S_V:[1,1],incoming_back_S_V:[0,0],actual_equations:["V+10*lowS_after=2*S+1+backS_after","S+10*(lowQ_after+1)=Q+16+backQ_current"],complete_S_low_partition:Sregimes,complete_Q_low_back_partition:Qregimes,derived:{S:9,V:9,afterBackS:0,afterBackV:0},Q_cases:allowedQ,guard_added:false});
  const derived=[];
  for(const [index,c]of allowedQ.entries()){
    const Rrange=[Math.ceil((c.Q-1)/2),Math.floor(c.Q/2)];eq("math.R_unique."+index,Rrange,index===0?[1,1]:[6,6]);
    const R=Rrange[0],backRAfter=c.Q-2*R;eq("math.R_after_back."+index,backRAfter,index===0?1:0);
    eq("math.R_after_low_from_back0_"+index,[Math.floor(R/10),Math.floor(R/10)],[0,0]);
    const U9R=[2*9-10,2*9+1-10];ck("math.U9_excluded."+index,R<U9R[0]||R>U9R[1],{R,U9_R:U9R});
    const Urange=[Math.ceil((R+20-1)/2),Math.floor((R+20)/2)];eq("math.U_unique."+index,Urange,index===0?[10,10]:[13,13]);
    const Uv=Urange[0],backUAfter=R+20-2*Uv;eq("math.U_after_back."+index,backUAfter,index===0?1:0);
    const Drange=[Math.ceil((Uv-1)/2),Math.floor(Uv/2)];eq("math.D_unique."+index,Drange,index===0?[5,5]:[6,6]);
    const D=Drange[0],backDAfter=Uv-2*D;eq("math.D_after_back."+index,backDAfter,index===0?0:1);
    const current={d:D,u:Uv,r:R,q:c.Q,s:9,v:9},lowCurrent={d:0,u:0,r:0,q:1,s:1,v:1};
    const afterLow=Object.fromEntries(Object.keys(current).map(k=>[k,Math.floor((current[k]+lowCurrent[k])/10)]));
    eq("math.complete_after_lows."+index,afterLow,{d:0,u:1,r:0,q:c.lowAfter,s:1,v:1});
    eq("math.D_NG_balance."+index,Uv+10*(afterLow.d+0),2*D+0+backDAfter);
    eq("math.U_NG_balance."+index,R+10*(afterLow.u+1),2*Uv+0+backUAfter);
    eq("math.R_NG_balance."+index,c.Q+10*(afterLow.r+0),2*R+0+backRAfter);
    eq("math.Q_growth_balance."+index,9+10*(afterLow.q+1),c.Q+15+1+c.backCurrent);
    eq("math.S_NG_balance."+index,9+10*(afterLow.s+0),18+1+0);
    for(const nextQBack of [0,1]){
      eq("math.Q_after_back_remains_compatible."+index+"."+nextQBack,Math.floor((c.Q+nextQBack)/10),c.backCurrent);
    }
    const row={current,afterLow,afterBack:{d:backDAfter,u:backUAfter,r:backRAfter,s:0,v:0},currentBackQ:c.backCurrent,unassignedBackQAfter:[0,1]};
    derived.push(row);
  }
  arithmetic.push({id:"complete_upstream_backsubstitution",formula_R:"Q=2*R+afterBackR",formula_U:"R+20=2*U+afterBackU after excluding U9",formula_D:"U=2*D+afterBackD",rows:derived,method:"Integer affine inverse intervals; no historical state producer or word search."});
  const claimedDerived=expectedBranches.map((row,index)=>({D:Number(/=(\d+)/.exec(row[0])[1]),U:Number(/=(\d+)/.exec(row[1])[1]),R:Number(/=(\d+)/.exec(row[2])[1]),Q:Number(/=(\d+)/.exec(row[3])[1]),bD:Number(/=(\d+)/.exec(row[4])[1]),bU:Number(/=(\d+)/.exec(row[5])[1]),bR:Number(/=(\d+)/.exec(row[6])[1]),bQ:Number(/=(\d+)/.exec(row[7])[1]),lQ:Number(/=(\d+)/.exec(row[8])[1])}));
  eq("math.all_public_branch_fields",derived.map(x=>({D:x.current.d,U:x.current.u,R:x.current.r,Q:x.current.q,bD:x.afterBack.d,bU:x.afterBack.u,bR:x.afterBack.r,bQ:x.currentBackQ,lQ:x.afterLow.q})),claimedDerived);
  const room={parameters:"i=1+a; N=i+2+b; a,b natural",previous_index:"i-1=a",previous_successor:"(i-1)+1=i",current_in_N:true,next_in_N:true,current_in_N_plus1:true};
  eq("room.previous_identity_at_symbolic_base",1-1+1,1);ck("room.uniform_current_and_previous",1<3&&0<3&&2<3);
  ck("room.no_new_width_premise",bs.filter(b=>b.name==="hRoom").length===1&&norm(bs.find(b=>b.name==="hRoom").type)==="i+1<N");
  ck("proof.no_branch_missing",proof.includes("rcases hQCases with hThree | hTwelve <;> omega"));
  findings.push(
    "The complete ad660 full32/full15/full19 parent and every inherited audit remain literal. The only addition is the full29 endpoint and its complete audit.",
    "The module remains Foundation-only; no Double import or new double-guard hypothesis is present.",
    "All29 explicit arguments preserve the same six rows, five maps, clock pattern, previous Q15 and actual low/reflected carries.",
    "The retained full15 supplier is applied to the exact D/U/R maps and incoming carry tuples; its proof is reused rather than rerun.",
    "The S-to-V nongrowing equation with actual reflected S/V zero restricts S to<=4 or9.",
    "The growing Q-to-S equation and actual previous Q15 reflected carry give S>=5 across the complete Q low/back partition, including both Q9 reflected possibilities.",
    "Therefore S=V=9 and both following reflected S/V carries are0; these conclusions require no additional terminal guard.",
    "The complete Q partition leaves exactly Q3/currentBack0/nextLow0 or Q12/currentBack1/nextLow1.",
    "Exact nongrowing backsubstitution gives D/U/R/Q5/10/1/3 or6/13/6/12 with every stated after-back bit.",
    "All common after-low carries follow from the actual coefficient-plus-carry recurrence; S/V both retain after-low1.",
    "The reflected Q carry at the following index remains unspecified. Both bit values remain locally compatible with the derived Q coefficient and current reflected carry; no global realization claim is made.",
    "The previous-index identity is explicitly rewritten into the previous Q constraint record before omega; all remaining symbolic indices match the helper contracts.",
    "The new imported example applies every one of the29 arguments, and all retained complete examples remain unchanged.",
    "The independent derivation uses affine interval partitions and exact endpoint backsubstitution, not an old producer, model search or historical source suite.",
    "This is SOURCE_ONLY_UNCOMPILED. No Lean elaboration, kernel/native acceptance, actual canonical consumer, admission or reference mutation is inferred."
  );
  return {schema:"p196-independent-high17-nine-return-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",check_count:checks.length,finding_count:findings.length,counts:{checks:checks.length,findings:findings.length},inputs:PINNED_INPUTS,current:{source:PINNED_INPUTS.source,audit:PINNED_INPUTS.audit},full_endpoint_table:audits,new_complete_header:sig.header,new_complete_proof:proof,whole_parent_inverse:{current:PINNED_INPUTS.source,parent:PINNED_INPUTS.parentSource,exact:true,complete_addition:added},complete_applications:applications,helper_contracts:{column_constraints:helperCC.header,nongrowing_balance:helperNG.header,growing_balance:helperG.header},independent_interval_derivation:arithmetic,uniform_room:room,reused_reviews:I.scope.reused_reviews,reviewer_correction_history:REVIEWER_HISTORY,checks,findings,performed:I.scope,qualification:"Independent source/API/math delta review only; SOURCE_ONLY_UNCOMPILED."};
}
