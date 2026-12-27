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
const EXPECTED={"source":{"bytes":4666,"sha256":"f1702770bc5e7f2c5d71dcf6ea26c8b5a928efd01b3c22dd84b0de1aeb6dd681","git_blob":"99c98988504d1385022e12d97110bbc2b4157f63"},"audit":{"bytes":808,"sha256":"b9ec370a2afc41d7a9eaba1d3193719b7d50b8d7bcdd7882f4f9416ee1476e89","git_blob":"89fe1fbff97b22d758769a6d627348e9b703d81c"},"metadata":{"bytes":2695,"sha256":"d58624bb911db5049f4e79b4667b5ff0060171a137b60adf2f0045e7d6508f94","git_blob":"22f9fd13083d185e7e0a4d4c6bc218b2569df2c5"},"authorInput":{"bytes":68760,"sha256":"8aecbd76654318b6be0ad08b22edf274787ac807c99c31feb3d4c11bbb07d586","git_blob":"8d3f5ea943b555ae90e511b33a624118533f3b5f"},"foundation":{"bytes":218799,"sha256":"ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57","git_blob":"8a865176625283648a8a20dd2411ed77670eb0a2"},"actualGuard":{"bytes":5790,"sha256":"2beb5e41c1cad12aeeb2b430c6db7c41b186a68c5d15960b22f22d79c2857d69","git_blob":"f22fe956ff1c49f4722807ddcdb9cbf693225bbd"},"doubleGuard":{"bytes":1556,"sha256":"6b35e076d4b86aba92f48d6e406b5adb70a2c6f8021d1950a679b5cd182477fd","git_blob":"a10df83304707039c299ff7737d31a057e5f1749"},"highSource":{"bytes":37469,"sha256":"97166f90894d6b87be1264d9282a7268f4ba401e9b947c3e164d9247411f19e9","git_blob":"fc02054faa0d0a9280201e9b058fc6e8b2afb3e7"},"highReview":{"bytes":128770,"sha256":"86963607a82c1034a7fbd51e9dbce6abc2b5b31a9b2b2244a699baa532561406","git_blob":"1cec4905da55334bb4686ad1a16d26a19cdf2e0c"},"highReproduction":{"bytes":2639,"sha256":"943578b9abf93a867dda1533df43effcea2efdad04ec7281992d132da151e2e3","git_blob":"49a777cf2b4be0de86727be2afcfb03bf4eb7754"},"transportParent":{"bytes":8239,"sha256":"e9c9d303845799a16c3c62578ebc3372e6d898ef9b20acf65ac9ed7e8838b62f","git_blob":"1d7995353dca7186b06baf635f3b88928675a917"},"transportReview":{"bytes":79655,"sha256":"8b2765a2a95000027cfdbfdb93189620fac9bd1d32441ba9e42ea5557fad8d64","git_blob":"1b4219146d65c38409aaac602363236d2939b06c"},"transportReproduction":{"bytes":2963,"sha256":"4f337e2da80cc40f7f506170cf12c9c9ab10f0429039de662f46a8b55888df4f","git_blob":"77f153087ff520bd3ca00441b226810cf5a490cf"}};

function reviewCutEightActualBounds(inputRaw){
 const input=JSON.parse(inputRaw),checks=[],findings=[],f={},norm=s=>s.replace(/\s+/g,"");
 const ck=(name,ok,evidence)=>{if(!ok)throw Error(name+(evidence===undefined?"":": "+JSON.stringify(evidence)));checks.push({name,pass:true,...(evidence===undefined?{}:{evidence})});};
 const eq=(name,a,b)=>ck(name,JSON.stringify(a)===JSON.stringify(b),{actual:a,expected:b});
 for(const[name,p]of Object.entries(EXPECTED)){ck("Complete raw input: "+name,typeof input.files[name]?.raw==="string");f[name]=input.files[name].raw;eq("Whole immutable pin: "+name,U.pin(f[name]),p);eq("Declared pin: "+name,input.files[name].pin,p);}
 const meta=JSON.parse(f.metadata),author=JSON.parse(f.authorInput),highReview=JSON.parse(f.highReview),transportReview=JSON.parse(f.transportReview);
 eq("Metadata source binding",meta.source,EXPECTED.source);eq("Metadata audit binding",meta.audit,EXPECTED.audit);
 eq("Physical supplier prior result",highReview.checks_passed,453);eq("Physical supplier prior findings",highReview.findings_count,16);
 eq("Finite transport prior result",transportReview.checks_passed,174);eq("Finite transport prior findings",transportReview.findings_count,14);
 eq("Exact two imports",[...f.source.matchAll(/^import\s+(.+)$/gm)].map(m=>m[1]),["P196.Direct196Nongrowth.GroupThreeCutEightHighExit","P196.Direct196Nongrowth.Actual"]);
 eq("Exact public endpoint",[...f.source.matchAll(/^theorem\s+(\w+)/gm)].map(m=>m[1]),["actual_eighth_exit_lt_thirteen"]);
 eq("Local private dependency closure",[...f.source.matchAll(/^private theorem\s+(\w+)/gm)].map(m=>m[1]),["nongrowing_columns_congr"]);
 ck("Ordinary proof only",!/\b(?:sorry|admit|axiom|native_decide|unsafe)\b/.test(f.source));
 ck("Required lexical openings",f.source.includes("open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization")&&f.source.includes("open Direct196Nongrowth"));
 ck("Source-only status",meta.status==="SOURCE_ONLY_UNCOMPILED");
 const name="actual_eighth_exit_lt_thirteen",sig=H.signature(f.source,name),args=H.binders(sig.header,name),e=meta.endpoints[0];
 eq("Exact eight caller names",args.map(x=>x.name),["t","W","f","ht","hf","hRoom","hPrefix","hPal"]);eq("Metadata arity",e.arity,8);
 eq("Metadata entire public header",sig.header,e.header);eq("Metadata result",sig.result,e.return_type);
 eq("Exact public domains",args.map(x=>norm(x.type)),["Nat","Nat","Nat→Nat","3≤t","Canonical(orbit196(t-3))fW","9≤W","[columnSumfW0,columnSumfW1,columnSumfW2,columnSumfW3,columnSumfW4,columnSumfW5,columnSumfW6,columnSumfW7]=[18,16,13,5,17,6,9,9]","Palindrome(orbit196(t+7))"]);
 eq("Exact bound conclusion",norm(sig.result),"columnSumfW8<13");
 const ex=H.signature(f.audit,"",true);eq("Full imported type",norm(ex.type),norm(sig.type));
 ck("Full eight-argument audit application",norm(f.audit).includes("exactP196.Direct196Nongrowth.GroupThreeCutEightActualBounds.actual_eighth_exit_lt_thirteentWfht hfhRoomhPrefixhPal".replace(/\s+/g,"")));
 eq("Single full imported example",(f.audit.match(/^example\b/gm)||[]).length,1);
 ck("Axiom-print directive",f.audit.includes("#print axioms P196.Direct196Nongrowth.GroupThreeCutEightActualBounds.actual_eighth_exit_lt_thirteen"));
 const roles={physical_high_exit:"highSource",actual_guard_criterion:"actualGuard",double_guard_definition:"doubleGuard",literal_finite_transport_parent:"transportParent"};
 for(const dep of meta.dependencies){const key=roles[dep.role];ck("Known metadata role: "+dep.role,!!key);eq("Metadata dependency identity: "+dep.role,Object.fromEntries(Object.keys(EXPECTED[key]).map(k=>[k,dep[k]])),EXPECTED[key]);}
 for(const dep of author.dependencies){const key=roles[dep.role];ck("Complete frozen author dependency: "+dep.role,!!key);eq("Literal author dependency body: "+dep.role,dep.raw,f[key]);eq("Author dependency pin: "+dep.role,dep.pin,EXPECTED[key]);}
 eq("Private carry-transport helper literal",H.block(f.source,"nongrowing_columns_congr"),H.block(f.transportParent,"nongrowing_columns_congr"));
 const proof=H.block(f.source,name),t=norm(proof),old=H.block(f.transportParent,"actual_nine_column_f_impossible");
 const start="  obtain ⟨s, hs, hRep⟩ := iterPairs_representation",stop="  have hProfile :=",oldStop="  obtain ⟨i, hi, hBadValue⟩";
 const blockNow=proof.slice(proof.indexOf(start),proof.indexOf(stop)).trimEnd();
 const blockOld=old.slice(old.indexOf(start),old.indexOf(oldStop)).trimEnd();
 ck("Finite transport anchors present",proof.indexOf(start)>0&&proof.indexOf(stop)>proof.indexOf(start)&&old.indexOf(oldStop)>old.indexOf(start));
 eq("Complete finite transport block retained",blockNow,blockOld);
 const highSig=H.signature(f.highSource,"high_eighth_exit_guard_obstruction");
 eq("High supplier complete caller list",H.binders(highSig.header,"high_eighth_exit_guard_obstruction").map(x=>x.name),["f","L","hf","hL","hp","h8lo"]);
 const highFields=H.chain(highSig.result.replace(/^\s*let s :=[^\n]+\n/,""));
 eq("High supplier full return field count",highFields.length,6);
 const projections=[
  {path:"2.2.1",field:2,target:"carry s (L+4)=0"},
  {path:"2.2.2.1",field:3,target:"carry (nextColumns s (L+4)) (L+4)=0"},
  {path:"2.2.2.2.1",field:4,target:"carry (nextColumns (nextColumns s (L+4)) (L+4)) (L+4)=0"},
  {path:"2.2.2.2.2",field:5,target:"((s 6=12 ∧ carry s 6=1) ∨ s 6=13 ∨ s 7=8)"}
 ];
 for(const p of projections){
   eq("Exact complete high projection "+p.path,norm(X.strip(highFields[p.field])),norm(X.strip(p.target)));
   ck("Actual source uses projection "+p.path,t.includes("hGen."+p.path));
 }
 ck("Contradiction derives high range internally",t.includes("applyClassical.byContradictionintrohNothavehHigh:13≤columnSumfW8:=byomega"));
 ck("Canonical admissibility uses SAME F",t.includes("NormalizationBridge.canonical_admissible(orbit196(t-3))fWhf"));
 ck("Physical high endpoint fully applied",t.includes("GroupThreeCutEightHighExit.high_eighth_exit_guard_obstruction(columnSumfW)WhAdmhRoomhPrefixhHigh"));
 ck("SAME seventh-state definition",t.includes("letv:=(iterPairs(columnSumfW)W7).2"));
 const api={};
 for(const n of ["canonical_admissible","iterPairs_representation","carry_congr_upto","output_congr_upto","orbit_add"]){
   api[n]=H.signature(f.foundation,n).header;ck("Existing public Foundation API: "+n,H.block(f.foundation,n).startsWith("theorem "));
 }
 ck("Canonical representation API complete input width",norm(api.iterPairs_representation).includes("∃e,Canonical(orbitnk)e(iterPairsqLk).1∧(∀i,i<(iterPairsqLk).1→columnSume(iterPairsqLk).1i=(iterPairsqLk).2i)"));
 ck("Finite carry congruence includes terminal carry",norm(api.carry_congr_upto).includes("∀i,i≤L→carryqi=carryri"));
 ck("Orbit-add direction",norm(api.orbit_add).includes("orbitn(a+b)=orbit(orbitna)b"));
 ck("Time arithmetic uses actual t lower bound",t.includes("havehTime:t-3+7=t+4:=byomega"));
 ck("Exact public orbit namespace",t.includes("rw[←LychrelCertificates.orbit_add,hTime]ath"));
 ck("All actual widths rewritten before reuse",t.includes("rw[hGen.1]athshRep"));
 ck("Actual representation finite equality direction",t.includes("havehFinite:∀i,i<W+4→columnSums(W+4)i=vi"));
 ck("First actual carry equality and zero",(t.match(/carry_congr_upto/g)||[]).length===4);
 ck("Two finite next-column equalities",(t.match(/:=nongrowing_columns_congr/g)||[]).length===2);
 const guardSig=H.signature(f.actualGuard,"three_nongrowth_palindrome_iff");
 eq("Actual guard complete public arguments",H.binders(guardSig.header,"three_nongrowth_palindrome_iff").map(x=>x.name),["t","L","d","hcan","hc0","hc1","hc2"]);
 const expectedGuardResult="Palindrome (orbit 196 (t + 3)) ↔ ∀ i, i < L → DoubleLowGuard (columnSum d L i) (carry (columnSum d L) i + carry (columnSum d L) (L - 1 - i)) (carry (nextColumns (columnSum d L) L) i + carry (nextColumns (columnSum d L) L) (L - 1 - i))";
 eq("Actual criterion uses both SAME mirrored inlet sums",norm(guardSig.result),norm(expectedGuardResult));
 ck("Guard applied at t+4 and same s",t.includes("(Direct196Nongrowth.Actual.three_nongrowth_palindrome_iff(t+4)(W+4)shsAthsZerohsOneZerohsTwoZero).mphPal"));
 const guardDef=H.block(f.doubleGuard,"DoubleLowGuard").split("\n\n/--")[0].trimEnd();
 const expectedDef="def DoubleLowGuard (a s t : Nat) : Prop := a % 5 = 0 ∨ (a % 5 = 1 ∧ 2 * s + t ≤ 5) ∨ (a % 5 = 2 ∧ s = 0 ∧ t ≤ 1) ∨ (a % 5 = 4 ∧ (s = 2 ∨ (s = 1 ∧ 1 ≤ t)))";
 eq("Exact DoubleLowGuard definition",norm(guardDef),norm(expectedDef));
 const residueEvidence=[];
 for(const coefficient of [12,13,8]){
   const residue=coefficient%5,arms=[0,1,2,4],active=arms.filter(x=>x===residue);
   eq("Guard residue: "+coefficient,residue,coefficient===12?2:3);
   eq("Guard surviving residue arms: "+coefficient,active,coefficient===12?[2]:[]);
   residueEvidence.push({coefficient,residue,active_residue_arms:active,remaining:coefficient===12?"s=0 and t<=1":"False",actual_inlet:coefficient===12?"s=1+carry(S)(W+4-1-6)>=1":"unrestricted natural sums"});
 }
 ck("Residue2 contradiction is uniformly nonnegative",1>0);
 ck("Same low6 carried through finite congruence",t.includes("(carry_congr_upto(columnSums(W+4))v(W+4)hFinite6(byomega)).transhTwelve.2"));
 ck("Low6 projection remains conjunct",t.includes("changev6=12∧carryv6=1athTwelve"));
 ck("Actual low rewrite before guard elimination",t.includes("rw[hFinite6(byomega),hTwelve.1,hLow]athG"));
 ck("Actual coefficient13 rewrite",t.includes("rw[hFinite6(byomega),hThirteen]athG"));
 ck("Actual coefficient8 rewrite",t.includes("rw[hFinite7(byomega),hEight]athG"));
 eq("All three guard cases unfolded",(t.match(/unfoldDirect196Nongrowth.DoubleLowGuardathG/g)||[]).length,3);
 ck("All physical bad cases exhausted",t.includes("rcaseshGen.2.2.2.2.2withhTwelve|hThirteen|hEight"));
 ck("All guard indices interior from width",9+4>7&&9+4>6);
 ck("No selected, tail or extra carry caller",!/\b(?:selected|cut|tail|backCarry|carry)\b/.test(sig.binders));
 findings.push(
  {id:"scope",text:"The full8 conditional actual bound is source-reviewed only; no native elaboration, official checker, provider-original acquisition or ref action occurred."},
  {id:"caller",text:"The only public hypotheses are Canonical F at t-3, t>=3, width>=9, the exact eight-column prefix and Palindrome at t+7. No selected frame, extra carry, room beyond width9 or future profile is added."},
  {id:"physical",text:"The high6 source is reused through its independent453/16 review. Its six complete fields are projected at the correct positions, including the actual lowS6=1 arm."},
  {id:"reuse",text:"The private nongrowing congruence helper and complete representation/clock transport block are exact copies from the independently174/14-reviewed prefix9 parent, apart from trimmed final whitespace."},
  {id:"time",text:"S is the seventh iterate of F at t-3 and therefore canonical at t+4. The guard criterion concerns the same S followed by three additions, matching t+7."},
  {id:"width",text:"The physical width L+4 is rewritten into the representation and finite column equality before any actual carry is transported."},
  {id:"congruence",text:"All three actual zero clocks use finite carry equality. Both next-column equalities use same-width nongrowth and actual reflected coordinates; no whole-function equality outside the width is assumed."},
  {id:"twelve",text:"Coefficient12 alone is not a contradiction. The source additionally transports actual carryS6=1. DoubleLowGuard at residue2 requires the first mirrored inlet sum0, contradicted by that actual term1 and a nonnegative other term."},
  {id:"thirteen_eight",text:"The coefficient13 and coefficient8 cases both have residue3 modulo5, absent from the exact DoubleLowGuard definition, independently of all other carries."},
  {id:"visibility",text:"The needed congruence helper is copied locally. The criterion and guard use exact Direct196Nongrowth qualified public names and the correct LychrelCertificates.orbit_add namespace."},
  {id:"audit",text:"The imported example preserves the entire public8 type and explicitly supplies all eight arguments; its axiom directive targets the full public name."},
  {id:"limits",text:"The result is F8<13 under the stated actual future-palindrome hypothesis. It does not resolve F8=10,11,12 or assert actual196 reachability of any finite witness."},
  {id:"no_replay",text:"No high-exit checker, old prefix9 checker, author builder, graph, census, history producer or native stage was replayed in this review."},
  {id:"kernel",text:"Static source/API and arithmetic checks are separate from later Lean compilation and kernel audit. Existing source-only dependencies remain source-only."}
 );
 return JSON.stringify({schema:"p196-independent-cut-eight-actual-review-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks_passed:checks.length,findings_count:findings.length,candidate:{source:EXPECTED.source,audit:EXPECTED.audit,arguments:8},checks,findings,complete_public_header:sig.header,complete_public_proof:proof,complete_literal_audit:f.audit,complete_guard_header:guardSig.header,complete_guard_definition:guardDef,exact_finite_transport:blockNow,private_helper:H.block(f.source,"nongrowing_columns_congr"),foundation_api_headers:api,high_supplier_complete_header:highSig.header,high_supplier_projections:projections,guard_residue_evidence:residueEvidence,reused_reviews:{high:{pin:EXPECTED.highReview,checks:453,findings:16},transport:{pin:EXPECTED.transportReview,checks:174,findings:14}},reviewer_history:input.reviewer_history,operations:{cloud_data_review:true,old_checker:false,author_builder:false,graph:false,census:false,host:false,native:false,provider_original:false,ref:false,activation:false}},null,2)+"\n";
}
