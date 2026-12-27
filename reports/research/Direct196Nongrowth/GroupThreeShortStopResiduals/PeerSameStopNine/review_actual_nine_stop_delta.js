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

const H=(function(X){  function block(src,name){const m=new RegExp("^(?:private )?(?:theorem|def) "+name+"\\b","m").exec(src);if(!m)throw Error("Missing "+name);const tail=src.slice(m.index),next=/\n(?:private )?(?:theorem|def|abbrev|structure|namespace|end|#print)\b/.exec(tail);return tail.slice(0,next?next.index:tail.length).trimEnd();}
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
return {signature,block,binders,chain,words};})(X);
const EXPECTED={
  "source": {
    "bytes": 145929,
    "sha256": "9310eebe8ddf2df4143e244717a123fb9c8b7db0abb1f7e85a8cb02292d06d15",
    "git_blob": "ae03a285905799bc568f084e174b0e7d61b65e36"
  },
  "audit": {
    "bytes": 179469,
    "sha256": "8efc85578acdd04a6d413f833b87f77d9226e3cf15947ef492f597d6d26187c5",
    "git_blob": "ca47e1cb96a002b43dcc1f5b6302301fd431ab65"
  },
  "metadata": {
    "bytes": 291888,
    "sha256": "adc016ac3c7287b3082b08140ee95af9f368e771f42318acbcd090e704861a76",
    "git_blob": "59e59689d1d3bedc13cae0b9b20b41cb86fee4a5"
  },
  "delta": {
    "bytes": 948,
    "sha256": "d151f362b2cc8ea086849e6f70d5c0f445db5105ae0df38c76b1c296c2ac0792",
    "git_blob": "0c5344a1d4debd12f7b4896b060102033d1d59fe"
  },
  "history": {
    "bytes": 1249,
    "sha256": "c35a3f5cc818e18da1ff5f5277ffe7683e0098fa4d5d0fed4f0d8765bfca9196",
    "git_blob": "c5bd17afb9f4a889993bab16ad7e32f55ab60cd5"
  },
  "parentSource": {
    "bytes": 145608,
    "sha256": "21a0a75338f03d03e10121b36be60fe7bbfc8adcb087bd772fa740d45dd274e7",
    "git_blob": "39062c45fe80b33bf19a0ea041d6a789c28f6406"
  },
  "parentAudit": {
    "bytes": 179484,
    "sha256": "9c3cd5eff70cf7e41d49bc6ba0b387c0ce6c4384f62739cca7635dcf4d02d338",
    "git_blob": "037d5824cb3e40133390365430e6143b7cdb58b0"
  },
  "parentReview": {
    "bytes": 462398,
    "sha256": "166f4b705b128f6185d1494160213efc4e0338c686a71f96e8cf993b60833c3e",
    "git_blob": "ab3982aecc7b1adc033f5e16fb0093d0617d7a98"
  },
  "coreSource": {
    "bytes": 8239,
    "sha256": "e9c9d303845799a16c3c62578ebc3372e6d898ef9b20acf65ac9ed7e8838b62f",
    "git_blob": "1d7995353dca7186b06baf635f3b88928675a917"
  },
  "coreAudit": {
    "bytes": 2183,
    "sha256": "426ed7f301ff4edfebfb990200e62bb2727772acc595da552c80a78ec4881891",
    "git_blob": "434f68d379ff238be3f85c76b8d81d61bb6f13b6"
  },
  "coreReview": {
    "bytes": 79655,
    "sha256": "8b2765a2a95000027cfdbfdb93189620fac9bd1d32441ba9e42ea5557fad8d64",
    "git_blob": "1b4219146d65c38409aaac602363236d2939b06c"
  },
  "oldCoreSource": {
    "bytes": 10089,
    "sha256": "f074d591f73cd720050a0c44e67655441e9011b97a4738cead7149116cac7e73",
    "git_blob": "4c5f00e2ece5bd95b7417cf237489211bb7ebcff"
  }
};

function reviewActualNineStopDelta(I){
 const checks=[],findings=[],norm=s=>s.replace(/\s+/g,""),ev=x=>typeof x==="string"&&x.length>300?U.pin(x):x;
 function c(name,passed,detail={}){checks.push({name,passed:!!passed,detail});if(!passed)throw Error(JSON.stringify({name,detail}));}
 function eq(name,x,y){c(name,JSON.stringify(x)===JSON.stringify(y),{actual:ev(x),expected:ev(y)});}
 function same(name,x,y){c(name,norm(x)===norm(y),{actual:U.pin(x),expected:U.pin(y)});}
 function has(name,s,t){c(name,norm(s).includes(norm(t)),{literal:t});}
 const F=I.files;eq("input schema",I.schema,"p196-independent-actual-nine-stop-delta-inputs-v1");eq("source-only",I.status,"SOURCE_ONLY_UNCOMPILED");
 eq("complete input keys",Object.keys(F).sort(),Object.keys(EXPECTED).sort());
 for(const k of Object.keys(EXPECTED)){eq("immutable "+k,U.pin(F[k].raw),EXPECTED[k]);eq("declared "+k,F[k].pin,EXPECTED[k]);}
 const s=F.source.raw,a=F.audit.raw,old=F.parentSource.raw,oa=F.parentAudit.raw,core=F.coreSource.raw,oldCore=F.oldCoreSource.raw;
 const meta=JSON.parse(F.metadata.raw),delta=JSON.parse(F.delta.raw),history=JSON.parse(F.history.raw),pr=JSON.parse(F.parentReview.raw),cr=JSON.parse(F.coreReview.raw);
 const name="actual196_older_third_palindrome_matched_stop_lt_nine",oldName="actual196_older_third_palindrome_matched_stop_lt_thirteen";
 const mod="P196.Direct196Nongrowth.ActualElevenOlderThirdNineColumnStop",oldMod="P196.Direct196Nongrowth.ActualElevenOlderThirdShortMatchedStop";
 const coreName="actual_precenter_six_palindrome_cut_lt_nine",oldCoreName="actual_precenter_six_palindrome_cut_lt_thirteen";
 const currentCall="GroupThreeNineColumnFExclusion."+coreName,oldCall="GroupThreeLongNineExclusion."+oldCoreName;
 const sig=H.signature(s,name),oldSig=H.signature(old,oldName),decl=H.block(s,name),oldDecl=H.block(old,oldName);
 const bind=H.binders(sig.header,name),oldBind=H.binders(oldSig.header,oldName);
 const exactEdits=[{before:oldName,after:name},{before:"matchedStop < 13",after:"matchedStop < 9"},{before:oldCall,after:currentCall}];
 eq("exact three declared edits",delta.edits,exactEdits);
 eq("delta parent identity",delta.parent,F.parentSource.pin);eq("delta supplier identity",delta.new_supplier,F.coreSource.pin);
 eq("delta no caller addition",delta.added_premises,0);
 let forward=oldDecl;
 for(const [i,e] of exactEdits.entries()){eq("forward edit unique"+i,forward.split(e.before).length-1,1);forward=forward.replace(e.before,e.after);}
 eq("whole declaration forward exact",forward,decl);
 let inverse=decl;for(const [i,e] of [...exactEdits].reverse().entries()){eq("inverse edit unique"+i,inverse.split(e.after).length-1,1);inverse=inverse.replace(e.after,e.before);}
 eq("whole declaration inverse exact",inverse,oldDecl);
 eq("full24 names preserved",bind.map(x=>x.name),oldBind.map(x=>x.name));eq("full24 exact input types",bind,oldBind);eq("full24 arity",bind.length,24);
 eq("full24 caller list",bind.map(x=>x.name),["t","c","b","f","a","e","d","C","B","U","V","W","L","r","hc","hb","hf","ha","he","hd","hL","hr0","hr1","hcurrent"]);
 eq("whole public domain literal",sig.binders,oldSig.binders);
 eq("complete public result changes one bound only",sig.result,oldSig.result.replace("matchedStop < 13","matchedStop < 9"));
 eq("one new bound in full result",sig.result.split("matchedStop < 9").length-1,1);
 eq("old selected lower13 guard occurrences retained",(norm(sig.result).match(/13≤matchedStop/g)||[]).length,(norm(oldSig.result).match(/13≤matchedStop/g)||[]).length);
 eq("old FullProfiledRun occurrences retained",(sig.result.match(/\bFullProfiledRun\b/g)||[]).length,(oldSig.result.match(/\bFullProfiledRun\b/g)||[]).length);
 const opens=x=>[...x.matchAll(/^open (.+)$/gm)].map(x=>x[1]);
 eq("all eleven source lexical openings retained",opens(s),opens(old));eq("eleven source open lines",opens(s).length,11);
 eq("all audit openings retained",opens(a),opens(oa));eq("audit opens equal source",opens(a),opens(s));
 eq("source exact two imports",[...s.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.Direct196Nongrowth.ActualElevenOlderThirdSelectedExitPorts","P196.Direct196Nongrowth.GroupThreeNineColumnFExclusion"]);
 eq("one public endpoint",[...s.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]),[name]);
 eq("no new private proof",[...s.matchAll(/^private theorem (\w+)/gm)].map(x=>x[1]),[]);
 eq("audit imports selected module",[...a.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[mod]);
 eq("source axiom endpoint",[...s.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),[name]);
 eq("audit axiom endpoint",[...a.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),[mod+"."+name]);
 for(const op of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"])has("unchanged source control "+op,s,op);
 c("no unchecked proof token",!/\b(sorry|admit|native_decide|unsafe)\b/.test(s));
 eq("parent227 report identity",F.parentReview.pin.git_blob,"ab3982aecc7b1adc033f5e16fb0093d0617d7a98");
 eq("parent227 check count",pr.checks_passed,227);eq("parent227 source",pr.candidate.source,F.parentSource.pin);eq("parent227 audit",pr.candidate.audit,F.parentAudit.pin);
 eq("core174 check count",cr.checks_passed,174);eq("core174 source",cr.candidate.source,F.coreSource.pin);eq("core174 audit",cr.candidate.audit,F.coreAudit.pin);
 const cs=H.signature(core,coreName),os=H.signature(oldCore,oldCoreName);
 eq("supplier full15 unchanged domain",cs.binders,os.binders);eq("supplier full15 exact names",H.binders(cs.header,coreName).map(x=>x.name),["t","W","cut","f","ht","hf","hRoom","h0","h1","h2","h3","h4","h5","hNine","hPal"]);
 same("new supplier strict9 result",cs.result,"cut < 9");
 const proof=decl.slice(decl.indexOf(":= by")+5),oldProof=oldDecl.slice(oldDecl.indexOf(":= by")+5);
 eq("entire proof literal except public supplier",proof,oldProof.replace(oldCall,currentCall));
 has("same original parent full24 call",proof,"ActualElevenOlderThirdSelectedExitPorts.actual196_older_third_selected_exit_ports t c b f a e d C B U V W L r hc hb hf ha he hd hL hr0 hr1 hcurrent");
 has("whole parent first conjunct",proof,"refine ⟨hParent.1, ?_⟩");
 has("existing three outer guards",proof,"intro hr6 hD5 hThird");
 has("same eight canonical witnesses unpacked",proof,"obtain ⟨j, k, m, w, J, K, N, Q, hj, hk, hm, hw, hJN, hKN, hCN, hBN, hUN, hLN, hFPrefix, hExtra⟩");
 has("same eight witnesses returned",proof,"refine ⟨j, k, m, w, J, K, N, Q, hj, hk, hm, hw, hJN, hKN, hCN, hBN, hUN, hLN, hFPrefix, ?_⟩");
 has("unchanged M/group/F6 guards",proof,"intro hM11 hGroup hF6");
 has("same matchedStop selected once",proof,"obtain ⟨matchedStop, hRich, hMid, hAdmF, hPrefixSix, hNine, hRoomF, hSelected⟩ := hExtra hM11 hGroup hF6");
 has("whole matchedStop tuple returned before new implication",proof,"refine ⟨matchedStop, hRich, hMid, hAdmF, hPrefixSix, hNine, hRoomF, hSelected, ?_⟩");
 has("palindrome is new implication premise only",proof,"intro hPal");
 has("old time certificate API retained",proof,"DecimalWidthGrowth.numeric196_width_bounds t");
 has("old actual SAME width alignment retained",proof,"DecimalPrefixObstruction.canonical_columns_agree (orbit 196 t) d z L Z hd hz");
 has("time derived internally",proof,"have ht : 3 ≤ t := by omega");
 const args="t U matchedStop f ht hf hRoomF h0.1 h1.1 h2.1 h3.1 h4.1 h5.1 hNine hPal";
 has("exact fully supplied full15 application",proof,"exact "+currentCall+" "+args);
 eq("one new supplier use",(proof.match(/GroupThreeNineColumnFExclusion\./g)||[]).length,1);
 for(let j=0;j<6;j++)has("old scalar prefix projection"+j,proof,"have h"+j+" := List.cons.inj "+(j===0?"hPrefixSix":"h"+(j-1)+".2"));
 let auditForward=oa;const auditEdits=[{before:oldMod,after:mod,count:3},{before:oldName,after:name,count:2},{before:"matchedStop < 13",after:"matchedStop < 9",count:1}];
 for(const [i,e] of auditEdits.entries()){eq("audit exact replacement count"+i,auditForward.split(e.before).length-1,e.count);auditForward=auditForward.split(e.before).join(e.after);}
 eq("whole expanded audit forward exact",auditForward,a);
 let auditInverse=a;for(const e of [...auditEdits].reverse())auditInverse=auditInverse.split(e.after).join(e.before);
 eq("whole expanded audit inverse exact",auditInverse,oa);
 const at=a.indexOf("example : ∀");c("universal full-type audit",at>=0);
 const bodyStart=at+"example : ∀".length,terminator=a.indexOf(":= @",bodyStart);c("audit exact term proof boundary",terminator>bodyStart);
 const auditType=a.slice(bodyStart,terminator).trim();let depth=0,comma=-1;
 for(let j=0;j<auditType.length;j++){const x=auditType[j];if("([{".includes(x))depth++;else if(")]}".includes(x))depth--;else if(x===","&&depth===0){comma=j;break;}}
 c("audit full24 domain boundary",comma>0);const ab=H.binders("theorem audit "+auditType.slice(0,comma)+" :","audit");
 eq("whole expanded audit callers",ab,bind);
 const end=a.indexOf("\n#print",terminator),auditProof=a.slice(terminator+4,end).trim();
 eq("whole universal theorem function is correct",auditProof,mod+"."+name);
 eq("one whole imported example",(a.match(/^example\b/gm)||[]).length,1);
 eq("metadata source",meta.source,F.source.pin);eq("metadata audit",meta.audit,F.audit.pin);
 eq("metadata full24 arity",meta.endpoints[0].arity,24);eq("metadata caller names",meta.endpoints[0].arguments,bind.map(x=>x.name));
 eq("metadata complete header",meta.endpoints[0].header,sig.header);eq("metadata full result",meta.endpoints[0].return_type,sig.result);
 eq("metadata expanded audit parent",meta.expanded_audit_parent,F.parentAudit.pin);eq("metadata inverse qualification",meta.expanded_audit_inverse_exact,true);
 eq("history no native failure",history.native_failure,false);eq("old context draft unselected",history.old_draft_not_selected_for_native,true);
 eq("history public claim changes0",history.claim_changes,0);eq("history public caller changes0",history.caller_changes,0);
 findings.push(
 {topic:"Exact narrow delta",result:"The complete public declaration has exactly three unique substitutions: endpoint name, matchedStop<13 to<9, and the full15 supplier. Forward and inverse are whole-byte exact."},
 {topic:"Original24",result:"All24 original caller types and names remain literal. No carry, selected-frame, future-Q or extra room hypothesis is added."},
 {topic:"Entire parent",result:"Every previous parent field and existing branch guard remains. The same eight canonical witnesses and the same matchedStop are returned without reselection."},
 {topic:"Implication scope",result:"The new future-palindrome bound remains a sibling of the retained selected-result field, outside its old cut≥13 guard. Exact declaration inversion preserves the previously reviewed scope."},
 {topic:"Existing guards",result:"The inherited r6/D5=14/third-prefix/M1=11/group3/F5=6 conditions remain unchanged; this is not an unconditional claim about all rows."},
 {topic:"Supplier interface",result:"Current core174 full15 has the same domain as its old cut13 supplier and now returns cut<9. The same actual F, original ht derivation, room, six coefficients, earlier-nine interval and palindrome are supplied."},
 {topic:"Proof reuse",result:"The actual proof body is literal except that supplier name. The227 parent proof and174 core mathematics are bound but not rerun."},
 {topic:"Lexical context",result:"All eleven original namespace-open lines are retained in both selected source and audit. The preliminary incomplete-context draft is historical and was never a native failure."},
 {topic:"Expanded audit",result:"The whole179469-byte expanded universal audit is the old179484-byte audit with only exact module/name/bound substitutions. Its full24 universal type correctly accepts the unapplied theorem constant."},
 {topic:"Status",result:"Source/API delta review only. No source or audit mutation, native, host, provider-original, ref or author-builder action."}
 );
 return JSON.stringify({schema:"p196-independent-actual-nine-stop-delta-review-v1",status:"PASS_SOURCE_API_DELTA_ONLY",checks_passed:checks.length,findings_count:findings.length,candidate:{source:F.source.pin,audit:F.audit.pin,metadata:F.metadata.pin},checks,findings,complete_public_header:sig.header,complete_public_proof:proof,complete_literal_audit:a,original24_domain:bind,source_delta:exactEdits,audit_delta:auditEdits,full15_application:{supplier:currentCall,arguments:args.split(" "),complete_supplier_header:cs.header},same_witnesses:["j","k","m","w","J","K","N","Q","matchedStop"],reused_reviews:{parent227:F.parentReview.pin,core174:F.coreReview.pin},publication_history:history,reviewer_history:I.reviewer_history,operations:{native:0,host:0,provider_original:0,ref:0,author_builder:0,old_proof_suites:0,census:0}},null,2)+"\n";
}
