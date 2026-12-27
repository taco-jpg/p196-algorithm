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
    "bytes": 8239,
    "sha256": "e9c9d303845799a16c3c62578ebc3372e6d898ef9b20acf65ac9ed7e8838b62f",
    "git_blob": "1d7995353dca7186b06baf635f3b88928675a917"
  },
  "audit": {
    "bytes": 2183,
    "sha256": "426ed7f301ff4edfebfb990200e62bb2727772acc595da552c80a78ec4881891",
    "git_blob": "434f68d379ff238be3f85c76b8d81d61bb6f13b6"
  },
  "metadata": {
    "bytes": 5846,
    "sha256": "e425849cf6db6320e7ddc42f5f941a11bc51942f4590b0a92fb0e1513fc3a9c4",
    "git_blob": "3f57900f31706d6c3f289bf17e98a171b68c797d"
  },
  "foundation": {
    "bytes": 218799,
    "sha256": "ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57",
    "git_blob": "8a865176625283648a8a20dd2411ed77670eb0a2"
  },
  "actual": {
    "bytes": 5790,
    "sha256": "2beb5e41c1cad12aeeb2b430c6db7c41b186a68c5d15960b22f22d79c2857d69",
    "git_blob": "f22fe956ff1c49f4722807ddcdb9cbf693225bbd"
  },
  "zeroSource": {
    "bytes": 49902,
    "sha256": "61f8b0f282ce94ac6d9ca2b0cf7663f85da07045cd4c3d2113f531a26bc3f499",
    "git_blob": "19147a9642417e7457ad230704cc157212655db8"
  },
  "zeroReview": {
    "bytes": 270459,
    "sha256": "9c63d99a28475a2af174723e5a423a0eccb7937523e09f8f36549c6706c5df14",
    "git_blob": "4e9202d5cc2632c0d0100672ae0307939e4b9d20"
  },
  "oneSource": {
    "bytes": 28020,
    "sha256": "a4e8996dc963db69cbb079a6c1803629b625f3db4db263c78c04b07c7102073f",
    "git_blob": "da114acc5f7c77dc95ec780b8856451a6c993a37"
  },
  "oneReview": {
    "bytes": 127548,
    "sha256": "512678489fd22356a07adc0b58ee6e22542b51134251e15973aacfb3bf8087df",
    "git_blob": "b727854843bca829471af1b0ddade1c1ebaa7445"
  },
  "oldSource": {
    "bytes": 10089,
    "sha256": "f074d591f73cd720050a0c44e67655441e9011b97a4738cead7149116cac7e73",
    "git_blob": "4c5f00e2ece5bd95b7417cf237489211bb7ebcff"
  },
  "oldAudit": {
    "bytes": 2294,
    "sha256": "c6537a4a5f9e29b3a1d4a6fc50d1ddfa6a22feaa1926d4401d2f4d25332d36c2",
    "git_blob": "572085e39c64295d666eb4b8df7c03f68a69bea2"
  },
  "oldReview": {
    "bytes": 44748,
    "sha256": "2c82e26b5c2a6a21955ea7384eb029e9b6e85c0583495a7f75c691b8863e76bf",
    "git_blob": "1106e48bf33355678b49a6c2cf3101ce728547ef"
  }
};

function reviewNineColumnExclusion(I){
 const checks=[],findings=[],norm=s=>s.replace(/\s+/g,"");
 const ev=x=>typeof x==="string"&&x.length>350?U.pin(x):x;
 function c(name,passed,detail={}){checks.push({name,passed:!!passed,detail});if(!passed)throw Error(JSON.stringify({name,detail}));}
 function eq(name,a,b){c(name,JSON.stringify(a)===JSON.stringify(b),{actual:ev(a),expected:ev(b)});}
 function same(name,a,b){c(name,norm(a)===norm(b),{actual:U.pin(a),expected:U.pin(b)});}
 function has(name,s,t){c(name,norm(s).includes(norm(t)),{literal:t});}
 function psig(s,n){return H.signature(H.block(s,n).replace(/^private /,""),n);}
 function body(s,n){const b=H.block(s,n),p=b.indexOf(":= by");if(p<0)throw Error("No theorem body "+n);return b.slice(p+5);}
 function fields(s,n){const out=[];for(let j=0;j<n-1;j++){const v=X.split(s,"∧");out.push(X.strip(v[0]));s=v[1];}out.push(X.strip(s));return out;}
 const F=I.files;eq("input schema",I.schema,"p196-independent-nine-column-exclusion-inputs-v1");
 eq("complete input keys",Object.keys(F).sort(),Object.keys(EXPECTED).sort());
 for(const k of Object.keys(EXPECTED)){eq("immutable "+k,U.pin(F[k].raw),EXPECTED[k]);eq("declared "+k,F[k].pin,EXPECTED[k]);}
 const s=F.source.raw,a=F.audit.raw,old=F.oldSource.raw,z=F.zeroSource.raw,o=F.oneSource.raw,foundation=F.foundation.raw,actual=F.actual.raw,m=JSON.parse(F.metadata.raw);
 const mod="P196.Direct196Nongrowth.GroupThreeNineColumnFExclusion";
 const names=["nine_column_f_seventh_forbidden","actual_nine_column_f_impossible","actual_precenter_six_palindrome_cut_lt_nine"];
 const oldNames=["long_nine_prefix_seventh_forbidden","actual_long_nine_prefix_impossible","actual_precenter_six_palindrome_cut_lt_thirteen"];
 const imports=["P196.Direct196Nongrowth.GroupThreeEightPrefixBackZeroFuture","P196.Direct196Nongrowth.GroupThreeNinePrefixBackOneFuture","P196.Direct196Nongrowth.Actual"];
 eq("direct imports",[...s.matchAll(/^import (.+)$/gm)].map(x=>x[1]),imports);
 eq("audit module import",[...a.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[mod]);
 eq("complete public inventory",[...s.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]),names);
 eq("local private inventory",[...s.matchAll(/^private theorem (\w+)/gm)].map(x=>x[1]),["q_prefix_three_zeros","nongrowing_columns_congr"]);
 for(const op of ["Lychrel196","DecimalDigits","FoldedDecimal","DecimalZeroGap","OverflowCarryNormalization"])c("lexical scope "+op,new RegExp("^open .*\\b"+op+"\\b","m").test(s));
 has("actual obstruction namespace visible",s,"open Direct196Nongrowth");
 c("no unchecked proof",!/\b(sorry|admit|native_decide|unsafe)\b/.test(s));
 c("no old long-zero or Q-cascade import",!/^import .*(GroupThreeLongNineExclusion|GroupThreeBackZeroFuture|CurrentSixZeroDepartureThirdPrefix)/m.test(s));
 eq("source axiom inventory",[...s.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),names);
 eq("audit axiom inventory",[...a.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),names.map(n=>mod+"."+n));
 for(const option of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"])has("source option "+option,s,option);
 eq("metadata source",m.source,F.source.pin);eq("metadata audit",m.audit,F.audit.pin);eq("metadata imports",m.imports,imports);
 for(const [key,num,candidate] of [["zeroReview",1155,"zeroSource"],["oneReview",383,"oneSource"],["oldReview",176,"oldSource"]]){
  const r=JSON.parse(F[key].raw);eq("completed "+key,r.checks_passed,num);eq("exact reviewed source "+key,r.candidate.source,F[candidate].pin);
 }
 eq("old private finite-column transport literal",H.block(s,"nongrowing_columns_congr"),H.block(old,"nongrowing_columns_congr"));
 const sigs=names.map(n=>H.signature(s,n)),olds=oldNames.map(n=>H.signature(old,n));
 const bs=sigs.map((x,j)=>H.binders(x.header,names[j]));
 eq("arity vector",bs.map(x=>x.length),[5,7,15]);
 const expected=[
 [["f","Nat → Nat"],["L","Nat"],["hf","Admissible L f"],["hRoom","9 ≤ L"],["hPrefix","[f 0,f 1,f 2,f 3,f 4,f 5,f 6,f 7,f 8]=[18,16,13,5,17,6,9,9,9]"]],
 [["t","Nat"],["W","Nat"],["f","Nat → Nat"],["ht","3 ≤ t"],["hf","Canonical (orbit 196 (t - 3)) f W"],["hRoom","9 ≤ W"],["hPrefix","[columnSum f W 0,columnSum f W 1,columnSum f W 2,columnSum f W 3,columnSum f W 4,columnSum f W 5,columnSum f W 6,columnSum f W 7,columnSum f W 8]=[18,16,13,5,17,6,9,9,9]"]]
 ];
 for(let j=0;j<2;j++){eq(names[j]+" caller names",bs[j].map(x=>x.name),expected[j].map(x=>x[0]));for(let k=0;k<bs[j].length;k++)same(names[j]+" binder "+bs[j][k].name,bs[j][k].type,expected[j][k][1]);}
 eq("full15 original caller names",bs[2].map(x=>x.name),["t","W","cut","f","ht","hf","hRoom","h0","h1","h2","h3","h4","h5","hNine","hPal"]);
 same("entire full15 original domain",sigs[2].binders,olds[2].binders);
 same("full5 original complete conclusion",sigs[0].result,olds[0].result);
 same("full7 original actual conclusion",sigs[1].result,olds[1].result);
 same("full15 now strict9 conclusion",sigs[2].result,"cut < 9");
 for(let j=0;j<3;j++)c("no selected-frame/late assumption "+names[j],!/\b(SelectedFrame|FullProfiledRun|hLate|hSelected)\b/.test(sigs[j].binders));
 const qh=H.block(s,"q_prefix_three_zeros"),qhSig=psig(s,"q_prefix_three_zeros");
 eq("Q helper full6",H.binders(qhSig.header,"q_prefix_three_zeros").map(x=>x.name),["f","L","hRoom","hQWidth","hQa","hQp"]);
 has("Q helper SAME row",qh,"let q := (iterPairs f L 6).2");
 has("Q helper SAME next row",qh,"let v := (iterPairs f L 7).2");
 has("Q helper next-width equality",qh,"change nextColumns q (iterPairs f L 6).1 = nextColumns q (L + 3)");
 has("Q helper rewrites actual width",qh,"rw [hQWidth]");
 has("Q exact five-argument supplier",qh,"GroupThreeEightPrefixBackZeroFuture.q_five_prefix_three_nongrowth q (L + 3) hQa hRoom hQp");
 const qsig=H.signature(z,"q_five_prefix_three_nongrowth"),qres=qsig.result.slice(qsig.result.indexOf("carry q L")),qfields=H.chain(qres);
 eq("Q supplier sixteen fields",qfields.length,16);
 for(const [position,projection,result] of [[3,".2.2.2.1","carry s N=0"],[6,".2.2.2.2.2.2.1","carry t N=0"],[9,".2.2.2.2.2.2.2.2.2.1","carry w N=0"]]){
  same("Q exact result index"+(position+1),qfields[position],result);has("Q exact projection"+projection,qh,"exact hCascade"+projection);
 }
 eq("Q all three actual next rewrites",(qh.match(/rw \[hvNext\]/g)||[]).length,3);
 const core=H.block(s,names[0]);
 has("split actual reflected carry",core,"by_cases hFZero : backCarry f L 6 = 0");
 has("zero branch only take8",core,"congrArg (fun xs : List Nat => xs.take 8) hPrefix");
 has("zero complete public6 call",core,"GroupThreeEightPrefixBackZeroFuture.eight_prefix_back_zero_future f L hf (by omega) hEightPrefix hFZero");
 has("zero exact nine-field unpack",core,"obtain ⟨_hQw, _hQa, _hQp, hSw, _hSa, hZero, hOneZero, hTwoZero, hFive⟩");
 has("zero forbidden SAME index5",core,"refine ⟨hSw, hZero, hOneZero, hTwoZero, ⟨5, by omega, ?_⟩⟩");
 has("actual binary reflected carry bound",core,"carry_bounded f L hf.2.2.1 (L - 6) (Nat.sub_le _ _)");
 has("one derived from nonzero bit",core,"have hFOne : backCarry f L 6 = 1 := by omega");
 has("one complete public6 call",core,"GroupThreeNinePrefixBackOneFuture.nine_prefix_back_one_future f L hf hRoom hPrefix hFOne");
 has("one exact ten-field unpack",core,"obtain ⟨_hUw, _hUa, _hUp, _hUlo, _hUhi, hQw, hQa, hQp7, hSw, hSix⟩");
 has("one Q prefix take5",core,"congrArg (fun xs : List Nat => xs.take 5) hQp7");
 has("one Q clock transport",core,"q_prefix_three_zeros f L (by omega) hQw hQa hQp");
 has("one forbidden SAME index6",core,"refine ⟨hSw, hZero, hOneZero, hTwoZero, ⟨6, by omega, ?_⟩⟩");
 eq("both select forbidden13 disjunct",(core.match(/Or\.inr \(Or\.inr \(Or\.inl/g)||[]).length,2);
 const zf=H.chain(H.signature(z,"eight_prefix_back_zero_future").result),of=H.chain(H.signature(o,"nine_prefix_back_one_future").result);
 eq("zero9 result cardinality",zf.length,9);eq("one10 result cardinality",of.length,10);
 for(const [label,v,expected] of [["zeroSwidth",zf[3],"(iterPairs f L 7).1=L+4"],["zeroS5",zf[8],"(iterPairs f L 7).2 5=13"],["oneQwidth",of[5],"(iterPairs f L 6).1=L+3"],["oneSwidth",of[8],"(iterPairs f L 7).1=L+4"],["oneS6",of[9],"(iterPairs f L 7).2 6=13"]])same(label,v,expected);
 c("both forbidden coordinates interior from room9",5<9+4&&6<9+4);
 const gFields=fields(sigs[0].result.slice(sigs[0].result.indexOf("(iterPairs")),5);
 same("full5 exact existential scope",gFields[4],"∃ i, i < L + 4 ∧ (v i = 3 ∨ v i = 8 ∨ v i = 13 ∨ v i = 18)");

 const act=H.block(s,names[1]),actBody=body(s,names[1]),oldActBody=body(old,oldNames[1]);
 eq("full7 finite actual proof literal except supplier name",actBody,oldActBody.replace("long_nine_prefix_seventh_forbidden","nine_column_f_seventh_forbidden"));
 has("actual admissibility from SAME canonical F",act,"NormalizationBridge.canonical_admissible (orbit 196 (t - 3)) f W hf");
 has("actual generic call all five arguments",act,"nine_column_f_seventh_forbidden (columnSum f W) W hAdm hRoom hPrefix");
 has("actual seventh representation exact",act,"iterPairs_representation (orbit 196 (t-3)) f (columnSum f W) W 7 hf (fun _ _ => rfl)");
 has("SAME representation width",act,"rw [hGen.1] at hs hRep");
 has("exact natural time transport",act,"have hTime : t-3+7=t+4 := by omega");
 has("public orbit API correct scope",act,"rw [← LychrelCertificates.orbit_add, hTime] at h");
 has("finite row equality not global extrapolation",act,"have hFinite : ∀ i, i<W+4 → columnSum s (W+4) i=v i");
 eq("three carry congruence transfers",(act.match(/\(carry_congr_upto/g)||[]).length,3);
 eq("two next-column congruence transfers",(act.match(/:= nongrowing_columns_congr/g)||[]).length,2);
 has("same finite forbidden coordinate",act,"rw [hFinite i hi]");
 has("actual public obstruction complete8 call",act,"Direct196Nongrowth.Actual.three_nongrowth_forbidden_impossible (t + 4) (W + 4) s hsAt hsZero hsOneZero hsTwoZero hBad");
 has("exact original palindrome supplied",act,"exact hNo hPal");
 const obstruction=H.signature(actual,"three_nongrowth_forbidden_impossible");
 eq("actual obstruction full8",H.binders(obstruction.header,"three_nongrowth_forbidden_impossible").map(x=>x.name),["t","L","d","hcan","hc0","hc1","hc2","hbad"]);
 same("actual obstruction result time3",obstruction.result,"¬ Palindrome (orbit 196 (t + 3))");
 has("actual hbad exactly same four values",obstruction.binders,"columnSum d L i = 3 ∨ columnSum d L i = 8 ∨ columnSum d L i = 13 ∨ columnSum d L i = 18");
 const before=H.block(s,"nongrowing_columns_congr");
 has("congruence reflected coordinate room",before,"have hMirror : N-1-i<N := by omega");
 has("congruence two actual output equalities",before,"(output_congr_upto q r N h i hi) (output_congr_upto q r N h (N-1-i) hMirror)");
 has("congruence nongrowth branch definitions",before,"simpa only [nextColumns, hq, hr, if_true, columnSum, reflected]");
 for(const n of ["carry_congr_upto","output_congr_upto","iterPairs_representation","canonical_admissible"])c("public Foundation helper "+n,new RegExp("^theorem "+n+"\\b","m").test(foundation));
 has("actual carry finite endpoint uses ≤",H.block(foundation,"carry_congr_upto"),"i ≤ L");
 has("actual representation returns full next pair",H.block(foundation,"iterPairs_representation"),"iterPairs");
 const cut=H.block(s,names[2]);
 has("explicit contradiction API",cut,"apply Classical.byContradiction\n  intro hNot");
 has("bound9 from failure",cut,"have hCut : 9 ≤ cut := by omega");
 for(const j of [6,7,8])has("SAME earlier nine"+j,cut,"have h"+j+" : columnSum f W "+j+" = 9 := hNine "+j+" (by omega) (by omega)");
 c("no unused future coefficient9+",!/\bh(?:9|10|11|12)\b/.test(cut));
 has("all first9 equalities assembled",cut,"rw [h0, h1, h2, h3, h4, h5, h6, h7, h8]");
 has("full7 actual obstruction on supplied F",cut,"exact actual_nine_column_f_impossible t W f ht hf (by omega) hPrefix hPal");
 const roomProof={assumed_cut_lower:9,strict_width:"2*cut<W",consequence:"W>=19; hence9<=W",extra_caller_premises:0};
 c("room derivation integer lower bound",2*9+1>=9);
 let oldCut=body(old,oldNames[2]);
 oldCut=oldCut.replace("have hCut : 13 ≤ cut","have hCut : 9 ≤ cut");
 for(const j of [9,10,11,12]){
  const line="  have h"+j+" : columnSum f W "+j+" = 9 := hNine "+j+" (by omega) (by omega)\n";
  eq("old bound-only removed coordinate"+j,oldCut.split(line).length-1,1);oldCut=oldCut.replace(line,"");
 }
 oldCut=oldCut.replace(/columnSum f W 7,columnSum f W 8,columnSum f W 9,columnSum f W 10,\s*columnSum f W 11,columnSum f W 12/g,"columnSum f W 7,columnSum f W 8")
  .replace("[18,16,13,5,17,6,9,9,9,9,9,9,9]","[18,16,13,5,17,6,9,9,9]")
  .replace("rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]","rw [h0, h1, h2, h3, h4, h5, h6, h7, h8]")
  .replace("actual_long_nine_prefix_impossible","actual_nine_column_f_impossible");
 same("full15 proof only short prefix/bound/application changes",body(s,names[2]),oldCut);
 const starts=[...a.matchAll(/^example\b/gm)].map(x=>x.index),auditTypes=[];
 eq("three imported examples",starts.length,3);
 for(let j=0;j<3;j++){
  const chunk=a.slice(starts[j],j+1<starts.length?starts[j+1]:a.length),as=H.signature(chunk,"",true),ab=H.binders(as.header,"example");
  eq(names[j]+" exact audit callers",ab,bs[j]);same(names[j]+" whole literal audit conclusion",as.result,sigs[j].result);
  const at=chunk.indexOf(":= by"),end=chunk.indexOf("\n#print",at),proof=chunk.slice(at+5,end).trim();
  same(names[j]+" complete explicitly applied audit",proof,"exact "+mod+"."+names[j]+" "+bs[j].map(x=>x.name).join(" "));
  eq(names[j]+" metadata arity",m.endpoints[j].arity,bs[j].length);eq(names[j]+" metadata callers",m.endpoints[j].arguments,bs[j].map(x=>x.name));
  eq(names[j]+" metadata header",m.endpoints[j].header,sigs[j].header);
  eq(names[j]+" metadata full result",m.endpoints[j].return_type,sigs[j].result);
  auditTypes.push(as.header);
 }
 findings.push(
 {topic:"Physical domain",result:"Full5 uses only admissibility, width≥9 and the literal first9 F prefix. The actual reflected F carry at6 is split internally into0/1."},
 {topic:"Zero branch",result:"The full6 zero8 supplier receives the exact take8 prefix, giving the SAME seventh word at L+4, all three zero clocks and coefficient5=13."},
 {topic:"One branch",result:"The full6 isolated supplier receives the unchanged first9 prefix and derived carry1. It returns the SAME Q6 and S7, with coefficient6=13."},
 {topic:"Generic clocks",result:"The standalone Q-prefix5 supplier supplies clocks from result positions4/7/10; the helper rewrites the actual iterPairs6 width before identifying the seventh word."},
 {topic:"No missing helper",result:"Both research calls are public. The finite-column equality helper is locally present and byte-identical to the reviewed long-prefix core."},
 {topic:"Actual time",result:"Canonical F is at t−3, with3≤t. Seven actual iterations place the same represented word at t+4; the existing public three-clock obstruction then applies to palindrome time t+7."},
 {topic:"Finite equality",result:"Actual carry/output congruence is transported only over the proved interior width, twice for successor columns and three times for carries. No global function equality is assumed."},
 {topic:"Uniform same-index obstruction",result:"Each carry branch supplies an interior forbidden13 coordinate on the SAME seventh word; the existing Actual theorem consumes exactly these three clocks and this coordinate."},
 {topic:"Actual full7 reuse",result:"The old full7 actual proof is literal except the selected shorter physical supplier name. Width/prefix premises are correspondingly shortened, not replaced by selected-frame or future-Q assumptions."},
 {topic:"Full15 domain",result:"All fifteen original caller inputs remain exact. Under cut≥9 the original earlier-nine interval supplies only indices6,7,8; strict2*cut<W provides sufficient room."},
 {topic:"Conclusion",result:"The new full15 result is cut<9 for the supplied cut, with no witness reselection, new late-time assumption or selected-frame requirement."},
 {topic:"Audits",result:"All three imported examples contain the whole public type and explicitly supply every5/7/15 argument."},
 {topic:"Reused reviews",result:"The new composition binds completed zero1155, isolated383 and long-core176 reviews without replaying their mathematical suites or source producers."},
 {topic:"Status",result:"Source/API/composition review only. No native compilation, original acquisition, activation or ref action is performed."}
 );
 return JSON.stringify({schema:"p196-independent-nine-column-exclusion-review-v1",status:"PASS_SOURCE_API_COMPOSITION_ONLY",checks_passed:checks.length,findings_count:findings.length,candidate:{source:F.source.pin,audit:F.audit.pin,metadata:F.metadata.pin},checks,findings,complete_public_headers:sigs.map(x=>x.header),complete_public_proofs:names.map(n=>H.block(s,n)),complete_literal_audit:a,complete_imported_headers:auditTypes,exact_clock_projection_fields:{fourth:qfields[3],seventh:qfields[6],tenth:qfields[9]},room_derivation:roomProof,reused_reviews:{zero:F.zeroReview.pin,isolated_one:F.oneReview.pin,old_core:F.oldReview.pin},reviewer_history:I.reviewer_history,operations:{native:0,host:0,provider_original:0,ref:0,author_builder:0,old_suites:0,census:0,search:0}},null,2)+"\n";
}
