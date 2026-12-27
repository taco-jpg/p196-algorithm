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
    "bytes": 49902,
    "sha256": "61f8b0f282ce94ac6d9ca2b0cf7663f85da07045cd4c3d2113f531a26bc3f499",
    "git_blob": "19147a9642417e7457ad230704cc157212655db8"
  },
  "audit": {
    "bytes": 2789,
    "sha256": "3bd73254975e6505ef940f865eaf026e4bc6402a069ffe5451a7da304ebddf03",
    "git_blob": "5322959381c85968ddeb639c61974b488bb95725"
  },
  "metadata": {
    "bytes": 6722,
    "sha256": "0590b654717dc0c418df4e20955823995ad1069c997a095c1d17ad69cb5cf789",
    "git_blob": "8a563bc91d1771ae2b45c602f30f6cf04180faef"
  },
  "ledger": {
    "bytes": 6048,
    "sha256": "497cfc3953c7df35585ca50673fa2d84bc427caaa92e1669281b65c336e15190",
    "git_blob": "efa1e85e3f58fe3d83caece24cb36790ef5d0c1e"
  },
  "packet": {
    "bytes": 8741,
    "sha256": "f10d228fe3e1e77f0da58f07048a7d7a07701bb30aef92bda9108128f8474d83",
    "git_blob": "1c934bbef918a0f1f9afb9a57a7c72e5e48d15a9"
  },
  "foundation": {
    "bytes": 218799,
    "sha256": "ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57",
    "git_blob": "8a865176625283648a8a20dd2411ed77670eb0a2"
  },
  "donor": {
    "bytes": 57752,
    "sha256": "534278de14eb4e8037002cc381d7ef97ca933fd3f8f771731d2f7bbedaaa6f62",
    "git_blob": "b395abde067d5cc9df15b336e2e87f4f709b3a21"
  },
  "priorReview": {
    "bytes": 160612,
    "sha256": "90fbe0fbe54e867de932d5c3b5fd85be276d351022288361e242c0518db4fad4",
    "git_blob": "cf5639094bf38848a20913314833816302f1098c"
  },
  "priorReproduction": {
    "bytes": 4111,
    "sha256": "1580c238139f5e2c33cea7216759d05babad63226e32bec62420e257be6a2b55",
    "git_blob": "043ee0caf9f2f24de35575d2d287518062fff3ba"
  },
  "history": {
    "bytes": 2976,
    "sha256": "0be43c8c3ac58c9417766d0f96dbfd1cd8454f44a29eaa72e7eae0066d156e25",
    "git_blob": "f2d59386d435146163ee8a94f00bf838b5249e57"
  }
};

function reviewEightPrefixZero(I){
 const checks=[],findings=[],norm=s=>s.replace(/\s+/g,"");
 const compact=x=>typeof x==="string"&&x.length>300?U.pin(x):x;
 function c(name,passed,detail={}){checks.push({name,passed:!!passed,detail});if(!passed)throw Error(JSON.stringify({name,detail}));}
 function eq(name,a,b){c(name,JSON.stringify(a)===JSON.stringify(b),{actual:compact(a),expected:compact(b)});}
 function same(name,a,b){c(name,norm(a)===norm(b),{actual:U.pin(a),expected:U.pin(b)});}
 function has(name,s,t){c(name,norm(s).includes(norm(t)),{literal:t});}
 function psig(s,n){return H.signature(H.block(s,n).replace(/^private /,""),n);}
 const F=I.files;
 eq("input schema",I.schema,"p196-independent-eight-prefix-zero-inputs-v1");
 eq("source-only status",I.status,"SOURCE_ONLY_UNCOMPILED");
 eq("raw input inventory",Object.keys(F).sort(),Object.keys(EXPECTED).sort());
 for(const k of Object.keys(EXPECTED).sort()){eq("immutable "+k,U.pin(F[k].raw),EXPECTED[k]);eq("declared pin "+k,F[k].pin,EXPECTED[k]);}
 const s=F.source.raw,a=F.audit.raw,foundation=F.foundation.raw,donor=F.donor.raw;
 const meta=JSON.parse(F.metadata.raw),packet=JSON.parse(F.packet.raw),ledger=JSON.parse(F.ledger.raw),prior=JSON.parse(F.priorReview.raw);
 const mod="P196.Direct196Nongrowth.GroupThreeEightPrefixBackZeroFuture";
 const pub=["q_five_prefix_three_nongrowth","q_fourteen_prefix_three_nongrowth","eight_prefix_back_zero_future"];
 const primitives=["back_bit","back_step","back_high","back_small","back_nine_step","growing_balance","nongrowing_balance"];
 const frameSpecs=[
 {name:"frame_F_eight",prefix:[18,16,13,5,17,6,9,9],low:[0,1,1,1,0,1,0,0,0],back:[1,1,1,0,1,0,0,0],clock:1,out:[9,16,11,9,13,14,15,18],minimum:8,special:["hBack6"]},
 {name:"frame_A_eight",prefix:[9,16,11,9,13,14,15,18],low:[0,0,1,1,1,1,1,1,1],back:[1,1,1,1,1,1,1,1],clock:1,out:[10,6,9,2,4,9,11,15],minimum:8,special:[]},
 {name:"frame_E_eight",prefix:[10,6,9,2,4,9,11,15],low:[0,1,0,0,0,0,0,1,1],back:[1,0,0,0,0,1,1,1],clock:1,out:[1,7,15,11,6,14,1,8],minimum:8,special:[]},
 {name:"frame_D_eight",prefix:[1,7,15,11,6,14,1,8],low:[0,0,0,1,1,0,1,0,0],back:[0,0,1,1,0,1,0,0],clock:0,out:[2,15,11,3,14,8,3],minimum:8,special:[]},
 {name:"frame_U_seven",prefix:[2,15,11,3,14,8,3],low:[0,0,1,1,0,1,0,0],back:[0,1,1,0,1,0,0,1],clock:0,out:[5,11,3,8,8,17,7],minimum:8,special:["hTail"]},
 {name:"frame_R_seven",prefix:[5,11,3,8,8,17,7],low:[0,0,1,0,0,0,1,0],back:[0,1,0,0,0,1,0],clock:0,out:[11,2,7,16,17,14],minimum:7,special:[]},
 {name:"frame_Q_five",prefix:[11,2,7,16,17],low:[0,1,0,0,1,1],back:[1,0,0,1,1],clock:1,out:[2,4,9,14,15],minimum:5,special:[]},
 {name:"frame_S_five",prefix:[2,4,9,14,15],low:[0,0,0,0,1,1],back:[0,0,1,1,1],clock:0,out:[4,9,9,9],minimum:5,special:[]}
 ];
 const privateNames=[...primitives,...frameSpecs.map(x=>x.name),"frame_T_bounded","frame_W_small"];
 eq("exact Foundation import",[...s.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.Foundations.LychrelDigitSums"]);
 eq("literal audit import",[...a.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[mod]);
 eq("three public endpoints",[...s.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]),pub);
 eq("seventeen local private helpers",[...s.matchAll(/^private theorem (\w+)/gm)].map(x=>x[1]),privateNames);
 for(const o of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"]){has("source control "+o,s,o);has("audit control "+o,a,o);}
 for(const [label,raw] of [["source",s],["audit",a]])has(label+" reflected namespace",raw,"open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization");
 c("no unchecked proof primitive",!/\b(sorry|admit|native_decide|unsafe)\b/.test(s));
 c("no unbound Foundation alias",!/^import P196\.Direct196Nongrowth\.Foundation$/m.test(s));
 c("no prior research module import",!/^import P196\.Direct196Nongrowth\./m.test(s));
 eq("source axiom requests",[...s.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),pub);
 eq("audit axiom requests",[...a.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),pub.map(x=>mod+"."+x));
 for(const [label,o] of [["packet",packet],["metadata",meta]]){eq(label+" source",o.source,F.source.pin);eq(label+" audit",o.audit,F.audit.pin);}
 eq("metadata arities",meta.arguments,[5,5,6]);
 eq("immutable pending author label",packet.status,"SOURCE_ONLY_UNCOMPILED; INDEPENDENT_REVIEW_PENDING");
 eq("prior927 identity",F.priorReview.pin.git_blob,"cf5639094bf38848a20913314833816302f1098c");eq("prior927 count",prior.summary.checks,927);eq("prior927 complete row count",prior.checks.length,927);
 for(const n of primitives)eq("literal primitive "+n,H.block(s,n),H.block(donor,n));
 const api={
 carry_bounded:"∀ i, i ≤ L → carry q i ≤ 1",
 folded_carry_transition:"carry q (i + 1) = (q i + carry q i) / 10 ∧ carry q (L - i) = (q i + carry q (L - 1 - i)) / 10",
 back_column_equation:"backOutput q L i + 10 * backCarry q L i = q i + backCarry q L (i + 1)",
 next_column_overflow_outer:"nextColumns q L 0 + 10 * carry q 1 = q 0 + 1",
 next_column_overflow_interior:"nextColumns q L i + 10 * (carry q (i + 1) + carry q (L - i + 1)) = q i + q (i - 1) + carry q i + carry q (L - i)",
 next_column_no_overflow:"nextColumns q L i + 10 * (carry q (i + 1) + carry q (L - i)) = 2 * q i + carry q i + carry q (L - 1 - i)",
 admissible_next:"Admissible (nextWidth q L) (nextColumns q L)"
 };
 for(const [n,r] of Object.entries(api))has("exact public Foundation "+n,H.block(foundation,n),r);
 has("actual iteration definition",H.block(foundation,"iterPairs"),"(nextWidth prev.2 prev.1, nextColumns prev.2 prev.1)");
 const frameEvidence=[];
 for(const f of frameSpecs){
  const b=H.block(s,f.name),sig=psig(s,f.name),bs=H.binders(sig.header,f.name);
  eq(f.name+" inputs",bs.map(x=>x.name),["q","L","hq","hL","hp",...f.special]);
  same(f.name+" admissible",bs[2].type,"Admissible L q");same(f.name+" room",bs[3].type,f.minimum+" ≤ L");
  same(f.name+" full prefix",bs[4].type,"["+f.prefix.map((_,j)=>"q "+j).join(",")+"]=["+f.prefix.join(",")+"]");
  has(f.name+" admissibility API",b,"NormalizationBridge.admissible_next q L hq");
  has(f.name+" width substitution",b,"rw [hWidth] at he");
  has(f.name+" clock value",b,"have hClock : carry q L = "+f.clock);
  has(f.name+" clock from reflected0",b,"simpa only [backCarry, Nat.sub_zero] using hb0");
  eq(f.name+" clock equality",f.clock,f.back[0]);
  has(f.name+" actual width",b,"have hWidth : nextWidth q L = "+(f.clock?"L + 1":"L"));
  has(f.name+" width branch",b,f.clock?"exact if_neg (by omega)":"exact if_pos hClock");
  has(f.name+" low0",b,"have hl0 : carry q 0 = 0 := rfl");
  for(let j=0;j<f.prefix.length;j++){
   has(f.name+" projection"+j,b,"congrArg (fun xs : List Nat => xs["+j+"]?.getD 0) hp");
   has(f.name+" coefficient"+j,b,"have hp"+j+" : q "+j+" = "+f.prefix[j]);
   eq(f.name+" low arithmetic"+j,Math.floor((f.prefix[j]+f.low[j])/10),f.low[j+1]);
   has(f.name+" actual low"+(j+1),b,"have hl"+(j+1)+" : carry q "+(j+1)+" = "+f.low[j+1]);
   has(f.name+" low specialization"+j,b,"change (q "+j+" + carry q "+j+") / 10 = "+f.low[j+1]);
   has(f.name+" low substitutions"+j,b,"rw [hp"+j+", hl"+j+"]");
  }
  for(let j=0;j<f.back.length;j++){
   has(f.name+" actual back"+j,b,"have hb"+j+" : backCarry q L "+j+" = "+f.back[j]);
   if(j<f.prefix.length&&f.prefix[j]>=10){
    eq(f.name+" high back arithmetic"+j,Math.floor(f.prefix[j]/10),f.back[j]);has(f.name+" high back route"+j,b,"back_high q L "+j+" hq (by omega) (by omega)");
   }else if(j<f.prefix.length&&f.prefix[j]<=8){
    eq(f.name+" small back arithmetic"+j,Math.floor((f.prefix[j]+1)/10),f.back[j]);has(f.name+" small back route"+j,b,"back_small q L "+j+" hq (by omega) (by omega)");
   }else if(f.name==="frame_F_eight"&&j===6){
    same("F actual seed",bs[5].type,"backCarry q L 6 = 0");has("F seed literal",b,"have hb6 : backCarry q L 6 = 0 := hBack6");
   }else if(f.name==="frame_F_eight"&&j===7){
    has("F reverse nine6",b,"(back_nine_step q L 6 hq (by omega) hp6).symm.trans hb6");eq("F back6/7",f.back[6],f.back[7]);
   }else if(f.name==="frame_U_seven"&&j===7){
    same("U tail lower bound",bs[5].type,"16 ≤ q 7");has("U tail high7",b,"back_high q L 7 hq (by omega) (by omega)");
   }else{
    eq(f.name+" back-nine equality"+j,f.back[j],f.back[j+1]);has(f.name+" actual nine-step"+j,b,"(back_nine_step q L "+j+" hq (by omega) hp"+j+").trans hb"+(j+1));
   }
  }
  const equations=[];
  for(let j=0;j<f.out.length;j++){
   let lhs,rhs;has(f.name+" output"+j,b,"have hy"+j+" : nextColumns q L "+j+" = "+f.out[j]);
   if(f.clock&&j===0){
    lhs=f.out[0]+10*f.low[1];rhs=f.prefix[0]+1;has(f.name+" outer API",b,"next_column_overflow_outer q L hq.1 hClock");has(f.name+" outer substitutions",b,"rw [hl1, hp0] at he");
   }else if(f.clock){
    lhs=f.out[j]+10*(f.low[j+1]+f.back[j-1]);rhs=f.prefix[j]+f.prefix[j-1]+f.low[j]+f.back[j];
    has(f.name+" growing call"+j,b,"growing_balance q L "+j+" hq (by omega) (by omega) hClock");
    has(f.name+" growing literal indices"+j,b,"change nextColumns q L "+j+" + 10 * (carry q "+(j+1)+" + backCarry q L "+(j-1)+") = q "+j+" + q "+(j-1)+" + carry q "+j+" + backCarry q L "+j+" at he");
    has(f.name+" growing substitutions"+j,b,"rw [hp"+j+", hp"+(j-1)+", hl"+(j+1)+", hb"+(j-1)+", hl"+j+", hb"+j+"] at he");
   }else{
    lhs=f.out[j]+10*(f.low[j+1]+f.back[j]);rhs=2*f.prefix[j]+f.low[j]+f.back[j+1];
    has(f.name+" nongrowing call"+j,b,"nongrowing_balance q L "+j+" hq (by omega) hClock");
    has(f.name+" nongrowing literal indices"+j,b,"change nextColumns q L "+j+" + 10 * (carry q "+(j+1)+" + backCarry q L "+j+") = 2 * q "+j+" + carry q "+j+" + backCarry q L "+(j+1)+" at he");
    has(f.name+" nongrowing substitutions"+j,b,"rw [hp"+j+", hl"+(j+1)+", hb"+j+", hl"+j+", hb"+(j+1)+"] at he");
   }
   eq(f.name+" independent balance"+j,lhs,rhs);equations.push({index:j,output:f.out[j],lhs,rhs});
  }
  const l=ledger.frames.find(x=>x.name===f.name);c(f.name+" ledger member",!!l);
  for(const k of ["prefix","low","back","clock","out"])eq(f.name+" ledger "+k,l[k],f[k]);
  eq(f.name+" ledger room",l.minimum_width,f.minimum);
  has(f.name+" complete output declaration",sig.result,"["+f.out.map((_,j)=>"nextColumns q L "+j).join(",")+"]=["+f.out.join(",")+"]");
  frameEvidence.push({...f,actual_equations:equations,complete_private_header:sig.header,proof_pin:U.pin(b)});
 }

 const d=H.block(s,"frame_D_eight"),sf=H.block(s,"frame_S_five"),t=H.block(s,"frame_T_bounded"),w=H.block(s,"frame_W_small");
 has("D actual free-tail equation",d,"change nextColumns q L 7 + 10 * (carry q 8 + backCarry q L 7) = 2 * q 7 + carry q 7 + backCarry q L 8 at he");
 has("D tail fixed substitutions only",d,"rw [hp7, hl8, hb7, hl7] at he");
 eq("D tail constant",2*8+0-10*(0+0),16);has("D only lower tail claim",psig(s,"frame_D_eight").result,"16 ≤ nextColumns q L 7");
 has("S actual free-fifth equation",sf,"change nextColumns q L 4 + 10 * (carry q 5 + backCarry q L 4) = 2 * q 4 + carry q 4 + backCarry q L 5 at he");
 has("S fifth fixed substitutions only",sf,"rw [hp4, hl5, hb4, hl4] at he");has("S actual free reflected bit",sf,"have hb5 := back_bit q L 5 hq");
 eq("S fifth lower bound",2*15+1-20,11);eq("S fifth upper bound",2*15+1+1-20,12);
 const tb=H.binders(psig(s,"frame_T_bounded").header,"frame_T_bounded");
 eq("T actual six inputs",tb.map(x=>x.name),["q","L","hq","hL","hp","h4"]);
 same("T only fifth interval",tb[5].type,"11≤q 4 ∧ q 4≤12");has("T admissibility API",t,"NormalizationBridge.admissible_next q L hq");
 for(let j=1;j<=4;j++){has("T actual low"+j,t,"have hl"+j+" : carry q "+j+"=0");has("T low formula"+j,t,"change (q "+(j-1)+"+carry q "+(j-1)+")/10=0");}
 has("T low5 bounded division",t,"change (q 4+carry q 4)/10=1");has("T low5 interval retained",t,"rw [hl4]\n    omega");
 has("T actual back4 high",t,"back_high q L 4 hq (by omega) (by omega)");
 for(let j=3;j>=1;j--)has("T reflected-nine"+j,t,"(back_nine_step q L "+j+" hq (by omega) hp"+j+").trans hb"+(j+1));
 has("T actual back0 small",t,"back_small q L 0 hq (by omega) (by omega)");
 for(let j=0;j<4;j++){
  has("T output9 declaration"+j,t,"have hy"+j+" : nextColumns q L "+j+"=9");
  has("T next literal equation"+j,t,"change nextColumns q L "+j+"+10*(carry q "+(j+1)+"+backCarry q L "+j+")=2*q "+j+"+carry q "+j+"+backCarry q L "+(j+1)+" at he");
  eq("T independent output balance"+j,9+10*(j===0?0:1),2*(j===0?4:9)+1);
 }
 has("T fifth exact equation",t,"change nextColumns q L 4+10*(carry q 5+backCarry q L 4)=2*q 4+carry q 4+backCarry q L 5 at he");
 has("T fifth leaves coefficient variable",t,"rw [hl5,hb4,hl4] at he");has("T actual bit bound",t,"have hb5 := back_bit q L 5 hq");
 eq("T fifth lower bound",2*11-20,2);eq("T fifth upper bound",2*12+1-20,5);
 same("W only small fifth premise",H.binders(psig(s,"frame_W_small").header,"frame_W_small")[5].type,"q 4≤5");
 has("W actual back4 small",w,"back_small q L 4 hq (by omega) (by omega)");
 for(let j=3;j>=0;j--)has("W reflected-nine"+j,w,"(back_nine_step q L "+j+" hq (by omega) hp"+j+").trans hb"+(j+1));
 has("W actual nongrowing clock",w,"simpa only [backCarry,Nat.sub_zero] using hb0");has("W exact nongrowing width",w,"exact if_pos hClock");
 const headers=[],bodies=[],auditTypes=[];
 const expectedBinders=[
 [["q","Nat → Nat"],["L","Nat"],["hq","Admissible L q"],["hL","5≤L"],["hp","[q 0,q 1,q 2,q 3,q 4]=[11,2,7,16,17]"]],
 [["q","Nat → Nat"],["L","Nat"],["hq","Admissible L q"],["hL","6≤L"],["hp","[q 0,q 1,q 2,q 3,q 4,q 5]=[11,2,7,16,17,14]"]],
 [["f","Nat → Nat"],["L","Nat"],["hf","Admissible L f"],["hL","8≤L"],["hp","[f 0,f 1,f 2,f 3,f 4,f 5,f 6,f 7]=[18,16,13,5,17,6,9,9]"],["hBack6","backCarry f L 6=0"]]
 ];
 const examples=[...a.matchAll(/^example\s*:\s*/gm)];eq("three complete universal examples",examples.length,3);
 for(let i=0;i<pub.length;i++){
  const name=pub[i],sig=H.signature(s,name),bs=H.binders(sig.header,name),e=meta.endpoints[i];
  eq(name+" binder names",bs.map(x=>x.name),expectedBinders[i].map(x=>x[0]));
  for(let j=0;j<bs.length;j++)same(name+" binder "+bs[j].name,bs[j].type,expectedBinders[i][j][1]);
  const universal="∀ "+sig.binders.trim()+", "+sig.result,st=examples[i].index+examples[i][0].length,en=a.indexOf(":= @",st);
  c(name+" audit terminator",en>=st);
  const atype=a.slice(st,en).trim(),pe=a.indexOf("\n#print",en),proof=a.slice(en+4,pe).trim();
  same(name+" whole literal universal audit",atype,universal);eq(name+" whole function proof",proof,mod+"."+name);
  eq(name+" metadata name",e.fully_qualified_name,mod+"."+name);eq(name+" metadata arity",e.arguments,bs.length);
  eq(name+" metadata callers",e.argument_names,bs.map(x=>x.name));
  same(name+" metadata header",e.header,sig.header);same(name+" metadata universal type",e.complete_type,universal);
  c(name+" no extra actual/tail domain",!/\b(Canonical|Palindrome|orbit|SelectedFrame|FullProfiledRun|matchedStop|cut)\b/.test(sig.binders));
  headers.push(sig.header);bodies.push(H.block(s,name));auditTypes.push(atype);
 }
 const q5=bodies[0],q14=bodies[1],main=bodies[2],q5result=H.signature(s,pub[0]).result;
 const q5fields=H.chain(q5result.slice(q5result.indexOf("carry q L")));eq("Q5 sixteen fields",q5fields.length,16);
 same("Q5 fourth field S clock",q5fields[3],"carry s N=0");same("Q5 seventh field T clock",q5fields[6],"carry t N=0");same("Q5 tenth field W clock",q5fields[9],"carry w N=0");
 has("Q5 actual first frame",q5,"frame_Q_five q L hq hL hp");
 has("Q5 actual second frame",q5,"frame_S_five s (L+1) hS (by omega) hSPrefix");
 has("Q5 actual bounded T",q5,"frame_T_bounded t (L+1) hT (by omega) hTPrefix hT4");
 has("Q5 actual bounded W",q5,"frame_W_small w (L+1) hW (by omega) hWPrefix hW4");
 has("Q5 all sixteen witnesses",q5,"exact ⟨hQGrow,hwQ,hS,hSNg,hwS,hT,hTNg,hwT,hW,hWNg,hwW,hSPrefix,hTPrefix,hT4,hWPrefix,hW4⟩");
 same("Q14 whole Q5 result retained",H.signature(s,pub[1]).result,q5result+" ∧ s 5=13");
 has("Q14 take5",q14,"congrArg (fun xs : List Nat => xs.take 5) hp");
 has("Q14 complete public5 call",q14,"q_five_prefix_three_nongrowth q L hq (by omega) hFive");
 has("Q14 growing fifth equation",q14,"change s 5+10*(carry q 6+backCarry q L 4)=q 5+q 4+carry q 5+backCarry q L 5 at he");
 has("Q14 exact substitutions",q14,"rw [hp5,hp4,hl6,hb4,hl5,hb5] at he");eq("Q14 S5 arithmetic",14+17+1+1-20,13);
 const qlow=[0,1,0,0,1,1,1],qp=[11,2,7,16,17,14];
 for(let j=0;j<6;j++){eq("Q14 actual low arithmetic"+j,Math.floor((qp[j]+qlow[j])/10),qlow[j+1]);has("Q14 literal low"+j,q14,"change (q "+j+"+carry q "+j+")/10="+qlow[j+1]);}
 for(const j of [4,5])has("Q14 reflected high"+j,q14,"back_high q L "+j+" hq (by omega) (by omega)");

 const aliases=[["a","nextColumns f L"],["e","nextColumns a (L+1)"],["d","nextColumns e (L+2)"],["u","nextColumns d (L+3)"],["r","nextColumns u (L+3)"],["q","nextColumns r (L+3)"],["s","nextColumns q (L+3)"]];
 for(const [n,v] of aliases)has("SAME alias "+n,main,"let "+n+" := "+v);
 const calls=["frame_F_eight f L hf hL hp hBack6","frame_A_eight a (L+1) hA (by omega) hAPrefix","frame_E_eight e (L+2) hE (by omega) hEPrefix","frame_D_eight d (L+3) hD (by omega) hDPrefix","frame_U_seven u (L+3) hU (by omega) hUPrefix hU7","frame_R_seven r (L+3) hR (by omega) hRPrefix","q_fourteen_prefix_three_nongrowth q (L+3) hQ (by omega) hQPrefix"];
 for(let j=0;j<calls.length;j++)has("exact frame call"+j,main,calls[j]);
 has("A exact width",main,"have hwA : nextWidth a (L+1)=L+2 := hwA0");
 has("E exact width",main,"have hwE : nextWidth e (L+2)=L+3 := hwE0");
 has("Q exact width",main,"have hwQ : nextWidth q (L+3)=L+4 := hwQ0");
 has("SAME sixth iterate",main,"have hSix : iterPairs f L 6=(L+3,q)");
 has("sixth recurrence",main,"simp only [iterPairs,hwF,hwA,hwE,hwD,hwU,hwR]");
 has("SAME seventh iterate",main,"have hSeven : iterPairs f L 7=(L+4,s)");
 has("seventh recurrence",main,"simp only [iterPairs,hwF,hwA,hwE,hwD,hwU,hwR,hwQ]");
 has("both iterate rewrites",main,"rw [hSix,hSeven]");
 has("all nine result witnesses",main,"exact ⟨rfl,hQ,hQPrefix,rfl,hS,hSNg,hTNg,hWNg,hS5⟩");
 const mainFields=H.chain(H.signature(s,pub[2]).result);eq("nine main result fields",mainFields.length,9);
 same("main Q-width",mainFields[0],"(iterPairs f L 6).1=L+3");same("main S-width",mainFields[3],"(iterPairs f L 7).1=L+4");
 same("main S admissible",mainFields[4],"Admissible (L+4) (iterPairs f L 7).2");same("main S5=13",mainFields[8],"(iterPairs f L 7).2 5=13");
 const widths=[0],clocks=[1,1,1,0,0,0,1,0,0,0];for(const k of clocks)widths.push(widths.at(-1)+k);
 eq("sixth offset",widths[6],3);eq("seventh offset",widths[7],4);eq("last three clocks",clocks.slice(7),[0,0,0]);eq("ledger full clock",ledger.clock,clocks);
 c("no diagnostic import/evaluation",!/\b(ANALYZE|DIAGNOSTIC|native_decide)\b/.test(s));
 findings.push(
 {topic:"Scope",result:"Foundation-only module, full3 endpoints with5,5,6 callers. The principal domain contains actual admissibility, width≥8, eight fixed F coefficients and backF6=0."},
 {topic:"Primitive reuse",result:"Seven private primitives are literal b395 copies; prior927 review is bound without replaying its suite or diagnostic analysis."},
 {topic:"Fixed frames",result:"Eight new prefix frames are independently checked against actual low/back recurrences and column balances. Literal indices are specialized before omega."},
 {topic:"No tail premise",result:"No F coefficient8 is supplied. Actual D7=8 gives U7=16+backD8≥16, sufficient for the U reflected carry at7."},
 {topic:"Bounded fifth",result:"Q-prefix5 gives T4=11+backS5∈[11,12] and W4=2*T4+backT5−20≤5. Thus four W nines propagate backward carry0, with no selected fixed T4/W4 value."},
 {topic:"Clock API",result:"Q-prefix5 returns Q growth followed by three nongrowth clocks. The4th,7th,10th result projections used by consumers are exact."},
 {topic:"Forbidden coefficient",result:"Q-prefix6 retains the whole sixteen-field Q-prefix5 result and adds S5=13 from Q4=17,Q5=14 and actual carry values."},
 {topic:"SAME rows",result:"Seven nextColumns aliases are derived from the supplied F. Exact widths identify iterPairs6=Q at L+3 and iterPairs7=S at L+4."},
 {topic:"Complete result",result:"The full6 endpoint returns both widths, admissibility, Q-prefix6, all three later zero clocks and S5=13."},
 {topic:"Audits",result:"Three imported examples state the complete universal public types and use the fully qualified theorem function; no explicit caller is left unapplied."},
 {topic:"Scope/API",result:"Actual Foundation import path and reflected namespaces are exact. All private research helpers are local."},
 {topic:"Room",result:"All fixed coordinates lie strictly inside the displayed widths; derived offsets supply later room. No13-column tail is introduced."},
 {topic:"Historical labels",result:"The immutable author pending-peer label is preserved. New source review is not native compilation or admission."},
 {topic:"Operations",result:"Only fixed-prefix arithmetic and source/type transport checks run. No author builder, old suite, diagnostic census, graph/search, host/native, provider-original or ref action."}
 );
 return JSON.stringify({schema:"p196-independent-eight-prefix-zero-review-v1",status:"PASS_SOURCE_MATH_API_ONLY",checks_passed:checks.length,findings_count:findings.length,candidate:{source:F.source.pin,audit:F.audit.pin,metadata:F.metadata.pin},checks,findings,complete_public_headers:headers,complete_public_proofs:bodies,complete_literal_audit:a,complete_imported_types:auditTypes,fixed_frame_evidence:frameEvidence,bounded_tail_equations:{D_to_U:"U7=16+backD8",S_to_T:"T4=11+backS5",T_to_W:"W4=2*T4+backT5-20; 11<=T4<=12"},same_iterates:{aliases,clocks,width_offsets:widths},reused_prior_review:F.priorReview.pin,reviewer_history:I.reviewer_history,operations:{native:0,host:0,provider_original:0,ref:0,author_builder:0,old_suite:0,diagnostic_analysis:0,model_search:0}},null,2)+"\n";
}
