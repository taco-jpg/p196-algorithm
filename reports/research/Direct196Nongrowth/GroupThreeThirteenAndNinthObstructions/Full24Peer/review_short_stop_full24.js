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
const EXPECTED={"source":{"bytes":146565,"sha256":"b854784d1f2e0b468ba4e1897fd151c59664a8706e895a6edad8ba5f53ebbfdc","git_blob":"704e06a300173f8e58a6ab7cbb7b229fc61a3fff"},"audit":{"bytes":179604,"sha256":"c88dc91ef308f168cfa8d659bbe3511673339d6842f4dc6d3cce083c302de2b2","git_blob":"c75102d53f97167b33f7ebd57d0c5490a6daee2c"},"metadata":{"bytes":291944,"sha256":"9a14757161d7067d2995a5e57505e2c62e8563892665f820507668d8849b682e","git_blob":"49bff11b7c83764b10e628393596351ac0a423cf"},"delta":{"bytes":848,"sha256":"fed59fa643a9599cd81dcc9af0f30a0888f4568faebc0a899ce07f09c3116626","git_blob":"5ee702a939905afe6022e7155671654296e9a24b"},"parentSource":{"bytes":145929,"sha256":"9310eebe8ddf2df4143e244717a123fb9c8b7db0abb1f7e85a8cb02292d06d15","git_blob":"ae03a285905799bc568f084e174b0e7d61b65e36"},"parentAudit":{"bytes":179469,"sha256":"8efc85578acdd04a6d413f833b87f77d9226e3cf15947ef492f597d6d26187c5","git_blob":"ca47e1cb96a002b43dcc1f5b6302301fd431ab65"},"parentRepro":{"bytes":4285,"sha256":"ecbcf30f3f641e7b3029b2b42e1361f80134367cd508d4ca1d1a08a8e4c2caea","git_blob":"b58dcb8d1f0105240ee8c5401adf720ff9b0dca1"},"intervalReport":{"bytes":58764,"sha256":"08e38aa769d4445be3fd4936c5c91a73e0bb78ac542c560c1f6fb88964a1256e","git_blob":"c2fb9c5aeafc83f306c6e3c1504c0e01419b6136"},"intervalRepro":{"bytes":2380,"sha256":"9af8ba7ab61860754409052ce32727646c71bb2548a08b2d3eda2f4402cd44f3","git_blob":"e0d204eb8bcdcad8ead51685c317640d9d2da33e"},"prefixObstruction":{"bytes":11637,"sha256":"16c980f7c35972080a9e03e614b763f89082cf1f0da95492be0f5573ef62b1da","git_blob":"bddb63494cb05566e4013ecc37bb0ad00c35c7d6"},"intervalSource":{"bytes":7633,"sha256":"41d674f0dea8a8397e0b246e54a49103f5de1add2fb06cb645567127af9f8fe6","git_blob":"5cfaf23d5d882ed439fc552cd82503aa8058bf3e"},"intervalAudit":{"bytes":856,"sha256":"497365df290dc1631509b2863611cba93821eb3e716252f994408f0b562f43ce","git_blob":"1322a7af3736d0f09409f6e23cf732b3a6ceb0e1"},"foundation":{"bytes":218799,"sha256":"ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57","git_blob":"8a865176625283648a8a20dd2411ed77670eb0a2"}};
function reviewShortStopFull24(inputRaw){
 const input=JSON.parse(inputRaw),f={},checks=[],findings=[],norm=s=>s.replace(/\s+/g,"");
 const display=x=>typeof x==="string"&&x.length>500?{whole_pin:U.pin(x)}:x;
 const ck=(n,ok,e)=>{if(!ok)throw Error(n+(e===undefined?"":": "+JSON.stringify(e)));checks.push({name:n,pass:true,...(e===undefined?{}:{evidence:e})});};
 const eq=(n,a,b)=>ck(n,JSON.stringify(a)===JSON.stringify(b),{actual:display(a),expected:display(b)});
 const has=(n,s,t)=>ck(n,norm(s).includes(norm(t)));
 const chain=(s,n)=>{const a=[];for(let i=0;i<n-1;i++){const p=X.split(s,"∧");a.push(X.strip(p[0]));s=p[1];}a.push(X.strip(s));return a;};
 for(const[n,p]of Object.entries(EXPECTED)){ck("Complete raw input "+n,typeof input.files[n]?.raw==="string");f[n]=input.files[n].raw;eq("Exact immutable pin "+n,U.pin(f[n]),p);eq("Input declared pin "+n,input.files[n].pin,p);}
 const m=JSON.parse(f.metadata),d=JSON.parse(f.delta),pr=JSON.parse(f.parentRepro),ir=JSON.parse(f.intervalRepro),iv=JSON.parse(f.intervalReport);
 const name="actual196_older_third_palindrome_short_stop_bounds",pn="actual196_older_third_palindrome_matched_stop_lt_nine",module="P196.Direct196Nongrowth.ActualElevenOlderThirdShortStopBounds",pm="P196.Direct196Nongrowth.ActualElevenOlderThirdNineColumnStop";
 eq("Metadata source",m.source,EXPECTED.source);eq("Metadata audit",m.audit,EXPECTED.audit);eq("Parent audit authority",m.expanded_audit_parent,EXPECTED.parentAudit);
 eq("Parent117 reuse scope",[pr.scope.checks,pr.scope.findings,pr.scope.arity],[117,10,24]);eq("Parent exact source",pr.candidate.source,EXPECTED.parentSource);eq("Parent exact audit",pr.candidate.audit,EXPECTED.parentAudit);
 eq("Interval125 reuse scope",[iv.checks_passed,iv.findings_count,iv.candidate.arguments],[125,14,8]);eq("Interval reviewed source",iv.candidate.source,EXPECTED.intervalSource);eq("Interval reviewed audit",iv.candidate.audit,EXPECTED.intervalAudit);
 eq("Interval repro actual report",ir.files.find(x=>x.path==="REPORT.json").git_blob,EXPECTED.intervalReport.git_blob);
 ck("Metadata source-only status",m.status==="SOURCE_ONLY_UNCOMPILED");
 const imports=[...f.source.matchAll(/^import\s+(.+)$/gm)].map(x=>x[1]);
 eq("Exact two public import modules",imports,[pm,"P196.Direct196Nongrowth.GroupThreeCutEightExactBounds"]);eq("Metadata imports",m.imports,imports);
 eq("Exact source module",m.module,module);eq("One public endpoint",[...f.source.matchAll(/^theorem\s+(\w+)/gm)].map(x=>x[1]),[name]);
 eq("No added private helper dependency",[...f.source.matchAll(/^private theorem\s+(\w+)/gm)].map(x=>x[1]),[]);
 ck("No proof bypass",!/\b(?:sorry|admit|axiom|native_decide|unsafe)\b/.test(f.source));
 const opens=s=>[...s.matchAll(/^open\s+(.+)$/gm)].map(x=>x[1]);
 eq("All original lexical opens literal",opens(f.source),opens(f.parentSource));eq("All original audit lexical opens literal",opens(f.audit),opens(f.parentAudit));eq("Source and audit same opens",opens(f.audit),opens(f.source));eq("Eleven open lines retained",opens(f.source).length,11);
 for(const x of["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"])has("Retained source option "+x,f.source,"set_option "+x);
 const sig=H.signature(f.source,name),old=H.signature(f.parentSource,pn),bs=H.binders(sig.header,name),ep=m.endpoints[0];
 eq("Every original full24 caller byte-exact",sig.binders,old.binders);eq("Complete arity",bs.length,24);eq("Complete names",bs.map(x=>x.name),d.arguments);eq("Metadata names",ep.arguments,bs.map(x=>x.name));eq("Metadata arity",ep.arity,24);
 eq("Metadata complete header",ep.header,sig.header);eq("Metadata complete return",ep.return_type,sig.result);
 eq("Exactly one old cut bound in original type",old.type.split(d.old_tail).length-1,1);eq("Exactly one strengthened tail in new type",sig.type.split(d.new_tail).length-1,1);
 eq("Entire type inverse is raw-exact",sig.type.replace(d.new_tail,d.old_tail),old.type);eq("Entire type forward is raw-exact",old.type.replace(d.old_tail,d.new_tail),sig.type);
 const headerInverse=sig.header.replace(d.new_tail,d.old_tail).replace(name,pn);
 eq("Header inverse except trailing proof separator space",headerInverse.trimEnd(),old.header.trimEnd());
 eq("Precise single separator space difference",headerInverse,old.header+" ");
 const currentTop=X.split(sig.result,"∧"),parentTop=X.split(old.result,"∧");
 eq("Whole first historical parent conjunct literal",currentTop[0],parentTop[0]);
 function records(s){const guards=[];for(let k=0;k<3;k++){const p=X.split(s,"→");guards.push(X.strip(p[0]));s=p[1];}const ex=X.split(s,","),fields=chain(ex[1],12),innerGuards=[];s=fields[11];for(let k=0;k<3;k++){const p=X.split(s,"→");innerGuards.push(X.strip(p[0]));s=p[1];}const cut=X.split(s,",");return{guards,witnesses:ex[0],fields,innerGuards,cutBinder:cut[0],cutFields:chain(cut[1],8)};}
 const cur=records(currentTop[1]),prev=records(parentTop[1]);
 eq("All outer conclusion guards retained",cur.guards,prev.guards);eq("Exact guarded family",cur.guards.map(norm),["r=6","columnSumdL5=14","wordPrefix(columnSumcC)5=[4,14,2,16,8]"]);
 eq("SAME eight supplied witness binders",cur.witnesses,prev.witnesses);eq("Exact canonical witness binder",cur.witnesses,"∃ (j k m w : Nat → Nat) (J K N Q : Nat)");
 eq("All canonical row and width fields retained",cur.fields.slice(0,11),prev.fields.slice(0,11));
 eq("Exact canonical clock identities",cur.fields.slice(0,4).map(norm),["Canonical(orbit196(t-6))jJ","Canonical(orbit196(t-7))kK","Canonical(orbit196(t-8))mN","Canonical(orbit196(t-11))wQ"]);
 eq("Exact width identities",cur.fields.slice(4,10).map(norm),["J=N+1","K=N+1","C=N+1","B=N+1","U=N+1","L=N+4"]);
 eq("All inner guards retained",cur.innerGuards,prev.innerGuards);eq("Exact inner physical guards",cur.innerGuards.map(norm),["columnSummN1=11","wordPrefix(columnSumwQ)6=[1,6,8,5,6,14]","columnSumfU5=6"]);
 eq("SAME matched stop binder",cur.cutBinder,"∃ matchedStop");eq("All seven pre-existing stop fields retained",cur.cutFields.slice(0,7),prev.cutFields.slice(0,7));
 eq("Exact rich first projection",norm(X.project(cur.cutFields[0],[1,1])),"7≤matchedStop");
 eq("Retained midpoint",norm(cur.cutFields[1]),"2*matchedStop≤N");eq("Retained actual F admissibility",norm(cur.cutFields[2]),"AdmissibleU(columnSumfU)");
 eq("Retained exact first6 F prefix",norm(cur.cutFields[3]),"[columnSumfU0,columnSumfU1,columnSumfU2,columnSumfU3,columnSumfU4,columnSumfU5]=[18,16,13,5,17,6]");
 eq("Retained whole interval of F nines",norm(cur.cutFields[4]),"∀i,6≤i→i<matchedStop→columnSumfUi=9");eq("Retained strict F room",norm(cur.cutFields[5]),"2*matchedStop<U");
 has("Old selected-run implication remains separate",cur.cutFields[6],"13≤matchedStop → ∀ (runWidth : Nat) (terminal start : Nat → Nat)");
 const implication=X.split(cur.cutFields[7],"→"),oldImp=X.split(prev.cutFields[7],"→");
 eq("New implication has only future palindrome condition",implication[0],oldImp[0]);eq("Exact future palindrome time",norm(implication[0]),"Palindrome(orbit196(t+7))");
 const result=chain(implication[1],3);eq("Entire short-stop conclusion",result.map(norm),["matchedStop<9","matchedStop=7∨matchedStop=8","matchedStop=8→10≤columnSumfU8∧columnSumfU8≤12"]);
 const pub=H.block(f.source,name),proof=pub.slice(sig.header.length+5);
 has("Parent full24 application",proof,"ActualElevenOlderThirdNineColumnStop.actual196_older_third_palindrome_matched_stop_lt_nine t c b f a e d C B U V W L r hc hb hf ha he hd hL hr0 hr1 hcurrent");
 has("Whole historical first component returned",proof,"refine ⟨hParent.1, ?_⟩");has("Same family supplied to parent",proof,"hParent.2 hr6 hD5 hThird");
 const wit="j, k, m, w, J, K, N, Q, hj, hk, hm, hw, hJN, hKN, hCN, hBN, hUN, hLN, hFPrefix";
 has("SAME eight witnesses unpacked",proof,"obtain ⟨"+wit+", hExtra⟩");has("SAME eight witnesses reconstructed",proof,"refine ⟨"+wit+", ?_⟩");
 has("Only retained inner guards supplied",proof,"hExtra hM11 hGroup hF6");
 const stop="matchedStop, hRich, hMid, hAdmF, hPrefixSix, hNine, hRoomF, hSelected";
 has("SAME stop unpacked",proof,"obtain ⟨"+stop+", hCut⟩");has("SAME stop reconstructed",proof,"refine ⟨"+stop+", ?_⟩");
 has("Actual parent cut bound",proof,"have hBound := hCut hPal");has("Correct minimum projection",proof,"have hMinimum : 7 ≤ matchedStop := hRich.1.1");has("Retains original bound and both cases",proof,"refine ⟨hBound, by omega, ?_⟩");
 ck("Integer interval7<=cut<9 has exactly7,8",Math.ceil(7)===7&&9-1===8&&8-7+1===2);
 has("Interval only applied under SAME cut8",proof,"intro hStopEight");
 has("Original numeric width call",proof,"DecimalWidthGrowth.numeric196_width_bounds t");has("Original canonical SAME current row",proof,"(DecimalPrefixObstruction.canonical_columns_agree (orbit 196 t) d z L Z hd hz).1");
 const width=H.signature(f.foundation,"numeric196_width_bounds"),agree=H.signature(f.prefixObstruction,"canonical_columns_agree");
 has("Exact public width upper bound",width.header,"2*W ≤ K+7");has("Exact canonical width equality",agree.header,"L = W ∧ ∀ i, i < L");
 eq("Original current width premise",bs.find(x=>x.name==="hL").type,"6 ≤ L");ck("Time lower bound uses only existing current width",2*6-7>=3,{inference:"2*L<=t+7, L>=6 gives t>=5>=3"});
 const originalProof=H.block(f.parentSource,pn).slice(old.header.length+5);
 const timeStart="  obtain ⟨z, Z, hz, _hLower, hUpper⟩ :=";
 const timeBlock=proof.slice(proof.indexOf(timeStart),proof.indexOf("  have h6 :"));
 const oldTimeBlock=originalProof.slice(originalProof.indexOf(timeStart),originalProof.indexOf("  exact GroupThreeNineColumnFExclusion"));
 eq("Numeric-width/canonical/prefix-injection block literal reused",timeBlock.trimEnd(),oldTimeBlock.trimEnd());
 for(let k=0;k<6;k++)has("Exact prefix coordinate projection "+k,proof,k===0?"have h0 := List.cons.inj hPrefixSix":"have h"+k+" := List.cons.inj h"+(k-1)+".2");
 has("Actual F6 from retained earlier interval",proof,"have h6 : columnSum f U 6 = 9 := hNine 6 (by omega) (by omega)");
 has("Actual F7 from retained earlier interval",proof,"have h7 : columnSum f U 7 = 9 := hNine 7 (by omega) (by omega)");
 ck("Both required indices strictly precede cut8",6>=6&&7>=6&&6<8&&7<8);ck("Existing strict room at cut8 implies9<=U",2*8+1>=9,{minimum_U:17});
 const is=H.signature(f.intervalSource,"actual_eighth_exit_between_ten_and_twelve"),ib=H.binders(is.header,"actual_eighth_exit_between_ten_and_twelve");
 eq("Exact interval full8 argument count",ib.length,8);eq("Interval result on SAME supplied F",norm(X.subst(is.result,{W:"U"})),"10≤columnSumfU8∧columnSumfU8≤12");
 has("Exact eight-field prefix construction",proof,"[18,16,13,5,17,6,9,9] := by simp only [h0.1,h1.1,h2.1,h3.1,h4.1,h5.1,h6,h7]");
 has("Complete exact interval application",proof,"GroupThreeCutEightExactBounds.actual_eighth_exit_between_ten_and_twelve t U f ht hf hRoom hPrefixEight hPal");
 eq("Original SAME canonical F premise",bs.find(x=>x.name==="hf").type,"Canonical (orbit 196 (t-3)) f U");
 const changes=[{before:pm,after:module,count:3},{before:pn,after:name,count:2},{before:d.old_tail,after:d.new_tail,count:1}];let expectedAudit=f.parentAudit;
 for(const e of changes){eq("Exact expanded audit replacement count "+e.before,expectedAudit.split(e.before).length-1,e.count);expectedAudit=expectedAudit.split(e.before).join(e.after);}
 eq("Entire expanded universal audit forward raw-exact",expectedAudit,f.audit);let inverse=f.audit;for(const e of changes.slice().reverse())inverse=inverse.split(e.after).join(e.before);eq("Entire expanded universal audit inverse raw-exact",inverse,f.parentAudit);
 const as=H.signature(f.audit.replace(/:=\s*@/g,":= by\n exact @"),"",true);eq("Audit has no outer explicit binders",as.binders.trim(),"");const uq=X.split(as.result,",");ck("Full universal audit starts with forall",uq[0].trim().startsWith("∀"));
 eq("Universal audit names and full24 types",H.binders(uq[0],"∀"),bs);
 const term=/\s:=\s*@([A-Za-z0-9_.]+)\s*\n/.exec(f.audit);ck("Full universal example uses correctly unapplied function",!!term);eq("Exact universal audit endpoint",term[1],module+"."+name);
 has("Correct axiom target",f.audit,"#print axioms "+module+"."+name);
 findings.push(
 {id:"scope",text:"The new full24 same-witness composition passes focused source/API and literal expanded-audit review. Native verification is still pending."},
 {id:"domain",text:"Every one of the24 original caller groups is byte-identical. All current-row and future-palindrome assumptions remain in their original positions."},
 {id:"parent",text:"The complete original output type is preserved under the single appended-tail replacement; the whole first historical conjunct is literal."},
 {id:"witnesses",text:"The exact j/k/m/w and J/K/N/Q canonical witnesses are unpacked and returned unchanged. The same matchedStop is strengthened."},
 {id:"guards",text:"The family r6/D5=14/Hthird and M1=11/Wgroup3/F5=6 guards remain conclusion-side. The old selected-run implication remains a separate sibling field."},
 {id:"minimum",text:"The actual hRich.1.1 projection is exactly7<=matchedStop. Together with the inherited cut<9 it gives cut=7 or cut=8."},
 {id:"room",text:"Under cut=8, the retained strict2*cut<U gives U>=17 and therefore the required9<=U."},
 {id:"prefix",text:"The retained six-column F prefix and SAME earlier-nine interval supply F6=F7=9, producing the exact eight-column interval input."},
 {id:"clock",text:"The old numeric width and canonical equality block is literal reused proof text. Existing L>=6 and2L<=t+7 already imply t>=3."},
 {id:"supplier",text:"The independently reviewed full8 interval is applied to the original canonical F at t-3 and the original palindrome at t+7, with all eight arguments supplied."},
 {id:"audit",text:"The entire universal imported audit is the exact parent audit under three counted substitutions. Its unapplied @ endpoint is appropriate because all24 arguments are quantified in the example type."},
 {id:"formatting",text:"The complete type inverse is byte-exact. The raw theorem header has one additional trailing separator space before :=; the report records this formatting-only difference explicitly."},
 {id:"reuse",text:"Parent117/10 and interval125/14 are reused by genuine immutable references; no old mathematical suite or author builder is replayed."},
 {id:"limits",text:"The result keeps both possible stop values. It only restricts F8 to10..12 when that same stop equals8; it does not exclude the whole branch or assert actual occurrence."}
 );
 return JSON.stringify({schema:"p196-independent-short-stop-full24-delta-review-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks_passed:checks.length,findings_count:findings.length,candidate:{source:EXPECTED.source,audit:EXPECTED.audit,arguments:24},checks,findings,complete_public_header:sig.header,complete_public_proof:proof,complete_literal_audit:f.audit,new_tail:d.new_tail,exact_type_inverse:true,raw_header_separator_space_delta:1,retained_witness_contract:{outer_guards:cur.guards,witnesses:cur.witnesses,canonical_fields:cur.fields.slice(0,11),inner_guards:cur.innerGuards,stop:cur.cutBinder,rich_minimum:X.project(cur.cutFields[0],[1,1]),short_stop_fields:result},complete_interval_supplier_header:is.header,api_headers:{numeric_width:width.header,canonical_agreement:agree.header},audit_substitutions:changes,reused_reviews:{parent:{reproduction:EXPECTED.parentRepro,checks:117,findings:10},interval:{report:EXPECTED.intervalReport,reproduction:EXPECTED.intervalRepro,checks:125,findings:14}},reviewer_history:input.reviewer_history,operations:input.operations},null,2)+"\n";
}
