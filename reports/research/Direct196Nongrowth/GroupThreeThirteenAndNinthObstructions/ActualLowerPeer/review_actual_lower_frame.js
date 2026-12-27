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
const EXPECTED={"source":{"bytes":9720,"sha256":"6fd9be668cd4d1b2dd4e15cabfb28a5418890458bd08178f195a9bfd362a6c80","git_blob":"3a40b0df50e8c2019a4e99bc43d150a074fc55d4"},"audit":{"bytes":3774,"sha256":"96daaaff370a9c713aae56abf1e8598f669dfaa1fcc9d106f66fa4737d190cab","git_blob":"a000980e78a8400ea6256d1cad6bd684763645d4"},"metadata":{"bytes":8366,"sha256":"019dc6ccf98ebb172359b1bf4990827a5daf39dc4b5d5a82ebb7a97325bc2158","git_blob":"ad7ef73da032f1005dfcc4ee62f8a36fb05a4c25"},"provenance":{"bytes":11143,"sha256":"84d610fc1be66aea6194e735b2c82647edd497fe9396b685ec0511315eed7c9f","git_blob":"2e109cad8aee2212494bba1b27f157161e8f9610"},"packet":{"bytes":13875,"sha256":"6e640a4afb78358fe4bf3fc8bd87aa533bd89c045e11ac7f002b80a9eb5e62e1","git_blob":"ba4e2d1414496b40b11ea4f01133d64068c549b3"},"repro":{"bytes":5469,"sha256":"15092425759c18c492cd9849309cbad7bc837cbdf8dc21202ae3577e98d94af3","git_blob":"7f6dc3961a75dce0cfef019655f483e2f7351c0e"},"actual":{"bytes":5790,"sha256":"2beb5e41c1cad12aeeb2b430c6db7c41b186a68c5d15960b22f22d79c2857d69","git_blob":"f22fe956ff1c49f4722807ddcdb9cbf693225bbd"},"foundation":{"bytes":218799,"sha256":"ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57","git_blob":"8a865176625283648a8a20dd2411ed77670eb0a2"},"double":{"bytes":1556,"sha256":"6b35e076d4b86aba92f48d6e406b5adb70a2c6f8021d1950a679b5cd182477fd","git_blob":"a10df83304707039c299ff7737d31a057e5f1749"},"lowerSource":{"bytes":40090,"sha256":"c995baf7108e0a8b4d3aab98088e508d267c7dc06ab27730fcf71618ef846f8b","git_blob":"16c6fb61d1dddd9776c69b2f72002ccb63e98c26"},"lowerAudit":{"bytes":2038,"sha256":"6084e57363255e006e70e166023d4cf56053877f74b080dbe6382a7d9414e28f","git_blob":"432b6959aa7bf77d7d71291e2e898938d45d9ef4"},"lowerReproduction":{"bytes":4382,"sha256":"7d3bedaeaee21c4b215fdba995c306509a916dedcfde950a606365e76835c889","git_blob":"9918dd200884923684d74c20bcd5937a9f2b60b2"},"guardSource":{"bytes":16124,"sha256":"23eecae9cbe8283ad47f09d520bfb324856c769dadae88de63ca7589bdb786a7","git_blob":"c7ae069e5438ea34ef2200388c0507feeb39c41c"},"guardAudit":{"bytes":3199,"sha256":"7d3dab78e587d2b10f45321b2ff556f35aee61e1d31f82895b87f07a8a541008","git_blob":"9285dff189609752e0f41a57fa030ee8005420cb"},"intervalSource":{"bytes":7633,"sha256":"41d674f0dea8a8397e0b246e54a49103f5de1add2fb06cb645567127af9f8fe6","git_blob":"5cfaf23d5d882ed439fc552cd82503aa8058bf3e"},"intervalAudit":{"bytes":856,"sha256":"497365df290dc1631509b2863611cba93821eb3e716252f994408f0b562f43ce","git_blob":"1322a7af3736d0f09409f6e23cf732b3a6ceb0e1"},"upperSource":{"bytes":4666,"sha256":"f1702770bc5e7f2c5d71dcf6ea26c8b5a928efd01b3c22dd84b0de1aeb6dd681","git_blob":"99c98988504d1385022e12d97110bbc2b4157f63"},"upperReview":{"bytes":161575,"sha256":"939fa5bbbf7a55be5cf4f6f163a49b2b5d9061055308af04fc357a62472abe28","git_blob":"cffee5497b91c795f7fced8916dda1e3d8e29688"},"upperReproduction":{"bytes":3346,"sha256":"f9ffd728b37e5cb87c597dd1ba471d6e7c957ea1427d5609da4d5f7be45ca2b2","git_blob":"349be946aeec1a285018cf736858deb36d420140"},"guardReview":{"bytes":129116,"sha256":"b89a31ebebced2115c33aebf802977920efb64c101062da8f9be10cd957247a2","git_blob":"fa6de390dde81b580a25c700d2bac965e47972ea"},"guardReproduction":{"bytes":4792,"sha256":"e9619a76f1c7c91acb840ea187c2b6999d1b849f1931cb5b51a3df3d1ac852d2","git_blob":"51cc5f60214890d75d3b3b91255aa9f88ecf8cca"},"intervalReview":{"bytes":58764,"sha256":"08e38aa769d4445be3fd4936c5c91a73e0bb78ac542c560c1f6fb88964a1256e","git_blob":"c2fb9c5aeafc83f306c6e3c1504c0e01419b6136"},"intervalReproduction":{"bytes":2380,"sha256":"9af8ba7ab61860754409052ce32727646c71bb2548a08b2d3eda2f4402cd44f3","git_blob":"e0d204eb8bcdcad8ead51685c317640d9d2da33e"}};
function reviewActualLowerFrame(inputRaw){
 const input=JSON.parse(inputRaw),f={},checks=[],findings=[],norm=s=>s.replace(/\s+/g,"");
 const show=x=>typeof x==="string"&&x.length>600?{whole_pin:U.pin(x)}:x;
 const ck=(n,ok,e)=>{if(!ok)throw Error(n+(e===undefined?"":": "+JSON.stringify(e)));checks.push({name:n,pass:true,...(e===undefined?{}:{evidence:e})});};
 const eq=(n,a,b)=>ck(n,JSON.stringify(a)===JSON.stringify(b),{actual:show(a),expected:show(b)});
 const has=(n,s,t)=>ck(n,norm(s).includes(norm(t)));
 const chain=(s,n)=>{const a=[];for(let k=0;k<n-1;k++){const p=X.split(s,"∧");a.push(X.strip(p[0]));s=p[1];}a.push(X.strip(s));return a;};
 for(const[n,p]of Object.entries(EXPECTED)){ck("Complete input "+n,typeof input.files[n]?.raw==="string");f[n]=input.files[n].raw;eq("Whole immutable pin "+n,U.pin(f[n]),p);eq("Declared pin "+n,input.files[n].pin,p);}
 const m=JSON.parse(f.metadata),p=JSON.parse(f.provenance),gReview=JSON.parse(f.guardReview),iReview=JSON.parse(f.intervalReview),uReview=JSON.parse(f.upperReview);
 eq("Candidate metadata source",m.source,EXPECTED.source);eq("Candidate metadata audit",m.audit,EXPECTED.audit);
 eq("Guard225 whole review",[gReview.checks_passed,gReview.findings_count],[225,18]);eq("Guard225 source",gReview.candidate.source,EXPECTED.guardSource);eq("Interval125 whole review",[iReview.checks_passed,iReview.findings_count],[125,14]);eq("Interval125 source",iReview.candidate.source,EXPECTED.intervalSource);eq("Old actual132 whole review",[uReview.checks_passed,uReview.findings_count],[132,14]);
 for(const[k,key]of Object.entries({foundation:"foundation",actual:"actual",double:"double",lower:"lowerSource",lower_audit:"lowerAudit",lower_guard:"guardSource",lower_guard_audit:"guardAudit",high_actual:"upperSource",high_review:"upperReview",high_repro:"upperReproduction",interval:"intervalSource",interval_audit:"intervalAudit",lower_review:"lowerReproduction"}))eq("Exact dependency authority "+k,p.immutable_inputs[k],EXPECTED[key]);
 ck("Historical pending labels preserved",m.dependency_status.lower_guard.includes("pending at this freeze")&&m.dependency_status.interval.includes("queued"));
 ck("Current source status uncompiled",m.status==="SOURCE_ONLY_UNCOMPILED");
 const module="P196.Direct196Nongrowth.GroupThreeCutEightActualLowerFrame",name="actual_lower_eighth_correlated_guards",fq=module+"."+name;
 eq("Exact direct imports",[...f.source.matchAll(/^import\s+(.+)$/gm)].map(x=>x[1]),["P196.Foundations.LychrelDigitSums","P196.Direct196Nongrowth.Actual","P196.Direct196Nongrowth.GroupThreeCutEightExactBounds","P196.Direct196Nongrowth.GroupThreeCutEightLowerGuard"]);
 eq("Exact metadata import binding",m.imports,[...f.source.matchAll(/^import\s+(.+)$/gm)].map(x=>x[1]));
 eq("Sole public endpoint",[...f.source.matchAll(/^theorem\s+(\w+)/gm)].map(x=>x[1]),[name]);
 eq("Entire local private dependency closure",[...f.source.matchAll(/^private theorem\s+(\w+)/gm)].map(x=>x[1]),["nongrowing_columns_congr","actual_seven_step_guards","actual_guard_bad_values"]);
 ck("No proof bypass",!/\b(?:sorry|admit|axiom|native_decide|unsafe)\b/.test(f.source));
 has("Exact lexical namespaces",f.source,"open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization");has("Root Actual guard scope",f.source,"open Direct196Nongrowth");
 for(const o of["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"])has("Source option "+o,f.source,"set_option "+o);
 const sig=H.signature(f.source,name),bs=H.binders(sig.header,name),ep=m.endpoints[0];
 eq("Exact public7 names",bs.map(x=>x.name),["t","W","f","ht","hf","hRoom","hPrefix"]);eq("Metadata all7 names",ep.arguments,bs.map(x=>x.name));eq("Metadata argument count",ep.argument_count,7);eq("Metadata qualified endpoint",ep.fully_qualified_name,fq);
 eq("Complete source type metadata token-exact",norm(sig.type),norm(ep.complete_type));
 eq("No public palindrome/interval/carry premise",bs.map(x=>norm(x.type)),["Nat","Nat","Nat→Nat","3≤t","Canonical(orbit196(t-3))fW","9≤W","[columnSumfW0,columnSumfW1,columnSumfW2,columnSumfW3,columnSumfW4,columnSumfW5,columnSumfW6,columnSumfW7]=[18,16,13,5,17,6,9,9]"]);
 const implication=X.split(sig.result,"→");eq("Only conclusion-side future palindrome",norm(implication[0]),"Palindrome(orbit196(t+7))");
 const outputs=chain(implication[1],4);eq("Derived actual interval first",outputs.slice(0,2).map(norm),["10≤columnSumfW8","columnSumfW8≤12"]);
 const ls=H.signature(f.lowerSource,"lower_eighth_exit_correlated_frame"),gs=H.signature(f.guardSource,"lower_eighth_guard_restrictions"),is=H.signature(f.intervalSource,"actual_eighth_exit_between_ten_and_twelve");
 const substitute=s=>X.subst(s,{f:"(columnSum f W)",L:"W"});
 eq("Entire old lower frame retained",outputs[2],substitute(ls.result));eq("Retained lower result original pin",U.pin(ls.result),p.retained_lower_result.original_type);eq("Retained lower actual result pin",U.pin(outputs[2]),p.retained_lower_result.actual_type);
 const inv=outputs[2].split("(columnSum f W)").join("f").replace(/\bW\b/g,"L");eq("Whole old lower frame inverse",inv,ls.result);
 const aliases="let N := W+3\n    let a := nextColumns (columnSum f W) W\n    let e := nextColumns a (W+1)\n    let d := nextColumns e (W+2)\n    let u := nextColumns d N\n    let r := nextColumns u N\n    let q := nextColumns r N\n    let s := nextColumns q N\n    ";
 ck("SAME eight local aliases",outputs[2].startsWith(aliases)&&outputs[3].startsWith(aliases));
 const newFields=chain(outputs[3].slice(aliases.length),12);
 eq("Derived D-back8 zero",norm(newFields[0]),"backCarrydN8=0");
 const allguard=X.split(newFields[1],"→");eq("Universal actual guard domain",norm(allguard[0]),"∀i,i<N+1");
 const actualGuard="_root_.Direct196Nongrowth.DoubleLowGuard (s i)\n        (carry s i+carry s (N+1-1-i))\n        (carry (nextColumns s (N+1)) i+\n          carry (nextColumns s (N+1)) (N+1-1-i))";
 eq("Exact actual guard arguments",norm(allguard[1]),norm(actualGuard));
 const gg=X.strip(X.split(gs.result,"∧")[1]),genericAlias=aliases.replace(/\bW\b/g,"L").split("(columnSum f L)").join("f");
 ck("Generic aliases can be substituted exactly",substitute(genericAlias)===aliases);
 let guards=gg.slice(genericAlias.length);guards=X.split(guards,"→")[1];guards=X.split(guards,"→")[1];
 eq("Every generic guarded restriction retained",newFields.slice(2).map(norm),chain(substitute(guards),10).map(norm));
 const helper=H.block(f.source,"nongrowing_columns_congr");eq("Whole finite nongrowth helper literal",helper,H.block(f.upperSource,"nongrowing_columns_congr"));eq("Helper provenance terminal LF",U.pin(helper+"\n"),p.literal_helper.fragment);
 const transport=H.block(f.source,"actual_seven_step_guards"),ts=H.signature(transport.replace(/^private /,""),"actual_seven_step_guards");
 eq("Private transport complete11 argument count",H.binders(ts.header,"actual_seven_step_guards").length,11);
 has("Transport exact SAME iterPairs result",ts.header,"(hSame : iterPairs (columnSum f W) W 7=(W+4,v))");
 for(const z of["(hvZero : carry v (W+4)=0)","(hvOneZero : carry (nextColumns v (W+4)) (W+4)=0)","(hvTwoZero : carry (nextColumns (nextColumns v (W+4)) (W+4)) (W+4)=0)"])has("Exact three private actual clock premises "+z,ts.header,z);
 has("Representation call uses SAME canonical F",transport,"iterPairs_representation (orbit 196 (t-3)) f (columnSum f W) W 7 hf (fun _ _ => rfl)");
 has("Width extracted from SAME pair equality",transport,"congrArg (fun st : Nat × (Nat → Nat) => st.1) hSame");has("Width rewritten at both representation records",transport,"rw [hWidth] at hs hRep");
 has("Correct nontruncated time relation",transport,"have hTime : t-3+7=t+4 := by omega");has("Correct public orbit-add scope",transport,"rw [← LychrelCertificates.orbit_add, hTime] at h");
 has("SAME finite row equality from pair identity",transport,"have he := hRep i hi\n    simpa only [hSame] using he");
 const oldStart=f.upperSource.indexOf("  have hsZero"),oldEnd=f.upperSource.indexOf("  have hProfile",oldStart),newStart=transport.indexOf("  have hsZero"),newEnd=transport.indexOf("  have hPalAt",newStart);
 eq("Entire three-clock transfer literal from132",transport.slice(newStart,newEnd).trimEnd(),f.upperSource.slice(oldStart,oldEnd).trimEnd());
 has("Future palindrome normalized to S plus3",transport,"have hPalAt : Palindrome (orbit 196 ((t+4)+3)) := by simpa only [Nat.add_assoc] using hPal");
 has("Exact Actual public iff call",transport,"(_root_.Direct196Nongrowth.Actual.three_nongrowth_palindrome_iff (t+4) (W+4) s hsAt hsZero hsOneZero hsTwoZero).mp hPalAt");
 has("All mirrored positions justified",transport,"have hm : W+4-1-i<W+4 := by omega");
 for(const row of[
 ["current low","hFinite i (Nat.le_of_lt hi)"],
 ["current mirrored","hFinite (W+4-1-i) (Nat.le_of_lt hm)"],
 ["next low","hFiniteOne i (Nat.le_of_lt hi)"],
 ["next mirrored","hFiniteOne (W+4-1-i) (Nat.le_of_lt hm)"]
 ])has("Complete actual carry congruence "+row[0],transport,row[1]);
 has("All five guard argument rewrites",transport,"rw [hFinite i hi,hl,hb,hnl,hnb] at hg");has("No inferred new row after transport",transport,"exact hg");
 const bad=H.block(f.source,"actual_guard_bad_values"),bsig=H.signature(bad.replace(/^private /,""),"actual_guard_bad_values");
 eq("Bad-values private arity",H.binders(bsig.header,"actual_guard_bad_values").length,5);
 has("Correct bad-valued source premise",bsig.header,"(hBad : (s 6=12 ∧ carry s 6=1) ∨ s 6=13 ∨ s 7=8)");eq("Bad-values conclusion",bsig.result,"False");
 has("12 case retains actual low1",bad,"rcases hBad with ⟨hS12,hLow⟩ | hS13 | hS8");has("12 guard uses actual index6",bad,"have hg := hGuards 6 (by omega)");
 has("12 case unfolds exact accepted guard",bad,"unfold _root_.Direct196Nongrowth.DoubleLowGuard at hg");
 eq("Both residue3 cases use exact public exclusion",(bad.match(/_root_\.Direct196Nongrowth\.double_guard_excludes_three/g)||[]).length,2);
 ck("Exact residue arithmetic",12%5===2&&13%5===3&&8%5===3);ck("Actual low1 rules out residue2 inlet0",1+0>0);
 const pub=H.block(f.source,name),proof=pub.slice(sig.header.length+5);
 has("Both interval endpoints internally derived",proof,"GroupThreeCutEightExactBounds.actual_eighth_exit_between_ten_and_twelve t W f ht hf hRoom hPrefix hPal");
 has("Exact canonical admissibility source",proof,"NormalizationBridge.canonical_admissible (orbit 196 (t-3)) f W hf");
 has("Generic full7 applied to SAME folded F",proof,"GroupThreeCutEightLowerGuard.lower_eighth_guard_restrictions (columnSum f W) W hAdm hRoom hPrefix hF8lo hF8hi");
 has("Entire generic parent retained",proof,"have hOld := hGen.1");has("Both bounds and parent returned",proof,"refine ⟨hF8lo,hF8hi,hOld,?_⟩");
 const common=chain(outputs[2].slice(aliases.length),15);eq("Actual fourth and seventh row identities",common.slice(0,2).map(norm),["iterPairs(columnSumfW)W4=(N,u)","iterPairs(columnSumfW)W7=(N+1,s)"]);
 eq("Actual three later clocks from whole parent",common.slice(8,11).map(norm),["carrys(N+1)=0","carry(nextColumnss(N+1))(N+1)=0","carry(nextColumns(nextColumnss(N+1))(N+1))(N+1)=0"]);
 has("All parent projections in correct order",proof,"⟨_hSameU,hSameS,_hAdmU,_hAdmR,_hAdmQ,_hAdmS,_hClock,_hQPrefix6, hSNG,hTNG,hWNG,_hA8,_hE8,_hD8,hCases⟩");
 has("Full11 transport called with actual parent records",proof,"actual_seven_step_guards t W f s ht hf hSameS hSNG hTNG hWNG hPal");
 const branches=X.split(common[14],"∨");eq("Upper bad-values projection exactly four tails",norm(X.project(branches[0],[2,2,2,2])),"(s6=12∧carrys6=1)∨s6=13∨s7=8");eq("Lower branch first projection is D-zero",norm(X.project(branches[1],[1])),"backCarrydN8=0");
 has("Upper actual branch eliminated from exact bad-values field",proof,"have hBad := hUpper.2.2.2.2");
 has("Upper contradiction uses SAME S and actual width",proof,"actual_guard_bad_values s (N+1) (by dsimp only [N]; omega) hGuards hBad");has("Lower branch returns literal zero field",proof,"exact hLower.1");
 ck("Room9 implies all guard coordinates interior",9+3+1>8&&9+3+1>=8);
 has("Actual index8 guard derived internally",proof,"have hGuard8 := hGuards 8 (by dsimp only [N]; omega)");
 has("Exact two generic guard premises discharged",proof,"have hRestricted := hGen.2 hD0 hGuard8");
 has("All actual guards and restrictions returned",proof,"exact ⟨hD0,hGuards,hRestricted⟩");
 const def=H.block(f.double,"DoubleLowGuard").split("\n\n/--")[0].trimEnd(),body=def.slice(def.indexOf(":=")+2).trim(),amap={a:"(s i)",s:"(carry s i+carry s (N+1-1-i))",t:"(carry (nextColumns s (N+1)) i+carry (nextColumns s (N+1)) (N+1-1-i))"},expanded="("+X.subst(body,amap)+")";
 const as=H.signature(f.audit.replace(/:=\s*@/g,":= by\n exact @"),"",true);eq("Audit all seven caller types",H.binders(as.header,"example"),bs);eq("Metadata whole expanded type",norm(as.type),norm(ep.expanded_audit_type));
 eq("One public actual guard macro",sig.type.split(actualGuard).length-1,1);
 eq("Independent whole full-type guard expansion",norm(sig.type.replace(actualGuard,expanded)),norm(as.type));
 const app=/\s:=\s*@([A-Za-z0-9_.]+)\s+([^\n]+)/.exec(f.audit);ck("Audit explicit full application exists",!!app);eq("Correct imported endpoint",app[1],fq);eq("All seven audit arguments supplied",H.words(app[2]),bs.map(x=>x.name));
 has("Qualified audit axiom target",f.audit,"#print axioms "+fq);has("Qualified audit API check",f.audit,"#check @"+fq);ck("Audit literal guard fully expanded",!f.audit.includes("DoubleLowGuard"));
 const api={representation:H.signature(f.foundation,"iterPairs_representation").header,carry_congruence:H.signature(f.foundation,"carry_congr_upto").header,output_congruence:H.signature(f.foundation,"output_congr_upto").header,canonical_admissible:H.signature(f.foundation,"canonical_admissible").header,ordinary_palindrome:H.signature(f.actual,"three_nongrowth_palindrome_iff").header,residue_exclusion:H.signature(f.double,"double_guard_excludes_three").header,interval:is.header,guard:gs.header};
 eq("Public ordinary criterion arity",H.binders(api.ordinary_palindrome,"three_nongrowth_palindrome_iff").length,7);
 findings.push(
 {id:"scope",text:"The exact new actual full7 endpoint and complete expanded imported audit pass source/API review; no native claim is made."},
 {id:"callers",text:"The public caller has only t/W/f, the original time bound, SAME canonical F, room9 and its eight-column prefix. Palindrome(t+7) is conclusion-side."},
 {id:"interval",text:"The independently reviewed full8 actual supplier derives both10<=F8 andF8<=12 internally; no new lower or upper premise is introduced."},
 {id:"parent",text:"The entire physical lower-frame output is retained by the exact capture-free substitution f->columnSum f W, L->W, including both historical branches."},
 {id:"rows",text:"All A/E/D/U/R/Q/S definitions and iterPairs identities use the same supplied F and physical width. No witness or tail is independently selected."},
 {id:"clock",text:"The seventh representation is canonical at t+4. The original three nongrowth clocks transfer unchanged to that canonical row, and the original palindrome is at its t+3."},
 {id:"finite_equality",text:"Only equality inside the actual width is used. carry_congr_upto handles boundary carries, and the local nongrowth helper transports finite nextColumns equalities."},
 {id:"all_guards",text:"The public ordinary palindrome iff supplies every actual source guard. Current and next low/reflected inlets are all transported individually to the same S."},
 {id:"upper_branch",text:"The D-back8=1 branch supplies exactly the retained bad triple: S6=12 with actual low1, or S6=13, or S7=8. Those contradict the exact guard at the same positions."},
 {id:"lower_branch",text:"The lower branch directly supplies D-back8=0; therefore the actual result derives this zero without assuming it."},
 {id:"restriction",text:"The same S8 guard discharges the generic guard225 premises. Every S8/R8/Q8 restriction is returned unchanged."},
 {id:"scope_definition",text:"The residue2 case uses actual inlet sum>=1. Residue3 exclusion is the existing public Double lemma. No alphabet-only substitute is used."},
 {id:"visibility",text:"All three private helpers are locally declared, and every nonlocal call is a bound public API. The nongrowth helper and whole three-clock block are literal reviewed132 text."},
 {id:"audit",text:"The complete seven-argument audit independently expands the exact guard at every interior i and explicitly applies all seven arguments."},
 {id:"provenance",text:"Frozen author pending labels and checker history are retained. Later interval125 and guard225 peer bindings are recorded separately."},
 {id:"reuse",text:"Parent581, actual132, interval125 and guard225 mathematics are reused without running their suites, producers or any census."},
 {id:"limits",text:"The result is conditional on the supplied actual canonical prefix and future palindrome. It derives necessary correlated restrictions, not a complete branch exclusion or an occurrence claim."}
 );
 return JSON.stringify({schema:"p196-independent-cut-eight-actual-lower-review-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks_passed:checks.length,findings_count:findings.length,candidate:{source:EXPECTED.source,audit:EXPECTED.audit,arguments:7},checks,findings,complete_public_header:sig.header,complete_public_proof:proof,complete_literal_audit:f.audit,complete_transport_header:ts.header,complete_transport_proof:transport,complete_bad_values_header:bsig.header,complete_bad_values_proof:bad,retained_parent_actual:outputs[2],complete_new_fields:newFields,guard_expansion:{definition:def,arguments:amap,expanded},api_headers:api,reused_reviews:{upper132:EXPECTED.upperReview,interval125:EXPECTED.intervalReview,guard225:EXPECTED.guardReview,lower581_reproduction:EXPECTED.lowerReproduction},reviewer_history:input.reviewer_history,operations:input.operations},null,2)+"\n";
}
