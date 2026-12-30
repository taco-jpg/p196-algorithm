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

const PINNED_INPUTS={"source":{"bytes":113601,"sha256":"68660e5efb32aa519658e81c9e88b5e532d79168bc32bb12d351de2cb13411c5","git_blob":"f63a803e127e9d8bd040b2943f390897922ebe84"},"audit":{"bytes":11466,"sha256":"7651b92387a69afa60c9bd408c6c0c87c4c664f9615fe0fb588cd3e5c3b71f5e","git_blob":"7ae40b7071359558b9b012b234b47f2d2ec13ca3"},"actualSource":{"bytes":29850,"sha256":"0537144e3a5a19bca50705be6625dba2a64685c49d3d3abcb7bca1f4a4c414cf","git_blob":"d6076d4e7fcbb38c8d5e4da11fac668188598a4a"},"actualAudit":{"bytes":11997,"sha256":"dc154bc75b527d5b55bdadde24eaf5d982d19f43ac0a372bada9c39932d7619f","git_blob":"93329bf67765ccf8a557d3f72e7f43e472e6507c"},"parentSource":{"bytes":103226,"sha256":"4aa870681a38f2c1223581a06444d176c94ae7228137717eccadfd60df08b077","git_blob":"ccd8d4c9035f1479ee8e72249b2cbc0a68461a00"},"parentAudit":{"bytes":8236,"sha256":"303d717a095ab259ceb66716c9bd64d11c5fd681a46175fcf4c5114115af8ecf","git_blob":"c4c8d922b2a9f19a3529fe30fb3c4d8db0e7c564"},"parentActualSource":{"bytes":23937,"sha256":"60e95e315a6cc3a4d079234cecea1c119ff91915797f6fca1949edce1c7288f7","git_blob":"d1bdc120def274cb92934a6186f73d8ea8459e9b"},"parentActualAudit":{"bytes":9046,"sha256":"9ca86d10f71e1e5a365c0a9fd346446672eb89592aeac7858db819e29acba061","git_blob":"c2d3dbb68d7cdda7612f064c0fa3bf99efe75171"},"parentReview":{"bytes":8022,"sha256":"3d8ccb5f410897436565f2949c86f9aa22c527880636c8b129b8977c75ddd0d1","git_blob":"2c7ee5bc59ae3827d2e5ecd0afdf005e4d348924"},"S11Review":{"bytes":9200,"sha256":"7e7bae572bb3d29dc38ac8269fe34a87fab822e8288fcdf529e74e86c78b286e","git_blob":"02be8b4cbaafdbf908d9c4eb7c2acb2858c731c1"},"nineSource":{"bytes":14220,"sha256":"69198085240be504349d1c976bfe93a7fbd9f6df22cb7f70d1c98a75f2b2a3a0","git_blob":"b8ee830629c99adb91e7859cc9284e8f2bbce729"},"nineAudit":{"bytes":5928,"sha256":"a7accb4aa273fc09c6d908461aa5af8d3895b720d117b64b36a134b63368aa12","git_blob":"2ef140e77b4a4cdc70c346eb5f814bfe25492da8"},"nineReview":{"bytes":5564,"sha256":"fd21e343958ba491dfaa3fe1d9564a38f36f650c17145a1c812cf7679fe5b6b4","git_blob":"a2ecb90e97cb211238a7dfc95f6620687123f784"},"foundation":{"bytes":218799,"sha256":"ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57","git_blob":"8a865176625283648a8a20dd2411ed77670eb0a2"},"double":{"bytes":1556,"sha256":"6b35e076d4b86aba92f48d6e406b5adb70a2c6f8021d1950a679b5cd182477fd","git_blob":"a10df83304707039c299ff7737d31a057e5f1749"},"actualAPI":{"bytes":5790,"sha256":"2beb5e41c1cad12aeeb2b430c6db7c41b186a68c5d15960b22f22d79c2857d69","git_blob":"f22fe956ff1c49f4722807ddcdb9cbf693225bbd"}};
const REVIEWER_HISTORY=[];
function reviewHighSeventeenNineReturnConsumers(I){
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

  const modules={physical:"P196.Direct196Nongrowth.HighSeventeenZeroForwardGuard",actual:"P196.Direct196Nongrowth.HighSeventeenZeroActualGuard"};
  const names={physical:"high_seventeen_double_zero_twelfth_nine_profiles",actual:"actual_high_seventeen_double_zero_twelfth_nine_profiles",oldPhysical:"high_seventeen_double_zero_twelfth_corridor",oldActual:"actual_high_seventeen_double_zero_twelfth_corridor",nine:"third_future_nine_return"};
  const signatures={},proofs={},audits=[],inverses=[],calls=[],arithmetic=[];
  for(const [k,pin]of Object.entries(PINNED_INPUTS)){
    ck("input.present."+k,!!I.files[k]&&typeof I.files[k].raw==="string");eq("input.pin."+k,U.pin(I.files[k].raw),pin);for(const z of ["bytes","sha256","git_blob"])eq("input.record."+k+"."+z,I.files[k][z],pin[z]);F[k]=I.files[k].raw;
  }
  eq("scope.new_arities",I.scope.new_arities,[10,7]);
  for(const k of ["author_builder","author_checker","old_review_replays","census_producer","word_search","native","host","provider_original","refs"])eq("scope."+k,I.scope[k],0);
  for(const [k,n,m,targets]of [["parentReview",546,18,["parentSource","parentAudit","parentActualSource","parentActualAudit"]],["S11Review",463,18,[]],["nineReview",289,15,["nineSource","nineAudit"]]]){
    const r=JSON.parse(F[k]);eq("reuse.status."+k,r.status,"PASS_SOURCE_ONLY_UNCOMPILED");eq("reuse.count."+k,[r.checks,r.findings],[n,m]);for(const t of targets)has("reuse.exact_binding."+k+"."+t,F[k],PINNED_INPUTS[t].git_blob);
  }
  has("reuse.S11_chain",F.parentReview,PINNED_INPUTS.S11Review.git_blob);
  function publics(s){return [...s.matchAll(/^theorem\s+(\w+)/gm)].map(x=>x[1]);}
  function peel(s,n){const out=[];for(let i=0;i<n;i++){s=s.trim();const m=/^let\s+(\w+)\s*:=\s*([^\n]+)\n/.exec(s);if(!m)throw Error("Missing let "+i);out.push({name:m[1],value:m[2].trim()});s=s.slice(m[0].length);}return{lets:out,result:s.trim()};}
  function addition(id,src,parent,module,name){
    const end="\nend "+module+"\n";ck(id+".parent_end",parent.endsWith(end));ck(id+".source_end",src.endsWith(end));const pref=parent.slice(0,-end.length);ck(id+".entire_parent_prefix",src.startsWith(pref));
    const added=src.slice(pref.length,-end.length),block=H.block(src,name),pr="#print axioms "+name;eq(id+".one_decl",count(added,block),1);eq(id+".one_print",count(added,pr),1);eq(id+".only_declaration",added.replace(block,"").replace(pr,"").trim(),"");eq(id+".whole_inverse",pref+end,parent);
    inverses.push({id,parent:U.pin(parent),current:U.pin(src),complete_addition:added,whole_inverse_exact:true});
  }
  addition("physical",F.source,F.parentSource,modules.physical,names.physical);addition("actual",F.actualSource,F.parentActualSource,modules.actual,names.actual);
  const groups=[["physical",F.source,F.parentSource,F.audit,F.parentAudit,names.physical,[7,8,8,10,10,10]],["actual",F.actualSource,F.parentActualSource,F.actualAudit,F.parentActualAudit,names.actual,[7,7,7,7,7,7,7]]];
  for(const [label,src,parent,aud,oldAud,name,arities]of groups){
    const oldNames=publics(parent),all=publics(src);eq("public.order."+label,all,oldNames.concat(name));for(const n of oldNames)eq("public.retained."+label+"."+n,H.block(src,n),H.block(parent,n));
    eq("private.names."+label,privateNames(src),privateNames(parent));for(const n of privateNames(parent))eq("private.literal."+label+"."+n,H.block(src,n),H.block(parent,n));
    eq("imports."+label,imports(src),imports(parent));eq("opens."+label,opens(src),opens(parent));eq("options."+label,src.match(/^set_option .+$/gm),parent.match(/^set_option .+$/gm));
    ck("audit.literal_parent."+label,aud.startsWith(oldAud));
    const xs=aud.split(/(?=^example\b)/m).slice(1).map(x=>x.split(/^#print\b/m)[0].trim());eq("audit.count."+label,xs.length,arities.length);
    xs.forEach((x,i)=>{const a=H.signature(x,"",true),s=H.signature(src,all[i]),bs=H.binders(s.header,all[i]);eq("audit.arity."+label+"."+i,bs.length,arities[i]);same("audit.binders."+label+"."+i,a.binders,s.binders);same("audit.result."+label+"."+i,a.result,s.result);eq("audit.complete_application."+label+"."+i,H.words(x.slice(a.header.length).replace(/^:=\s*by\s*/,"").trim()),["exact",modules[label]+"."+all[i],...bs.map(b=>b.name)]);has("audit.axiom_print."+label+"."+i,aud,"#print axioms "+modules[label]+"."+all[i]);audits.push({module:modules[label],endpoint:all[i],arity:arities[i],full_header:s.header,full_audit:x,retained:oldNames.includes(all[i])});});
    for(const [type,text]of [["source",src],["audit",aud]]){ck("ordinary_proof."+label+"."+type,!/\b(?:sorry|admit|native_decide|run_tac)\b/.test(text));ck("no_new_axiom."+label+"."+type,!/^\s*(?:axiom|unsafe)\b/m.test(text));}
    signatures[label]=H.signature(src,name);proofs[label]=body(src,name);ck("no_bare_by_contra."+label,!/\bby_contra\b/.test(proofs[label]));
  }
  const oldP=H.signature(F.parentSource,names.oldPhysical),oldA=H.signature(F.parentActualSource,names.oldActual),nine=H.signature(F.nineSource,names.nine);
  const pb=H.binders(signatures.physical.header,names.physical),ab=H.binders(signatures.actual.header,names.actual);
  eq("physical.same_ten_binders",pb,H.binders(oldP.header,names.oldPhysical));eq("actual.same_seven_binders",ab,H.binders(oldA.header,names.oldActual));
  same("physical.no_new_width_caller",pb.find(x=>x.name==="hRoom").type,"13≤L");same("actual.no_new_width_caller",ab.find(x=>x.name==="hRoom").type,"9≤W");
  const p=peel(signatures.physical.result,9),op=peel(oldP.result,9);eq("physical.same_lets",p.lets,op.lets);
  const pt=seq(p.result,"∧",6),opt=seq(op.result,"∧",6);for(let i=0;i<5;i++)same("physical.same_pair_clocks."+i,pt[i],opt[i]);
  const pg=im(pt[5],4),opg=im(opt[5],4);pg.guards.forEach((g,i)=>same("physical.same_guard."+i,g,opg.guards[i]));
  const pr=seq(pg.result,"∧",5);
  same("physical.new_width_conclusion",pr[0],"14≤L");same("physical.whole_previous_result",pr[1],opg.result);
  function atTwelve(s){return X.subst(s,{i:"12"}).replace(/\(12\s*\+\s*1\)/g,"13").replace(/\(12\s*-\s*1\)/g,"11").replace(/\b12\s*\+\s*1\b/g,"13").replace(/\b12\s*-\s*1\b/g,"11");}
  same("physical.whole29_return",pr[2],atTwelve(nine.result));
  same("physical.one_result",pr[3],"f 11=1 → f 12=3 ∨ f 12=4 ∨ f 12=12 ∨ f 12=13");
  same("physical.nine_result",pr[4],"f 11=9 → f 12=14 ∨ f 12=15");
  const ag=im(signatures.actual.result,6),oag=im(oldA.result,6);ag.guards.forEach((g,i)=>same("actual.same_guard."+i,g,oag.guards[i]));
  const a=peel(ag.result,10),oa=peel(oag.result,10);eq("actual.same_lets",a.lets,oa.lets);
  const af=seq(a.result,"∧",10),oaf=seq(oa.result,"∧",7);
  same("actual.width_strengthened",af[0],"14≤W");same("actual.retained_parent_width",oaf[0],"13≤W");
  for(let i=1;i<6;i++)same("actual.same_pair_clocks."+i,af[i],oaf[i]);
  same("actual.entire_parent_fields",af[6],oaf[6]);
  for(let i=1;i<5;i++)same("actual.same_physical_result."+i,af[i+5],X.subst(pr[i],{f:"ff",L:"W"}));
  ck("new.no_S12_guard",!pg.guards.some(g=>g.includes("(s 12)")));
  ck("new.Q_after_reflection_unassigned",!pr[2].includes("backCarry q N 13"));
  calls.push({id:"physical_parent10",bindings:application("physical.call.parent10",proofs.physical,names.oldPhysical,oldP,["f","L","hf","hRoom","hPrefix","hF7","hF8","hF9","hF10Nine","hF11Cases"])});
  eq("physical.same_four_guards",argsAt(proofs.physical,"hRestrict",4,1),["hGuard7","hGuard8","hGuard10","hGuard11"]);
  has("physical.prior_projection",proofs.physical,"have hPrior := hAll.1");has("physical.corridor_projection",proofs.physical,"have hCorridor := hAll.2.2");
  const oldAll=seq(opg.result,"∧",3),priorFields=seq(oldAll[0],"∧",22),corridor=oldAll[2];
  same("prior.Q11",priorFields[6],"q 11=15");
  for(const [j,want]of [[16,"carry d 12=0"],[17,"carry u 12=0"],[18,"carry r 12=0"],[19,"carry q 12=1"],[20,"carry s 12=1"],[21,"carry v 12=1"],[9,"backCarry d N 12=0"],[10,"backCarry u N 12=1"],[11,"backCarry r N 12=0"],[12,"backCarry s (N+1) 12=0"],[13,"backCarry v (N+1) 12=0"]])same("full29.actual_inlet."+j,priorFields[j],want);
  const oldBody=body(F.parentSource,names.oldPhysical);
  eq("physical.entire_literal_frame_reuse",proofSpan(proofs.physical,"  have hF0Value","  have hSWidth"),proofSpan(oldBody,"  have hF0Value","  have hBounds"));
  const oldS11=body(F.parentSource,"high_seventeen_double_zero_third_future_profiles");
  eq("physical.V_admissibility_literal",proofSpan(proofs.physical,"  have hSWidth","  have hNine :="),proofSpan(oldS11,"  have hSWidth","  have hSBack9"));
  const nineArgs=["d","u","r","q","s","v","N","12","hD","hU","hR","hQ","hS","hV","(by omega)","(by dsimp [N]; omega)","hDNg","hUNg","hRNg","hQG","hSNg","(fun _ _ => rfl)","(fun _ _ => rfl)","(fun _ _ => rfl)","(fun _ _ => rfl)","(fun _ _ => rfl)","(by omega)","(by omega)","(by omega)"];
  calls.push({id:"complete_full29",bindings:application("physical.call.full29",proofs.physical,"HighSeventeenThirdFuturePorts."+names.nine,nine,nineArgs)});
  const nbs=H.binders(nine.header,names.nine);
  same("full29.previous_type",atTwelve(nbs[26].type),priorFields[6]);
  same("full29.low_type",atTwelve(nbs[27].type),priorFields.slice(16,22).join(" ∧ "));
  same("full29.back_type",atTwelve(nbs[28].type),priorFields.slice(9,14).join(" ∧ "));
  function changeAt(s,n){const a=[...s.matchAll(/\n  change ([\s\S]*?) at (\w+)\n/g)].filter(x=>x[2]===n);if(a.length!==1)throw Error("Unique change "+n);return a[0][1];}
  same("full29.complete_explicit_index_result",changeAt(proofs.physical,"hNine"),atTwelve(nine.result));
  has("D12_complete_cases",proofs.physical,"have hD12Cases : d 12=5 ∨ d 12=6 := by omega");
  const nf=seq(atTwelve(nine.result),"∧",10),nr=seq(nf[9],"∨",2);
  same("full29.first_D",seq(nr[0],"∧",9)[0],"d 12=5");same("full29.second_D",seq(nr[1],"∧",9)[0],"d 12=6");
  eq("physical.actual_Fback12_bit",argsAt(proofs.physical,"back_bit",4),["f","L","12","hf"]);
  const one=X.project(corridor,[2,2,2,2,2,2,1]),nineBranch=X.project(corridor,[2,2,2,2,2,2,2]);
  const oneSplit=im(one,1),nineSplit=im(nineBranch,1);same("corridor.one_guard",oneSplit.guards[0],"f 11=1");same("corridor.nine_guard",nineSplit.guards[0],"f 11=9");
  same("corridor.one_affine",seq(oneSplit.result,"∧",5)[1],"f 12+2=d 12+9*backCarry f L 12");
  same("corridor.nine_affine",seq(nineSplit.result,"∧",7)[2],"f 12=d 12+9");
  has("physical.one_projection",proofs.physical,"have hp := hCorridor.2.2.2.2.2.2.1 hOne");
  has("physical.nine_projection",proofs.physical,"have hp := hCorridor.2.2.2.2.2.2.2 hNineCurrent");
  const refinedOne=[];for(const D of [5,6])for(const bit of [0,1]){
    const Fv=D+9*bit-2;eq("math.one_affine_D"+D+"_bit"+bit,Fv+2,D+9*bit);
    ck("math.one_natural_D"+D+"_bit"+bit,Fv>=0);
    refinedOne.push({D12:D,actual_backF12:bit,F12:Fv});
  }
  const oneValues=[...new Set(refinedOne.map(x=>x.F12))].sort((a,b)=>a-b);eq("math.complete_one_set",oneValues,[3,4,12,13]);
  const refinedNine=[5,6].map(D=>({D12:D,F12:D+9}));eq("math.complete_nine_set",refinedNine.map(x=>x.F12),[14,15]);
  arithmetic.push({id:"new_F12_refinement",retained_D12_cases:[5,6],actual_reflected_F12_bit:[0,1],retained_one_equation:"F12+2=D12+9*backF12",retained_nine_equation:"F12=D12+9",one_rows:refinedOne,nine_rows:refinedNine,all_prior_correlations_retained:true,old_producer_replay:false});
  const adm=H.block(F.foundation,"Admissible").split(":=")[1].split("/--")[0].trim();
  same("Foundation.exact_center_projection",X.project(adm,[2,2,2,2]),"∀ i, i < L → i = L - 1 - i → q i % 2 = 0");
  has("physical.F6_from_original_prefix",proofs.physical,"have hF6Value : f 6=9 := by");
  has("physical.F6_exact_projection",proofs.physical,"exact congrArg (fun xs : List Nat => xs[6]?.getD 0) hPrefix");
  has("physical.width_complete_split",proofs.physical,"have hCases : L=13 ∨ 14≤L := by omega");
  has("physical.exact_center_call",proofs.physical,"have hCenter := hf.2.2.2.2 6 (by omega) (by omega)");
  has("physical.center_value_rewrite",proofs.physical,"rw [hF6Value] at hCenter");
  eq("math.width13_center_index",13-1-6,6);ck("math.width13_center_interior",6<13);eq("math.actual_F6_parity",9%2,1);
  ck("math.center_contradiction",9%2!==0);
  arithmetic.push({id:"uniform_width14",public_lower_bound:13,complete_split:["L=13","14<=L"],excluded_case:{L:13,center:6,mirror:6,actual_F6:9,required_parity:0,actual_parity:1},conclusion:"14<=L",additional_caller_assumptions:0});
  ck("room.full29_from_old_width",13<13+3,{original_L_minimum:13,N_minimum:16,next_index:13});
  ck("room.full29_positive_i",12>0);ck("room.canonical_guard11",11<14+4);
  has("physical.whole_final_tuple",proofs.physical,"exact ⟨hRoom14,hAll,hNine,hOneCases,hNineCases⟩");
  const oldActualBody=body(F.parentActualSource,names.oldActual),start="  have hNextProfiles := actual_high_seventeen_double_zero_next_profiles";
  let reduced=proofs.actual.slice(proofs.actual.indexOf(start)).replace(names.physical,names.oldPhysical).replace("exact ⟨hPorts.1,hSame,hS,hSNg,hVNg,hWNg,hPorts.2⟩","exact ⟨hRoom13,hSame,hS,hSNg,hVNg,hWNg,hPorts⟩");
  eq("actual.exact_proof_tail_inverse",reduced,oldActualBody.slice(oldActualBody.indexOf(start)));
  calls.push({id:"canonical_full10",bindings:application("actual.physical_call10",proofs.actual,"HighSeventeenZeroForwardGuard."+names.physical,signatures.physical,["ff","W","hAdm","hRoom13","hPrefix","hF7","hF8","hF9","hF10","hF11"])});
  const guardHelper=psig(F.actualSource,"actual_seven_step_guards");
  calls.push({id:"canonical_actual_guard_helper",bindings:application("actual.guard_helper",proofs.actual,"actual_seven_step_guards",guardHelper,["t","W","f","s","ht","hf","hSameActual","hSNg","hVNg","hWNg","hPal"])});
  eq("actual.same_four_guard_queries",argsAt(proofs.actual,"hRestrict",4,1),["(hGuards 7 (by omega))","(hGuards 8 (by omega))","(hGuards 10 (by omega))","(hGuards 11 (by omega))"]);
  has("actual.complete_pair_identity",proofs.actual,"have hSameActual : iterPairs (columnSum f W) W 7=(W+4,s) := by");
  has("actual.final_width_from_new_supplier",proofs.actual,"exact ⟨hPorts.1,hSame,hS,hSNg,hVNg,hWNg,hPorts.2⟩");
  ck("actual.no_new_public_guard",ab.every(x=>!x.type.includes("DoubleLowGuard")));
  ck("actual.no_witness_rechoice",!/\b(?:Classical\.choose|Exists\.choose)\b/.test(proofs.actual));
  findings.push(
    "Both current parent sources and imported audits remain literal; exactly one physical full10 and one canonical full7 endpoint are appended.",
    "The physical caller still assumes13<=L, and the canonical caller still assumes9<=W. Width14 is derived in the result.",
    "The entire prior twelfth corridor and all earlier S11 carry fields remain as a complete conjunct.",
    "The full29 application is at column12 on the SAME D/U/R/Q/S/V rows, clocks and maps.",
    "Its previous Q15, six incoming low carries and five incoming reflected carries are all exact projections of the retained S11 result.",
    "V admissibility is derived with the unchanged nongrowing S width, and the reconstruction of the earlier frames is literal parent proof text.",
    "Every full29 return field is retained, including both D/U/R/Q profiles and the unassigned following reflected Q carry.",
    "D12=5 or6 combines with the retained one-branch affine equation and actual reflected F12 bit to yield precisely3/4/12/13.",
    "The nine-branch affine equation yields F12=14 or15. The complete prior correlations remain available with both branches.",
    "At width13, admissibility requires folded center F6 to be even. The original prefix fixes F6=9, so width13 is excluded and14<=L follows.",
    "The full29 room is already available before that width strengthening; the proof contains no circular use of width14.",
    "The canonical wrapper preserves the original seven callers and all six conclusion-side conditions, includingF11=1-or-9.",
    "The complete iterPairs pair, S admissibility and three successive nongrowth clocks are retained; the same guards7/8/10/11 are transported.",
    "The new canonical proof tail is exactly its reviewed parent after only changing the physical supplier and extracting the strengthened width from that supplier.",
    "All thirteen current public declarations have full literal audit examples with every explicit argument applied.",
    "No new S12 guard, selected-frame premise, width assumption, source mutation, old-suite replay, census, host or native action occurred."
  );
  return {schema:"p196-independent-high17-nine-return-consumers-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",check_count:checks.length,finding_count:findings.length,counts:{checks:checks.length,findings:findings.length},inputs:PINNED_INPUTS,current:{physical_source:PINNED_INPUTS.source,physical_audit:PINNED_INPUTS.audit,canonical_source:PINNED_INPUTS.actualSource,canonical_audit:PINNED_INPUTS.actualAudit},full_endpoint_table:audits,whole_parent_inverses:inverses,new_complete_proofs:proofs,complete_applications:calls,independent_new_derivations:arithmetic,reused_reviews:I.scope.reused_reviews,reviewer_correction_history:REVIEWER_HISTORY,checks,findings,performed:I.scope,qualification:"Independent source/API/math delta review only. SOURCE_ONLY_UNCOMPILED; no elaboration, kernel/native acceptance or admission."};
}
