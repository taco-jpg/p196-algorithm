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

function reviewOneFourFiveFourteenConsumers(I){
  const checks=[],findings=[],F={};
  function ck(id,ok,evidence){if(!ok)throw Error("CHECK FAILED "+id+(evidence===undefined?"":" "+JSON.stringify(evidence)));checks.push({id,status:"PASS",...(evidence===undefined?{}:{evidence})});}
  function eq(id,a,b){ck(id,JSON.stringify(a)===JSON.stringify(b),typeof a==="string"&&a.length>500?{actual:U.pin(a),expected:U.pin(b)}:{actual:a,expected:b});}
  function norm(s){return X.strip(s).replace(/\s+/g,"");}
  function same(id,a,b){eq(id,norm(a),norm(b));}
  function has(id,s,t){ck(id,s.includes(t),{required:t});}
  function argsAt(s,n,num){let at=s.indexOf(n);if(at<0)throw Error("Missing call "+n);let p=at+n.length,out=[],st=[],start=-1;const C={")":"(","]":"[","}":"{","⟩":"⟨"};for(;p<=s.length;p++){const c=s[p]||" ";if(start<0&&!/\s/.test(c))start=p;if("([{⟨".includes(c))st.push(c);else if(")]}⟩".includes(c)){if(!st.length){if(start>=0){out.push(s.slice(start,p));start=-1;}if(out.length===num)return out;throw Error("Call close "+n);}if(st.pop()!==C[c])throw Error("Call delimiters "+n);}if(/\s/.test(c)&&!st.length&&start>=0){out.push(s.slice(start,p));start=-1;if(out.length===num)return out;}}throw Error("Incomplete call "+n);}
  function body(s,n){const b=H.block(s,n),h=H.signature(b,n).header;return b.slice(h.length);}
  function imports(s){return [...s.matchAll(/^import (.+)$/gm)].map(x=>x[1]);}
  function publics(s){return [...s.matchAll(/^theorem\s+(\w+)/gm)].map(x=>x[1]);}
  function privates(s){return [...s.matchAll(/^private theorem\s+(\w+)/gm)].map(x=>x[1]);}
  function auditExamples(s){const positions=[...s.matchAll(/^example\b/gm)].map(x=>x.index);return positions.map((a,j)=>s.slice(a,j+1<positions.length?positions[j+1]:s.length).split(/\n#print axioms /)[0].trim());}
  function typecheck(id,src,name,expected,result){
    const sig=H.signature(src,name),bs=H.binders(sig.header,name);
    eq(id+".arity",bs.length,expected.length);eq(id+".names",bs.map(b=>b.name),expected.map(b=>b[0]));
    bs.forEach((b,i)=>same(id+".binder."+b.name,b.type,expected[i][1]));
    same(id+".return",sig.result,result);return{sig,binders:bs};
  }
  function application(id,src,name,signature,expected){
    const got=argsAt(src,name,expected.length),decl=signature.header.match(/^theorem\s+(\w+)/)[1],bs=H.binders(signature.header,decl);
    eq(id+".arity",bs.length,expected.length);got.forEach((v,i)=>same(id+".arg."+(i+1),v,expected[i]));
    return{call:name,arguments:bs.map((b,i)=>({position:i+1,name:b.name,type:b.type,argument:got[i]})),return_type:signature.result};
  }

  function seq(s,n){const out=[];for(let i=0;i<n-1;i++){const p=X.split(s,"∧");out.push(X.strip(p[0]));s=p[1];}out.push(X.strip(s));return out;}
  function peelLets(s){const lets=[];s=s.trim();while(s.startsWith("let ")){const end=s.indexOf("\n");if(end<0)throw Error("Unterminated let");lets.push(s.slice(0,end).trim());s=s.slice(end+1).trim();}return{lets,rest:s};}
  function implications(s,n){const guards=[];for(let i=0;i<n;i++){const z=X.split(s,"→");guards.push(X.strip(z[0]));s=z[1];}return{guards,result:X.strip(s)};}
  function psig(s,n){return H.signature(H.block(s,n).replace(/^private /,""),n);}
  function span(s,a,b){const x=s.indexOf(a),y=s.indexOf(b,x);if(x<0||y<x)throw Error("Missing span");return s.slice(x,y);}
  function specialized(s,i){s=X.subst(s,{i:String(i)});for(let j=0;j<3;j++)s=s.replace(/\((\d+)\s*([+-])\s*(\d+)\)/g,(_,a,op,b)=>String(op==="+"?Number(a)+Number(b):Math.max(Number(a)-Number(b),0)));return s;}

  const pins={};
  for(const[k,e]of Object.entries(I.files)){ck("input."+k+".raw",typeof e.raw==="string");const p=U.pin(e.raw);for(const n of["bytes","sha256","git_blob"])eq("input."+k+"."+n,p[n],e[n]);F[k]=e.raw;pins[k]=p;}
  const fixed={physicalSource:"726782d841214250e7fb4dfecee2fc318c208fb8",physicalAudit:"acc2eb4d4bd81924bf125df8468a38e477de12ac",canonicalSource:"246527d8440dad67e4fb133eab265cea4d26ed36",canonicalAudit:"6baa36eb575a15b80d66a890adda8eb7e201164d",parentPhysicalSource:"fce3a31710bc33d23f435399662f5ba077ed57e9",parentPhysicalAudit:"d493763204e810c1268659cad7311c7a6dcb1956",parentCanonicalSource:"3e6e7fb339ec7b86fcf98c44eab896ab5434a1c1",parentCanonicalAudit:"6ef7f3b21ebcf5099bc6b389b5c4e75ac74c712f",leafSource:"217472526d7211a4b58f9f1a3ad4322578574aee",leafAudit:"8724f7adcb44cc59e3f4c6d97e7fd8c2e1bee0fe",external18:"7d74a26e54ddbf9c63ee40069ee6ad4f91e4af1e",external18PeerReproduction:"5cb8043410cbb3ea4c156ef575301d14c2fd2cb3",canonicalCorrection:"e0b85a0fa54bbf03f194bcae3e8df015b3300149",canonicalOriginalSource:"e2ba88e1b60cc301da5e8cb8f44a344022bbf327",canonicalOriginalAudit:"d43450f52a90800b1f3408a609d08ef6c5a7ffe2",parentConsumerPeerReproduction:"c00da51aa3112c551ccd408c19364ce1d5620b15",leafIndependentReproduction:"66bc399c4bb05dccb9f01bfbd0304092a15cfb68",foundation:"8a865176625283648a8a20dd2411ed77670eb0a2"};
  for(const[k,v]of Object.entries(fixed))eq("fixed."+k,pins[k].git_blob,v);
  const pn="high_seventeen_one_five_fourteen_next_candidates",cn="actual_high_seventeen_one_five_fourteen_next_candidates",
    pns="P196.Direct196Nongrowth.HighSeventeenZeroForwardGuard",cns="P196.Direct196Nongrowth.HighSeventeenZeroActualGuard";
  const pblock=H.block(F.physicalSource,pn),cblock=H.block(F.canonicalSource,cn),ps=H.signature(pblock,pn),cs=H.signature(cblock,cn),pb=body(F.physicalSource,pn),cb=body(F.canonicalSource,cn);
  const priorP="high_seventeen_double_zero_thirteenth_one_corridor",priorC="actual_high_seventeen_double_zero_thirteenth_one_corridor",oldPN="high_seventeen_one_four_next_candidates",oldCN="actual_high_seventeen_one_four_next_candidates";
  const priorPS=H.signature(F.parentPhysicalSource,priorP),priorCS=H.signature(F.parentCanonicalSource,priorC);
  const addedImports=["P196.Direct196Nongrowth.HighSeventeenOneFourFiveFourteen","P196.Direct196Nongrowth.NongrowingThreeZeroBacksSmall"];
  let pInverse=F.physicalSource.replace(pblock+"\n\n#print axioms "+pn+"\n\n","");for(const n of addedImports)pInverse=pInverse.replace("import "+n+"\n","");
  eq("physical.whole_parent_inverse",pInverse,F.parentPhysicalSource);
  eq("canonical.whole_parent_inverse",F.canonicalSource.replace(cblock+"\n\n#print axioms "+cn+"\n\n",""),F.parentCanonicalSource);
  ck("physical.audit_parent_literal",F.physicalAudit.startsWith(F.parentPhysicalAudit));ck("canonical.audit_parent_literal",F.canonicalAudit.startsWith(F.parentCanonicalAudit));
  eq("physical.imports",imports(F.physicalSource),[...addedImports,...imports(F.parentPhysicalSource)]);
  eq("canonical.imports",imports(F.canonicalSource),imports(F.parentCanonicalSource));
  eq("physical.public_inventory",publics(F.physicalSource),[...publics(F.parentPhysicalSource),pn]);eq("canonical.public_inventory",publics(F.canonicalSource),[...publics(F.parentCanonicalSource),cn]);
  for(const label of["physical","canonical"]){const old="parent"+label[0].toUpperCase()+label.slice(1)+"Source";
    eq(label+".private_inventory",privates(F[label+"Source"]),privates(F[old]));
    for(const name of privates(F[label+"Source"]))eq(label+".literal_private."+name,H.block(F[label+"Source"],name),H.block(F[old],name));
    ck(label+".new_proof_no_bypass",!/\b(?:sorry|admit|native_decide|axiom|unsafe)\b|by_contra/.test(label==="physical"?pblock:cblock));
  }
  const pExpected=[["f","Nat → Nat"],["L","Nat"],["hf","Admissible L f"],["hRoom","13≤L"],["hPrefix","[f 0,f 1,f 2,f 3,f 4,f 5,f 6]=[18,16,13,5,17,6,9]"],["hF7","f 7=17"],["hF8","f 8=0"],["hF9","f 9=0"],["hF10Nine","f 10=9"],["hF11One","f 11=1"],["hF12Four","f 12=4"],["hF13Cases","f 13=5 ∨ f 13=14"]];
  const cExpected=[["t","Nat"],["W","Nat"],["f","Nat → Nat"],["ht","3≤t"],["hf","Canonical (orbit 196 (t-3)) f W"],["hRoom","9≤W"],["hPrefix","[columnSum f W 0,columnSum f W 1,columnSum f W 2,columnSum f W 3,columnSum f W 4,columnSum f W 5,columnSum f W 6]=[18,16,13,5,17,6,9]"]];
  const pbind=H.binders(ps.header,pn),cbind=H.binders(cs.header,cn);
  for(const[label,bs,expected]of[["physical12",pbind,pExpected],["canonical7",cbind,cExpected]]){eq(label+".arity",bs.length,expected.length);eq(label+".names",bs.map(x=>x.name),expected.map(x=>x[0]));bs.forEach((x,i)=>same(label+".binder."+x.name,x.type,expected[i][1]));}
  eq("canonical.original7_binders_literal",cbind,H.binders(priorCS.header,priorC));
  const cResult="Palindrome (orbit 196 (t+7)) → columnSum f W 7=17 → columnSum f W 8=0 → columnSum f W 9=0 → columnSum f W 10=9 → columnSum f W 11=1 → columnSum f W 12=4 → (columnSum f W 13=5 ∨ columnSum f W 13=14) → (columnSum f W 14=2 ∨ columnSum f W 14=3 ∨ columnSum f W 14=11 ∨ columnSum f W 14=12)";
  same("canonical.complete_result",cs.result,cResult);
  const pLet=peelLets(ps.result),oldLet=peelLets(priorPS.result),pFields=seq(pLet.rest,6),oldFields=seq(oldLet.rest,6);
  eq("physical.SAME_aliases",pLet.lets,oldLet.lets);eq("physical.alias_count",pLet.lets.length,9);
  for(let j=0;j<5;j++)same("physical.same_outer_field."+j,pFields[j],oldFields[j]);
  const g=implications(pFields[5],5),oldG=implications(oldFields[5],5);
  for(let j=0;j<5;j++)same("physical.same_guard."+j,g.guards[j],oldG.guards[j]);
  eq("physical.guard_positions",g.guards.map(x=>Number(/\(s (\d+)\)/.exec(x)[1])),[7,8,10,11,13]);
  const afterName="after_fifteen_nine_twelve_thirteen",growthName="three_growing_five_fourteen_next_corridor",
    afterSig=H.signature(F.leafSource,afterName),growthSig=H.signature(F.leafSource,growthName);
  const returned=seq(g.result,2);
  same("physical.complete29_result_at14",returned[0],specialized(afterSig.result,14));
  const growResult="(f 14=2 ∨ f 14=3 ∨ f 14=11 ∨ f 14=12) ∧ (a 14=7 ∨ a 14=8) ∧ e 14=a 14+9 ∧ d 14=a 14+5 ∧ backCarry a (L+1) 14=0 ∧ backCarry e (L+2) 14=1 ∧ carry a 15=0 ∧ carry e 15=1 ∧ carry f 15=backCarry f L 14";
  same("physical.complete_growing_result",returned[1],growResult);
  const applications=[],auditEvidence=[];
  for(const[label,src,audit,ns,n,sig,bs]of[["physical",F.physicalSource,F.physicalAudit,pns,pn,ps,pbind],["canonical",F.canonicalSource,F.canonicalAudit,cns,cn,cs,cbind]]){
    const ex=auditExamples(audit).at(-1),es=H.signature(ex,"",true);same(label+".audit.complete_type",es.type,sig.type);
    applications.push(application(label+".audit.application",ex,ns+"."+n,sig,bs.map(x=>x.name)));
    eq(label+".audit.complete_applied_body",ex.slice(es.header.length).trim(),":= by\n  exact "+ns+"."+n+" "+bs.map(x=>x.name).join(" "));
    has(label+".source.print",src,"#print axioms "+n);has(label+".audit.print",audit,"#print axioms "+ns+"."+n);
    auditEvidence.push({module:ns,name:n,arity:bs.length,full_type:es.type,application:ex.slice(es.header.length).trim()});
    const meta=JSON.parse(F[label+"Metadata"]),e=meta.endpoints.at(-1);
    eq(label+".metadata.name",e.name,n);eq(label+".metadata.arity",e.arity,bs.length);same(label+".metadata.header",e.header,sig.header);same(label+".metadata.result",e.return_type,sig.result);eq(label+".metadata.arguments",e.arguments,bs.map(x=>x.name));
  }
  const leafPeer=JSON.parse(F.leafIndependentReproduction),parentPeer=JSON.parse(F.parentConsumerPeerReproduction);
  eq("reuse.leaf.status",leafPeer.status,"PASS_SOURCE_ONLY_UNCOMPILED");eq("reuse.leaf.source",leafPeer.source.git_blob,pins.leafSource.git_blob);
  eq("reuse.parent.physical",parentPeer.current.physical.source.git_blob,pins.parentPhysicalSource.git_blob);eq("reuse.parent.canonical",parentPeer.current.canonical.source.git_blob,pins.parentCanonicalSource.git_blob);

  const leafNS="HighSeventeenOneFourFiveFourteen.";
  applications.push(application("physical.parent10",pb,priorP,priorPS,["f","L","hf","hRoom","hPrefix","hF7","hF8","hF9","hF10Nine","hF11One"]));
  applications.push(application("physical.new29",pb,leafNS+afterName,afterSig,["d","u","r","q","s","v","N","14","hD","hU","hR","hQ","hS","hV","(by omega)","(by dsimp [N]; omega)","hDNg","hUNg","hRNg","hQG","hSNg","(fun _ _ => rfl)","(fun _ _ => rfl)","(fun _ _ => rfl)","(fun _ _ => rfl)","(fun _ _ => rfl)","hQ13","hNextLow","hNextBack"]));
  applications.push(application("physical.new19",pb,leafNS+growthName,growthSig,["f","a","e","d","L","13","hf","hA","hE","(by omega)","hFG","hAG","hEG","rfl","rfl","rfl","hCurrent","(by omega)","(by omega)"]));
  const smallName="nongrowing_three_zero_backs_small",smallSig=H.signature(F.external18,smallName),smallBinders=H.binders(smallSig.header,smallName);
  eq("external18.exact_arity",smallBinders.length,18);
  same("external18.exact_source_import",imports(F.external18).join("\n"),"P196.Foundations.LychrelDigitSums");
  const expectedSmall=[["d","Nat → Nat"],["u","Nat → Nat"],["r","Nat → Nat"],["L","Nat"],["i","Nat"],["hd","Admissible L d"],["hu","Admissible L u"],["hr","Admissible L r"],["hi","i<L"],["hDNG","carry d L=0"],["hUNG","carry u L=0"],["hDU","nextColumns d L i=u i"],["hUR","nextColumns u L i=r i"],["hDLow","carry d i=1"],["hULow","carry u i=0"],["hDBack","backCarry d L i=0"],["hUBack","backCarry u L i=0"],["hRBack","backCarry r L i=0"]];
  smallBinders.forEach((b,j)=>{eq("external18.binder_name."+j,b.name,expectedSmall[j][0]);same("external18.binder_type."+j,b.type,expectedSmall[j][1]);});
  applications.push(application("physical.existing18",pb,"NongrowingThreeZeroBacksSmall."+smallName,smallSig,["d","u","r","N","14","hD","hU","hR","(by dsimp [N]; omega)","hDNg","hUNg","rfl","rfl","(by omega)","(by omega)","(by omega)","(by omega)","(by omega)"]));
  same("external18.needed_result",seq(smallSig.result,6)[0],"d i≤1");
  eq("external18.peer_source",JSON.parse(F.external18PeerReproduction).source,pins.external18.git_blob);
  applications.push(application("canonical.parent7",cb,priorC,priorCS,["t","W","f","ht","hf","hRoom","hPrefix"]));
  eq("canonical.parent_conclusion_arguments",argsAt(cb,priorC,13).slice(7),["hPal","hF7","hF8","hF9","hF10","hF11"]);
  applications.push(application("canonical.physical12",cb,"HighSeventeenZeroForwardGuard."+pn,ps,["ff","W","hAdm","(by omega)","hPrefix","hF7","hF8","hF9","hF10","hF11","hF12","hF13"]));
  const admSig=H.signature(F.foundation,"canonical_admissible");
  applications.push(application("canonical.admissibility",cb,"NormalizationBridge.canonical_admissible",admSig,["(orbit 196 (t-3))","f","W","hf"]));
  const guardSig=psig(F.canonicalSource,"actual_seven_step_guards");
  applications.push(application("canonical.actual_guards",cb,"actual_seven_step_guards",guardSig,["t","W","f","s","ht","hf","hSameActual","hSNg","hVNg","hWNg","hPal"]));
  const oldPhysicalBlock=H.block(F.parentPhysicalSource,oldPN);
  eq("physical.frame_setup_literal",span(pb,"  have hBase :=","  have hRoom15 :"),span(oldPhysicalBlock,"  have hBase :=","  have hRoom15 :"));
  eq("physical.width15_reflection_literal",span(pb,"  have hRoom15 :","  have hCurrent :"),span(oldPhysicalBlock,"  have hRoom15 :","  have hQ13 :"));
  const frameNames=["frame_F_seventeen_zero","frame_A_seven_eight","frame_E_fourteen_fifteen","frame_D_high","frame_U_five","frame_R_ten_eleven","frame_Q_one_four","back_small","back_high","back_bit"];
  for(const n of frameNames)ck("physical.private_visible."+n,privates(F.physicalSource).includes(n));
  has("physical.parent_tuple",pb,"rcases hPrevious with ⟨hSame,hS,hSNg,hVNg,hWNg,hRestrict⟩");
  has("physical.retain_same_three_clocks",pb,"refine ⟨hSame,hS,hSNg,hVNg,hWNg,?_⟩");
  has("physical.guard_intros",pb,"intro hGuard7 hGuard8 hGuard10 hGuard11 hGuard13");
  has("physical.parent_guards",pb,"have hPorts := hRestrict hGuard7 hGuard8 hGuard10 hGuard11 hGuard13");
  const oldParts=seq(oldG.result,3),env={hPorts:oldG.result},projectionEvidence=[];
  function projectFact(name,ref){const parts=ref.split("."),base=env[parts[0]];if(!base)throw Error("Missing projection base "+ref);const type=parts.length===1?base:X.project(base,parts.slice(1).map(Number));has("projection.source."+name,pb,"have "+name+" := "+ref);env[name]=type;projectionEvidence.push({name,reference:ref,type});return type;}
  projectFact("hAll","hPorts.1");projectFact("hForward","hPorts.2.1");projectFact("hGrowing","hPorts.2.2");projectFact("hOld","hAll.2");projectFact("hCorridor","hOld.1.2.2");projectFact("hNine","hOld.2.1");
  same("physical.room14_projection",X.project(env.hAll,[1]),"14≤L");
  const one=implications(X.project(env.hCorridor,[2,2,2,2,2,2,1]),1);
  same("physical.one_guard",one.guards[0],"f 11=1");env.hOneCorridor=one.result;
  has("physical.one_application",pb,"have hOneCorridor := hCorridor.2.2.2.2.2.2.1 hF11One");
  const forwardTwelve=implications(X.project(env.hForward,[2,2,2,2,2,2]),1);
  same("physical.forward_twelve_guard",forwardTwelve.guards[0],"q 12=12");env.hForwardTwelve=forwardTwelve.result;
  has("physical.forward_twelve_application",pb,"have hForwardTwelve := hForward.2.2.2.2.2.2 hQ12");
  const growingFour=implications(X.project(env.hGrowing,[2,2,2,2,2,2,2,2,2,2]),1);
  same("physical.growing_four_guard",growingFour.guards[0],"f 12=4 ∨ f 12=13");env.hGrowingFour=growingFour.result;
  has("physical.growing_four_application",pb,"have hGrowingFour := hGrowing.2.2.2.2.2.2.2.2.2.2 (Or.inl hF12Four)");
  const growFields=seq(env.hGrowing,11);
  same("physical.retained_F_match",growFields[8],"carry f 14=backCarry f L 13");
  for(const[j,s]of[[4,"backCarry a (L+1) 13=0"],[5,"backCarry e (L+2) 13=1"],[6,"carry a 14=0"],[7,"carry e 14=1"]])same("physical.retained_growing_port."+j,growFields[j],s);

  const hFrontExpected=specialized(growthSig.result,13);
  const frontType=/\bchange ([\s\S]*?) at hFront/.exec(pb.slice(pb.indexOf("  have hFront :=")))[1];
  same("physical.hFront_full_normalized_type",frontType,hFrontExpected);
  const nextType=/\bchange ([\s\S]*?) at hNext/.exec(pb.slice(pb.indexOf("  have hNext :=")))[1];
  same("physical.hNext_full_normalized_type",nextType,specialized(afterSig.result,14));
  env.hFront=frontType;env.hNext=nextType;
  const frontFields=seq(frontType,10),frontConditional=implications(frontFields[9],1);
  same("physical.unconditional_D_lower",frontFields[0],"9≤d 14");
  ck("physical.new19_before_Q10_case",pb.indexOf("  have hFront :=")<pb.indexOf("    by_cases hTen :"));
  ck("physical.new19_no_D14_options_argument",argsAt(pb,leafNS+growthName,19).every(x=>x!=="hD14Options"));
  has("physical.D_lower_projection",pb,"have hD14Lower : 9≤d 14 := hFront.1");
  has("physical.D_small_projection",pb,"have hD14Small : d 14≤1 := hSmall.1");
  same("physical.conditional_later_guard",frontConditional.guards[0],"d 14=12 ∨ d 14=13");
  has("physical.final_conditional_call",pb,"have hOptions := hFront.2.2.2.2.2.2.2.2.2 hD14Options");
  env.hOptions=frontConditional.result;
  const resultRefs=["hOptions.1","hOptions.2.1","hFront.2.2.2.2.1","hFront.2.1.symm","hFront.2.2.2.2.2.1","hFront.2.2.2.2.2.2.1","hFront.2.2.2.2.2.2.2.1","hFront.2.2.2.2.2.2.2.2.1","hOptions.2.2"],resultFields=seq(returned[1],9);
  function refType(ref){let symm=ref.endsWith(".symm");if(symm)ref=ref.slice(0,-5);const z=ref.split("."),base=env[z[0]];if(!base)throw Error("Missing ref "+ref);let t=z.length===1?base:X.project(base,z.slice(1).map(Number));if(symm){const q=X.split(t,"=");t=q[1]+"="+q[0];}return t;}
  resultRefs.forEach((ref,j)=>{same("physical.result_projection."+j,refType(ref),resultFields[j]);projectionEvidence.push({name:"result"+j,reference:ref,type:refType(ref)});});
  const resultBody=pb.slice(pb.indexOf("  have hResult :"));
  has("physical.complete_final_tuple",norm(resultBody),"exact⟨"+resultRefs.join(",")+"⟩");
  has("physical.final_two_returns",pb,"exact ⟨hNext,hResult⟩");
  const oldCanonicalBody=body(F.parentCanonicalSource,oldCN);
  eq("canonical.same_proof_except_supplier",cb.replaceAll(pn,oldPN),oldCanonicalBody);
  has("canonical.SAME_pair_normalization",cb,"simpa only [N,Nat.add_assoc] using hSame");
  has("canonical.guard_indices",cb,"(hGuards 7 (by omega)) (hGuards 8 (by omega))\n    (hGuards 10 (by omega)) (hGuards 11 (by omega))\n    (hGuards 13 (by omega))");
  has("canonical.final_projection",cb,"exact hPorts.2.1");
  const finalProjected=X.subst(X.project(g.result,[2,1]),{f:"columnSum f W",L:"W"}).replace(/columnSum f W (\d+)/g,"columnSum f W $1");
  same("canonical.final_projected_result",finalProjected,implications(cs.result,8).result);
  const corr=JSON.parse(F.canonicalCorrection);
  eq("history.corrected_source",corr.current_source.git_blob,pins.canonicalSource.git_blob);eq("history.original_source",corr.original_source.git_blob,pins.canonicalOriginalSource.git_blob);
  eq("history.exact_single_declaration_replacement",corr.changes.length,1);
  eq("history.whole_source_forward",F.canonicalOriginalSource.replace(corr.changes[0].before,corr.changes[0].after),F.canonicalSource);
  eq("history.whole_source_inverse",F.canonicalSource.replace(corr.changes[0].after,corr.changes[0].before),F.canonicalOriginalSource);
  eq("history.source_body_literal",body(F.canonicalOriginalSource,cn),cb);
  eq("history.original7_literal",H.binders(H.signature(F.canonicalOriginalSource,cn).header,cn),cbind);
  const oldAuditLast=auditExamples(F.canonicalOriginalAudit).at(-1),newAuditLast=auditExamples(F.canonicalAudit).at(-1);
  const correctedOldAudit=oldAuditLast.replace("columnSum f W 13=4 ∨ columnSum f W 13=13","columnSum f W 13=5 ∨ columnSum f W 13=14").replace("columnSum f W 14=4","columnSum f W 14=3").replace("columnSum f W 14=13","columnSum f W 14=12");
  eq("history.audit_exact_conditional_replacement",correctedOldAudit,newAuditLast);
  eq("history.whole_audit_forward",F.canonicalOriginalAudit.replace(oldAuditLast,newAuditLast),F.canonicalAudit);
  eq("history.no_native_failure",corr.native_failure,false);
  function gcdInt(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b){const r=a%b;a=b;b=r;}return a;}
  function floorDiv(a,b){if(b<=0n)throw Error("nonpositive divisor");return a>=0n?a/b:-((-a+b-1n)/b);}
  function addPoly(a,b){return a.map((v,i)=>v+b[i]);}
  function scalePoly(a,k){return a.map(v=>v*k);}
  function subPoly(a,b){return addPoly(a,scalePoly(b,-1n));}
  function constantPoly(vars,c){return [...vars.map(()=>0n),BigInt(c)];}
  function arith(raw,vars){
    const s=raw.replace(/\s+/g,""),tokens=s.match(/[A-Za-z_][A-Za-z0-9_]*|\d+|[()+*]/g)||[];
    if(tokens.join("")!==s)throw Error("Scalar arithmetic token "+raw);
    let at=0;
    function atom(){const t=tokens[at++];if(t==="("){const p=sum();if(tokens[at++]!==")")throw Error("arithmetic close");return p;}if(/^\d+$/.test(t||""))return constantPoly(vars,t);const j=vars.indexOf(t);if(j<0)throw Error("Unknown scalar variable "+t);const p=constantPoly(vars,0);p[j]=1n;return p;}
    function prod(){let p=atom();while(tokens[at]==="*"){at++;const q=atom(),pc=p.slice(0,-1).every(v=>v===0n),qc=q.slice(0,-1).every(v=>v===0n);if(!pc&&!qc)throw Error("Nonlinear scalar expression");p=pc?scalePoly(q,p[p.length-1]):scalePoly(p,q[q.length-1]);}return p;}
    function sum(){let p=prod();while(tokens[at]==="+"){at++;p=addPoly(p,prod());}return p;}
    const p=sum();if(at!==tokens.length)throw Error("Unused scalar tokens");return p;
  }
  function splitMaybe(s,op){try{return X.split(s,op);}catch(e){if(String(e).includes("Missing top-level"))return null;throw e;}}
  function formula(s,vars){
    s=X.strip(s);for(const op of["∨","∧"]){const p=splitMaybe(s,op);if(p)return{op,left:formula(p[0],vars),right:formula(p[1],vars)};}
    let depth=0;for(let i=0;i<s.length;i++){if(s[i]==="(")depth++;else if(s[i]===")")depth--;else if(depth===0&&["=","≤","<"].includes(s[i]))return{op:s[i],left:arith(s.slice(0,i),vars),right:arith(s.slice(i+1),vars),text:s};}
    throw Error("Unknown scalar proposition "+s);
  }
  function dnfJoin(a,b){const o=[];for(const x of a)for(const y of b)o.push([...x,...y]);return o;}
  function asDNF(p,truth){
    if(p.op==="∧"||p.op==="∨"){const and=truth?p.op==="∧":p.op==="∨";const a=asDNF(p.left,truth),b=asDNF(p.right,truth);return and?dnfJoin(a,b):[...a,...b];}
    const d=subPoly(p.right,p.left),one=constantPoly(p.left.slice(0,-1),-1);
    if(p.op==="=")return truth?[[d,scalePoly(d,-1n)]]:[[addPoly(d,one)],[addPoly(scalePoly(d,-1n),one)]];
    if(p.op==="≤")return truth?[[d]]:[[addPoly(scalePoly(d,-1n),one)]];
    if(p.op==="<")return truth?[[addPoly(d,one)]]:[[scalePoly(d,-1n)]];
    throw Error("Unknown relation");
  }
  function showPoly(p,vars){return{coefficients:Object.fromEntries(vars.map((v,i)=>[v,p[i].toString()]).filter(([,c])=>c!=="0")),constant:p[p.length-1].toString(),relation:">=0"};}
  function roundPoly(p){let g=0n;for(const c of p.slice(0,-1))g=gcdInt(g,c);return g>1n?[...p.slice(0,-1).map(c=>c/g),floorDiv(p[p.length-1],g)]:p;}
  function canonicalPolys(list){
    const m=new Map();
    for(const raw of list){
      const p=roundPoly(raw),allzero=p.slice(0,-1).every(c=>c===0n);
      if(allzero&&p[p.length-1]>=0n)continue;
      const key=p.slice(0,-1).join(","),old=m.get(key);
      if(!old||p[p.length-1]<old[old.length-1])m.set(key,p);
    }
    return [...m.entries()].sort((a,b)=>(a[0]<b[0]?-1:a[0]>b[0]?1:0)).map(x=>x[1]);
  }
  function proveInfeasible(raw,vars){
    let ps=canonicalPolys(raw),active=vars.map((_,i)=>i);const steps=[];
    for(;;){
      const contradiction=ps.find(p=>p.slice(0,-1).every(v=>v===0n)&&p[p.length-1]<0n);
      if(contradiction)return{proved:true,contradiction:showPoly(contradiction,vars),steps};
      if(active.length===0)return{proved:false,residual:ps.map(p=>showPoly(p,vars)),steps};
      const choices=active.map(i=>{
        const unary=ps.filter(p=>p.slice(0,-1).every((v,j)=>j===i||v===0n));
        const lows=unary.filter(p=>p[i]>0n).map(p=>-floorDiv(p[p.length-1],p[i]));
        const highs=unary.filter(p=>p[i]<0n).map(p=>floorDiv(p[p.length-1],-p[i]));
        const low=lows.length?lows.reduce((a,b)=>a>b?a:b):null,high=highs.length?highs.reduce((a,b)=>a<b?a:b):null;
        return{i,positive:ps.filter(p=>p[i]>0n).length,negative:ps.filter(p=>p[i]<0n).length,constant:low!==null&&high!==null&&low>=high};
      }).sort((a,b)=>Number(b.constant)-Number(a.constant)||a.i-b.i);
      const c=choices[0],pos=ps.filter(p=>p[c.i]>0n),neg=ps.filter(p=>p[c.i]<0n),zero=ps.filter(p=>p[c.i]===0n),next=zero.slice();
      for(const a of pos)for(const b of neg)next.push(addPoly(scalePoly(a,-b[c.i]),scalePoly(b,a[c.i])));
      const before=ps.length;ps=canonicalPolys(next);active=active.filter(i=>i!==c.i);
      steps.push({variable:vars[c.i],input_count:before,positive_count:pos.length,negative_count:neg.length,nonnegative_combinations:pos.length*neg.length,rounded_remaining:ps.map(p=>showPoly(p,vars))});
      if(ps.length>4000)throw Error("Independent elimination size limit");
    }
  }

  const atoms=[];
  for(const[row,width]of[["f","L"],["a","(L+1)"],["e","(L+2)"],["d","N"],["u","N"],["r","N"],["q","N"],["s","(N+1)"],["v","(N+1)"]])
    for(const i of[6,7,11,12,13,14,15]){
      const tag=row.toUpperCase()+i;
      atoms.push({term:row+" "+i,name:tag},{term:"carry "+row+" "+i,name:"L"+tag},{term:"backCarry "+row+" "+width+" "+i,name:"B"+tag});
    }
  function abstractPoint(raw){let s=raw.replace(/\s+/g,"");for(const a of atoms.slice().sort((a,b)=>b.term.replace(/\s+/g,"").length-a.term.replace(/\s+/g,"").length))s=s.split(a.term.replace(/\s+/g,"")).join(a.name);return s;}
  const mathematicalImplications=[];
  function proveImplication(id,positive,target,negative=[]){
    const expressions=[...positive,target,...negative].map(abstractPoint);
    const vars=[...new Set(expressions.flatMap(s=>s.match(/[A-Za-z_][A-Za-z0-9_]*/g)||[]))].sort();
    const hyps=positive.map(s=>formula(abstractPoint(s),vars)),negs=negative.map(s=>formula(abstractPoint(s),vars)),goal=formula(abstractPoint(target),vars);
    let clauses=[[]];for(const h of hyps)clauses=dnfJoin(clauses,asDNF(h,true));for(const h of negs)clauses=dnfJoin(clauses,asDNF(h,false));clauses=dnfJoin(clauses,asDNF(goal,false));
    const naturals=vars.map((v,i)=>{const p=constantPoly(vars,0);p[i]=1n;return p;}),runs=[];
    const bitVars=vars.filter(v=>positive.some(h=>abstractPoint(h)===v+"≤1"));
    let bitCases=[{}];for(const v of bitVars)bitCases=bitCases.flatMap(c=>[{...c,[v]:0},{...c,[v]:1}]);
    for(let bi=0;bi<bitCases.length;bi++)for(let ci=0;ci<clauses.length;ci++){
      const assignment=bitCases[bi],raw=[...naturals,...clauses[ci]].map(original=>{
        const p=original.slice();for(const[v,k]of Object.entries(assignment)){const i=vars.indexOf(v);p[p.length-1]+=p[i]*BigInt(k);p[i]=0n;}return p;
      }),proof=proveInfeasible(raw,vars);
      ck("math."+id+"."+bi+"."+ci,proof.proved,{bit_case:assignment,counterexample_clause:ci,contradiction:proof.contradiction,steps:proof.steps.length});
      runs.push({bit_case:assignment,counterexample_clause:ci,initial:canonicalPolys(raw).map(p=>showPoly(p,vars)),...proof});
    }
    mathematicalImplications.push({id,positive,negative,target,variables:vars,exhaustive_bit_partition:bitVars,runs});
  }
  const oneEquation=seq(env.hOneCorridor,5)[1],nineCase=seq(env.hNine,10)[9];
  same("math.Q12_equation",oneEquation,"f 12+2=d 12+9*backCarry f L 12");
  proveImplication("F12four_Q12twelve",["f 12=4",oneEquation,nineCase],"q 12=12");
  const fwdThree=seq(env.hForwardTwelve,3),gFour=seq(env.hGrowingFour,4);
  proveImplication("F13five_fourteen_DAE",["f 13=5 ∨ f 13=14",fwdThree[0],fwdThree[1],...gFour,"backCarry f L 13≤1"],"d 13=11 ∧ a 13=9 ∧ e 13=14");
  const smallNeeded="carry d 14=1 ∧ carry u 14=0 ∧ backCarry d N 14=0 ∧ backCarry u N 14=0 ∧ backCarry r N 14=0";
  proveImplication("Q13ten_supplies_existing18",["d 13=11","q 13=10",env.hForwardTwelve],smallNeeded);
  proveImplication("D14_unconditional_contradiction",["9≤d 14","d 14≤1"],"0=1");
  const nextLow="carry d 14=1 ∧ carry u 14=0 ∧ carry r 14=0 ∧ carry q 14=1 ∧ carry s 14=1 ∧ carry v 14=1",
    nextBack="backCarry d N 14=1 ∧ backCarry u N 14=0 ∧ backCarry r N 14=1 ∧ backCarry s (N+1) 14=0 ∧ backCarry v (N+1) 14=0";
  const forwardCommon=seq(env.hForward,7).slice(0,5);
  proveImplication("Q13fifteen_and_exact_next_frame",["d 13=11",env.hForwardTwelve,...forwardCommon],"q 13=15 ∧ "+nextLow+" ∧ "+nextBack,["q 13=10"]);
  const nextLowText=/have hNextLow\s*:\s*([\s\S]*?)\s*:= by omega/.exec(pb)[1],nextBackText=/have hNextBack\s*:\s*([\s\S]*?)\s*:= by omega/.exec(pb)[1];
  same("physical.actual_next_low_type",nextLowText,nextLow);same("physical.actual_next_back_type",nextBackText,nextBack);
  const currentType=/have hCurrent\s*:\s*([\s\S]*?)\s*:= by/.exec(pb)[1],currentBranches=X.split(currentType,"∨");
  same("physical.current_correlated_F_cases",currentType,"(f 13=5 ∧ backCarry f L 13=0 ∧ carry f 14=0) ∨ (f 13=14 ∧ backCarry f L 13=1 ∧ carry f 14=1)");
  proveImplication("current_F5_low",["f 13=5","backCarry f L 13=0",growFields[8]],currentBranches[0]);
  proveImplication("current_F14_low",["f 13=14","backCarry f L 13=1",growFields[8]],currentBranches[1]);
  const smallBackSig=psig(F.physicalSource,"back_small"),highBackSig=psig(F.physicalSource,"back_high");
  same("back_small.premise",H.binders(smallBackSig.header,"back_small").at(-1).type,"q i≤8");
  same("back_small.result",smallBackSig.result,"backCarry q L i=0");
  same("back_high.premise",H.binders(highBackSig.header,"back_high").at(-1).type,"10≤q i");
  same("back_high.result",highBackSig.result,"backCarry q L i=1");
  applications.push(application("physical.current_small_back",pb.slice(pb.indexOf("  have hCurrent :")),"back_small",smallBackSig,["f","L","13","hf","(by omega)","(by omega)"]));
  applications.push(application("physical.current_high_back",pb.slice(pb.indexOf("  have hCurrent :")),"back_high",highBackSig,["f","L","13","hf","(by omega)","(by omega)"]));
  proveImplication("F5_back_small_domain",["f 13=5"],"f 13≤8");proveImplication("F14_back_high_domain",["f 13=14"],"10≤f 13");
  proveImplication("front_previous_and_next_low",["a 13=9","e 13=14",...growFields.slice(4,8)],"a 13=9 ∧ e 13=14 ∧ backCarry a (L+1) 13=0 ∧ backCarry e (L+2) 13=1 ∧ carry a 14=0 ∧ carry e 14=1");
  proveImplication("new29_D14_options",[nextType],"d 14=12 ∨ d 14=13");
  proveImplication("width14_impossible",["L=14","f 6=9","f 7=17","f 6=f 7"],"0=1");
  proveImplication("width15_after_boundary",["14≤L"],"15≤L",["L=14"]);
  proveImplication("room_new19",["15≤L"],"13+1<L");
  proveImplication("room_new29",["15≤L"],"14+1<L+3");
  proveImplication("room_existing18",["15≤L"],"14<L+3");
  proveImplication("canonical_guard_room",["14≤W"],"7<W+4 ∧ 8<W+4 ∧ 10<W+4 ∧ 11<W+4 ∧ 13<W+4");
  const changeBody=span(pb,"  change iterPairs f L 7","  have hPrevious :=").replace(/^  change /,"").trim();
  same("physical.body_result_exact",changeBody,pLet.rest);
  const normalizedLets=pLet.lets.map(x=>x.replace(/^let /,"  let "));
  normalizedLets.forEach((line,j)=>has("physical.definition_in_proof."+j,pb,line));
  has("physical.growing_clock_source",pb,"frame_F_seventeen_zero f L hf");
  has("physical.U_actual_map",pb,"let u := nextColumns d N");
  has("physical.R_actual_map",pb,"let r := nextColumns u N");
  has("physical.Q_actual_map",pb,"let q := nextColumns r N");
  has("physical.S_actual_map",pb,"let s := nextColumns q N");
  has("physical.V_actual_map",pb,"let v := nextColumns s (N+1)");

  const descriptions=[
    "Both new endpoints preserve the original full modules: exact whole-source inverses remove only the new declarations, their axiom-print lines and the two physical imports; all older audits remain literal prefixes.",
    "The new physical endpoint has exactly12 arguments. The canonical endpoint preserves all original7 callers; palindrome and the F7/F8/F9/F10/F11/F12/F13 conditions remain conclusion-side.",
    "The nine physical let aliases retain the identical F/A/E/D/U/R/Q/S/V history; no independent row, carry, width or future guard is supplied.",
    "The SAME iterPairs7 equality, admissibility and three nongrowth clocks are retained before the five implication guards at7/8/10/11/13.",
    "The full prior thirteenth-one result is reused by exact source projections; the new review checks those projections without replaying the prior mathematical suite.",
    "F12=4 selects Q12=12 from the existing two exact profiles and the retained F12/D12 balance.",
    "F13=5 or14 forces D13/A13/E13=11/9/14 using the existing forward and growing formulas, including the actual F reflected bit.",
    "The literal parent frame construction derives all admissible rows and clocks internally; every invoked private helper is present in the current source.",
    "The width15 proof is unchanged: at width14, reflection identifies F6=9 with F7=17. No stronger room premise is added to either endpoint.",
    "The new growing19 endpoint is applied before excluding Q13=10. Its unconditional D14>=9 is available without assuming the later D14 cases.",
    "The Q13=10 profile supplies exactly the five low/back inputs required by existing public18. Its result D14<=1 contradicts the prior lower bound.",
    "The external18 application is checked against its complete source contract and existing38+9 receipt. Its private proof and historical imported audit are not rerun or credited with new native status.",
    "The surviving Q13=15 profile supplies every actual low/back bit needed by new29 at14, including V's carry and both S/V reflected bits.",
    "The new29 return gives D14=12 or13. Only then is the conditional part of new19 applied; the logical ordering is noncircular.",
    "Every final physical conjunction projection, including the reversed A14+5=D14 equality, matches the literal result field.",
    "The canonical proof is byte-identical to the prior proof apart from the new supplier name. It uses local copied guard transport and the complete SAME pair equality.",
    "The canonical guard indices all fit the derived width; no external selected frame, guard14, new history premise or changed witness occurs.",
    "Both new imported examples reproduce the entire public types and explicitly apply every12/every7 argument; older examples remain unchanged.",
    "The pre-review canonical construction correction is preserved with exact forward/inverse source and audit checks. It fixes only the appended inlet5/14 and output2/3/11/12, with the original7 callers and proof body unchanged.",
    "This is a source/math/API delta review only. No author producer, old table or suite, host, native compile, object replay, reference mutation or admission is performed."
  ];
  descriptions.forEach((text,j)=>findings.push({id:"F"+String(j+1).padStart(2,"0"),text}));
  return{schema:"p196-independent-one-four-five-fourteen-consumers-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",
    check_count:checks.length,finding_count:findings.length,new_arities:[12,7],new_explicit_arguments:19,
    current:{physical:{source:pins.physicalSource,audit:pins.physicalAudit},canonical:{source:pins.canonicalSource,audit:pins.canonicalAudit}},
    complete_new_types:[{name:pn,binders:pbind,result:ps.result},{name:cn,binders:cbind,result:cs.result}],
    full_audit_examples:auditEvidence,exact_applications:applications,projection_evidence:projectionEvidence,
    new_logical_implications:mathematicalImplications,checks,findings,
    canonical_construction_history:{correction:pins.canonicalCorrection,old_source:pins.canonicalOriginalSource,old_audit:pins.canonicalOriginalAudit,public_body_unchanged:true,native_failure:false},
    reused_reviews:I.reused_reviews,provenance:pins.reproduction,
    restrictions:{old_suites:0,old_censuses:0,author_programs:0,host:0,native:0,refs:0,new_source_edits:0,new_audit_edits:0},
    qualification:"The new29/19 source has its own1356+20 receipt. External18 is reused only within its recorded source/API scope; native custody is separately owned. No actual24 theorem or e81b34 parent proof is covered by this receipt."
  };
}
