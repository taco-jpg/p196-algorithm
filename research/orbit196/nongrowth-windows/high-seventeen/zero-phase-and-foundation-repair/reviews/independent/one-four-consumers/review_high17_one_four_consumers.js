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

function reviewHighSeventeenOneFourConsumers(I){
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
  for(const[k,e]of Object.entries(I.files)){ck("input."+k+".raw",typeof e.raw==="string");const p=U.pin(e.raw);for(const n of ["bytes","sha256","git_blob"])eq("input."+k+"."+n,p[n],e[n]);pins[k]=p;F[k]=e.raw;}
  const fixed={
   physicalSource:"fce3a31710bc33d23f435399662f5ba077ed57e9",physicalAudit:"d493763204e810c1268659cad7311c7a6dcb1956",
   canonicalSource:"3e6e7fb339ec7b86fcf98c44eab896ab5434a1c1",canonicalAudit:"6ef7f3b21ebcf5099bc6b389b5c4e75ac74c712f",
   parentPhysicalSource:"e17f855c6a4767fb6f6cf4fb171be0c498c9c262",parentPhysicalAudit:"b41f48f13ce7deed44b2415f9ec63307734518a3",
   parentCanonicalSource:"7a50729f8be249b9241a60d13f1a656d3e364568",parentCanonicalAudit:"dc9e3d87df0273ec1890cab4f5c79bc40b98220e",
   forwardSource:"c460bbdc4ec726d9c95193dc9f7eefc7f5194faa",forwardAudit:"58c959d7d0d3c0b2f5bc76b50ed1ca07fede0cf2",
   foundation:"8a865176625283648a8a20dd2411ed77670eb0a2",actualAPI:"f22fe956ff1c49f4722807ddcdb9cbf693225bbd",double:"a10df83304707039c299ff7737d31a057e5f1749",
   new79Review:"f62e22f2fb9ad3c3fe1611fa6cc942a3dfed8492",parent322Review:"6078cf93ef17f186909dbd563a025f3c3c8620ae",authorReproduction:"7e38a2612d66012660c17d3722df5febe0253b06"
  };
  for(const[k,v]of Object.entries(fixed))eq("fixed."+k,pins[k].git_blob,v);
  const pn="high_seventeen_one_four_next_candidates",cn="actual_high_seventeen_one_four_next_candidates";
  const pns="P196.Direct196Nongrowth.HighSeventeenZeroForwardGuard",cns="P196.Direct196Nongrowth.HighSeventeenZeroActualGuard";
  const pblock=H.block(F.physicalSource,pn),cblock=H.block(F.canonicalSource,cn),ps=H.signature(pblock,pn),cs=H.signature(cblock,cn),pb=body(F.physicalSource,pn),cb=body(F.canonicalSource,cn);
  const oldPN="high_seventeen_one_three_six_fifteen_impossible",oldCN="actual_high_seventeen_one_three_thirteenth_not_six_fifteen";
  const priorP="high_seventeen_double_zero_thirteenth_one_corridor",priorC="actual_high_seventeen_double_zero_thirteenth_one_corridor";
  const priorPS=H.signature(F.parentPhysicalSource,priorP),priorCS=H.signature(F.parentCanonicalSource,priorC);
  eq("physical.whole_parent_inverse",F.physicalSource.replace(pblock+"\n\n#print axioms "+pn+"\n\n","").replace("import P196.Direct196Nongrowth.HighSeventeenOneFourFollowing\n",""),F.parentPhysicalSource);
  eq("canonical.whole_parent_inverse",F.canonicalSource.replace(cblock+"\n\n#print axioms "+cn+"\n\n",""),F.parentCanonicalSource);
  ck("physical.audit_parent_literal",F.physicalAudit.startsWith(F.parentPhysicalAudit));ck("canonical.audit_parent_literal",F.canonicalAudit.startsWith(F.parentCanonicalAudit));
  eq("physical.imports",imports(F.physicalSource),["P196.Direct196Nongrowth.HighSeventeenOneFourFollowing",...imports(F.parentPhysicalSource)]);
  eq("canonical.imports",imports(F.canonicalSource),imports(F.parentCanonicalSource));
  eq("physical.public_inventory",publics(F.physicalSource),[...publics(F.parentPhysicalSource),pn]);eq("canonical.public_inventory",publics(F.canonicalSource),[...publics(F.parentCanonicalSource),cn]);
  for(const label of ["physical","canonical"]){
    eq(label+".private_names_literal",privates(F[label+"Source"]),privates(F["parent"+label[0].toUpperCase()+label.slice(1)+"Source"]));
    ck(label+".new_proof_no_bypass",!/\b(?:sorry|admit|native_decide|axiom|unsafe)\b|by_contra/.test(label==="physical"?pblock:cblock));
  }
  eq("canonical.guard_helper_literal",H.block(F.canonicalSource,"actual_seven_step_guards"),H.block(F.parentCanonicalSource,"actual_seven_step_guards"));
  eq("canonical.congruence_helper_literal",H.block(F.canonicalSource,"nongrowing_columns_congr"),H.block(F.parentCanonicalSource,"nongrowing_columns_congr"));
  const pExpected=[
   ["f","Nat → Nat"],["L","Nat"],["hf","Admissible L f"],["hRoom","13≤L"],
   ["hPrefix","[f 0,f 1,f 2,f 3,f 4,f 5,f 6]=[18,16,13,5,17,6,9]"],
   ["hF7","f 7=17"],["hF8","f 8=0"],["hF9","f 9=0"],["hF10Nine","f 10=9"],["hF11One","f 11=1"],["hF12Four","f 12=4"],["hF13Cases","f 13=4 ∨ f 13=13"]
  ];
  const cExpected=[
   ["t","Nat"],["W","Nat"],["f","Nat → Nat"],["ht","3≤t"],["hf","Canonical (orbit 196 (t-3)) f W"],["hRoom","9≤W"],
   ["hPrefix","[columnSum f W 0,columnSum f W 1,columnSum f W 2,columnSum f W 3,columnSum f W 4,columnSum f W 5,columnSum f W 6]=[18,16,13,5,17,6,9]"]
  ];
  const pbind=H.binders(ps.header,pn),cbind=H.binders(cs.header,cn);
  for(const[label,bs,expected]of [["physical12",pbind,pExpected],["canonical7",cbind,cExpected]]){
    eq(label+".arity",bs.length,expected.length);eq(label+".names",bs.map(x=>x.name),expected.map(x=>x[0]));bs.forEach((x,i)=>same(label+".binder."+x.name,x.type,expected[i][1]));
  }
  const oldCB=H.binders(priorCS.header,priorC);eq("canonical.original7_literal_binders",cbind,oldCB);
  const cResult="Palindrome (orbit 196 (t+7)) → columnSum f W 7=17 → columnSum f W 8=0 → columnSum f W 9=0 → columnSum f W 10=9 → columnSum f W 11=1 → columnSum f W 12=4 → (columnSum f W 13=4 ∨ columnSum f W 13=13) → (columnSum f W 14=2 ∨ columnSum f W 14=4 ∨ columnSum f W 14=11 ∨ columnSum f W 14=13)";
  same("canonical.complete_return",cs.result,cResult);
  const pLet=peelLets(ps.result),oldLet=peelLets(priorPS.result),pFields=seq(pLet.rest,6),oldFields=seq(oldLet.rest,6);
  eq("physical.SAME_aliases",pLet.lets,oldLet.lets);eq("physical.outer_fields",pFields.length,6);
  for(let i=0;i<5;i++)same("physical.retained_outer."+i,pFields[i],oldFields[i]);
  const g=implications(pFields[5],5),oldG=implications(oldFields[5],5);
  for(let i=0;i<5;i++)same("physical.guard."+i,g.guards[i],oldG.guards[i]);
  eq("physical.guard_positions",g.guards.map(x=>Number(/\(s (\d+)\)/.exec(x)[1])),[7,8,10,11,13]);
  const afterName="after_six_nine_two_profiles",growthName="three_growing_four_thirteen_next_candidates",afterSig=H.signature(F.forwardSource,afterName),growthSig=H.signature(F.forwardSource,growthName);
  const returned=seq(g.result,2);eq("physical.two_complete_returns",returned.length,2);
  same("physical.full29_return_at14",returned[0],specialized(afterSig.result,14));same("physical.full20_return_at13",returned[1],specialized(growthSig.result,13));
  const applications=[];
  for(const[label,src,audit,ns,n,sig,bs]of [["physical",F.physicalSource,F.physicalAudit,pns,pn,ps,pbind],["canonical",F.canonicalSource,F.canonicalAudit,cns,cn,cs,cbind]]){
    const ex=auditExamples(audit).at(-1),es=H.signature(ex,"",true);same(label+".audit.complete_type",es.type,sig.type);
    applications.push(application(label+".audit.application",ex,ns+"."+n,sig,bs.map(x=>x.name)));
    eq(label+".audit.complete_applied_body",ex.slice(es.header.length).trim(),":= by\n  exact "+ns+"."+n+" "+bs.map(x=>x.name).join(" "));
    has(label+".source.print",src,"#print axioms "+n);has(label+".audit.print",audit,"#print axioms "+ns+"."+n);
  }

  applications.push(application("physical.parent10",pb,priorP,priorPS,["f","L","hf","hRoom","hPrefix","hF7","hF8","hF9","hF10Nine","hF11One"]));
  const leafNS="HighSeventeenOneFourFollowing.";
  applications.push(application("physical.leaf29",pb,leafNS+afterName,afterSig,
   ["d","u","r","q","s","v","N","14","hD","hU","hR","hQ","hS","hV","(by omega)","(by dsimp [N]; omega)",
    "hDNg","hUNg","hRNg","hQG","hSNg","(fun _ _ => rfl)","(fun _ _ => rfl)","(fun _ _ => rfl)","(fun _ _ => rfl)","(fun _ _ => rfl)","hQ13","hNextLow","hNextBack"]));
  applications.push(application("physical.leaf20",pb,leafNS+growthName,growthSig,
   ["f","a","e","d","L","13","hf","hA","hE","(by omega)","hFG","hAG","hEG","rfl","rfl","rfl","hCurrent","(by omega)","(by omega)","hD14Cases"]));
  applications.push(application("canonical.parent7",cb,priorC,priorCS,["t","W","f","ht","hf","hRoom","hPrefix"]));
  eq("canonical.parent_conclusion_arguments",argsAt(cb,priorC,13).slice(7),["hPal","hF7","hF8","hF9","hF10","hF11"]);
  applications.push(application("canonical.physical12",cb,"HighSeventeenZeroForwardGuard."+pn,ps,
   ["ff","W","hAdm","(by omega)","hPrefix","hF7","hF8","hF9","hF10","hF11","hF12","hF13"]));
  const admSig=H.signature(F.foundation,"canonical_admissible");
  applications.push(application("canonical.admissibility",cb,"NormalizationBridge.canonical_admissible",admSig,
   ["(orbit 196 (t-3))","f","W","hf"]));
  const guardSig=psig(F.canonicalSource,"actual_seven_step_guards");
  applications.push(application("canonical.actual_guard_transport",cb,"actual_seven_step_guards",guardSig,
   ["t","W","f","s","ht","hf","hSameActual","hSNg","hVNg","hWNg","hPal"]));
  const frameOld=span(H.block(F.parentPhysicalSource,oldPN),"  have hBase :=","  have hQ13 :"),frameNew=span(pb,"  have hBase :=","  have hQ13 :");
  eq("physical.literal_frame_room_proof",frameNew,frameOld);
  const frameNames=["frame_F_seventeen_zero","frame_A_seven_eight","frame_E_fourteen_fifteen","frame_D_high","frame_U_five","frame_R_ten_eleven","frame_Q_one_four","back_small","back_high","back_bit"];
  for(const n of frameNames){ck("physical.private_visible."+n,privates(F.physicalSource).includes(n));eq("physical.helper_literal."+n,H.block(F.physicalSource,n),H.block(F.parentPhysicalSource,n));}
  has("physical.parent_tuple",pb,"rcases hPrevious with ⟨hSame,hS,hSNg,hVNg,hWNg,hRestrict⟩");
  has("physical.preserve_same_three_clocks",pb,"refine ⟨hSame,hS,hSNg,hVNg,hWNg,?_⟩");
  has("physical.guard_intros",pb,"intro hGuard7 hGuard8 hGuard10 hGuard11 hGuard13");
  has("physical.parent_guard_application",pb,"have hPorts := hRestrict hGuard7 hGuard8 hGuard10 hGuard11 hGuard13");
  const oldParts=seq(oldG.result,3);eq("physical.parent_ports_arity",oldParts.length,3);
  const all=oldParts[0],forward=oldParts[1],growing=oldParts[2],old=X.project(all,[2]),corridor=X.project(old,[1,2,2]),nine=X.project(old,[2,1]);
  same("physical.hAll_room_projection",X.project(all,[1]),"14≤L");
  for(const[variable,term]of [["hAll","hPorts.1"],["hForward","hPorts.2.1"],["hGrowing","hPorts.2.2"],["hOld","hAll.2"],["hCorridor","hOld.1.2.2"],["hNine","hOld.2.1"]])
   has("physical.projection."+variable,pb,"have "+variable+" := "+term);
  const oneField=X.project(corridor,[2,2,2,2,2,2,1]),one=implications(oneField,1);
  same("physical.one_corridor_guard",one.guards[0],"f 11=1");
  same("physical.one_corridor_equation",H.chain(one.result)[1],"f 12+2=d 12+9*backCarry f L 12");
  has("physical.one_corridor_application",pb,"have hOneCorridor := hCorridor.2.2.2.2.2.2.1 hF11One");
  const nineParts=H.chain(nine),nineCases=X.split(nineParts.at(-1),"∨").map(H.chain);
  eq("physical.nine_return_cases",nineCases.length,2);
  same("physical.nine_case0_D",nineCases[0][0],"d 12=5");same("physical.nine_case0_Q",nineCases[0][3],"q 12=3");
  same("physical.nine_case1_D",nineCases[1][0],"d 12=6");same("physical.nine_case1_Q",nineCases[1][3],"q 12=12");
  const d12Selections=[{D:5,Q:3},{D:6,Q:12}].map(p=>({...p,backF12:(4+2-p.D)/9})).filter(p=>Number.isInteger(p.backF12)&&p.backF12>=0);
  eq("physical.F12four_selects_Q12twelve",d12Selections,[{D:6,Q:12,backF12:0}]);
  const forwardField=X.project(forward,[2,2,2,2,2,2]),forwardTwelve=implications(forwardField,1);
  same("physical.forward_twelve_guard",forwardTwelve.guards[0],"q 12=12");
  const forwardTerms=H.chain(forwardTwelve.result);same("physical.D13_lower",forwardTerms[0],"10≤d 13");same("physical.D13_upper",forwardTerms[1],"d 13≤11");
  const growingField=X.project(growing,[2,2,2,2,2,2,2,2,2,2]),growingFour=implications(growingField,1);
  same("physical.growing_four_guard",growingFour.guards[0],"f 12=4 ∨ f 12=13");
  const growingFourTerms=H.chain(growingFour.result);
  same("physical.A13_relation",growingFourTerms[1],"a 13+2=d 13");
  same("physical.E13_relation",growingFourTerms[2],"e 13=d 13+3");
  same("physical.F13_relation",growingFourTerms[3],"f 13+6=d 13+9*backCarry f L 13");
  has("physical.forward_projection_application",pb,"have hForwardTwelve := hForward.2.2.2.2.2.2 hQ12");
  has("physical.growing_projection_application",pb,"have hGrowingFour := hGrowing.2.2.2.2.2.2.2.2.2.2 (Or.inl hF12Four)");
  const f13Selections=[];for(const f13 of [4,13])for(const d13 of [10,11]){
    const back=(f13+6-d13)/9;if(Number.isInteger(back)&&0<=back&&back<=1)f13Selections.push({F13:f13,D13:d13,backF13:back,A13:d13-2,E13:d13+3});
  }
  eq("physical.F13_two_cases_same_D10",f13Selections,[{F13:4,D13:10,backF13:0,A13:8,E13:13},{F13:13,D13:10,backF13:1,A13:8,E13:13}]);
  for(const[n,t]of [["hD13","d 13=10"],["hA13","a 13=8"],["hE13","e 13=13"],["hQ13","q 13=6"]])has("physical.selected_fact."+n,pb,"have "+n+" : "+t+" := by omega");
  function orCases(s){const out=[];for(;;){try{const x=X.split(s,"∨");out.push(X.strip(x[0]));s=x[1];}catch(e){if(!String(e.message).startsWith("Missing top-level"))throw e;out.push(X.strip(s));return out;}}}
  const three=orCases(forwardTerms[2]).map(H.chain);eq("physical.forward_twelve_case_count",three.length,3);
  same("physical.forward_case1_D",three[1][0],"d 13=11");same("physical.forward_case2_D",three[2][0],"d 13=11");
  const selectedExpected=["d 13=10","u 13=1","r 13=3","q 13=6","s 13=9","backCarry d N 14=1","backCarry u N 14=0","backCarry r N 14=0","backCarry q N 13=0","carry d 14=1","carry u 14=0","carry r 14=0","carry q 14=0","carry s 14=1"];
  eq("physical.selected_row_field_count",three[0].length,selectedExpected.length);three[0].forEach((v,i)=>same("physical.selected_row."+i,v,selectedExpected[i]));
  const commonForward=H.chain(forward).slice(0,5),nextFacts=[...three[0],...commonForward];
  const nextLow=["carry d 14=1","carry u 14=0","carry r 14=0","carry q 14=0","carry s 14=1","carry v 14=1"],nextBack=["backCarry d N 14=1","backCarry u N 14=0","backCarry r N 14=0","backCarry s (N+1) 14=0","backCarry v (N+1) 14=0"];
  for(const[field,list]of [["lower",nextLow],["reflected",nextBack]])list.forEach((v,i)=>ck("physical.next29."+field+"."+i,nextFacts.some(x=>norm(x)===norm(v)),{required:v}));
  same("physical.hNextLow_type",/have hNextLow :\s*([\s\S]*?) := by omega/.exec(pb)[1],nextLow.join(" ∧ "));
  same("physical.hNextBack_type",/have hNextBack :\s*([\s\S]*?) := by omega/.exec(pb)[1],nextBack.join(" ∧ "));
  const gTerms=H.chain(growing);
  const nextGrowth=["backCarry a (L+1) 13=0","backCarry e (L+2) 13=1","carry a 14=0","carry e 14=1","carry f 14=backCarry f L 13"];
  nextGrowth.forEach((v,i)=>ck("physical.next20.parent_port."+i,gTerms.some(x=>norm(x)===norm(v)),{required:v}));
  has("physical.current_four_branch",pb,"exact Or.inl ⟨hFour,hb,by omega⟩");has("physical.current_thirteen_branch",pb,"exact Or.inr ⟨hThirteen,hb,by omega⟩");
  applications.push(application("physical.back_small",pb.slice(pb.indexOf("have hCurrent :")),"back_small",psig(F.physicalSource,"back_small"),["f","L","13","hf","(by omega)","(by omega)"]));
  applications.push(application("physical.back_high",pb.slice(pb.indexOf("have hCurrent :")),"back_high",psig(F.physicalSource,"back_high"),["f","L","13","hf","(by omega)","(by omega)"]));
  has("physical.room15_boundary",pb,"have hRoom15 : 15≤L := by\n    by_cases hL14 : L=14\n    · have hIndex : L-1-6=7 := by omega\n      have hSym := hf.2.2.2.1 6 (by omega)\n      rw [hIndex,hF6Value,hF7] at hSym\n      omega\n    · omega");
  eq("physical.width14_mirror",14-1-6,7);ck("physical.width14_values_conflict",9!==17);
  ck("physical.room29_at14",14+1<15+3);ck("physical.room20_at13",13+1<15);
  same("physical.changed_full29_result",span(pb,"  change s 14=9"," at hNext").slice("  change ".length),returned[0]);
  same("physical.changed_full20_result",span(pb,"  change (f 14=2"," at hFront").slice("  change ".length),returned[1]);
  has("physical.final_complete_pair",pb,"exact ⟨hNext,hFront⟩");
  has("canonical.parent_width14",cb,"have hRoom14 : 14≤W := hPrevious.1");
  const parentActualConclusion=peelLets(implications(priorCS.result,6).result);same("canonical.parent_first_projection",H.chain(parentActualConclusion.rest)[0],"14≤W");
  has("canonical.same_whole_pair",cb,"have hSameActual : iterPairs (columnSum f W) W 7=(W+4,s) := by\n    simpa only [N,Nat.add_assoc] using hSame");
  has("canonical.same_tuple",cb,"rcases hPhysical with ⟨hSame,hS,hSNg,hVNg,hWNg,hRestrict⟩");
  eq("canonical.guard_positions",argsAt(cb,"have hPorts := hRestrict",5).map(x=>Number(/hGuards (\d+)/.exec(x)[1])),[7,8,10,11,13]);
  for(const i of [7,8,10,11,13])ck("canonical.guard_room."+i,i<14+4);
  has("canonical.final_projection",cb,"exact hPorts.2.1");
  same("canonical.final_projection_type",X.project(g.result,[2,1]),"(f 14=2 ∨ f 14=4 ∨ f 14=11 ∨ f 14=13)");

  const parentReview=JSON.parse(F.parent322Review),newReview=JSON.parse(F.new79Review),author=JSON.parse(F.authorReproduction);
  eq("parent_review.status",parentReview.status,"PASS_SOURCE_ONLY_UNCOMPILED");eq("parent_review.counts",[parentReview.checks,parentReview.findings],[322,18]);
  eq("parent_review.physical_pin",parentReview.current.physical.source.git_blob,pins.parentPhysicalSource.git_blob);
  eq("parent_review.canonical_pin",parentReview.current.canonical.source.git_blob,pins.parentCanonicalSource.git_blob);
  eq("new_leaf_review.status",newReview.status,"PASS_SOURCE_ONLY_UNCOMPILED");eq("new_leaf_review.counts",[newReview.checks,newReview.findings],[727,20]);
  eq("new_leaf_review.forward_pin",newReview.current.forward.source.git_blob,pins.forwardSource.git_blob);
  eq("new_leaf_review.forward_audit",newReview.current.forward.audit.git_blob,pins.forwardAudit.git_blob);
  eq("author.status_uncompiled",author.status,"SOURCE_ONLY_UNCOMPILED");eq("author.native",author.native,0);
  for(const[dir,source,audit]of [["ForwardFollowing","forwardSource","forwardAudit"],["PhysicalFollowing","physicalSource","physicalAudit"],["ActualFollowing","canonicalSource","canonicalAudit"]]){
    const e=author.current_sources.find(x=>x.directory===dir);ck("author."+dir+".present",!!e);eq("author."+dir+".source",e.source,pins[source]);eq("author."+dir+".audit",e.audit,pins[audit]);
  }
  const findingsText=[
   "This delta review covers only the added physical12 and canonical7 endpoints. Whole source inverses recover e17 and7a507 exactly, and both old imported audits remain literal prefixes.",
   "The physical module adds only the forward49 import. All existing declarations, private helpers, lexical scopes and options remain unchanged. The canonical module's imports and private transport closure are unchanged.",
   "All twelve physical inputs are checked individually. The seven canonical callers remain exactly t/W/f/ht/hf/hRoom/hPrefix; no palindrome, future-value or guard assumption is moved into the caller domain.",
   "Every new imported example repeats the complete public type and explicitly supplies all twelve or seven arguments. Exact axiom-print targets are present.",
   "The physical endpoint returns the SAME whole iterPairs7 pair, admissible S and all three nongrowing clocks before its five conclusion-side guards.",
   "The guard positions remain7/8/10/11/13. No guard at14 or later is required.",
   "The parent tuple projections hAll/hForward/hGrowing and the nested one/nine corridor projections resolve to the exact retained public fields.",
   "F12four selects D12six/Q12twelve through the actual previous corridor equation. This is a new SAME-row application of the retained alternatives, not a rerun of their proof or census.",
   "The retained D13 interval10..11 and the F13four-or-thirteen balance force D13ten in both branches, with A13eight/E13thirteen.",
   "The selected Q12twelve row supplies Q13six and every incoming low/reflected bit required by the new29 call at14. The common parent fields supply the S/V reflected carries and V lower carry.",
   "The complete frame and width-recovery proof is literal from the independently reviewed previous consumer. Its private frame functions remain locally visible.",
   "The stronger width15 follows internally: width14 would reflect coefficient6 to7, contradicting the retained values9 and17. No caller-width strengthening occurs.",
   "The new29 call receives all29 exact arguments and SAME adjacent maps. Its complete result, including both D9/11 branches and all carries, is retained in the physical conclusion.",
   "The new20 call receives the actual F13four/thirteen alternatives, A/E previous values, current low/reflected ports and the D14nine/eleven result. Its complete F14two/four/eleven/thirteen conclusion and all correlations are retained.",
   "The canonical wrapper uses the exact existing canonical_admissible API and SAME whole finite pair. The width rewrite is (W+3)+1=W+4.",
   "The local eleven-argument actual_seven_step_guards helper derives all required guards from the original palindrome and the SAME three nongrowing clocks. Its body is unchanged and no private import visibility is assumed.",
   "The final canonical projection is exactly the first field of the full20 result. The older30 exclusion and any actual24 attachment are outside this consumer review.",
   "The independent322/18 and727/20 receipts are reused without execution. Both deterministic reports cover source/API/composition only; no author builder, old suite, DATA producer, Lean/native execution or admission is asserted."
  ];
  findingsText.forEach((text,i)=>findings.push({id:"finding."+String(i+1).padStart(2,"0"),status:"PASS",text}));
  return{
   schema:"p196-independent-high17-one-four-consumers-review-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",
   check_count:checks.length,finding_count:findings.length,counts:{checks:checks.length,findings:findings.length},
   inputs:pins,current:{physical:{source:pins.physicalSource,audit:pins.physicalAudit,new_arity:12},canonical:{source:pins.canonicalSource,audit:pins.canonicalAudit,new_arity:7}},
   complete_endpoints:[{module:pns,name:pn,arity:12,signature:ps,binders:pbind},{module:cns,name:cn,arity:7,signature:cs,binders:cbind}],
   complete_applications:applications,
   exact_parent_inverses:{physical:true,canonical:true,physical_audit_prefix:true,canonical_audit_prefix:true},
   projection_and_SAME_row_evidence:{
    aliases:pLet.lets,retained_outer:pFields.slice(0,5),guards:g.guards,
    retained_parent_projections:{all,forward,growing,corridor,nine,one_corridor:one,forward_twelve:forwardTwelve,growing_four:growingFour},
    F12four_selection:d12Selections,F13_selection:f13Selections,selected_row:three[0],next_low:nextLow,next_back:nextBack,
    shared_frame_proof:U.pin(frameNew),minimum_width:{parent:14,excluded_boundary:14,derived:15,reflection:[6,7],conflicting_values:[9,17]},
    complete_new_leaf_returns:returned,
    canonical:{same_pair:"iterPairs (columnSum f W) W 7=(W+4,s)",guard_positions:[7,8,10,11,13],final_projection:"hPorts.2.1",actual24:"NOT_REVIEWED"}
   },
   reused_reviews:I.reused_reviews,author_reproduction:pins.authorReproduction,
   reviewer_correction_history:[{"stage":"independent checker first execution","error":"CHECK FAILED physical.outer_fields: parsed15, expected6","cause":"The unrestricted conjunction flattener traversed the final implication and the final conjunct's internal fields after removing its grouping parentheses.","correction":"Use bounded right-associated conjunction extraction for the outer6 fields, the two new leaf returns and the three parent port groups. No source/audit change.","failure":{"bytes":1038,"sha256":"366cac67a8b9addebcc6ef0eaaef79a23fa8a47cf8bff588d1a726d39174810c","git_blob":"8d0e5e80f42643c0d6dab1baecccf119bb3f54ea","created":true,"whole_readback":true},"old_checker":{"bytes":36058,"sha256":"847aa3bb0e5a6af7d0ff520d7f51d678624d298a727d3b686e6e0711b7fa80f4","git_blob":"b1a6c4926adddc450a3adf94d885b8d9e2468e46","created":true,"whole_readback":true},"candidate_source_changed":false,"candidate_audit_changed":false}],source_corrections:[],
   checks,findings,
   performed:{independent_source_API_composition:true,author_builder:0,author_checker:0,old_review_suite:0,DATA_producer:0,graph_or_word_search:0,Lean_elaboration:0,native:0,host:0,provider_original:0,activation:0,refs:0},
   qualification:"Source-only independent delta review. No kernel verification, native admission or separate actual24 closure is claimed."
  };
}
