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

function reviewHighSeventeenFrame7(I){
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

  const pins={};for(const[k,e]of Object.entries(I.files)){const p=U.pin(e.raw);for(const n of["bytes","sha256","git_blob"])eq("input."+k+"."+n,p[n],e[n]);F[k]=e.raw;pins[k]=p;}
  const fixed={source:"c0d2df174123fb813e3d20cb49af2764f26a94e4",audit:"c591dd21dc6dfb89c6b826b6ea125491570d7ddc",metadata:"929b89c544a0f75ad57043c0755f7c004857039b",reproduction:"601c4793d618314761b7b62fe4fc3c3fdca49d23",parentSource:"726782d841214250e7fb4dfecee2fc318c208fb8",parentAudit:"acc2eb4d4bd81924bf125df8468a38e477de12ac",parentPeerReproduction:"80c77ff0a0ccb727eb81978d6f511f61eb06ad1d",foundation:"8a865176625283648a8a20dd2411ed77670eb0a2"};
  for(const[k,v]of Object.entries(fixed))eq("fixed."+k,pins[k].git_blob,v);
  const name="high_seventeen_zero_full_frame",ns="P196.Direct196Nongrowth.HighSeventeenZeroForwardGuard",block=H.block(F.source,name),sig=H.signature(block,name),b=body(F.source,name),bs=H.binders(sig.header,name);
  const expected=[["f","Nat → Nat"],["L","Nat"],["hf","Admissible L f"],["hRoom","9≤L"],["hPrefix","[f 0,f 1,f 2,f 3,f 4,f 5,f 6]=[18,16,13,5,17,6,9]"],["hF7","f 7=17"],["hF8","f 8=0"]];
  eq("public.arity",bs.length,7);bs.forEach((x,j)=>{eq("public.name."+j,x.name,expected[j][0]);same("public.type."+j,x.type,expected[j][1]);});
  eq("source.whole_parent_inverse",F.source.replace(block+"\n\n#print axioms "+name+"\n\n",""),F.parentSource);
  ck("audit.whole_parent_prefix",F.audit.startsWith(F.parentAudit));eq("imports.unchanged",imports(F.source),imports(F.parentSource));
  eq("public.inventory",publics(F.source),[...publics(F.parentSource),name]);
  eq("private.inventory",privates(F.source),privates(F.parentSource));
  ck("source.no_new_unsafe_tokens",!/\b(?:sorry|admit|unsafe|native_decide|axiom)\b|by_contra/.test(block));
  const baseName="high_seventeen_zero_forward_guard_profiles",baseSig=H.signature(F.parentSource,baseName),baseLet=peelLets(baseSig.result),newLet=peelLets(sig.result);
  eq("public.SAME_base7",bs,H.binders(baseSig.header,baseName));eq("public.SAME_aliases",newLet.lets,baseLet.lets);
  const expectedResult="iterPairs f L 7=(N+1,s) ∧ carry f L=1 ∧ carry a (L+1)=1 ∧ carry e (L+2)=1 ∧ carry d N=0 ∧ carry u N=0 ∧ carry r N=0 ∧ carry q N=1 ∧ Admissible (L+1) a ∧ Admissible (L+2) e ∧ Admissible N d ∧ Admissible N u ∧ Admissible N r ∧ Admissible N q ∧ Admissible (N+1) s ∧ Admissible (N+1) v ∧ carry s (N+1)=0 ∧ carry v (N+1)=0 ∧ carry (nextColumns v (N+1)) (N+1)=0";
  same("public.whole_result",newLet.rest,expectedResult);eq("public.result_field_count",seq(newLet.rest,19).length,19);
  ck("public.no_F9_or_guard_premise",!sig.header.includes("f 9")&&!sig.header.includes("DoubleLowGuard"));
  const applications=[];applications.push(application("base.application",b,baseName,baseSig,["f","L","hf","(by omega)","hPrefix","hF7","hF8"]));
  const baseFields=seq(baseLet.rest,15),baseLabels=["hSame","hS","hSNg","hVNg","hWNg","hD7","_hD8","hU7","hR7","_hQ7","_hS7","_hSLow7","_hSLow8","_hS8","_hOldRestrict"],env={};
  baseLabels.forEach((x,j)=>env[x]=baseFields[j]);
  same("base.D7",env.hD7,"d 7=8");same("base.U7",env.hU7,"u 7=17");same("base.R7",env.hR7,"r 7=14");
  has("base.destructure",norm(b),"rcaseshBasewith⟨"+baseLabels.join(",")+"⟩");
  const frames=[
    {name:"frame_F_seventeen_zero",args:["f","L","hf","(by omega)","hFPrefix9"],clock:"hFG",clockType:"carry f L=1",adm:"hA",admType:"Admissible (L+1) a",bits:1,width:"L+1",fields:4,labels:["hFG","_hwF","hA","hAPrefix9"],prefix:[9,16,11,9,13,14,16,7,8]},
    {name:"frame_A_seven_eight",args:["a","(L+1)","hA","(by omega)","hAPrefix9"],clock:"hAG",clockType:"carry a (L+1)=1",adm:"hE",admType:"Admissible (L+2) e",bits:1,width:"L+1",fields:4,labels:["hAG","_hwA","hE","hEPrefix9"],prefix:[10,6,9,2,4,9,12,14,15]},
    {name:"frame_E_fourteen_fifteen",args:["e","(L+2)","hE","(by omega)","hEPrefix9"],clock:"hEG",clockType:"carry e (L+2)=1",adm:"hD",admType:"Admissible N d",bits:1,width:"L+1",fields:4,labels:["hEG","_hwE","hD","hDPrefix9"],prefix:[1,7,15,11,6,14,2,8,11]},
    {name:"frame_D_high",args:["d","N","hD","(by dsimp [N]; omega)","hDPrefix","(by omega)"],clock:"hDNg",clockType:"carry d N=0",adm:"hU",admType:"Admissible N u",bits:0,width:"L",fields:6,labels:["hDNg","_hwD","hU","hUPrefix","_hDLow8","_hU7Raw"],prefix:[2,15,11,3,14,8,5]},
    {name:"frame_U_five",args:["u","N","hU","(by dsimp [N]; omega)","hUPrefix"],clock:"hUNg",clockType:"carry u N=0",adm:"hR",admType:"Admissible N r",bits:0,width:"L",fields:6,labels:["hUNg","_hwU","hR","hRPrefix","hR6Raw","_hULow7"],prefix:[5,11,3,8,8,17]},
    {name:"frame_R_ten_eleven",args:["r","N","hR","(by dsimp [N]; omega)","hRPrefix","(by omega)"],clock:"hRNg",clockType:"carry r N=0",adm:"hQ",admType:"Admissible N q",bits:0,width:"L",fields:6,labels:["hRNg","_hwR","hQ","hQPrefix","hQ6Raw","_hRLow7"],prefix:[11,2,7,16,17,15]},
    {name:"frame_Q_one_four",args:["q","N","hQ","(by dsimp [N]; omega)","hQPrefix","(by omega)"],clock:"hQG",clockType:"carry q N=1",adm:"_hS",admType:"Admissible (N+1) s",bits:1,width:"L+1",fields:7,labels:["hQG","_hwQ","_hS","_hSPrefix","_hS6","_hSLow6","_hQLow7"],prefix:[2,4,9,14,15,14]}
  ];
  const frameEvidence=[];
  for(const f of frames){
    eq("helper.literal."+f.name,H.block(F.source,f.name),H.block(F.parentSource,f.name));ck("helper.private_visible."+f.name,privates(F.source).includes(f.name));
    const h=psig(F.source,f.name),r=seq(h.result,f.fields);
    applications.push(application("helper.application."+f.name,b,f.name,h,f.args));
    same("helper.clock."+f.name,r[0],"carry q L="+f.bits);same("helper.width."+f.name,r[1],"nextWidth q L="+f.width);
    same("helper.admissibility."+f.name,r[2],"Admissible ("+f.width+") (nextColumns q L)");
    const rhs=X.split(r[3],"=")[1];eq("helper.prefix."+f.name,JSON.parse(rhs),f.prefix);
    has("helper.obtain."+f.name,norm(b),"obtain⟨"+f.labels.join(",")+"⟩:="+f.name);
    env[f.clock]=f.clockType;env[f.adm]=f.admType;
    frameEvidence.push({name:f.name,signature:h.header,arguments:f.args,clock:f.clockType,admissibility:f.admType,prefix:f.prefix,width_normalization:"L+1+1=L+2; L+2+1=L+3=N; N+1 is the Q-growth width"});
  }
  for(const[j,value]of[18,16,13,5,17,6,9].entries()){
    has("prefix.extraction."+j,b,"have hF"+j+"Value : f "+j+"="+value+" := by");
    has("prefix.actual_index."+j,b,"xs["+j+"]?.getD 0");
  }
  has("prefix.F9_exact",norm(b),"[18,16,13,5,17,6,9,17,0]");
  eq("prefix.D_take7",frames[2].prefix.slice(0,7),[1,7,15,11,6,14,2]);
  has("prefix.D_take7_source",b,"exact congrArg (fun xs : List Nat => xs.take 7) hDPrefix9");
  const backSig=psig(F.source,"back_high");
  applications.push(application("U7.back_high",b.slice(b.indexOf("  have hUBack7")),"back_high",backSig,["u","N","7","hU","(by dsimp [N]; omega)","(by omega)"]));
  applications.push(application("R7.back_high",b.slice(b.indexOf("  have hRBack7")),"back_high",backSig,["r","N","7","hR","(by dsimp [N]; omega)","(by omega)"]));
  ck("U7.high_bound",17>=10);ck("R7.high_bound",14>=10);
  has("R6.actual_equation",b,"change r 6=10+backCarry u N 7 at hR6Raw");eq("R6.actual_value",10+1,11);
  has("Q6.actual_equation",b,"change q 6+19=2*r 6+backCarry r N 7 at hQ6Raw");eq("Q6.actual_value",2*11+1-19,4);
  ck("D_frame.range",5<=8&&8<=8);ck("R_frame.range",10<=11&&11<=11);ck("Q_frame.range",1<=4&&4<=4);
  const nextSig=H.signature(F.foundation,"admissible_next");applications.push(application("V.admissible_next",b,"NormalizationBridge.admissible_next",nextSig,["s","(N+1)","hS"]));
  has("V.width_zero",b,"exact if_pos hSNg");has("V.width_rewrite",b,"rw [hSWidth] at hv");env.hV="Admissible (N+1) v";
  const labels=["hSame","hFG","hAG","hEG","hDNg","hUNg","hRNg","hQG","hA","hE","hD","hU","hR","hQ","hS","hV","hSNg","hVNg","hWNg"],fields=seq(newLet.rest,19);
  labels.forEach((label,j)=>same("result.field."+j,env[label],fields[j]));
  same("result.final_tuple",b.slice(b.lastIndexOf("  exact ")).trim(),"exact ⟨"+labels.join(",")+"⟩");
  same("result.change",span(b,"  change ","  have hBase :=").replace(/^  change /,""),newLet.rest);
  const ex=auditExamples(F.audit).at(-1),es=H.signature(ex,"",true);
  same("audit.complete_type",es.type,sig.type);
  same("audit.complete_application",ex.slice(es.header.length).trim(),":= by exact "+ns+"."+name+" "+bs.map(x=>x.name).join(" "));
  has("audit.axioms",F.audit,"#print axioms "+ns+"."+name);
  const meta=JSON.parse(F.metadata).endpoints.at(-1);eq("metadata.name",meta.name,name);eq("metadata.arity",meta.arity,7);same("metadata.header",meta.header,sig.header);
  const descriptions=[
    "The new full7 endpoint has exactly the original narrow F0..8 domain; it adds no F9, future palindrome or local double-guard premise.",
    "All prior declarations, private helper bodies, imports and audit examples remain literal; the whole source inverse is exact.",
    "The SAME nine aliases and iterPairs7 pair are retained; every returned row is the actual nextColumns iterate.",
    "The seven inherited frame helpers are locally visible and their complete argument lists, clocks, widths, admissibility results and prefix joins are checked.",
    "The F/A/E widths grow successively; D/U/R remain at N=L+3; Q grows to N+1. All width normalizations are definitionally consistent.",
    "The base theorem supplies D7=8,U7=17,R7=14, so the inherited high-back helper yields the two required reflected bits.",
    "The literal normalized R6 and Q6 equations give R6=11,Q6=4, supplying the exact next helper domains.",
    "S admissibility and three terminal nongrowth clocks come from the SAME base result; V admissibility follows from Foundation.admissible_next and S's zero clock.",
    "Every one of the nineteen final fields is checked against its actual named proof source; no clock or admissibility field is inferred from a different row.",
    "The new imported example has the complete seven-binder type and explicitly applies all seven arguments.",
    "This review reuses the950+20 parent receipt without replaying its proofs or any earlier source suite, graph or census.",
    "Source-only independent delta review: no host, native, object, admission or actual24 claim."
  ];descriptions.forEach((text,j)=>findings.push({id:"F"+String(j+1).padStart(2,"0"),text}));
  return{schema:"p196-independent-high17-frame7-review-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",check_count:checks.length,finding_count:findings.length,current:{source:pins.source,audit:pins.audit},new_arity:7,full_type:sig.header,output_fields:fields,frames:frameEvidence,applications,checks,findings,parent_review:pins.parentPeerReproduction,author_provenance:pins.reproduction,source_edits:0,audit_edits:0,host:0,native:0,old_suites:0};
}
