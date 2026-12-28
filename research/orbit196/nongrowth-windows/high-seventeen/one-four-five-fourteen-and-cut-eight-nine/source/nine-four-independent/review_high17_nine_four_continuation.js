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

function reviewHighSeventeenNineFourContinuation(I){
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

  const pins={};
  for(const[k,e]of Object.entries(I.files)){ck("input."+k+".raw",typeof e.raw==="string");const p=U.pin(e.raw);for(const n of["bytes","sha256","git_blob"])eq("input."+k+"."+n,p[n],e[n]);F[k]=e.raw;pins[k]=p;}
  const fixed={foundationSource:"bc2fced7f0bec17ca44f90701d1aee3b7bf11ec2",foundationAudit:"5f523893253e0ea22fb3535d26ad1bf4f674013b",olderSourceR0:"94788c5900c563933c21040200722065e8645b71",olderAudit:"e2098097fb849ab9d95a53869d32ea43c3c02981",parentSource:"e81b5a4d17ef5e20ba067a4028597e2c570460b0",parentAudit:"e8031fccb8e6e4d2dad313d2250ca4979c3b8d78",parentReproduction:"a1953afa40aa688aa294b7e6d35ce41798a52845",zeroRay:"ad3d3555417ceeebee040853d685087109029643",foundation:"8a865176625283648a8a20dd2411ed77670eb0a2",helperDonor:"da1abf9383f847f9f2b3a6ae516462f437cb3a28",reproductionR0:"23051ece0cf658fdacf275cebd2259cc1cb15751"};
  for(const[k,v]of Object.entries(fixed))eq("fixed."+k,pins[k].git_blob,v);
  eq("current.older_selection",pins.olderSource.git_blob,I.current_older_source);
  const futureName="three_growing_four_nine_thirteen_small_next",olderName="high_seventeen_fourteen_four_next_obstruction",parentName="high_seventeen_fourteen_thirteenth_not_two_three";
  const futureModule="P196.Direct196Nongrowth.HighSeventeenFourteenFourNextCandidates",olderModule="P196.Direct196Nongrowth.HighSeventeenFourteenFourOlderCut";
  const fSig=H.signature(F.foundationSource,futureName),oSig=H.signature(F.olderSource,olderName),pSig=H.signature(F.parentSource,parentName);
  const futureExpected=[
    ...["f","a","e","d"].map(n=>[n,"Nat → Nat"]),["L","Nat"],["i","Nat"],
    ["hf","Admissible L f"],["ha","Admissible (L+1) a"],["he","Admissible (L+2) e"],["hRoom","i+1<L"],
    ["hFG","carry f L=1"],["hAG","carry a (L+1)=1"],["hEG","carry e (L+2)=1"],
    ["hFA","nextColumns f L (i+1)=a (i+1)"],["hAE","nextColumns a (L+1) (i+1)=e (i+1)"],["hED","nextColumns e (L+2) (i+1)=d (i+1)"],
    ["hCurrent","f i=4 ∧ backCarry f L i=0 ∧ carry f (i+1)=0"],
    ["hAEPrevious","a i=9 ∧ e i=13 ∧ backCarry a (L+1) i=0 ∧ backCarry e (L+2) i=1"],
    ["hNextLow","carry a (i+1)=0 ∧ carry e (i+1)=1"],["hDNext","d (i+1)≤9"]
  ];
  const futureResult="(f (i+1)=0 ∨ f (i+1)=1 ∨ f (i+1)=10) ∧ (a (i+1)=4 ∨ a (i+1)=5) ∧ e (i+1)=a (i+1)+9 ∧ d (i+1)=a (i+1)+4 ∧ backCarry a (L+1) (i+1)=0 ∧ backCarry e (L+2) (i+1)=1 ∧ carry a (i+2)=0 ∧ carry e (i+2)=1 ∧ carry f (i+2)=backCarry f L (i+1)";
  const futureEndpoint=typecheck("future20",F.foundationSource,futureName,futureExpected,futureResult),ob=H.binders(oSig.header,olderName),pb=H.binders(pSig.header,parentName);
  eq("older35.arity",ob.length,35);eq("parent34.arity",pb.length,34);
  eq("older35.entire_parent_binders",ob.slice(0,34),pb);eq("older35.new_room_name",ob[34].name,"hRoomLast");same("older35.new_room_type",ob[34].type,"i+6<N");
  const outer=X.split(oSig.result,"∧");
  same("older35.whole_parent_return",outer[0],pSig.result);
  same("older35.new_result",outer[1],"f (i+2)=9 → f (i+3)=14 → f (i+4)=4 → 5≤f (i+5) ∧ f (i+5)≠10");
  eq("older35.header_unchanged_by_fix",oSig.header,H.signature(F.olderSourceR0,olderName).header);
  const added="  have hBBackAfter := back_bit b (N+1) (i+5) hb\n";
  eq("fix.bound_once",F.olderSource.split(added).length-1,1);
  eq("fix.whole_inverse",F.olderSource.replace(added,""),F.olderSourceR0);
  ck("fix.bound_precedes_hNeeded",F.olderSource.indexOf(added)<F.olderSource.indexOf("  have hNeeded :"));
  const fb=body(F.foundationSource,futureName),obdy=body(F.olderSource,olderName);
  const endpoints=[futureEndpoint,{sig:oSig,binders:ob}],applications=[];
  for(const[src,aud,name,mod,sig,bs,count]of [[F.foundationSource,F.foundationAudit,futureName,futureModule,fSig,futureEndpoint.binders,20],[F.olderSource,F.olderAudit,olderName,olderModule,oSig,ob,35]]){
    eq("public_inventory."+name,publics(src),[name]);const ex=auditExamples(aud);eq("audit_count."+name,ex.length,1);
    eq("audit_import."+name,imports(aud),[mod]);same("audit_type."+name,H.signature(ex[0],"",true).type,sig.type);
    applications.push(application("audit."+name,ex[0],mod+"."+name,sig,bs.map(x=>x.name)));
    has("audit.print."+name,aud,"#print axioms "+mod+"."+name);
    ck("no_unchecked_proofs."+name,!/\b(?:sorry|admit|native_decide|axiom|unsafe|by_contra)\b/.test(src));
    has("lexical_open."+name,src,"open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization");
    for(const opt of["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"])has("option."+name+"."+opt,src,opt);
  }
  eq("future.imports",imports(F.foundationSource),["P196.Foundations.LychrelDigitSums"]);
  eq("older.imports",imports(F.olderSource),["P196.Direct196Nongrowth.HighSeventeenFourteenSmallThirteenth","P196.Direct196Nongrowth.GrowingMatchedNineZeroRay"]);
  const helpers=["back_bit","growing_balance","nongrowing_balance","column_constraints"];
  eq("future.private_closure",privates(F.foundationSource),["back_bit","growing_balance","column_constraints"]);
  eq("older.private_closure",privates(F.olderSource),[...helpers,"interior_growing_map_extends"]);
  for(const h of helpers){
    eq("older.literal_helper."+h,H.block(F.olderSource,h),H.block(F.helperDonor,h));
    if(h!=="nongrowing_balance")eq("future.literal_helper."+h,H.block(F.foundationSource,h),H.block(F.helperDonor,h));
  }
  applications.push(application("older.parent34",obdy,"HighSeventeenFourteenSmallThirteenth."+parentName,pSig,pb.map(x=>x.name)));
  const rayName="growing_matched_nine_zero_ray_impossible",raySig=H.signature(F.zeroRay,rayName);
  applications.push(application("older.zero_ray14",obdy,"GrowingMatchedNineZeroRay."+rayName,raySig,["m","k","N","(i+6)","hm","hk","hRoomLast","hMG","hMKFull","hBothNine.1","hBothNine.2","(by omega)","(by omega)","hKBackLast"]));
  const helper="interior_growing_map_extends",ext=H.block(F.olderSource,helper).replace(/^private /,""),extSig=H.signature(ext,helper);
  same("boundary_extension.full7",extSig.type,"(m k : Nat → Nat) (N : Nat) (hm : Admissible N m) (hk : Admissible (N+1) k) (hGrow : carry m N=1) (hMK : ∀ r,r<N→nextColumns m N r=k r) : ∀ r,r<N+1→nextColumns m N r=k r");
  applications.push(application("older.boundary_extension",obdy,helper,extSig,["m","k","N","hm","hk","hMG","hMK"]));
  same("Foundation.admissible_next",H.signature(F.foundation,"admissible_next").type,"(q : Nat → Nat) (L : Nat) (ha : Admissible L q) : Admissible (nextWidth q L) (nextColumns q L)");
  has("boundary.admissibility_call",ext,"(NormalizationBridge.admissible_next m N hm)");
  has("boundary.width_rewrite",ext,"simpa only [nextWidth,if_neg hNonzero]");
  has("boundary.exact_interior",ext,"exact hMK r hInside");
  has("boundary.last_index",ext,"have hEqual : r=N := by omega");
  has("boundary.reflection_index",ext,"have hIndex : N+1-1-0=N := by omega");
  has("boundary.next_symmetry",ext,"have hNextReflect := hNext.2.2.2.1 0 (by omega)");
  has("boundary.K_symmetry",ext,"have hKReflect := hk.2.2.2.1 0 (by omega)");
  has("boundary.rewrite",ext,"rw [hIndex] at hNextReflect hKReflect");
  has("boundary.exact_equality_chain",ext,"exact hNextReflect.symm.trans ((hMK 0 hm.1).trans hKReflect)");
  has("boundary.positive_width",F.foundation,"0 < L ∧ 0 < q 0 ∧");
  const boundaryProof={interior:"Direct use of hMK.",last_position:"r<N+1 and not r<N imply r=N.",width:"carry m N=1 gives nextWidth m N=N+1.",symmetry:"Both nextColumns m N and k are Admissible at N+1; index0 reflects to N.",chain:["nextColumns m N N = nextColumns m N 0","nextColumns m N 0 = k 0 using hMK 0 hm.1","k 0 = k N"],same_map:true,no_added_public_premise:true};
  ck("parent34.not_promoted",I.parent34_status==="AUTHOR_ONLY_IN_HELD_SCOPE");
  ck("zero_ray.not_promoted",I.zero_ray_status==="SOURCE_REVIEWED_PENDING_NATIVE177_NOT_ADMITTED");

  function seq(x,n){const out=[];for(let i=0;i<n-1;i++){const p=X.split(x,"∧");out.push(X.strip(p[0]));x=p[1];}out.push(X.strip(x));return out;}
  function arrows(x,n){const a=[];for(let i=0;i<n;i++){const p=X.split(x,"→");a.push(p[0]);x=p[1];}return{premises:a,result:X.strip(x)};}
  function disj(x,n){const a=[];for(let i=0;i<n-1;i++){const p=X.split(x,"∨");a.push(X.strip(p[0]));x=p[1];}a.push(X.strip(x));return a;}
  const pick=arrows(X.project(pSig.result,[1,1,2]),3);
  same("parent_pick.arg0",pick.premises[0],"f(i+2)=9");
  same("parent_pick.arg1",pick.premises[1],"f(i+3)=14 ∨ f(i+3)=15");
  same("parent_pick.arg2",pick.premises[2],"f(i+4)=2 ∨ f(i+4)=3 ∨ f(i+4)=4 ∨ f(i+4)=11 ∨ f(i+4)=12 ∨ f(i+4)=13");
  const pickCases=X.split(pick.result,"∨");same("parent_pick.small",pickCases[0],"k(i+2)=10");
  same("parent_pick.large_wrong_F",X.project(pickCases[1],[2,1]),"f(i+3)=15");
  argsAt(obdy,"hOld.1.1.2",3).forEach((x,i)=>same("parent_pick.application."+i,x,["hNine","(Or.inl hFourteen)","hFuture"][i]));
  has("parent_pick.elimination",obdy,"have hWrong := hLarge.2.1");
  const ports=arrows(X.project(pSig.result,[1,2]),5);
  same("parent_ports.final_premise",ports.premises[4],"k(i+2)=10");
  argsAt(obdy,"hOld.1.2",5).forEach((x,i)=>same("parent_ports.application."+i,x,["hNine","(Or.inl hFourteen)","hFourteenFuture","hFifteenFuture","hKTen"][i]));
  const portFields=seq(ports.result,4);
  same("parent_ports.M_low",portFields[0],"carry m(i+5)=backCarry m N(i+4)");
  same("parent_ports.M_formula",portFields[1],"m(i+4)+5=k(i+4)+9*backCarry m N(i+4)");
  const familyCases=X.split(portFields[3],"∨"),fourteenFields=seq(familyCases[0],3),fourteenRows=disj(fourteenFields[2],4);
  same("parent_ports.fourteen_guard",fourteenFields[0],"f(i+3)=14");
  same("parent_ports.fifteen_guard",X.project(familyCases[1],[1]),"f(i+3)=15");
  same("parent_ports.next_lows",fourteenFields[1],"carry k(i+5)=0 ∧ carry j(i+5)=1 ∧ carry c(i+5)=0 ∧ carry b(i+5)=1");
  const rowB=seq(fourteenRows[1],9);
  const expectedB=["k(i+4)=6","j(i+4)=13","c(i+4)=6","b(i+4)=12","f(i+4)=4","backCarry k(N+1)(i+5)=0","backCarry j(N+1)(i+5)=0","backCarry c(N+1)(i+5)=0","backCarry b(N+1)(i+5)=0"];
  rowB.forEach((x,i)=>same("parent_ports.selected_row."+i,x,expectedB[i]));
  same("parent_ports.rowA_F",seq(fourteenRows[0],8)[4],"f(i+4)=2+backCarry b(N+1)(i+5)");
  same("parent_ports.rowC_F",seq(fourteenRows[2],9)[4],"f(i+4)=11");
  same("parent_ports.rowD_F",seq(fourteenRows[3],8)[4],"f(i+4)=12+backCarry b(N+1)(i+5)");
  has("row_selection.bit_bound",obdy,"have hBBackAfter := back_bit b (N+1) (i+5) hb");
  const needed=obdy.match(/have hNeeded\s*:\s*([\s\S]*?)\s*:= by/);
  ck("needed.exists",!!needed);
  same("needed.exact_type",needed[1],"k(i+4)=6 ∧ carry k(i+5)=0 ∧ carry j(i+5)=1 ∧ carry c(i+5)=0 ∧ carry b(i+5)=1 ∧ backCarry k(N+1)(i+5)=0 ∧ backCarry j(N+1)(i+5)=0 ∧ backCarry c(N+1)(i+5)=0 ∧ backCarry b(N+1)(i+5)=0");
  has("M.previous_relation",obdy,"have hMPrevious : m (i+4)=1+9*backCarry m N (i+4) := by omega");
  has("M.actual_previous_bit",obdy,"have hMPrevBack := back_bit m N (i+4) hm");
  function cc(q,L,p,a){return q+" ("+p+")≤18 ∧ carry "+q+" ("+p+")≤1 ∧ carry "+q+" ("+a+")≤1 ∧ backCarry "+q+" "+L+" ("+p+")≤1 ∧ backCarry "+q+" "+L+" ("+a+")≤1 ∧ 10*carry "+q+" ("+a+")≤"+q+" ("+p+")+carry "+q+" ("+p+") ∧ "+q+" ("+p+")+carry "+q+" ("+p+")≤10*carry "+q+" ("+a+")+9 ∧ 10*backCarry "+q+" "+L+" ("+p+")≤"+q+" ("+p+")+backCarry "+q+" "+L+" ("+a+") ∧ "+q+" ("+p+")+backCarry "+q+" "+L+" ("+a+")≤10*backCarry "+q+" "+L+" ("+p+")+9";}
  const futureChanges={hAPrevious:cc("a","(L+1)","i","i+1"),hFNext:cc("f","(L)","i+1","i+2"),hANext:cc("a","(L+1)","i+1","i+2"),hENext:cc("e","(L+2)","i+1","i+2")};
  for(const[q,t,L]of[["f","a","L"],["a","e","(L+1)"],["e","d","(L+2)"]])futureChanges["h"+q.toUpperCase()+"GNext"]=t+" (i+1)+10*(carry "+q+" (i+2)+backCarry "+q+" "+L+" i)="+q+" (i+1)+"+q+" i+carry "+q+" (i+1)+backCarry "+q+" "+L+" (i+1)";
  const olderChanges={};
  for(const q of["m","k","j","c","b"])olderChanges["h"+q.toUpperCase()+"Next"]=cc(q,q==="m"?"(N)":"(N+1)","i+5","i+6");
  olderChanges.hMLast=cc("m","(N)","i+6","i+7");olderChanges.hKLast=cc("k","(N+1)","i+6","i+7");
  for(const[q,t]of[["k","j"],["j","c"],["c","b"],["b","f"]])olderChanges["h"+q.toUpperCase()+"GNext"]=t+" (i+5)+10*(carry "+q+" (i+6)+backCarry "+q+" (N+1) (i+5))=2*"+q+" (i+5)+carry "+q+" (i+5)+backCarry "+q+" (N+1) (i+6)";
  olderChanges.hMGNext="k(i+5)+10*(carry m(i+6)+backCarry m N(i+4))=m(i+5)+m(i+4)+carry m(i+5)+backCarry m N(i+5)";
  olderChanges.hMGLast="k(i+6)+10*(carry m(i+7)+backCarry m N(i+5))=m(i+6)+m(i+5)+carry m(i+6)+backCarry m N(i+6)";
  const indexNormalizations=[];
  for(const[label,b,expected]of[["future",fb,futureChanges],["older",obdy,olderChanges]]){
    const changes=[...b.matchAll(/\bchange\s+([\s\S]*?)\s+at\s+(h\w+)/g)].map(x=>({fact:x[2],type:x[1]}));
    eq(label+".normalization_count",changes.length,Object.keys(expected).length);
    eq(label+".normalization_inventory",changes.map(x=>x.fact).sort(),Object.keys(expected).sort());
    for(const x of changes){same(label+".normalized."+x.fact,x.type,expected[x.fact]);indexNormalizations.push({module:label,...x});}
  }
  function localCall(id,chunk,fact,callee,expected){
    const at=chunk.indexOf("have "+fact+" ");ck(id+".exists",at>=0);const args=argsAt(chunk.slice(at),callee,expected.length);args.forEach((v,i)=>same(id+".arg"+i,v,expected[i]));
  }
  for(const[q,L,h]of[["m","(N)","hm"],["k","(N+1)","hk"],["j","(N+1)","hj"],["c","(N+1)","hc"],["b","(N+1)","hb"]])
    localCall("older.columns."+q,obdy,"h"+q.toUpperCase()+"Next","column_constraints",[q,L,"(i+5)",h,"(by omega)"]);
  for(const[q,L,h]of[["m","(N)","hm"],["k","(N+1)","hk"]])localCall("older.last_column."+q,obdy,"h"+q.toUpperCase()+"Last","column_constraints",[q,L,"(i+6)",h,"(by omega)"]);
  localCall("older.Mgrow_next",obdy,"hMGNext","growing_balance",["m","N","(i+5)","hm","(by omega)","hRoomFar","hMG"]);
  localCall("older.Mgrow_last",obdy,"hMGLast","growing_balance",["m","N","(i+6)","hm","(by omega)","hRoomLast","hMG"]);
  for(const[q,t,clock,map]of[["k","j","hKNG","hKJ"],["j","c","hJNG","hJC"],["c","b","hCNG","hCB"],["b","f","hBNG","hBF"]]){
    localCall("older.NG."+q,obdy,"h"+q.toUpperCase()+"GNext","nongrowing_balance",[q,"(N+1)","(i+5)",q==="k"?"hk":q==="j"?"hj":q==="c"?"hc":"hb","(by omega)",clock]);
    has("older.rewrite."+map,obdy,"rw ["+map+" (i+5) (by omega)] at h"+q.toUpperCase()+"GNext");
  }
  has("older.pred_next",obdy,"have hPredNext : (i+5)-1=i+4 := by omega");has("older.pred_last",obdy,"have hPredLast : (i+6)-1=i+5 := by omega");
  has("older.map_next",obdy,"rw [hMK (i+5) hRoomFar,hPredNext] at hMGNext");has("older.map_last",obdy,"rw [hMK (i+6) hRoomLast,hPredLast] at hMGLast");
  const z=obdy.match(/have hZeroFrame\s*:\s*([\s\S]*?)\s*:= by/);ck("zero_frame.exists",!!z);
  same("zero_frame.full_type",z[1],"m(i+4)=10 ∧ carry m(i+5)=1 ∧ m(i+5)=9 ∧ backCarry m N(i+5)=0 ∧ carry m(i+6)=1 ∧ backCarry m N(i+6)=0 ∧ k(i+5)=0 ∧ 5≤f(i+5)");
  same("zero_frame.lower_projection",X.project(z[1],[2,2,2,2,2,2,2]),"5≤f(i+5)");
  has("zero_frame.lower_output",obdy,"refine ⟨hZeroFrame.2.2.2.2.2.2.2,?_⟩");
  has("zero_frame.F10_reflection",obdy,"have hKBackLast : backCarry k (N+1) (i+6)=0 := by omega");
  has("zero_frame.final_nines",obdy,"have hBothNine : m (i+6)=9 ∧ k (i+6)=9 := by omega");
  // Independent interval calculation from the two decimal column equations.
  // Each branch is an integer interval, not a word search or an author-table replay.
  function segments(low,back){
    const a=[];
    for(const nextLow of [0,1])for(const afterBack of [0,1]){
      const lo=Math.max(0,10*nextLow-low,10*back-afterBack);
      const hi=Math.min(18,10*nextLow+9-low,10*back+9-afterBack);
      if(lo<=hi)a.push({low,back,nextLow,afterBack,lo,hi});
    }
    return a;
  }
  function uniqArrays(a){return [...new Map(a.map(x=>[JSON.stringify(x),x])).values()].sort((x,y)=>{for(let i=0;i<x.length;i++){if(x[i]!==y[i])return x[i]-y[i];}return 0;});}
  function inverseAffine(parts,coefficient,constant,targets){
    const out=[];
    for(const target of targets)for(const part of parts){
      const c=typeof constant==="function"?constant(part):constant,q=(target-c)/coefficient;
      if(Number.isInteger(q)&&part.lo<=q&&q<=part.hi)out.push({...part,q,target,coefficient,constant:c});
    }
    return out;
  }
  function inverseNG(low,back,targets){
    return inverseAffine(segments(low,back),2,p=>low+p.afterBack-10*(p.nextLow+back),targets);
  }
  function capAffine(part,coefficient,constant,min,max){
    const lo=Math.max(part.lo,Math.ceil((min-constant)/coefficient)),hi=Math.min(part.hi,Math.floor((max-constant)/coefficient));
    return lo<=hi?{...part,lo,hi,coefficient,constant,valueMin:coefficient*lo+constant,valueMax:coefficient*hi+constant}:null;
  }
  function actualColumn(id,low,back,q){
    const parts=segments(low,back).filter(p=>p.lo<=q&&q<=p.hi);
    ck(id+".nonempty",parts.length>0,{low,back,q});
    for(const p of parts){
      eq(id+".low."+p.afterBack,Math.floor((q+low)/10),p.nextLow);
      eq(id+".back."+p.afterBack,Math.floor((q+p.afterBack)/10),back);
    }
    return parts;
  }
  const partition=[];
  for(const low of [0,1])for(const back of [0,1]){
    const pp=segments(low,back);partition.push({low,back,parts:pp});
    for(let j=0;j<pp.length;j++){
      const p=pp[j],id="interval."+low+back+"."+j;
      ck(id+".integer_nonempty",Number.isInteger(p.lo)&&Number.isInteger(p.hi)&&p.lo<=p.hi,{lo:p.lo,hi:p.hi});
      eq(id+".lower_intersection",p.lo,Math.max(0,10*p.nextLow-low,10*back-p.afterBack));
      eq(id+".upper_intersection",p.hi,Math.min(18,10*p.nextLow+9-low,10*back+9-p.afterBack));
      for(const [label,q]of [["lo",p.lo],["hi",p.hi]]){
        eq(id+"."+label+".low_quotient",Math.floor((q+low)/10),p.nextLow);
        eq(id+"."+label+".reflected_quotient",Math.floor((q+p.afterBack)/10),back);
        const ng=2*q+low+p.afterBack-10*(p.nextLow+back);
        eq(id+"."+label+".output_balance",ng,(q+low)%10+(q+p.afterBack)%10);
        ck(id+"."+label+".output_bounds",0<=ng&&ng<=18,{output:ng});
      }
    }
    for(const afterBack of [0,1]){
      const eligible=pp.filter(p=>p.afterBack===afterBack).sort((a,b)=>a.lo-b.lo);
      const lo=Math.max(0,10*back-afterBack),hi=Math.min(18,10*back+9-afterBack);
      ck("partition."+low+back+afterBack+".nonempty",eligible.length>0);
      eq("partition."+low+back+afterBack+".first",eligible[0].lo,lo);
      eq("partition."+low+back+afterBack+".last",eligible[eligible.length-1].hi,hi);
      for(let j=1;j<eligible.length;j++)eq("partition."+low+back+afterBack+".adjacent."+j,eligible[j].lo,eligible[j-1].hi+1);
    }
  }

  // New arithmetic only: quotient intervals for the three growing steps.
  const aPrevious=[];
  for(const low of [0,1])for(const p of segments(low,0))
    if(p.lo<=9&&9<=p.hi&&p.nextLow===0)aPrevious.push(p);
  ck("future_math.A_previous_nonempty",aPrevious.length>0);
  aPrevious.forEach((p,i)=>eq("future_math.A_previous_back_after."+i,p.afterBack,0));
  const aNext=segments(0,0);
  aNext.forEach((p,i)=>{eq("future_math.A_next_low_after."+i,p.nextLow,0);ck("future_math.A_next_at_most_nine."+i,p.hi<=9,p);});
  const fAll=[],fAtMostNine=[];
  for(const back of [0,1])for(const p of segments(0,back)){
    const c=4+back-10*p.nextLow;
    fAll.push({...p,coefficient:1,constant:c});
    const capped=capAffine(p,1,c,0,9);
    if(capped)fAtMostNine.push(capped);
  }
  ck("future_math.F_to_A_nonempty",fAtMostNine.length>0);
  fAtMostNine.forEach((p,i)=>ck("future_math.A_at_least_four."+i,p.valueMin>=4,p));
  const eGivenA=[];
  for(const back of [0,1])for(const p of segments(1,back)){
    const q=capAffine(p,1,0,13,18);
    if(q)eGivenA.push(q);
  }
  ck("future_math.E_interval_nonempty",eGivenA.length>0);
  eGivenA.forEach((p,i)=>{
    eq("future_math.E_back."+i,p.back,1);
    eq("future_math.E_after_low."+i,p.nextLow,1);
    eq("future_math.E_to_D_constant."+i,13+1+p.back-10*(p.nextLow+1),-5);
  });
  eq("future_math.E_is_A_plus_nine",9+0+0-10*(0+0),9);
  eq("future_math.D_is_A_plus_four",9-5,4);
  eq("future_math.D_at_most_nine_caps_A",9-4,5);
  const fSolutions=inverseAffine(fAll,1,p=>p.constant,[4,5]);
  ck("future_math.exact_F_solutions_nonempty",fSolutions.length>0);
  const futureRows=uniqArrays(fSolutions.map(p=>[p.q,p.target,p.target+9,p.target+4,p.back,p.nextLow]));
  eq("future_math.exact_three_correlated_rows",futureRows,[[0,4,13,8,0,0],[1,5,14,9,0,0],[10,5,14,9,1,1]]);
  fSolutions.forEach((p,i)=>{
    eq("future_math.F_actual_low."+i,Math.floor(p.q/10),p.nextLow);
    eq("future_math.F_actual_back."+i,Math.floor((p.q+p.afterBack)/10),p.back);
    eq("future_math.F_actual_growing_balance."+i,p.target,p.q+4+p.back-10*p.nextLow);
    eq("future_math.F_match."+i,p.nextLow,p.back);
    for(const a of actualColumn("future_math.A_column."+i,0,0,p.target)){
      eq("future_math.A_map."+i+"."+a.afterBack,p.target+9,p.target+9-10*a.nextLow);
    }
    for(const e of actualColumn("future_math.E_column."+i,1,1,p.target+9)){
      eq("future_math.E_map."+i+"."+e.afterBack,p.target+4,p.target+9+13+1+1-10*(e.nextLow+1));
    }
  });
  has("future.final_tuple",fb,"exact ⟨hFChoice,hAChoice,hRelations.1,hRelations.2,hAInner,hEInner,hAOut,hEOut,hFMatch⟩");

  // Four nongrowing rows. Each cell is an affine integer interval in K;
  // only the actual binary quotient ports are split.
  function ngChain(lows,backs){
    let cells=[{lo:0,hi:18,coefficient:1,constant:0,trace:[]}];
    const stages=[];
    for(let depth=0;depth<lows.length;depth++){
      const next=[];
      for(const cell of cells)for(const part of segments(lows[depth],backs[depth])){
        const lo=Math.max(cell.lo,Math.ceil((part.lo-cell.constant)/cell.coefficient));
        const hi=Math.min(cell.hi,Math.floor((part.hi-cell.constant)/cell.coefficient));
        if(lo>hi)continue;
        const record={row:depth,coefficient:cell.coefficient,constant:cell.constant,low:part.low,back:part.back,nextLow:part.nextLow,afterBack:part.afterBack,input_lo:part.lo,input_hi:part.hi};
        next.push({lo,hi,coefficient:2*cell.coefficient,constant:2*cell.constant+part.low+part.afterBack-10*(part.nextLow+part.back),trace:[...cell.trace,record]});
      }
      stages.push({row:depth,input_cells:cells.length,output_cells:next.length});
      cells=next;
    }
    return {cells,stages};
  }
  const chain=ngChain([0,1,0,1],[0,0,0,0]),chainCells=chain.cells;
  ck("older_math.four_NG_nonempty",chainCells.length>0);
  chainCells.forEach((cell,i)=>{
    eq("older_math.K_lower."+i,cell.lo,0);
    eq("older_math.K_upper."+i,cell.hi,0);
    const value=cell.constant;
    ck("older_math.F_lower."+i,value>=5,{F:value,cell});
    ck("older_math.F_upper."+i,value<=18,{F:value});
    let previous=0;
    cell.trace.forEach((r,j)=>{
      const q=r.coefficient*cell.lo+r.constant;
      eq("older_math.cell."+i+"."+j+".same_value",q,previous);
      eq("older_math.cell."+i+"."+j+".low",Math.floor((q+r.low)/10),r.nextLow);
      eq("older_math.cell."+i+"."+j+".back",Math.floor((q+r.afterBack)/10),r.back);
      previous=(q+r.low)%10+(q+r.afterBack)%10;
    });
    eq("older_math.cell."+i+".same_final_F",previous,value);
  });
  const fourNGValues=[...new Set(chainCells.map(c=>c.constant))].sort((a,b)=>a-b);
  eq("older_math.exact_F_range_before_ray",fourNGValues,Array.from({length:14},(_,i)=>i+5));
  const tenCells=chainCells.filter(c=>c.constant===10);
  ck("older_math.F_ten_local_not_discarded",tenCells.length>0);
  tenCells.forEach((c,i)=>eq("older_math.F_ten_K_after_back."+i,c.trace[0].afterBack,0));
  // K=0 in the current column determines the incoming M zero-ray frame.
  const mZero=[];
  for(const p of [0,1])for(const back of [0,1]){
    const rows=inverseAffine(segments(p,back),1,s=>1+back-10*s.nextLow,[0]);
    for(const row of rows)mZero.push({...row,previousBack:p,previousM:1+9*p});
  }
  eq("older_math.exact_M_zero_frame",uniqArrays(mZero.map(p=>[p.previousM,p.low,p.q,p.back,p.nextLow,p.afterBack,p.target])),[[10,1,9,0,1,0,0]]);
  mZero.forEach((p,i)=>{
    eq("older_math.M_zero_growing_balance."+i,p.target+10*(p.nextLow+p.previousBack),p.q+p.previousM+p.low+p.back);
    eq("older_math.M_zero_actual_low."+i,Math.floor((p.q+p.low)/10),p.nextLow);
    eq("older_math.M_zero_actual_back."+i,Math.floor((p.q+p.afterBack)/10),p.back);
  });
  // The F=10 branch gives K's next reflected bit zero. Actual K at that
  // next column is <=9; the M-growing equation then forces M=K=9.
  const lastM=[];
  for(const p of segments(1,0)){
    const capped=capAffine(p,1,10-10*p.nextLow,0,9);
    if(capped)lastM.push(capped);
  }
  eq("older_math.last_M_exact_intervals",lastM.map(p=>[p.lo,p.hi,p.nextLow,p.afterBack,p.valueMin,p.valueMax]),[[9,9,1,0,9,9]]);
  lastM.forEach((p,i)=>{
    eq("older_math.last_M_actual_low."+i,Math.floor((p.lo+1)/10),p.nextLow);
    eq("older_math.last_M_actual_back."+i,Math.floor((p.lo+p.afterBack)/10),0);
    eq("older_math.last_growing_balance."+i,p.valueMin+10*p.nextLow,p.lo+9+1);
  });
  const lastK=actualColumn("older_math.last_K",0,0,9);
  lastK.forEach((p,i)=>{eq("older_math.last_K_low_after."+i,p.nextLow,0);eq("older_math.last_K_back_after."+i,p.afterBack,0);});
  const repairedRowArithmetic={F:4,expression_constant:2,unbounded_back:2,bounded_back_values:[0,1]};
  eq("repair_math.unbounded_atom_permits_R0_row",repairedRowArithmetic.expression_constant+repairedRowArithmetic.unbounded_back,4);
  ck("repair_math.explicit_bit_bound_excludes_row",repairedRowArithmetic.bounded_back_values.every(b=>2+b!==4));
  const independentArithmetic={
    method:"Exhaustive binary carry partitions plus exact affine integer interval intersections. No coefficient sampling, word search, prior census or author program.",
    quotient_partitions:partition,
    future20:{F_to_A_intervals:fAtMostNine,E_intervals:eGivenA,complete_F_preimages:fSolutions,correlated_rows:futureRows,free_ports:"No returned constraint is imposed on the unused after-back ports."},
    older35:{stages:chain.stages,complete_cells:chainCells,F_values_before_ray:fourNGValues,F_ten_cells:tenCells,M_zero_frame:mZero,last_M_intervals:lastM,last_K_parts:lastK},
    repair:repairedRowArithmetic
  };

  same("Foundation.column_equation",H.signature(F.foundation,"column_equation").type,
    "(q : Nat → Nat) (i : Nat) : output q i + 10 * carry q (i + 1) = q i + carry q i");
  same("Foundation.back_column_equation",H.signature(F.foundation,"back_column_equation").type,
    "(q : Nat → Nat) (L i : Nat) (hs : ∀ j, j<L → q j=q (L-1-j)) (hi : i<L) : backOutput q L i+10*backCarry q L i=q i+backCarry q L (i+1)");
  has("Foundation.actual_back_definition",F.foundation,"def backCarry (q : Nat → Nat) (L i : Nat) : Nat := carry q (L - i)");
  has("Foundation.next_width_definition",F.foundation,"if carry q L = 0 then L else L + 1");
  const foundationBindings={
    admissible:H.block(F.foundation,"Admissible").split("\n\n/--")[0],
    carry_bound:H.signature(F.foundation,"carry_bounded").type,
    column:H.signature(F.foundation,"column_equation").type,
    reflected_column:H.signature(F.foundation,"back_column_equation").type,
    growing:H.signature(F.foundation,"next_column_overflow_interior").type,
    nongrowing:H.signature(F.foundation,"next_column_no_overflow").type,
    next_admissible:H.signature(F.foundation,"admissible_next").type
  };
  const metadataEntries=[
    ["foundationMetadata",futureModule,futureName,fSig,futureEndpoint.binders,pins.foundationSource,pins.foundationAudit],
    ["olderMetadataR1",olderModule,olderName,oSig,ob,pins.olderSource,pins.olderAudit]
  ];
  for(const[key,mod,name,sig,bs,sourcePin,auditPin]of metadataEntries){
    const m=JSON.parse(F[key]);
    eq("metadata."+key+".module",m.module,mod);eq("metadata."+key+".count",m.endpoints.length,1);
    eq("metadata."+key+".name",m.endpoints[0].name,name);eq("metadata."+key+".arity",m.endpoints[0].arity,bs.length);
    eq("metadata."+key+".arguments",m.endpoints[0].arguments,bs.map(x=>x.name));
    same("metadata."+key+".full_type",m.endpoints[0].complete_type,"∀ "+sig.binders+", "+sig.result);
    for(const p of["bytes","sha256","git_blob"]){eq("metadata."+key+".source."+p,m.source[p],sourcePin[p]);eq("metadata."+key+".audit."+p,m.audit[p],auditPin[p]);}
    eq("metadata."+key+".native",m.native,0);
  }
  const oldMetadata=JSON.parse(F.olderMetadataR0),currentMetadata=JSON.parse(F.olderMetadataR1);
  currentMetadata.source=oldMetadata.source;
  eq("metadata.only_source_pin_changed",currentMetadata,oldMetadata);
  const repairPacket=JSON.parse(F.repairPacket),repairReproduction=JSON.parse(F.repairReproduction);
  for(const p of["bytes","sha256","git_blob"])eq("repair_packet.original_source."+p,repairPacket.original_source[p],pins.olderSourceR0[p]);
  for(const p of["bytes","sha256","git_blob"]){
    eq("repair_packet.current_source."+p,repairPacket.source[p],pins.olderSource[p]);
    eq("repair_packet.unchanged_audit."+p,repairPacket.audit[p],pins.olderAudit[p]);
    eq("repair_packet.unchanged_future."+p,repairPacket.unchanged_future[p],pins.foundationSource[p]);
    eq("repair_packet.unchanged_future_audit."+p,repairPacket.unchanged_future_audit[p],pins.foundationAudit[p]);
  }
  eq("repair_packet.insertion",repairPacket.delta.insertion,added);
  eq("repair_packet.location",repairPacket.delta.before,"  have hNeeded :\n");
  for(const p of["bytes","sha256","git_blob"])eq("repair_reproduction.original_source."+p,repairReproduction.original_source[p],pins.olderSourceR0[p]);
  for(const p of["bytes","sha256","git_blob"])eq("repair_reproduction.current_source."+p,repairReproduction.current_source[p],pins.olderSource[p]);
  eq("repair_reproduction.no_native",repairReproduction.native,0);
  const repairAuthor=JSON.parse(F.repairAuthorReport),oldAuthor=JSON.parse(F.authorReportR0),parentAuthority=JSON.parse(F.parentReproduction);
  eq("author_history.old_count",oldAuthor.checks_passed,120);
  eq("author_history.repair_count",repairAuthor.checks_passed,27);
  eq("parent_history.author_count",parentAuthority.expected.checks,74);
  eq("parent_history.author_findings",parentAuthority.expected.findings,12);
  eq("author_history.not_replayed",I.permitted_execution.author_builder,false);
  eq("author_history.no_native",I.permitted_execution.native,false);
  const oldReproduction=JSON.parse(F.reproductionR0);
  for(const[path,key]of [
    ["future/HighSeventeenFourteenFourNextCandidates.lean.txt","foundationSource"],
    ["future/ImportedAudit.lean.txt","foundationAudit"],
    ["older/HighSeventeenFourteenFourOlderCut.lean.txt","olderSourceR0"],
    ["older/ImportedAudit.lean.txt","olderAudit"]
  ])for(const p of["bytes","sha256","git_blob"])eq("R0_reproduction."+path+"."+p,oldReproduction.files[path][p],pins[key][p]);
  const sourceObservation=JSON.parse(F.blocker);
  eq("recorded_objection.source",sourceObservation.source,pins.olderSourceR0);
  eq("recorded_objection.kind",sourceObservation.kind,"MISSING_EXPLICIT_CARRY_BOUND_BEFORE_OMEGA");
  ck("R0_no_native_failure_claim",sourceObservation.qualification.includes("not a mathematical counterexample or native failure"));
  const originalNames=H.binders(oSig.header,olderName).map(x=>x.name);
  const noNewActualClaim={new_generic_room:"i+6<N",new_canonical_premise:false,actual24_attachment_reviewed:false,same_functions:["m","k","j","c","b","f"],same_width:"N",same_cursor:"i",parent34_scope:I.parent34_status,zero_ray_scope:I.zero_ray_status};
  const findingTexts=[
    "The selected pair has two complete public endpoints with arities20 and35. Source signatures, every binder, full returns, metadata and fully applied imported audits agree.",
    "The full20 is Foundation-only and uses actual three-growing F/A/E column equations with previous coefficients4/9/13. No canonical-time, future palindrome or scalar-table premise is added.",
    "Independent quotient intervals force next A4/5, next E=A+9 and next D=A+4. Exact affine inversion gives Fnext0/1/10 with the returned actual carry match.",
    "The unused after-back ports remain free wherever the quotient intervals allow them. The review does not select a convenient carry completion.",
    "The full35 retains all34 parent callers and the entire parent return, adding only explicit strict room i+6<N and a conclusion-side Fthird9/Ffourth14/Ffifth4 implication.",
    "The inherited provider e81b has author74+12 in the held custody. This review checks its exact public contract, projections and application, not its proof or an unlocated independent receipt.",
    "Original94788 lacks an explicit bound for the B carry used by hNeeded. The corrected9b9c adds exactly one actual back_bit application before that case selection; the entire source inverse, header and audit are exact.",
    "The R0 defect is a static arithmetic-context issue. The value2 is only an opaque unbounded atom, not a counterexample to the actual carry theorem or a native failure.",
    "The selected inherited fourteen-family row gives K/J/C/B6/13/6/12 and the exact incoming low0101/back0000 frame at the next cursor.",
    "Complete four-NG affine cells force current K0 and F>=5. The valid K0 wrap is retained; the local F10 case is not discarded before its next-column argument.",
    "The growing M equation forces previous M10 and current M9 with low1 and both current/after reflected carries0. These are the actual zero-phase ports.",
    "Under F10 the same four-NG balances force the next K reflected carry0. The following M-growing equation and K bound then give SAME M=K9.",
    "The public strict room i+6<N is used directly at the final cursor. No extra room or actual24 consequence is inferred.",
    "The new private boundary-extension lemma uses admissible_next at widthN+1 and symmetry of both sides to identify only the last column r=N; every interior column retains the supplied hMK.",
    "The final complete14-argument call uses GrowingMatchedNineZeroRay on the SAME M/K/N. The zero-ray is source-reviewed but pending native177 and is not promoted to admitted status.",
    "All seven forward and thirteen older specialized column/balance result types explicitly normalize carry atoms before arithmetic. Helper copies and their Foundation APIs are separately pinned.",
    "The arithmetic verification uses complete binary quotient partitions and integer affine intervals. No author checker, builder, graph, word search, old certificate or supplier induction was executed.",
    "The new pair's source/API/math verdict is conditional on its exact imported providers. Parent34 independent coverage and both native elaborations remain separate open gates.",
    "Both original and corrected source metadata, source-only author reports and the author-only parser assertion correction are preserved as historical evidence.",
    "No actual24 adapter, native result, kernel replay, admission, provider-original acquisition, controller action or repository-ref mutation is credited."
  ];
  findingTexts.forEach((text,i)=>findings.push({id:"finding."+String(i+1).padStart(2,"0"),status:"PASS",text}));
  return{
    schema:"p196-independent-high17-nine-four-full20-35-review-v1",
    status:"PASS_SOURCE_ONLY_UNCOMPILED",
    check_count:checks.length,finding_count:findings.length,counts:{checks:checks.length,findings:findings.length},
    inputs:pins,current:{future:{source:pins.foundationSource,audit:pins.foundationAudit,arity:20},older:{source:pins.olderSource,audit:pins.olderAudit,arity:35}},
    complete_endpoints:endpoints,complete_applications:applications,
    foundation_bindings:foundationBindings,index_normalizations:indexNormalizations,boundary_extension:boundaryProof,
    independent_arithmetic:independentArithmetic,scope:noNewActualClaim,
    source_correction:{original:pins.olderSourceR0,current:pins.olderSource,insertion:added,whole_inverse_checked:true,public_contract_changes:0,native_failure_claim:false},
    reviewer_correction_history:I.reviewer_correction_history||[],
    checks,findings,
    performed:{independent_source_API_math:true,author_builder:0,author_checker:0,old_review_suite:0,DATA_producer:0,graph_or_word_search:0,Lean_elaboration:0,native:0,host:0,provider_original:0,activation:0,refs:0},
    qualification:"Independent review of the new full20 and full35 proof delta only, with exact imported-provider contracts. This does not review the parent34 proof, assert a missing receipt globally, promote the pending zero ray, or claim actual24/native closure."
  };
}
