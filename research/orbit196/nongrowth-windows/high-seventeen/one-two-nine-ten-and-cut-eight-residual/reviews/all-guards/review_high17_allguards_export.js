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
function reviewHighSeventeenAllGuardsExport(I){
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


  const projections=[],applications=[];
  for(const[k,v]of Object.entries(I.files)){const p=U.pin(v.raw);for(const field of["bytes","sha256","git_blob"])eq("identity."+k+"."+field,p[field],v.pin[field]);F[k]=v.raw;}
  const src=F.source,audit=F.audit,parent=F.parentSource,parentAudit=F.parentAudit,
    name="actual_high_seventeen_zero_all_guards",frameName="actual_high_seventeen_zero_guard_profiles",
    module="P196.Direct196Nongrowth.HighSeventeenZeroActualGuard";
  eq("imports.literal",imports(src),imports(parent));
  eq("namespace.openings.literal",[...src.matchAll(/^open (.+)$/gm)].map(m=>m[1]),[...parent.matchAll(/^open (.+)$/gm)].map(m=>m[1]));
  eq("publics.old_count",publics(parent).length,12);
  eq("publics.additive",publics(src),[...publics(parent),name]);
  eq("private.closure.literal",privates(src),privates(parent));
  for(const n of privates(parent))eq("private.literal."+n,H.block(src,n),H.block(parent,n));
  for(const n of publics(parent))eq("old_public.literal."+n,H.block(src,n),H.block(parent,n));
  const boundary="end "+module+"\n",head=parent.slice(0,parent.lastIndexOf(boundary)),start=src.indexOf("theorem "+name);
  eq("whole_source.prefix",src.slice(0,start),head);
  const oldFromCurrent=src.slice(0,start)+src.slice(src.lastIndexOf(boundary));
  eq("whole_source.inverse",oldFromCurrent,parent);
  ck("whole_audit.prefix",audit.startsWith(parentAudit));
  const addition=audit.slice(parentAudit.length).trim(),newExamples=auditExamples(addition);
  eq("audit.new_count",newExamples.length,1);eq("audit.complete_count",auditExamples(audit).length,13);
  const expected=[
    ["t","Nat"],["W","Nat"],["f","Nat → Nat"],["ht","3≤t"],
    ["hf","Canonical (orbit 196 (t-3)) f W"],["hRoom","9≤W"],
    ["hPrefix","[columnSum f W 0,columnSum f W 1,columnSum f W 2,columnSum f W 3,columnSum f W 4,columnSum f W 5,columnSum f W 6]=[18,16,13,5,17,6,9]"]
  ];
  const expectedGuards=["Palindrome (orbit 196 (t+7))","columnSum f W 7=17","columnSum f W 8=0"];
  const lets=["let ff := columnSum f W","let N := W+3","let a := nextColumns ff W","let e := nextColumns a (W+1)","let d := nextColumns e (W+2)","let u := nextColumns d N","let r := nextColumns u N","let q := nextColumns r N","let s := nextColumns q N","let v := nextColumns s (N+1)"];
  const result="∀ i, i<N+1 → _root_.Direct196Nongrowth.DoubleLowGuard (s i) (carry s i+carry s (N+1-1-i)) (carry v i+carry v (N+1-1-i))";
  const sig=H.signature(src,name),bs=H.binders(sig.header,name);
  eq("new.full_arity",bs.length,7);eq("new.argument_names",bs.map(x=>x.name),expected.map(x=>x[0]));
  bs.forEach((b,j)=>same("new.argument."+b.name,b.type,expected[j][1]));
  const guarded=implications(sig.result,3),peeled=peelLets(guarded.result);
  guarded.guards.forEach((g,j)=>same("new.conclusion_guard."+j,g,expectedGuards[j]));
  eq("new.same_let_count",peeled.lets.length,10);peeled.lets.forEach((l,j)=>same("new.same_let."+j,l,lets[j]));
  same("new.universal_guard",peeled.rest,result);
  const frame=H.signature(src,frameName),frameBs=H.binders(frame.header,frameName),frameGuarded=implications(frame.result,3),framePeeled=peelLets(frameGuarded.result);
  same("frame.same7binders",frame.binders,sig.binders);
  frameGuarded.guards.forEach((g,j)=>same("frame.same_guard."+j,g,guarded.guards[j]));
  eq("frame.same_let_count",framePeeled.lets.length,lets.length);
  framePeeled.lets.forEach((l,j)=>same("frame.same_let."+j,l,peeled.lets[j]));
  const paths=[
    {name:"hSameActual",path:[1],type:"iterPairs ff W 7=(N+1,s)"},
    {name:"S_zero",path:[2,2,1],type:"carry s (N+1)=0"},
    {name:"V_zero",path:[2,2,2,1],type:"carry v (N+1)=0"},
    {name:"nextV_zero",path:[2,2,2,2,1],type:"carry (nextColumns v (N+1)) (N+1)=0"}
  ];
  for(const p of paths){const actual=X.project(framePeeled.rest,p.path);same("frame.projection."+p.name,actual,p.type);projections.push({...p,actual});}
  const main=body(src,name);
  has("proof.introduces_exact_guards",main,"intro hPal hF7 hF8");
  for(const l of lets)has("proof.same_local_"+l.slice(4,l.indexOf(" :=")),main,l);
  const changeAt=main.indexOf("  change "),frameAt=main.indexOf("  have hFrame");
  same("proof.changed_exact_universal",main.slice(changeAt+"  change ".length,frameAt),result);
  const frameArgs=argsAt(main.slice(frameAt),frameName,10),frameExpected=["t","W","f","ht","hf","hRoom","hPrefix","hPal","hF7","hF8"];
  frameArgs.forEach((a,j)=>same("call.frame.arg."+j,a,frameExpected[j]));
  applications.push({name:frameName,explicit_arity:7,applied_return_guards:3,arguments:frameArgs,full_type:frame.type});
  has("proof.same_pair_type",main,"have hSameActual : iterPairs (columnSum f W) W 7=(W+4,s) := by");
  has("proof.same_pair_normalization",main,"simpa only [N,Nat.add_assoc] using hFrame.1");
  const helper=psig(src,"actual_seven_step_guards"),helperExpected=["t","W","f","s","ht","hf","hSameActual","hFrame.2.2.1","hFrame.2.2.2.1","hFrame.2.2.2.2.1","hPal"];
  applications.push(application("call.guard_transport",main.slice(main.indexOf("  have hGuards")), "actual_seven_step_guards",helper,helperExpected));
  eq("private.guard_transport_local_count",[...src.matchAll(/^private theorem actual_seven_step_guards\b/gm)].length,1);
  ck("private.guard_transport_visible_before_call",src.indexOf("private theorem actual_seven_step_guards")<start);
  has("proof.final_exact_normalization",main,"simpa only [N,Nat.add_assoc] using hGuards");
  ck("proof.no_new_arithmetic_search",!/\b(?:omega|decide|native_decide)\b/.test(main));
  const helperBs=H.binders(helper.header,"actual_seven_step_guards");
  const helperManual=[
    ["t","Nat"],["W","Nat"],["f","Nat → Nat"],["v","Nat → Nat"],["ht","3≤t"],["hf","Canonical (orbit 196 (t-3)) f W"],
    ["hSame","iterPairs (columnSum f W) W 7=(W+4,v)"],["hvZero","carry v (W+4)=0"],
    ["hvOneZero","carry (nextColumns v (W+4)) (W+4)=0"],["hvTwoZero","carry (nextColumns (nextColumns v (W+4)) (W+4)) (W+4)=0"],
    ["hPal","Palindrome (orbit 196 (t+7))"]
  ];
  helperBs.forEach((b,j)=>{eq("helper.name."+j,b.name,helperManual[j][0]);same("helper.type."+j,b.type,helperManual[j][1]);});
  function widthNormalize(s){return norm(s).replaceAll("N+1","W+4");}
  const clockActual=[
    X.project(framePeeled.rest,[2,2,1]),
    X.project(framePeeled.rest,[2,2,2,1]),
    X.project(framePeeled.rest,[2,2,2,2,1])
  ].map(t=>X.subst(t,{v:"(nextColumns s (N+1))"}));
  for(let j=0;j<3;j++)same("application.clock_domain."+j,widthNormalize(clockActual[j]),X.subst(helperBs[j+7].type,{v:"s"}));
  const targetExpanded=X.subst(result,{v:"(nextColumns s (N+1))"}),helperReturn=X.subst(helper.result,{v:"s"});
  same("application.full_same_return",widthNormalize(targetExpanded),helperReturn);
  ck("width.Nplus1_is_Wplus4",3+1===4,{identity:"(W+3)+1=W+4",method:"associativity of Nat.add and closed numeral reduction",no_extra_width_assumption:true});
  const ex=H.signature(newExamples[0],"",true);
  same("audit.new_binders",ex.binders,sig.binders);same("audit.new_complete_return",ex.result,sig.result);
  same("audit.new_complete_application",newExamples[0].slice(ex.header.length),":= by exact "+module+"."+name+" t W f ht hf hRoom hPrefix");
  has("audit.new_axiom_print",addition,"#print axioms "+module+"."+name);
  eq("audit.import",imports(audit),[module]);
  const meta=JSON.parse(F.metadata);
  eq("metadata.module",meta.module,module);eq("metadata.endpoint_count",meta.endpoints.length,13);
  const last=meta.endpoints[12];eq("metadata.new_name",last.name,name);eq("metadata.new_arity",last.arity,7);
  same("metadata.new_header",last.header,sig.header);same("metadata.new_return",last.return_type,sig.result);
  const prior=JSON.parse(F.parentReview);
  eq("review.parent_canonical_source",prior.source_scope.canonical.git_blob,I.files.parentSource.pin.git_blob);
  eq("review.parent_canonical_audit",prior.source_scope.canonical_audit.git_blob,I.files.parentAudit.pin.git_blob);
  eq("review.parent_checks",prior.checks,950);eq("review.parent_findings",prior.findings,20);
  ck("review.no_parent_replay",I.reused_review.rerun===false);
  for(const bad of[/\bsorry\b/,/\badmit\b/,/\bnative_decide\b/,/^axiom\s/m])ck("new.no_"+bad.toString(),!bad.test(H.block(src,name)));
  findings.push(
    {id:"F01",text:"The addition preserves all 12 previous public declarations, both local private helpers, imports, options, and namespace openings byte-for-byte."},
    {id:"F02",text:"Removing only the new declaration and its axiom-print entry reproduces the complete old source. The entire old imported audit is an exact prefix."},
    {id:"F03",text:"The new theorem retains the original seven canonical callers. Palindrome, F7=17, and F8=0 remain conclusion-side implications."},
    {id:"F04",text:"The frame supplier is applied to the same t/W/f and all seven caller arguments, followed by exactly its three existing conclusion guards."},
    {id:"F05",text:"All ten local row/width aliases are identical to the frame supplier, so the returned S is the same iterPairs step-seven row."},
    {id:"F06",text:"The four selected projections are the full SAME pair equality and the three successive nongrowing clock equalities; no projection is inferred by name."},
    {id:"F07",text:"The private actual_seven_step_guards theorem is retained locally before the new declaration. No imported private-name visibility is assumed."},
    {id:"F08",text:"All eleven transport-helper arguments are checked against the exact retained signature. N=W+3 converts N+1 to W+4."},
    {id:"F09",text:"The exported guard quantifies every i<N+1 and preserves both reflected indices N+1−1−i, with the exact same nextColumns S row."},
    {id:"F10",text:"The imported example repeats the complete type and explicitly applies every one of the seven public arguments."},
    {id:"F11",text:"The completed parent950+20 source review is reused by its exact source/audit and reproduction pins; its proof suite is not rerun."},
    {id:"F12",text:"This receipt covers the additive export only. It makes no new native, object, admission, or complete actual-orbit closure claim."}
  );
  return{schema:"p196.independent.high17.allguards.export.v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",source:U.pin(src),audit:U.pin(audit),check_count:checks.length,finding_count:findings.length,checks,findings,
    new_endpoint:{module,name,arity:7,full_type:sig.type},parent:{source:U.pin(parent),audit:U.pin(parentAudit),publics:12,reused_review:I.reused_review},
    projections,applications,execution_restrictions:I.execution,reviewer_history:I.reviewer_history};
}
