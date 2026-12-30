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

function reviewSuppliers224225(I){
  const checks=[],findings=[],F={};
  function ck(id,ok,evidence){if(!ok)throw Error("CHECK FAILED "+id+(evidence===undefined?"":" "+JSON.stringify(evidence)));checks.push({id,status:"PASS",...(evidence===undefined?{}:{evidence})});}
  function stable(v){if(Array.isArray(v))return v.map(stable);if(v&&typeof v==="object")return Object.fromEntries(Object.keys(v).sort().map(k=>[k,stable(v[k])]));return v;}
  function eq(id,a,b){ck(id,JSON.stringify(stable(a))===JSON.stringify(stable(b)),typeof a==="string"&&a.length>500?{actual:U.pin(a),expected:U.pin(b)}:{actual:a,expected:b});}
  function norm(s){return X.strip(s).replace(/\s+/g,"");}
  function same(id,a,b){eq(id,norm(a),norm(b));}
  function has(id,s,t){ck(id,s.includes(t),{required:t});}
  function argsAt(s,n,num){let at=s.indexOf(n);while(at>=0&&at>0&&/[A-Za-z0-9_\x27.]/.test(s[at-1]))at=s.indexOf(n,at+1);if(at<0)throw Error("Missing call "+n);let p=at+n.length,out=[],st=[],start=-1;const C={")":"(","]":"[","}":"{","⟩":"⟨"};for(;p<=s.length;p++){const c=s[p]||" ";if(start<0&&!/\s/.test(c))start=p;if("([{⟨".includes(c))st.push(c);else if(")]}⟩".includes(c)){if(!st.length){if(start>=0){out.push(s.slice(start,p));start=-1;}if(out.length===num)return out;throw Error("Call close "+n);}if(st.pop()!==C[c])throw Error("Call delimiters "+n);}if(/\s/.test(c)&&!st.length&&start>=0){out.push(s.slice(start,p));start=-1;if(out.length===num)return out;}}throw Error("Incomplete call "+n);}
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
    return{call:name,arguments:bs.map((b,i)=>({position:i+1,name:b.name,type:b.type,argument:got[i]})),return_type_pin:U.pin(signature.result)};
  }

  function seq(s,n){const out=[];for(let i=0;i<n-1;i++){const p=X.split(s,"∧");out.push(X.strip(p[0]));s=p[1];}out.push(X.strip(s));return out;}
  function peelLets(s){const lets=[];s=s.trim();while(s.startsWith("let ")){const end=s.indexOf("\n");if(end<0)throw Error("Unterminated let");lets.push(s.slice(0,end).trim());s=s.slice(end+1).trim();}return{lets,rest:s};}
  function implications(s,n){const guards=[];for(let i=0;i<n;i++){const z=X.split(s,"→");guards.push(X.strip(z[0]));s=z[1];}return{guards,result:X.strip(s)};}
  function psig(s,n){return H.signature(H.block(s,n).replace(/^private /,""),n);}
  function span(s,a,b){const x=s.indexOf(a),y=s.indexOf(b,x);if(x<0||y<x)throw Error("Missing span");return s.slice(x,y);}
  function specialized(s,i){s=X.subst(s,{i:String(i)});for(let j=0;j<3;j++)s=s.replace(/\((\d+)\s*([+-])\s*(\d+)\)/g,(_,a,op,b)=>String(op==="+"?Number(a)+Number(b):Math.max(Number(a)-Number(b),0)));return s;}





  const apps=[],contracts=[],projections=[],mathChecks=[],sourceFacts=[];
  function pSig(src,n){let z=H.block(src,n).replace(/^private /,"");if(!z.includes(":= by"))z=z.replace(":=",":= by\n  exact ");return H.signature(z,n);}
  function haveType(src,label){const at=src.indexOf("have "+label+" :");if(at<0)throw Error("Missing typed fact "+label);const colon=src.indexOf(":",at),end=src.indexOf(":=",colon);return src.slice(colon+1,end).trim();}
  function factRegion(src,label){const at=src.indexOf("  have "+label);if(at<0)throw Error("Missing fact "+label);const next=src.indexOf("\n  have ",at+5);return src.slice(at,next<0?src.length:next);}
  function scalar(s,pairs){let v=norm(s);for(const[from,to]of pairs.slice().sort((a,b)=>norm(b[0]).length-norm(a[0]).length))v=v.split(norm(from)).join(to);return v;}
  function foldNat(s){for(let j=0;j<3;j++)s=s.replace(/\(\s*(\d+)\s*([+-])\s*(\d+)\s*\)/g,(_,a,o,b)=>String(o==="+"?+a + +b:Math.max(+a - +b,0)));return s;}
  function dsame(id,a,b){same(id,foldNat(a),foldNat(b));}
  function applicationIn(id,src,label,callee,sig,args){const reg=factRegion(src,label);const v=application(id,reg,callee,sig,args);apps.push(v);return reg;}
  for(const[k,v]of Object.entries(I.files)){eq("input."+k+".identity",U.pin(v.raw),v.pin);F[k]=v.raw;}
  const spec=[
    [224,"GrowingEighteenFifteenNineFollowing",[["growing_eighteen_fifteen_nine_following",31]],"b157ed1348760dc88bb3f26d9d32d01d4b06b4ad","bd194f4505b002d9796d4f7955aae5ee6052eb07"],
    [225,"ThreeGrowingTenNineFollowingGuard",[["three_growing_ten_nine_back_one_forces_three",38],["three_growing_ten_nine_guard_forces_zero_back",38]],"e9604b6bb233930e5b1e254345812c3f3c8fe688","abb6014154dee2423b3a867c2e43fcc857f58142"]
  ],sigs={},proofs={};
  for(const[id,mod,ends,sp,ap]of spec){
    const s=F["s"+id],a=F["a"+id],r=JSON.parse(F["r"+id]);
    eq(id+".selected_source",U.pin(s).git_blob,sp);eq(id+".selected_audit",U.pin(a).git_blob,ap);
    eq(id+".imports",imports(s),["P196.Foundations.LychrelDigitSums"]);
    eq(id+".audit_import",imports(a),["P196.Direct196Nongrowth."+mod]);
    has(id+".namespace",s,"namespace P196.Direct196Nongrowth."+mod);has(id+".namespace_close",s,"end P196.Direct196Nongrowth."+mod);
    has(id+".foundation_scope",s,"open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization");
    has(id+".audit_scope",a,"open P196.Direct196Nongrowth");
    eq(id+".public_inventory",publics(s),ends.map(x=>x[0]));
    eq(id+".options",s.match(/^set_option.*$/gm),["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"]);
    ck(id+".no_holes_native_or_extra_axiom",!/\b(sorry|admit|axiom|native_decide|undefined)\b/.test(s));
    const exs=auditExamples(a);eq(id+".complete_audits",exs.length,ends.length);
    ends.forEach(([n,arity],j)=>{
      const sig=H.signature(s,n),bs=H.binders(sig.header,n),ax=H.signature(exs[j],"",true),fq="P196.Direct196Nongrowth."+mod+"."+n;
      sigs[n]=sig;proofs[n]=body(s,n);
      eq(id+"."+n+".arity",bs.length,arity);same(id+"."+n+".audit_domain",ax.binders,sig.binders);same(id+"."+n+".audit_result",ax.result,sig.result);
      same(id+"."+n+".audit_fully_applied",exs[j].slice(ax.header.length),":= by exact @"+fq+" "+bs.map(v=>v.name).join(" "));
      has(id+"."+n+".print_axioms",a,"#print axioms "+fq);
      contracts.push({module:mod,name:n,arity,binders:bs,complete_type:sig.type,source:U.pin(s),audit:U.pin(a)});
    });
    for(const[path,raw]of[[mod+".lean.txt",s],["ImportedAudit.lean.txt",a]]){const e=r.files.find(v=>v.path===path);ck(id+".author_manifest_member."+path,!!e);for(const k of["git_blob","bytes","sha256"])eq(id+".author_manifest_pin."+path+"."+k,e[k],U.pin(raw)[k]);}
  }
  eq("public.total",contracts.length,3);eq("public.arguments",contracts.reduce((a,x)=>a+x.arity,0),107);
  const helperNames=["ng_emission","ng_relation","low_bit","low_bounds","back_bit","back_bounds","growth_identity"];
  eq("225.private_inventory",privates(F.s225),helperNames);
  eq("224.private_inventory",privates(F.s224),["back_equation","growth_identity","incoming_a_base","ng_emission","ng_relation","low_bit","low_bounds","back_bit","back_bounds","physical_matched_growing_offset","four_nines_values"]);
  for(const id of[224,225])for(const n of helperNames)eq(id+".literal_reviewed_helper."+n,H.block(F["s"+id],n),H.block(F.reviewedHelpers,n));
  const oldPeer=JSON.parse(F.matchedPeer);
  eq("matched119.status",oldPeer.status,"PASS_SOURCE_ONLY_UNCOMPILED");eq("matched119.counts",[oldPeer.passed,oldPeer.findings.length],[119,15]);
  eq("matched119.exact_source",oldPeer.source,U.pin(F.matchedOffset));
  for(const n of["back_equation","growth_identity","incoming_a_base"])eq("matched119.literal_helper."+n,H.block(F.s224,n),H.block(F.matchedOffset,n));
  eq("matched119.exact_private_copy_inverse",H.block(F.s224,"physical_matched_growing_offset").replace(/^private /,""),H.block(F.matchedOffset,"physical_matched_growing_offset"));
  const oldHelpersPeer=JSON.parse(F.helpersIndependentReproduction);
  eq("helpers1598.status",oldHelpersPeer.status,"PASS_SOURCE_ONLY_UNCOMPILED");eq("helpers1598.scope",[oldHelpersPeer.metrics.checks,oldHelpersPeer.metrics.findings],[1598,22]);
  has("helpers1598.exact_source_binding",F.helpersIndependentReproduction,U.pin(F.reviewedHelpers).git_blob);
  eq("Foundation.exact_source",U.pin(F.foundation).git_blob,"8a865176625283648a8a20dd2411ed77670eb0a2");
  const fCol=H.signature(F.foundation,"column_equation"),fOut=H.signature(F.foundation,"output_bounded"),fCarry=H.signature(F.foundation,"carry_bounded");
  same("Foundation.column_contract",fCol.result,"output q i+10*carry q (i+1)=q i+carry q i");
  same("Foundation.output_contract",fOut.result,"output q i≤9");
  same("Foundation.carry_contract",fCarry.result,"∀ i,i≤L → carry q i≤1");
  has("Foundation.symmetry",F.foundation,"(∀ i, i < L → q i = q (L - 1 - i))");
  has("Foundation.backCarry",F.foundation,"def backCarry (q : Nat → Nat) (L i : Nat) : Nat := carry q (L - i)");
  eq("reuse.old_helpers_not_replayed",I.reuse.helpers.replayed,false);eq("reuse.matched119_not_replayed",I.reuse.matchedOffset.replayed,false);


  const n224="growing_eighteen_fifteen_nine_following",n225a="three_growing_ten_nine_back_one_forces_three",n225b="three_growing_ten_nine_guard_forces_zero_back";
  const expected224=[
    ...["m","k","j","c","b","f"].map(n=>[n,"Nat → Nat"]),["N","Nat"],["i","Nat"],
    ["hm","Admissible N m"],...["k","j","c","b"].map(n=>["h"+n,"Admissible (N+1) "+n]),
    ["hRoom","0<i ∧ i+1<N"],["hMGrow","carry m N=1"],
    ...["k","j","c","b"].map(n=>["h"+n.toUpperCase()+"NG","carry "+n+" (N+1)=0"]),
    ["hMK","nextColumns m N i=k i"],["hMKNext","nextColumns m N (i+1)=k (i+1)"],
    ...[["k","j"],["j","c"],["c","b"],["b","f"]].map(([a,b])=>["h"+a.toUpperCase()+b.toUpperCase(),"nextColumns "+a+" (N+1) (i+1)="+b+" (i+1)"]),
    ["hPrevious","m (i-1)=18"],["hLowM","carry m i=1"],["hPreviousBack","backCarry m N (i-1)=1"],
    ["hK","k i=15"],
    ["hLowNext","carry k (i+1)=1 ∧ carry j (i+1)=1 ∧ carry c (i+1)=0 ∧ carry b (i+1)=0"],
    ["hBackNext","backCarry k (N+1) (i+1)=0 ∧ backCarry j (N+1) (i+1)=0 ∧ backCarry c (N+1) (i+1)=1 ∧ backCarry b (N+1) (i+1)=1"]
  ];
  const result224="((m i=6 ∧ backCarry m N i=0 ∧ carry m (i+1)=0) ∨ (m i=15 ∧ backCarry m N i=1 ∧ carry m (i+1)=1)) ∧ k (i+1)=9 ∧ j (i+1)=9 ∧ c (i+1)=9 ∧ b (i+1)=9 ∧ f (i+1)=9 ∧ ((m (i+1)=3 ∧ backCarry m N (i+1)=0 ∧ carry m (i+2)=0) ∨ (m (i+1)=12 ∧ backCarry m N (i+1)=1 ∧ carry m (i+2)=1)) ∧ [carry k (i+2),carry j (i+2),carry c (i+2),carry b (i+2)]=[1,1,0,0] ∧ [backCarry k (N+1) (i+2),backCarry j (N+1) (i+2),backCarry c (N+1) (i+2),backCarry b (N+1) (i+2)]=[0,0,1,1]";
  typecheck("224.public_domain",F.s224,n224,expected224,result224);
  ck("224.free_later_M_back",!norm(sigs[n224].result).includes("backCarrymN(i+2)"));
  const expected225=[
    ...["f","a","e","d","u","r","q","s"].map(n=>[n,"Nat → Nat"]),["N","Nat"],["i","Nat"],
    ...[["f","N"],["a","(N+1)"],["e","(N+2)"],["d","(N+3)"],["u","(N+3)"],["r","(N+3)"],["q","(N+3)"]].map(([n,w])=>["h"+n,"Admissible "+w+" "+n]),
    ["hRoom","0<i ∧ i+1<N"],["hFGrow","carry f N=1"],["hAGrow","carry a (N+1)=1"],["hEGrow","carry e (N+2)=1"],
    ["hDNG","carry d (N+3)=0"],["hUNG","carry u (N+3)=0"],["hRNG","carry r (N+3)=0"],["hQGrow","carry q (N+3)=1"],
    ["hFA","nextColumns f N (i+1)=a (i+1)"],["hAE","nextColumns a (N+1) (i+1)=e (i+1)"],["hED","nextColumns e (N+2) (i+1)=d (i+1)"],
    ["hDU","nextColumns d (N+3) i=u i ∧ nextColumns d (N+3) (i+1)=u (i+1)"],
    ["hUR","nextColumns u (N+3) i=r i ∧ nextColumns u (N+3) (i+1)=r (i+1)"],
    ["hRQ","nextColumns r (N+3) i=q i"],["hQS","nextColumns q (N+3) i=s i"],
    ["hCurrent","f i=10 ∧ a i=9 ∧ e i=18 ∧ d i=12"],
    ["hLow","carry a i=0 ∧ carry d i=0 ∧ carry u i=1 ∧ carry r i=1"],
    ["hABack","backCarry a (N+1) i=0"],["hPreviousQ","q (i-1)=0"],["hNextF","f (i+1)=9"]
  ];
  const result225a="s i=3 ∧ a (i+1)=1 ∧ e (i+1)=10 ∧ d (i+1)=10 ∧ u i=5 ∧ u (i+1)=1+backCarry d (N+3) (i+2) ∧ r i=11 ∧ r (i+1)≤5 ∧ q i=3 ∧ backCarry u (N+3) (i+1)=0 ∧ backCarry r (N+3) (i+1)=0";
  typecheck("225.first_domain",F.s225,n225a,[...expected225,["hFBack","backCarry f N (i+1)=1"]],result225a);
  typecheck("225.guard_domain",F.s225,n225b,[...expected225,["hSNotThree","s i≠3"]],"backCarry f N (i+1)=0 ∧ backCarry f N (i+2)=0 ∧ (i+2<N → f (i+2)≤9)");
  ck("225.no_extra_guard_or_width",!expected225.some(v=>/Double|Palindrome|i\+2<N/.test(v[1])));
  const p224=proofs[n224],p225=proofs[n225a],p225b=proofs[n225b];
  const helperSig=n=>pSig(F.s224,n);
  const oldOffsetSig=H.signature(F.matchedOffset,"physical_matched_growing_offset");
  applicationIn("224.current_offset",p224,"hCurrent","physical_matched_growing_offset",oldOffsetSig,["m","N","i","9","6","1","hm","⟨hRoom.1,by omega⟩","hMGrow","hPrevious","hLowM","hPreviousBack","(hMK.trans hK)","(by decide)"]);
  applicationIn("224.following_offset",p224,"hFollowing","physical_matched_growing_offset",oldOffsetSig,["m","N","(i+1)","6","3","(backCarry m N i)","hm","⟨by omega,hRoom.2⟩","hMGrow","hPreviousNext","hCurrentLow","hBackPreviousNext","(hMKNext.trans hKNine)","(by decide)"]);
  applicationIn("224.next_growth",p224,"hNextGrowth","growth_identity",helperSig("growth_identity"),["m","N","(i+1)","hm","hMGrow","(by omega)","hRoom.2"]);
  for(const [label,j]of[["hMBit","i"],["hMNextBit","(i+1)"]])applicationIn("224."+label,p224,label,"back_bit",helperSig("back_bit"),["m","N",j,"hm"]);
  same("224.current_value_projection",haveType(p224,"hCurrentM"),"m i=6+9*backCarry m N i");
  has("224.current_value_projection_rhs",p224,":= hCurrent.1");
  same("224.current_carry_projection",haveType(p224,"hCurrentLow"),"carry m (i+1)=backCarry m N i");
  has("224.current_carry_projection_rhs",p224,":= hCurrent.2");
  same("224.next_growth_change",span(p224,"  change nextColumns m N (i+1)","  have hKLower"),"  change nextColumns m N (i+1)+10*backCarry m N (i+1-1)= output m (i+1)+m (i+1-1)+backCarry m N (i+1) at hNextGrowth\n  rw [hPreviousIndex,hMKNext] at hNextGrowth\n");
  const lows224=[1,1,0,0],backs224=[0,0,1,1],rows224=["k","j","c","b"];
  for(const [idx,q]of rows224.entries()){
    const Q=q.toUpperCase(),ha="h"+q;
    for(const [suffix,index]of[["current","(i+1)"],["after","(i+2)"]]){
      applicationIn("224."+q+".back_"+suffix,p224,"hBackBit_"+q+"_"+suffix,"back_bit",helperSig("back_bit"),[q,"(N+1)",index,ha]);
      applicationIn("224."+q+".low_"+suffix,p224,"hLowBit_"+q+"_"+suffix,"low_bit",helperSig("low_bit"),[q,"(N+1)",index,ha,"(by omega)"]);
    }
    const lo="10*carry "+q+" (i+2)≤"+q+" (i+1)+carry "+q+" (i+1) ∧ "+q+" (i+1)+carry "+q+" (i+1)≤10*carry "+q+" (i+2)+9";
    const ba="10*backCarry "+q+" (N+1) (i+1)≤"+q+" (i+1)+backCarry "+q+" (N+1) (i+2) ∧ "+q+" (i+1)+backCarry "+q+" (N+1) (i+2)≤10*backCarry "+q+" (N+1) (i+1)+9";
    same("224."+q+".low_literal_i2",haveType(p224,"hLow_"+q),lo);
    same("224."+q+".back_literal_i2",haveType(p224,"hBack_"+q),ba);
    same("224."+q+".column_literal_i2",haveType(p224,"hColumn_"+q),"output "+q+" (i+1)+10*carry "+q+" (i+2)="+q+" (i+1)+carry "+q+" (i+1)");
    applicationIn("224."+q+".low_bounds",p224,"hLow_"+q,"low_bounds",helperSig("low_bounds"),[q,"(i+1)"]);
    applicationIn("224."+q+".back_bounds",p224,"hBack_"+q,"back_bounds",helperSig("back_bounds"),[q,"(N+1)","(i+1)",ha,"(by omega)"]);
    applicationIn("224."+q+".column",p224,"hColumn_"+q,"column_equation",fCol,[q,"(i+1)"]);
    applicationIn("224."+q+".ng",p224,"hStep_"+q,"ng_relation",helperSig("ng_relation"),[q,"(N+1)","(i+1)",ha,"(by omega)","h"+Q+"NG"]);
    has("224."+q+".ng_index_rewrite",factRegion(p224,"hStep_"+q),"rw [hStepIndex,h"+Q+(["J","C","B","F"][idx])+"] at hStep_"+q);
    has("224."+q+".low_normalization",factRegion(p224,"hLow_"+q),"simpa only [hStepIndex]");
    has("224."+q+".back_normalization",factRegion(p224,"hBack_"+q),"simpa only [hStepIndex]");
  }
  const scalar224=pSig(F.s224,"four_nines_values"),scalarNames=H.binders(scalar224.header,"four_nines_values");
  eq("224.scalar30_arity",scalarNames.length,30);
  const scalarExpected=[
    ...["k","j","c","b","f","lk","lj","lc","lb","bk","bj","bc","bb"].map(n=>[n,"Nat"]),
    ["hLower","5≤k"],["hBKBit","bk≤1"],["hBJBit","bj≤1"],["hBCBit","bc≤1"],["hBBBit","bb≤1"],
    ["hKLow","10*lk≤k+1 ∧ k+1≤10*lk+9"],["hJLow","10*lj≤j+1 ∧ j+1≤10*lj+9"],
    ["hCLow","10*lc≤c ∧ c≤10*lc+9"],["hBLow","10*lb≤b ∧ b≤10*lb+9"],
    ["hKBack","k+bk≤9"],["hJBack","j+bj≤9"],["hCBack","10≤c+bc ∧ c+bc≤19"],["hBBack","10≤b+bb ∧ b+bb≤19"],
    ["hKJ","j+10*lk=2*k+1+bk"],["hJC","c+10*lj=2*j+1+bj"],["hCB","b+10*(lc+1)=2*c+bc"],["hBF","f+10*(lb+1)=2*b+bb"]
  ];
  scalarNames.forEach((b,j)=>{eq("224.scalar.name."+j,b.name,scalarExpected[j][0]);same("224.scalar.type."+b.name,b.type,scalarExpected[j][1]);});
  same("224.scalar_result",scalar224.result,"k=9 ∧ j=9 ∧ c=9 ∧ b=9 ∧ f=9 ∧ lk=1 ∧ lj=1 ∧ lc=0 ∧ lb=0 ∧ bk=0 ∧ bj=0 ∧ bc=1 ∧ bb=1");
  const scalar224Args=[
    ...["k","j","c","b","f"].map(n=>"("+n+" (i+1))"),
    ...rows224.map(n=>"(carry "+n+" (i+2))"),...rows224.map(n=>"(backCarry "+n+" (N+1) (i+2))"),
    "hKLower",...rows224.map(n=>"hBackBit_"+n+"_after"),"hKLow","hJLow","hCLow","hBLow","hKBack","hJBack","hCBack","hBBack","hKMap","hJMap","hCMap","hBMap"
  ];
  applicationIn("224.scalar_call30",p224,"hRows","four_nines_values",scalar224,scalar224Args);
  const scalarParamMap=Object.fromEntries(scalarNames.slice(0,13).map((b,j)=>[b.name,X.strip(scalar224Args[j])]));
  for(let j=13;j<scalarNames.length;j++)same("224.scalar_hypothesis."+scalarNames[j].name,X.subst(scalarNames[j].type,scalarParamMap),haveType(p224,scalar224Args[j]));
  has("224.complete13_scalar_fields",p224,"obtain ⟨hKNine,hJNine,hCNine,hBNine,hFNine,hKLNext,hJLNext,\n    hCLNext,hBLNext,hKBNext,hJBNext,hCBNext,hBBNext⟩ := hRows");
  same("224.current_alternatives",haveType(p224,"hCurrentChoices"),seq(result224,9)[0]);
  same("224.following_alternatives",haveType(p224,"hFollowingChoices"),seq(result224,9)[6]);
  has("224.following_index_normalization",p224,"simpa only [hStepIndex] using hFollowing.2");
  has("224.complete_result_assembly",p224,"exact ⟨hCurrentChoices,hKNine,hJNine,hCNine,hBNine,hFNine,hFollowingChoices,\n    by simp only [hKLNext,hJLNext,hCLNext,hBLNext],\n    by simp only [hKBNext,hJBNext,hCBNext,hBBNext]⟩");


  const s225Primitive=n=>pSig(F.s225,n);
  const width225={f:"N",a:"(N+1)",e:"(N+2)",d:"(N+3)",u:"(N+3)",r:"(N+3)",q:"(N+3)"};
  const primitiveFacts225=[
    ["hFCurrentLowBit","low_bit",["f","N","i","hf","(by omega)"]],
    ["hFCurrentBackBit","back_bit",["f","N","i","hf"]],
    ["hFLowBounds","low_bounds",["f","i"]],
    ["hFBackBounds","back_bounds",["f","N","i","hf","(by omega)"]],
    ["hFOutputNextBound","output_bounded",["f","(i+1)"]],
    ["hFColumnNext","column_equation",["f","(i+1)"]],
    ["hFAGrowth","growth_identity",["f","N","(i+1)","hf","hFGrow","(by omega)","hRoom.2"]],
    ["hALowBounds","low_bounds",["a","i"]],
    ["hABackBounds","back_bounds",["a","(N+1)","i","ha","(by omega)"]],
    ["hAOutputNextBound","output_bounded",["a","(i+1)"]],
    ["hAColumnNext","column_equation",["a","(i+1)"]],
    ["hAEGrowth","growth_identity",["a","(N+1)","(i+1)","ha","hAGrow","(by omega)","(by omega)"]],
    ["hECurrentLowBit","low_bit",["e","(N+2)","i","he","(by omega)"]],
    ["hECurrentBackBit","back_bit",["e","(N+2)","i","he"]],
    ["hENextBackBit","back_bit",["e","(N+2)","(i+1)","he"]],
    ["hELowBounds","low_bounds",["e","i"]],
    ["hEBackBounds","back_bounds",["e","(N+2)","i","he","(by omega)"]],
    ["hEBackNextBounds","back_bounds",["e","(N+2)","(i+1)","he","(by omega)"]],
    ["hEOutputNextBound","output_bounded",["e","(i+1)"]],
    ["hEColumnNext","column_equation",["e","(i+1)"]],
    ["hEDGrowth","growth_identity",["e","(N+2)","(i+1)","he","hEGrow","(by omega)","(by omega)"]],
    ["hDCurrentBackBit","back_bit",["d","(N+3)","i","hd"]],
    ["hDNextBackBit","back_bit",["d","(N+3)","(i+1)","hd"]],
    ["hDAfterBackBit","back_bit",["d","(N+3)","(i+2)","hd"]],
    ["hDLowBounds","low_bounds",["d","i"]],
    ["hDBackBounds","back_bounds",["d","(N+3)","i","hd","(by omega)"]],
    ["hDBackNextBounds","back_bounds",["d","(N+3)","(i+1)","hd","(by omega)"]],
    ["hDLowNextBounds","low_bounds",["d","(i+1)"]],
    ["hDUCurrentBalance","ng_relation",["d","(N+3)","i","hd","(by omega)","hDNG"]],
    ["hDUNextBalance","ng_relation",["d","(N+3)","(i+1)","hd","(by omega)","hDNG"]],
    ["hUNextBackBit","back_bit",["u","(N+3)","(i+1)","hu"]],
    ["hUAfterBackBit","back_bit",["u","(N+3)","(i+2)","hu"]],
    ["hULowBounds","low_bounds",["u","i"]],
    ["hUBackBounds","back_bounds",["u","(N+3)","i","hu","(by omega)"]],
    ["hUBackNextBounds","back_bounds",["u","(N+3)","(i+1)","hu","(by omega)"]],
    ["hULowNextBounds","low_bounds",["u","(i+1)"]],
    ["hURCurrentBalance","ng_relation",["u","(N+3)","i","hu","(by omega)","hUNG"]],
    ["hURNextBalance","ng_relation",["u","(N+3)","(i+1)","hu","(by omega)","hUNG"]],
    ["hRCurrentBackBit","back_bit",["r","(N+3)","i","hr"]],
    ["hRAfterBackBit","back_bit",["r","(N+3)","(i+2)","hr"]],
    ["hRLowBounds","low_bounds",["r","i"]],
    ["hRBackBounds","back_bounds",["r","(N+3)","i","hr","(by omega)"]],
    ["hRBackNextBounds","back_bounds",["r","(N+3)","(i+1)","hr","(by omega)"]],
    ["hRQBalance","ng_relation",["r","(N+3)","i","hr","(by omega)","hRNG"]],
    ["hQPreviousLowBit","low_bit",["q","(N+3)","(i-1)","hq","(by omega)"]],
    ["hQCurrentBackBit","back_bit",["q","(N+3)","i","hq"]],
    ["hQNextBackBit","back_bit",["q","(N+3)","(i+1)","hq"]],
    ["hQLowPrevious","low_bounds",["q","(i-1)"]],
    ["hQBackPreviousBounds","back_bounds",["q","(N+3)","(i-1)","hq","(by omega)"]],
    ["hQBackBounds","back_bounds",["q","(N+3)","i","hq","(by omega)"]],
    ["hQOutputBound","output_bounded",["q","i"]],
    ["hQColumn","column_equation",["q","i"]],
    ["hQSGrowth","growth_identity",["q","(N+3)","i","hq","hQGrow","hRoom.1","(by omega)"]]
  ];
  function primitiveSig(name){return["output_bounded","column_equation"].includes(name)?H.signature(F.foundation,name):s225Primitive(name);}
  for(const[label,callee,args]of primitiveFacts225)applicationIn("225."+label,p225,label,callee,primitiveSig(callee),args);
  for(const[q,g,next,label]of[["f","hFA","a","hFAGrowth"],["a","hAE","e","hAEGrowth"],["e","hED","d","hEDGrowth"]]){
    const w=width225[q],reg=factRegion(p225,label);
    has("225."+label+".back_index_change",norm(reg),norm("change nextColumns "+q+" "+w+" (i+1)+10*backCarry "+q+" "+w+" (i+1-1)= output "+q+" (i+1)+"+q+" (i+1-1)+backCarry "+q+" "+w+" (i+1) at "+label));
    has("225."+label+".same_map_rewrite",reg,"rw [hPreviousIndex,"+g+"] at "+label);
  }
  has("225.Q_growth_current",norm(factRegion(p225,"hQSGrowth")),norm("change nextColumns q (N+3) i+10*backCarry q (N+3) (i-1)= output q i+q (i-1)+backCarry q (N+3) i at hQSGrowth"));
  has("225.Q_same_map",factRegion(p225,"hQSGrowth"),"rw [hQS] at hQSGrowth");
  const normalized225=["hFColumnNext","hAColumnNext","hEBackNextBounds","hEColumnNext","hDBackNextBounds","hDLowNextBounds","hDUNextBalance","hUBackNextBounds","hULowNextBounds","hURNextBalance","hRBackNextBounds"];
  for(const name of normalized225){has("225.explicit_i2."+name,haveType(p225,name),"(i+2)");has("225.normalized_i2."+name,factRegion(p225,name),"hAfterIndex");}
  for(const name of["hQLowPrevious","hQBackPreviousBounds"])has("225.normalized_previous."+name,factRegion(p225,name),"hBeforeIndex");
  same("225.index_positive_previous",haveType(p225,"hBeforeIndex"),"i-1+1=i");
  same("225.index_next_previous",haveType(p225,"hPreviousIndex"),"i+1-1=i");
  same("225.index_next_next",haveType(p225,"hAfterIndex"),"i+1+1=i+2");
  const pairs225=[];
  for(const[q,w]of Object.entries(width225)){
    for(const[ix,suffix]of[["(i-1)","p"],["(i+2)","a"],["(i+1)","n"],["i","c"]]){
      pairs225.push(["backCarry "+q+" "+w+" "+ix,q+"b"+suffix]);
      pairs225.push(["carry "+q+" "+ix,q+"l"+suffix]);
      pairs225.push(["output "+q+" "+ix,q+"o"+suffix]);
      pairs225.push([q+" "+ix,q+suffix]);
    }
  }
  pairs225.push(["s i","sc"]);
  const facts225={};
  function sourceFact(label,expected){
    const raw=haveType(p225,label),converted=scalar(raw,pairs225);
    same("225.scalar_fact."+label,converted,expected);facts225[label]=expected;
    sourceFacts.push({supplier:225,label,type:raw,scalar:expected});return expected;
  }
  const low225=q=>"10*"+q+"ln≤"+q+"c+"+q+"lc ∧ "+q+"c+"+q+"lc≤10*"+q+"ln+9";
  const back225=q=>"10*"+q+"bc≤"+q+"c+"+q+"bn ∧ "+q+"c+"+q+"bn≤10*"+q+"bc+9";
  const nextBack225=q=>"10*"+q+"bn≤"+q+"n+"+q+"ba ∧ "+q+"n+"+q+"ba≤10*"+q+"bn+9";
  const nextLow225=q=>"10*"+q+"la≤"+q+"n+"+q+"ln ∧ "+q+"n+"+q+"ln≤10*"+q+"la+9";
  for(const[label,term]of[
    ["hFCurrentLowBit","flc≤1"],["hFCurrentBackBit","fbc≤1"],["hFLowBounds",low225("f")],["hFBackBounds",back225("f")],
    ["hFOutputNextBound","fon≤9"],["hFColumnNext","fon+10*fla=fn+fln"],
    ["hALowBounds",low225("a")],["hABackBounds",back225("a")],["hAOutputNextBound","aon≤9"],["hAColumnNext","aon+10*ala=an+aln"],
    ["hECurrentLowBit","elc≤1"],["hECurrentBackBit","ebc≤1"],["hENextBackBit","ebn≤1"],
    ["hELowBounds",low225("e")],["hEBackBounds",back225("e")],["hEBackNextBounds",nextBack225("e")],["hEOutputNextBound","eon≤9"],["hEColumnNext","eon+10*ela=en+eln"],
    ["hDCurrentBackBit","dbc≤1"],["hDNextBackBit","dbn≤1"],["hDAfterBackBit","dba≤1"],
    ["hDLowBounds",low225("d")],["hDBackBounds",back225("d")],["hDBackNextBounds",nextBack225("d")],["hDLowNextBounds",nextLow225("d")],
    ["hDUCurrentBalance","uc+10*(dln+dbc)=2*dc+dlc+dbn"],["hDUNextBalance","un+10*(dla+dbn)=2*dn+dln+dba"],
    ["hUNextBackBit","ubn≤1"],["hUAfterBackBit","uba≤1"],["hULowBounds",low225("u")],["hUBackBounds",back225("u")],["hUBackNextBounds",nextBack225("u")],["hULowNextBounds",nextLow225("u")],
    ["hURCurrentBalance","rc+10*(uln+ubc)=2*uc+ulc+ubn"],["hURNextBalance","rn+10*(ula+ubn)=2*un+uln+uba"],
    ["hRCurrentBackBit","rbc≤1"],["hRAfterBackBit","rba≤1"],["hRLowBounds",low225("r")],["hRBackBounds",back225("r")],["hRBackNextBounds",nextBack225("r")],["hRQBalance","qc+10*(rln+rbc)=2*rc+rlc+rbn"],
    ["hQPreviousLowBit","qlp≤1"],["hQCurrentBackBit","qbc≤1"],["hQNextBackBit","qbn≤1"],
    ["hQLowPrevious","10*qlc≤qp+qlp ∧ qp+qlp≤10*qlc+9"],["hQBackPreviousBounds","10*qbp≤qp+qbc ∧ qp+qbc≤10*qbp+9"],
    ["hQBackBounds",back225("q")],["hQOutputBound","qoc≤9"],["hQColumn","qoc+10*qln=qc+qlc"]
  ])sourceFact(label,term);
  for(const[q,label,target]of[["f","hFAGrowth","an"],["a","hAEGrowth","en"],["e","hEDGrowth","dn"]]){
    facts225[label]=target+"+10*"+q+"bc="+q+"on+"+q+"c+"+q+"bn";
    sourceFacts.push({supplier:225,label,source_region:factRegion(p225,label),scalar:facts225[label],basis:"Exact reviewed growing identity; explicit mirrored-index change; retained current/next row equality"});
  }
  facts225.hQSGrowth="sc+10*qbp=qoc+qp+qbc";
  sourceFacts.push({supplier:225,label:"hQSGrowth",source_region:factRegion(p225,"hQSGrowth"),scalar:facts225.hQSGrowth,basis:"Same Q growing row at i; preceding index retains q(i-1)"});
  for(const[k,v]of Object.entries({hF:"fc=10",hA:"ac=9",hE:"ec=18",hD:"dc=12",hAL:"alc=0",hDL:"dlc=0",hUL:"ulc=1",hRL:"rlc=1",hABack:"abc=0",hPreviousQ:"qp=0",hNextF:"fn=9",hFBack:"fbn=1"}))facts225[k]=v;
  same("225.current_input_atoms",scalar(expected225.find(x=>x[0]==="hCurrent")[1],pairs225),"fc=10 ∧ ac=9 ∧ ec=18 ∧ dc=12");
  same("225.low_input_atoms",scalar(expected225.find(x=>x[0]==="hLow")[1],pairs225),"alc=0 ∧ dlc=0 ∧ ulc=1 ∧ rlc=1");
  applicationIn("225.guard.full38_call",p225b,"hForced",n225a,sigs[n225a],[...expected225.map(x=>x[0]),"hOne"]);
  applicationIn("225.guard.first_back_bit",p225b,"hBit","back_bit",s225Primitive("back_bit"),["f","N","(i+1)","hf"]);
  applicationIn("225.guard.next_back_bounds",p225b,"hBackBounds","back_bounds",s225Primitive("back_bounds"),["f","N","(i+1)","hf","hRoom.2"]);
  applicationIn("225.guard.conditional_further_bounds",p225b,"hFurther","back_bounds",s225Primitive("back_bounds"),["f","N","(i+2)","hf","hFurtherRoom"]);
  has("225.guard.contradiction_projection",p225b,"exact False.elim (hSNotThree hForced.1)");
  same("225.guard.projection_type",seq(sigs[n225a].result,11)[0],"s i=3");
  has("225.guard.conditional_room_only",p225b,"refine ⟨hBack,hAfter,?_⟩\n  intro hFurtherRoom");
  same("225.guard.after_bounds_i2",haveType(p225b,"hBackBounds"),"10*backCarry f N (i+1)≤f (i+1)+backCarry f N (i+2) ∧ f (i+1)+backCarry f N (i+2)≤10*backCarry f N (i+1)+9");
  has("225.guard.after_normalization",factRegion(p225b,"hBackBounds"),"simpa only [hAfterIndex]");
  has("225.complete_first_result",p225,"exact ⟨hS,hANext,hENext,hDNext,hUCurrent,hUNext,\n    hRCurrent,hRNextUpper,hQCurrent,hUBackNext,hRBackNext⟩");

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

  
  function abs(s){return norm(s);}
  function prove(id,positive,target,bits=[]){
    const es=[...positive,target].map(abs),vars=[...new Set(es.flatMap(s=>s.match(/[A-Za-z_][A-Za-z0-9_]*/g)||[]))].sort();
    let clauses=[[]];for(const h of positive)clauses=dnfJoin(clauses,asDNF(formula(abs(h),vars),true));clauses=dnfJoin(clauses,asDNF(formula(abs(target),vars),false));
    const actualBits=bits.map(abs);for(const b of actualBits)ck("math."+id+".binary_bound_"+b,positive.some(h=>abs(h)===b+"≤1"),{variable:b});
    let cases=[{}];for(const b of actualBits)cases=cases.flatMap(c=>[{...c,[b]:0},{...c,[b]:1}]);
    const naturals=vars.map((_,i)=>{const p=constantPoly(vars,0);p[i]=1n;return p;}),runs=[];
    for(const choice of cases)for(let ci=0;ci<clauses.length;ci++){
      const raw=[...naturals,...clauses[ci]].map(p=>{const r=p.slice();for(const[v,val]of Object.entries(choice)){const j=vars.indexOf(v);r[r.length-1]+=r[j]*BigInt(val);r[j]=0n;}return r;}),proof=proveInfeasible(raw,vars);
      ck("math."+id+"."+runs.length,proof.proved,{binary_case:choice,counterexample_clause:ci,contradiction:proof.contradiction,steps:proof.steps.length});
      runs.push({binary_case:choice,counterexample_clause:ci,initial:canonicalPolys(raw).map(p=>showPoly(p,vars)),...proof});
    }
    mathChecks.push({id,positive,target,complete_binary_partition:actualBits,variables:vars,runs});return target;
  }




  prove("room_current",["0<i","i+1<N"],"i<N");
  prove("room_next_wider",["i+1<N"],"i+1<N+1");
  prove("room_after_carry",["i+1<N"],"i+2≤N+1");
  prove("room_previous",["p+1=i","i+1<N"],"p<N+3");
  prove("room_previous_reconstruction",["0<i","p+1=i"],"0<i");
  const scalar224Hyp=Object.fromEntries(scalarExpected.slice(13));
  const math224=[];
  function m224(id,names,target,bits=[]){
    const pos=names.map(x=>typeof x==="string"&&Object.hasOwn(scalar224Hyp,x)?scalar224Hyp[x]:x);
    const t=prove("224."+id,pos,target,bits);math224.push({id,used:names,result:t});return t;
  }
  const kUpper=m224("K_upper",["hKBack"],"k≤9");
  const jUpper=m224("J_upper",["hJBack"],"j≤9");
  const lkBit=m224("K_low_binary",[kUpper,"hKLow"],"lk≤1");
  const kNine=m224("K_nine",["hLower",kUpper,jUpper,"hKLow","hKJ",lkBit],"k=9",["lk"]);
  const lkOne=m224("K_low_one",[kNine,"hKLow"],"lk=1");
  const bkZero=m224("K_back_zero",[kNine,"hKBack"],"bk=0");
  const jNine=m224("J_nine",[kNine,lkOne,bkZero,"hKJ"],"j=9");
  const ljOne=m224("J_low_one",[jNine,"hJLow"],"lj=1");
  const bjZero=m224("J_back_zero",[jNine,"hJBack"],"bj=0");
  const cNine=m224("C_nine",[jNine,ljOne,bjZero,"hJC"],"c=9");
  const lcZero=m224("C_low_zero",[cNine,"hCLow"],"lc=0");
  const bcOne=m224("C_back_one",[cNine,"hCBack","hBCBit"],"bc=1");
  const bNine=m224("B_nine",[cNine,lcZero,bcOne,"hCB"],"b=9");
  const lbZero=m224("B_low_zero",[bNine,"hBLow"],"lb=0");
  const bbOne=m224("B_back_one",[bNine,"hBBack","hBBBit"],"bb=1");
  const fNine=m224("F_nine",[bNine,lbZero,bbOne,"hBF"],"f=9");
  const all224=[kNine,jNine,cNine,bNine,fNine,lkOne,ljOne,lcZero,lbZero,bkZero,bjZero,bcOne,bbOne];
  same("224.independent_all_scalar_conclusions",all224.join(" ∧ "),scalar224.result);
  const extraction224=[];
  for(const[idx,q]of rows224.entries()){
    const Q=q.toUpperCase(),nxt=["j","c","b","f"][idx],lo=lows224[idx],ba=backs224[idx];
    const pairs=[
      ["backCarry "+q+" (N+1) (i+2)","bq"],["backCarry "+q+" (N+1) (i+1)","bcur"],
      ["carry "+q+" (i+2)","lq"],["carry "+q+" (i+1)","lcur"],
      [q+" (i+1)","v"],[nxt+" (i+1)","w"]
    ];
    const sourceLow=scalar(haveType(p224,"hLow_"+q),pairs),sourceBack=scalar(haveType(p224,"hBack_"+q),pairs);
    same("224."+q+".scalar_low_source",sourceLow,"10*lq≤v+lcur ∧ v+lcur≤10*lq+9");
    same("224."+q+".scalar_back_source",sourceBack,"10*bcur≤v+bq ∧ v+bq≤10*bcur+9");
    const lowTarget=scalar(haveType(p224,"h"+Q+"Low"),pairs);
    const backTarget=scalar(haveType(p224,"h"+Q+"Back"),pairs);
    const mapTarget=scalar(haveType(p224,"h"+Q+"Map"),pairs);
    prove("224."+q+".low_specialization",[sourceLow,"lcur="+lo],lowTarget);
    prove("224."+q+".back_specialization",[sourceBack,"bcur="+ba],backTarget);
    const ng="w+10*(lq+bcur)=2*v+lcur+bq";
    prove("224."+q+".map_specialization",[ng,"lcur="+lo,"bcur="+ba],mapTarget);
    extraction224.push({row:q,sourceLow,sourceBack,ng,lowTarget,backTarget,mapTarget,incoming_low:lo,incoming_back:ba});
  }
  prove("224.next_K_lower",["m=6+9*bm","bm≤1","kn+10*bm=o+m+bn"],"5≤kn",["bm"]);
  prove("224.current_M_both_phases",["m=6+9*bm","ln=bm","bm≤1"],"(m=6 ∧ bm=0 ∧ ln=0) ∨ (m=15 ∧ bm=1 ∧ ln=1)",["bm"]);
  prove("224.next_M_both_phases",["mn=3+9*bn","la=bn","bn≤1"],"(mn=3 ∧ bn=0 ∧ la=0) ∨ (mn=12 ∧ bn=1 ∧ la=1)",["bn"]);
  contracts.push({private_scalar:"four_nines_values",arity:30,complete_type:scalar224.type,independent_results:math224,application_specializations:extraction224});


  const deductions225=[];
  function m225(label,used,target,bits=[]){
    sourceFact(label,target);
    const positive=used.map(n=>{if(!Object.hasOwn(facts225,n))throw Error("Unknown prior scalar fact "+n);return facts225[n];});
    prove("225."+label,positive,target,bits);
    deductions225.push({label,used,positive,target});return target;
  }
  m225("hFLowNext",["hF","hFCurrentLowBit","hFLowBounds"],"fln=1");
  m225("hFBackCurrent",["hF","hFBack","hFBackBounds"],"fbc=1");
  facts225.reviewerFCarryAfterBit=prove("225.F_after_bit_from_column",[facts225.hNextF,facts225.hFLowNext,facts225.hFColumnNext],"fla≤1");
  m225("hFOutputNext",["hNextF","hFLowNext","hFOutputNextBound","hFColumnNext","reviewerFCarryAfterBit"],"fon=0",["fla"]);
  m225("hANext",["hFAGrowth","hFOutputNext","hF","hFBack","hFBackCurrent"],"an=1");
  m225("hALowNext",["hA","hAL","hALowBounds"],"aln=0");
  m225("hABackNext",["hA","hABack","hABackBounds"],"abn=0");
  m225("hAOutputNext",["hANext","hALowNext","hAOutputNextBound","hAColumnNext"],"aon=1");
  m225("hENext",["hAEGrowth","hAOutputNext","hA","hABack","hABackNext"],"en=10");
  m225("hELowNext",["hE","hECurrentLowBit","hELowBounds"],"eln=1");
  m225("hEBackCurrent",["hE","hENextBackBit","hEBackBounds"],"ebc=1");
  m225("hEBackNext",["hENext","hENextBackBit","hEBackNextBounds"],"ebn=1");
  facts225.reviewerECarryAfterBit=prove("225.E_after_bit_from_column",[facts225.hENext,facts225.hELowNext,facts225.hEColumnNext],"ela≤1");
  m225("hEOutputNext",["hENext","hELowNext","hEOutputNextBound","hEColumnNext","reviewerECarryAfterBit"],"eon=1",["ela"]);
  m225("hDNext",["hEDGrowth","hEOutputNext","hE","hEBackCurrent","hEBackNext"],"dn=10");
  m225("hDLowNext",["hD","hDL","hDLowBounds"],"dln=1");
  m225("hDBackCurrent",["hD","hDNextBackBit","hDBackBounds"],"dbc=1");
  m225("hDBackNext",["hDNext","hDNextBackBit","hDBackNextBounds"],"dbn=1");
  m225("hDLowAfter",["hDNext","hDLowNext","hDLowNextBounds"],"dla=1");
  m225("hUCurrent",["hDUCurrentBalance","hD","hDL","hDLowNext","hDBackCurrent","hDBackNext"],"uc=5");
  m225("hUNext",["hDUNextBalance","hDNext","hDLowNext","hDLowAfter","hDBackNext"],"un=1+dba");
  m225("hUNextUpper",["hUNext","hDAfterBackBit"],"un≤2");
  m225("hULowNext",["hUCurrent","hUL","hULowBounds"],"uln=0");
  m225("hUBackCurrent",["hUCurrent","hUNextBackBit","hUBackBounds"],"ubc=0");
  m225("hUBackNext",["hUNextUpper","hUAfterBackBit","hUBackNextBounds"],"ubn=0");
  m225("hULowAfter",["hUNextUpper","hULowNext","hULowNextBounds"],"ula=0");
  m225("hRCurrent",["hURCurrentBalance","hUCurrent","hUL","hULowNext","hUBackCurrent","hUBackNext"],"rc=11");
  m225("hRNextUpper",["hURNextBalance","hUNextUpper","hUAfterBackBit","hULowNext","hULowAfter","hUBackNext"],"rn≤5");
  m225("hRLowNext",["hRCurrent","hRL","hRLowBounds"],"rln=1");
  m225("hRBackCurrent",["hRCurrent","hRCurrentBackBit","hRBackBounds"],"rbc=1");
  m225("hRBackNext",["hRNextUpper","hRAfterBackBit","hRBackNextBounds"],"rbn=0");
  m225("hQCurrent",["hRQBalance","hRCurrent","hRL","hRLowNext","hRBackCurrent","hRBackNext"],"qc=3");
  m225("hQLow",["hPreviousQ","hQPreviousLowBit","hQLowPrevious"],"qlc=0");
  m225("hQBackPrevious",["hPreviousQ","hQCurrentBackBit","hQBackPreviousBounds"],"qbp=0");
  m225("hQBack",["hQCurrent","hQNextBackBit","hQBackBounds"],"qbc=0");
  facts225.reviewerQLowNextZero=prove("225.Q_next_low_zero_from_column",[facts225.hQCurrent,facts225.hQLow,facts225.hQColumn],"qln=0");
  m225("hQOutput",["hQCurrent","hQLow","hQOutputBound","hQColumn","reviewerQLowNextZero"],"qoc=3");
  m225("hS",["hQSGrowth","hQOutput","hPreviousQ","hQBackPrevious","hQBack"],"sc=3");
  const return225Labels=["hS","hANext","hENext","hDNext","hUCurrent","hUNext","hRCurrent","hRNextUpper","hQCurrent","hUBackNext","hRBackNext"];
  same("225.all_return_fields_verified",return225Labels.map(x=>facts225[x]).join(" ∧ "),scalar(sigs[n225a].result,pairs225));
  prove("225.guard.binary_exhaustion",["fbn≤1"],"fbn=0 ∨ fbn=1");
  prove("225.guard.nonzero_is_one",["fbn≤1","0<fbn"],"fbn=1");
  prove("225.guard.after_back_zero",["fn=9","fbn=0","fn+fba≤10*fbn+9"],"fba=0");
  prove("225.guard.later_coefficient_conditional",["fba=0","fnn+fbb≤10*fba+9"],"fnn≤9");
  contracts.push({endpoint:n225a,independent_scalar_chain:deductions225,complete_output_labels:return225Labels});


  findings.push(
    {id:"scope",text:"Three public endpoints, arities31/38/38, total107 explicit arguments; independent source/API/math review only."},
    {id:"exact_sources",text:"Selected b157ed13 and e9604b6b plus both literal audits are unchanged. Every complete input pin is checked."},
    {id:"Foundation",text:"Both modules import only the exact accepted Foundation module path. This review binds source8a865, not a new runtime or compiled object."},
    {id:"helper_reuse",text:"Seven common helper bodies are literal to the independently1598-reviewed source. Their old mathematical suites are not replayed."},
    {id:"matched_offset_reuse",text:"The matched-offset14 body and its three helpers are literal to source915632 under independent119/15. Only the two new224 applications are reviewed."},
    {id:"224_domain",text:"Supplier224 requires positive i and i+1<N, the actual growing M map at both columns, four nongrowing maps at the following column, and the exact incoming carry lists."},
    {id:"224_current_phase",text:"The base9/offset6 matched call retains both M_i6 with carry0 and M_i15 with carry1."},
    {id:"224_lower",text:"The same growing equation at i+1 forces K_next≥5; its reflected M carry remains an actual bounded variable."},
    {id:"224_scalar",text:"The new four_nines_values contract independently forces all K/J/C/B/F following coefficients9 and all thirteen stated scalar fields."},
    {id:"224_following_phase",text:"The base6/offset3 matched call retains both M_next3 and M_next12 with their exact actual carry correlations."},
    {id:"224_free_port",text:"No later reflected M(i+2) value is assigned by the public result."},
    {id:"224_return",text:"The complete coefficient, phase, low-carry1100, and reflected-carry0011 records are returned together."},
    {id:"225_domain",text:"Supplier225 uses the stated SAME F/A/E/D/U/R/Q maps, incoming current coefficients10/9/18/12, Q_previous0, and F_next9. No actual196 or palindrome premise is invented."},
    {id:"225_growth",text:"With reflected F_next1, the three growing maps force A_next1, E_next10, D_next10 using actual current and after carry constraints."},
    {id:"225_ng",text:"The current and following D/U constraints force U_current5,U_next1+actualDafterback,R_current11,R_next≤5 and the two reflected next zeros."},
    {id:"225_Q",text:"Q_previous0 gives its current low carry0 and previous reflected carry0; Q_current3 then produces S_current3 through the SAME growing map."},
    {id:"225_guard",text:"The second full38 endpoint replaces the last back-one premise by the explicit S_current≠3 guard and eliminates the nonzero reflected F bit using the first full38 endpoint."},
    {id:"225_room",text:"The first two reflected F carries are zero unconditionally under the endpoint domain. The later coefficient bound remains explicitly conditional on i+2<N."},
    {id:"indices",text:"Every used following low/back/column equation has explicit i+2 atoms, and the i−1 reconstruction uses positive i. Room is checked for each actual width."},
    {id:"audits",text:"All three imported examples preserve the full domain and result and apply every explicit argument. Public namespace visibility and axiom-print targets are checked."},
    {id:"independent_math",text:"New implications are verified by separate exact integer linear elimination over Nat with complete finite bit partitions where used. No author builder, DATA producer, census, or historical mathematical suite is executed."},
    {id:"qualification",text:"PASS_SOURCE_ONLY_UNCOMPILED is not a Lean elaboration, tactic-performance, object, native, or actual24 admission. Supplier226 and all actual24 attachment deltas are outside this receipt."}
  );
  return {
    schema:"p196-independent-suppliers224225-review-v1",
    status:"PASS_SOURCE_ONLY_UNCOMPILED",
    reviewer:"verification_route",
    scope:I.scope,
    passed:checks.length,
    findings,
    metrics:{checks:checks.length,findings:findings.length,public_endpoints:3,explicit_arguments:107,exact_applications:apps.length,new_scalar_implications:mathChecks.length,negated_clauses:mathChecks.reduce((n,p)=>n+p.runs.length,0)},
    sources:spec.map(([id,module])=>({supplier:id,module,source:U.pin(F["s"+id]),audit:U.pin(F["a"+id]),author_reproduction:U.pin(F["r"+id])})),
    complete_public_contracts:contracts,
    exact_applications:apps,
    source_scalar_facts:sourceFacts,
    new_scalar_certificates:mathChecks,
    checks,
    reused_reviews:I.reuse,
    exclusions:I.exclusions,
    reviewer_history_input:I.reviewer_history,
    native_executions:0,
    source_changes:0
  };
}
