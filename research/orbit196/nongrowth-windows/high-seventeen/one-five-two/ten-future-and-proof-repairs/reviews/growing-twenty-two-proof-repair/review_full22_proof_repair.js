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
function reviewFull22ProofRepair(I){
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


  const apps=[],mathChecks=[],projections=[],simpaChecks=[];
  for(const[k,v]of Object.entries(I.files)){const p=U.pin(v.raw);for(const t of["bytes","sha256","git_blob"])eq("identity."+k+"."+t,p[t],v.pin[t]);F[k]=v.raw;}
  const s=F.source,o=F.oldSource,a=F.audit,name="three_growing_two_small_nine_ten",module="P196.Direct196Nongrowth.HighSeventeenOneTwoNineTen";
  const sig=H.signature(s,name),oldSig=H.signature(o,name),b=body(s,name);
  eq("source.selected",U.pin(s).git_blob,"d88704bc6e8e3fc32bbf2d79866d7bd7d03d3c2d");
  eq("source.original",U.pin(o).git_blob,"999bce42ea2efb38d15d9365130da67dbcf70d68");
  eq("source.foundation",U.pin(F.foundation).git_blob,"8a865176625283648a8a20dd2411ed77670eb0a2");
  eq("source.exact_import",imports(s),["P196.Foundations.LychrelDigitSums"]);
  eq("source.public_inventory",publics(s),[name]);eq("public.full_header_literal",sig.header,oldSig.header);
  eq("public.full_return_literal",sig.result,oldSig.result);
  const publicBinders=H.binders(sig.header,name);eq("public.arity",publicBinders.length,22);
  const oldNames=["back_bit","growing_balance","column_constraints","narrow_e_back","narrow_a_match","narrow_two_seven_rows"],newNames=["narrow_index_room","narrow_e_normalized","narrow_seven_lower","narrow_e_values"];
  eq("private.complete_inventory",privates(s),oldNames.concat(newNames));
  for(const n of oldNames)eq("private.old_literal."+n,H.block(s,n),H.block(o,n));
  const insertStart=s.indexOf("private theorem narrow_index_room"),publicStart=s.indexOf("theorem "+name+"\n");
  const added=s.slice(insertStart,publicStart);
  eq("delta.added_inventory",privates(added),newNames);
  const inverse=(s.slice(0,insertStart)+s.slice(publicStart)).replace(H.block(s,name),H.block(o,name));
  eq("delta.complete_inverse",inverse,o);
  eq("audit.whole_literal",a,F.oldAudit);
  eq("audit.selected",U.pin(a).git_blob,"e201647f6e241b722845dcd15f037f7a6628c91b");
  eq("source.opens",s.match(/^open .+$/gm),o.match(/^open .+$/gm));
  eq("source.options",s.match(/^set_option .+$/gm),o.match(/^set_option .+$/gm));
  ck("source.no_escape",!/\b(sorry|admit|native_decide|unsafe|implemented_by|by_contra)\b|^axiom\s/m.test(s));
  ck("public.no_omega",!/\bomega\b/.test(b));
  ck("public.original_had_omega",/\bomega\b/.test(body(o,name)));
  const ex=auditExamples(a);eq("audit.count",ex.length,1);
  const ax=H.signature(ex[0],"",true);same("audit.all22_binders",ax.binders,sig.binders);same("audit.full_result",ax.result,sig.result);
  same("audit.all22_applied",ex[0].slice(ax.header.length),":= by exact "+module+"."+name+" "+publicBinders.map(x=>x.name).join(" "));
  eq("audit.import",imports(a),[module]);has("audit.axioms",a,"#print axioms "+module+"."+name);
  const meta=JSON.parse(F.metadata);eq("metadata.arity",meta.endpoints[0].arity,22);eq("metadata.arguments",meta.endpoints[0].arguments,publicBinders.map(x=>x.name));eq("metadata.header",meta.endpoints[0].header,sig.header);eq("metadata.result",meta.endpoints[0].return_type,sig.result);eq("metadata.source",meta.source,U.pin(s));eq("metadata.audit",meta.audit,U.pin(a));
  const peer=JSON.parse(F.priorPeer);eq("reuse.exact_peer",U.pin(F.priorPeer).git_blob,I.reuse.reproduction);eq("reuse.count",peer.review.checks,738);eq("reuse.findings",peer.review.findings,18);eq("reuse.old_source",peer.selected.source.git_blob,U.pin(o).git_blob);
  const specs={
    narrow_index_room:{v:["i","N"],p:[["_hi","i<N"]],r:"i<N+1 ∧ i<N+2",proof:":= by omega"},
    narrow_e_normalized:{v:["d","e","n","b"],p:[["_hMap","d+10*(n+1)=e+16+1+b"]],r:"d+10*(n+1)=e+17+b",proof:":= by omega"},
    narrow_seven_lower:{v:["a","e","n","b"],p:[["_hLow","10*n≤a"],["_hMap","e+10*n=a+7+b"]],r:"7≤e",proof:":= by omega"},
    narrow_e_values:{v:["d","e"],p:[["_hD","d=7 ∨ d=8"],["_hE","e=d+2"]],r:"e=9 ∨ e=10",proof:":= by rcases _hD with hSeven | hEight <;> omega"}
  };
  for(const[n,c]of Object.entries(specs)){
    const t=H.block(s,n).replace(/^private /,"");
    typecheck("new_contract."+n,t,n,c.v.map(x=>[x,"Nat"]).concat(c.p),c.r);
    same("new_proof."+n,body(t,n),c.proof);
    ck("new_contract."+n+".proof_labels",c.p.length>0&&c.p.every(x=>x[0].startsWith("_")));
  }
  const ctx=Object.fromEntries(publicBinders.map(x=>[x.name,x.type]));
  function pnorm(t){return norm(t).replace(/\((N\+[12])\)/g,"$1");}
  function psame(id,x,y){eq(id,pnorm(x),pnorm(y));}
  function resolve(arg){const z=/^([A-Za-z_][A-Za-z0-9_]*)(\.[12])*$/.exec(arg);if(!z||!ctx[z[1]])throw Error("No proof fact "+arg);const path=arg.slice(z[1].length).split(".").filter(Boolean).map(Number);const t=path.length?X.project(ctx[z[1]],path):ctx[z[1]];if(path.length)projections.push({argument:arg,type:t});return t;}
  function call(label,n,expected){
    const start=b.indexOf("have "+label+" :=");if(start<0)throw Error("No call binding "+label);
    const decl=psig(s,n),args=application("call."+label,b.slice(start),n,decl,expected);apps.push(args);
    const bs=H.binders(decl.header,n),subst={};
    for(let i=0;i<bs.length;i++){
      const x=bs[i],arg=expected[i],want=X.subst(x.type,subst);
      if(x.type!=="Nat"&&x.type!=="Nat → Nat")psame("call_type."+label+"."+x.name,resolve(arg),want);
      subst[x.name]=X.strip(arg);
    }
    ctx[label]=X.subst(decl.result,subst);return ctx[label];
  }
  function typed(label){const at=b.indexOf("have "+label+" :");if(at<0)throw Error("Missing typed "+label);const p=b.indexOf(":",at),end=b.indexOf(":=",p);return b.slice(p+1,end).trim();}
  function addTyped(label,t){same("typed."+label,typed(label),t);ctx[label]=typed(label);}
  call("hRoom","narrow_index_room",["i","N","hi"]);
  for(const[label,q,L,hq,hi]of[["hFCol","f","N","hf","hi"],["hACol","a","(N+1)","ha","hRoom.1"],["hECol","e","(N+2)","he","hRoom.2"]]){
    call(label,"column_constraints",[q,L,"i",hq,hi]);
  }
  for(const[label,q,L,hq,hi,hg,map,out]of[["hFMap","f","N","hf","hi","hFG","hFA","a"],["hAMap","a","(N+1)","ha","hRoom.1","hAG","hAE","e"],["hEMap","e","(N+2)","he","hRoom.2","hEG","hED","d"]]){
    call(label,"growing_balance",[q,L,"i",hq,"hi0",hi,hg]);has("map_rewrite."+label,b,"rw ["+map+"] at "+label);
    const old="nextColumns "+q+" "+X.strip(L)+" i";
    const withParen="nextColumns "+q+" "+L+" i";
    const raw=ctx[label];ck("map_head."+label,raw.includes(old)||raw.includes(withParen));
    ctx[label]=raw.replace(withParen,out+" i").replace(old,out+" i");
  }
  addTyped("hFNormalized","a i+10*carry f (i+1)=f i+2+backCarry f N i");
  addTyped("hANormalized","e i+10*carry a (i+1)=a i+7+backCarry a (N+1) i");
  for(const label of["hFNormalized","hANormalized"]){
    const next=label==="hFNormalized"?"hANormalized":"hERaw";
    const oldNext=label==="hFNormalized"?"hANormalized":"hENormalized";
    eq("simpa.old_literal."+label,span(b,"  have "+label,"  have "+next),span(body(o,name),"  have "+label,"  have "+oldNext));
  }
  addTyped("hERaw","d i+10*(carry e (i+1)+1)=e i+16+1+backCarry e (N+2) i");
  has("simpa.E_exact_list",b,"simpa only [hPrev.2.2,hLow.2.2,hBackPrev.2.2] using hEMap");
  let raw=ctx.hEMap;for(const[arg,value]of[["hPrev.2.2","16"],["hLow.2.2","1"],["hBackPrev.2.2","1"]]){
    const [lhs,rhs]=X.split(resolve(arg),"=");same("simpa.E_value."+arg,rhs,value);
    const needle=pnorm(lhs);raw=pnorm(raw).split(needle).join(value);
  }
  psame("simpa.E_normalized_result",raw,ctx.hERaw);simpaChecks.push({label:"hERaw",source:ctx.hEMap,target:ctx.hERaw,rewrites:["hPrev.2.2","hLow.2.2","hBackPrev.2.2"]});
  call("hENormalized","narrow_e_normalized",["(d i)","(e i)","(carry e (i+1))","(backCarry e (N+2) i)","hERaw"]);
  function lowSimpa(label,q,col,dir){
    const p=dir==="lo"?[2,2,2,2,2,1]:[2,2,2,2,2,2,1],fact=X.project(ctx[col],p),lowFact=q==="a"?"hLow.2.1":"hLow.1";
    const expect=dir==="lo"?"10*carry "+q+" (i+1)≤"+q+" i":q+" i≤10*carry "+q+" (i+1)+9";
    addTyped(label,expect);same("simpa."+label+".incoming",resolve(lowFact),"carry "+q+" i=0");
    const result=norm(fact).split(norm("carry "+q+" i")).join("0").replace(/\+0(?=[=≤<)]|$)/g,"");
    psame("simpa."+label+".result",result,expect);
    has("simpa."+label+".code",b,"simpa only ["+lowFact+",Nat.add_zero] using "+col+"."+p.join("."));
    simpaChecks.push({label,source:fact,target:expect,rewrites:[lowFact,"Nat.add_zero"]});
  }
  lowSimpa("hALowLo","a","hACol","lo");lowSimpa("hALowHi","a","hACol","hi");
  call("hELower","narrow_seven_lower",["(a i)","(e i)","(carry a (i+1))","(backCarry a (N+1) i)","hALowLo","hANormalized"]);
  call("hER","narrow_e_back",["(d i)","(e i)","(carry e (i+1))","(backCarry e (N+2) i)","(backCarry e (N+2) (i+1))","hD","hELower","hECol.2.2.1","hECol.2.2.2.1","hECol.2.2.2.2.2.2.2.2","hENormalized"]);
  call("hEValues","narrow_e_values",["(d i)","(e i)","hD","hER.1"]);
  call("hAMatched","narrow_a_match",["(a i)","(e i)","(carry a (i+1))","(backCarry a (N+1) i)","(backCarry a (N+1) (i+1))","hEValues","hACol.2.2.1","hACol.2.2.2.1","hACol.2.2.2.2.1","hALowLo","hALowHi","hACol.2.2.2.2.2.2.2.1","hACol.2.2.2.2.2.2.2.2","hANormalized"]);
  lowSimpa("hFLowLo","f","hFCol","lo");lowSimpa("hFLowHi","f","hFCol","hi");
  call("hRows","narrow_two_seven_rows",["(f i)","(a i)","(e i)","(carry f (i+1))","(backCarry f N i)","(backCarry f N (i+1))","(carry a (i+1))","(backCarry a (N+1) i)","hF.1","hF.2","hFCol.2.2.1","hFCol.2.2.2.1","hFCol.2.2.2.2.1","hACol.2.2.1","hFLowLo","hFLowHi","hFCol.2.2.2.2.2.2.2.1","hFCol.2.2.2.2.2.2.2.2","hFNormalized","hAMatched","hANormalized","hEValues"]);
  const actualReturn=seq(sig.result,4),parts=["hER.1","hER.2.1","hER.2.2","hRows"];
  parts.forEach((p,i)=>psame("return.field."+i,resolve(p),actualReturn[i]));
  same("return.exact_assembly",b.slice(b.lastIndexOf("  exact ")).trim(),"exact ⟨hER.1,hER.2.1,hER.2.2,hRows⟩");
  eq("proof.complete_have_inventory",[...b.matchAll(/^\s*have\s+(\w+)/gm)].map(x=>x[1]),["hRoom","hFCol","hACol","hECol","hFMap","hAMap","hEMap","hFNormalized","hANormalized","hERaw","hENormalized","hALowLo","hALowHi","hELower","hER","hEValues","hAMatched","hFLowLo","hFLowHi","hRows"]);
  for(const atom of["backCarry f N (i+1)","backCarry a (N+1) (i+1)","backCarry e (N+2) (i+1)"])ck("return.free_tail."+atom,!sig.result.includes(atom));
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


  for(const[n,c]of Object.entries(specs))prove("new_private."+n,c.p.map(x=>x[1]),c.r);
  findings.push(
    {id:"scope",statement:"Focused proof-only repair review of four new private scalar lemmas and the complete replacement public proof; prior738+18 is reused without replay."},
    {id:"inverse",statement:"Deleting exactly the four inserted private declarations and restoring the old public proof gives the complete original source byte-for-byte."},
    {id:"old_private",statement:"All six original private helper declarations, including the three already reviewed scalar contracts and proofs, remain literal."},
    {id:"public",statement:"The full22 public header, all three correlated rows, imports, options and lexical opens remain byte-identical."},
    {id:"audit",statement:"The entire imported audit remains byte-identical and its qualified example explicitly applies all22 arguments."},
    {id:"room",statement:"narrow_index_room proves i<N+1 and i<N+2 from the original i<N; cached projections replace all four public room omega calls."},
    {id:"normalization",statement:"The E growing equation is rewritten using the original previous coefficient16, incoming low1 and previous reflected1. narrow_e_normalized changes only the scalar sum16+1 to17."},
    {id:"low_bounds",statement:"Four explicit simpa facts reduce the actual F/A low inequalities using their original incoming zero carries; every conjunction projection and resulting type is checked."},
    {id:"seven_lower",statement:"The new scalar lower lemma uses only 10*n≤a and e+10*n=a+7+b over Nat; this suffices for e≥7 without new carry bounds."},
    {id:"E_values",statement:"The new scalar value lemma derives E9or10 from D7or8 and E=D+2. No branch or future reflected carry is removed."},
    {id:"applications",statement:"Every helper application in the replacement public proof is checked at full arity, including every proof-argument type after substitution and every final conjunction field."},
    {id:"public_arithmetic",statement:"The public body contains no omega. Remaining omega calls are restricted to literal old helpers or the four newly checked small Nat lemmas."},
    {id:"mathematics",statement:"Four new universal Nat affine implications are independently certified; no author scalar program, old source suite, DATA graph or finite-word census is executed."},
    {id:"history",statement:"The original strict compile timeout179.800894619s with empty logs is retained solely as Root-reported context. Its stalled declaration is UNKNOWN; this review performs no native custody acquisition."},
    {id:"runtime_limit",statement:"Source reorganization does not establish compilation performance or kernel acceptance. The repaired source remains SOURCE_ONLY_UNCOMPILED."},
    {id:"actual_limit",statement:"All actual196 consumer width/history obligations and transitive native admissions remain separate; no actual-orbit claim is introduced."}
  );
  return {schema:"p196-independent-full22-proof-repair-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",check_count:checks.length,finding_count:findings.length,counts:{public_endpoints:1,explicit_arguments:22,new_private_contracts:4,old_private_declarations_reused:6,complete_calls:apps.length,projection_uses:projections.length,simpa_new_steps:simpaChecks.length,universal_implications:mathChecks.length,counterexample_clauses:mathChecks.reduce((n,c)=>n+c.runs.length,0)},selected:{source:U.pin(s),audit:U.pin(a)},checks,applications:apps,projections,simpa_checks:simpaChecks,mathematical_certificates:mathChecks,findings,reuse:I.reuse,native_history:I.native_history,limits:I.limits,execution:I.execution};
}
