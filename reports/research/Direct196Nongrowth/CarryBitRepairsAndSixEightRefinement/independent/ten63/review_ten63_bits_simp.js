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

function reviewTen63BitsAndSimp(I){
  const checks=[],findings=[],F={};
  function ck(id,ok,evidence){if(!ok)throw Error("CHECK FAILED "+id+(evidence===undefined?"":" "+JSON.stringify(evidence)));checks.push({id,status:"PASS",...(evidence===undefined?{}:{evidence})});}
  function eq(id,a,b){ck(id,JSON.stringify(a)===JSON.stringify(b),typeof a==="string"&&a.length>500?{actual:U.pin(a),expected:U.pin(b)}:{actual:a,expected:b});}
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
    return{call:name,arguments:bs.map((b,i)=>({position:i+1,name:b.name,type:b.type,argument:got[i]})),return_type:signature.result};
  }

  function seq(s,n){const out=[];for(let i=0;i<n-1;i++){const p=X.split(s,"∧");out.push(X.strip(p[0]));s=p[1];}out.push(X.strip(s));return out;}
  function peelLets(s){const lets=[];s=s.trim();while(s.startsWith("let ")){const end=s.indexOf("\n");if(end<0)throw Error("Unterminated let");lets.push(s.slice(0,end).trim());s=s.slice(end+1).trim();}return{lets,rest:s};}
  function implications(s,n){const guards=[];for(let i=0;i<n;i++){const z=X.split(s,"→");guards.push(X.strip(z[0]));s=z[1];}return{guards,result:X.strip(s)};}
  function psig(s,n){return H.signature(H.block(s,n).replace(/^private /,""),n);}
  function span(s,a,b){const x=s.indexOf(a),y=s.indexOf(b,x);if(x<0||y<x)throw Error("Missing span");return s.slice(x,y);}
  function specialized(s,i){s=X.subst(s,{i:String(i)});for(let j=0;j<3;j++)s=s.replace(/\((\d+)\s*([+-])\s*(\d+)\)/g,(_,a,op,b)=>String(op==="+"?Number(a)+Number(b):Math.max(Number(a)-Number(b),0)));return s;}




  const mathChecks=[],apps=[];
  for(const[k,v]of Object.entries(I.files)){eq("input."+k+".pin",U.pin(v.raw),v.pin);F[k]=v.raw;}
  const s=F.source,old=F.parentSource,a=F.audit,delta=JSON.parse(F.delta),bd=JSON.parse(F.buildInput),md=JSON.parse(F.metadata),prior=JSON.parse(F.parentReproduction);
  eq("selection.source",U.pin(s).git_blob,"d532d46ffa564c2ae65c7b400bf1a657103a1f82");
  eq("selection.old",U.pin(old).git_blob,"ce9099c7c35cc21685e840702ab8cbd9ccf192a4");
  eq("selection.audit",U.pin(a).git_blob,"66d3a02e650a1fd9984a89c8bd2e17bec13d05ac");
  for(const k of["bytes","sha256","git_blob"]){eq("delta.before."+k,delta.before[k],U.pin(old)[k]);eq("delta.after."+k,delta.after[k],U.pin(s)[k]);eq("delta.audit."+k,delta.audit_unchanged[k],U.pin(a)[k]);}
  eq("delta.span_count",delta.spans.length,3);
  let fw=old,inv=s;
  for(const[p,i]of delta.spans.map((x,i)=>[x,i])){eq("span."+i+".old_unique",fw.split(p.old).length-1,1);eq("span."+i+".new_unique",inv.split(p.new).length-1,1);fw=fw.replace(p.old,p.new);inv=inv.replace(p.new,p.old);}
  eq("source.forward",fw,s);eq("source.inverse",inv,old);eq("source.net_bytes",U.pin(s).bytes-U.pin(old).bytes,144);
  eq("builder.old_raw",bd.source.raw,old);eq("builder.audit_raw",bd.audit.raw,a);
  eq("builder.native_failure_id",U.pin(bd.native_failure.raw).git_blob,I.native_history.git_blob);
  eq("budget.no_reset",I.resource_scope.reset,false);eq("budget.unchanged",I.resource_scope,delta.budget);
  eq("reuse.selected_source",prior.selected.source,U.pin(old));eq("reuse.selected_audit",prior.selected.audit,U.pin(a));eq("reuse.count",prior.expected.checks,1167);eq("reuse.findings",prior.expected.findings,18);
  const pub=["three_growing_ten_small_profiles","reflected_fifteen_small_guard_impossible","two_nongrowing_zero_zero_one_bound"],arity=[21,27,15],helper="narrow_three_ten_profiles";
  eq("source.imports",imports(s),["P196.Foundations.LychrelDigitSums"]);eq("source.publics",publics(s),pub);eq("source.private_names",privates(s),privates(old));
  ck("source.no_escape",!/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(s));ck("source.no_linter_suppression",!/set_option\s+(?:linter|warningAsError)/.test(s));
  for(const n of privates(s))if(n!==helper)eq("private.unchanged."+n,H.block(s,n),H.block(old,n));
  const hs=psig(s,helper),ho=psig(old,helper),hb=H.block(s,helper),ob=H.block(old,helper),hbs=H.binders(hs.header,helper);
  eq("private.header",hs.header,ho.header);eq("private.result",hs.result,ho.result);eq("private.arity",hbs.length,20);
  eq("private.prefix",hb.slice(0,hb.indexOf("  have hEBit")),ob.slice(0,ob.indexOf("  have hEValues")));
  eq("private.exact_delta",ob.replace(delta.spans[0].old,delta.spans[0].new),hb);
  const FC=hbs.find(x=>x.name==="_hFC").type,EC=hbs.find(x=>x.name==="_hEC").type;
  same("new.en_bound_projection",X.project(EC,[1]),"en≤1");same("new.fn_bound_projection",X.project(FC,[1]),"fn≤1");
  has("new.en_fact",hb,"have hEBit : en=0 ∨ en=1 := by\n    have hEnBound := _hEC.1\n    omega");
  has("new.fn_fact",hb,"have hFBit : fn=0 ∨ fn=1 := by\n    have hFnBound := _hFC.1\n    omega");
  has("new.E_two_branches",hb,"have hEValues : e=3 ∨ e=10 ∨ e=11 ∨ e=12 := by\n    rcases hEBit with hEnZero | hEnOne <;> omega");
  has("new.final_eight_branches",hb,"rcases hEValues with hThree | hTen | hEleven | hTwelve <;>\n    rcases hFBit with hFnZero | hFnOne <;> omega");
  const priorDerived=["a≤9","an=0","3≤e ∧ e≤13","d≤9"],guard="2≤d ∧ d≤4";
  has("private.guard_stays_conditional",hb,"refine ⟨hAUpper,hEBounds.2,hDUpper,hANextZero,?_⟩\n  intro hD");
  const tail=X.split(X.project(hs.result,[2,2,2,2]),"→");same("private.guard",tail[0],guard);
  const consequences=X.project(tail[1],[2,2]),rowParts=[];let remain=consequences;
  for(let i=0;i<3;i++){const q=X.split(remain,"∨");rowParts.push(q[0]);remain=q[1];}rowParts.push(remain);
  const expectedRows=[
   "f=6 ∧ a=7 ∧ e=10 ∧ d=2 ∧ fn=0 ∧ en=1 ∧ eb=1",
   "f=7 ∧ a=8 ∧ e=11 ∧ d=3 ∧ fn=0 ∧ en=1 ∧ eb=1",
   "f=8 ∧ a=9 ∧ e=12 ∧ d=4 ∧ fn=0 ∧ en=1 ∧ eb=1",
   "f=9 ∧ a=0 ∧ e=3 ∧ d=4 ∧ fn=1 ∧ en=0 ∧ eb=0"
  ];
  rowParts.forEach((r,i)=>same("private.correlated_row."+i,r,expectedRows[i]));
  const pubTypes=[],exs=auditExamples(a);eq("audit.examples",exs.length,3);
  pub.forEach((n,i)=>{const sg=H.signature(s,n),os=H.signature(old,n),bs=H.binders(sg.header,n),ex=exs[i],es=H.signature(ex,"",true);
   eq("public.header."+n,sg.header,os.header);eq("public.arity."+n,bs.length,arity[i]);
   eq("metadata.name."+i,md.endpoints[i].name,n);eq("metadata.arity."+i,md.endpoints[i].arity,arity[i]);eq("metadata.arguments."+i,md.endpoints[i].arguments,bs.map(x=>x.name));
   same("audit.domain."+n,es.binders,sg.binders);same("audit.result."+n,es.result,sg.result);
   apps.push(application("audit.full_call."+n,ex,"P196.Direct196Nongrowth.OneFiveTwoTenFuture."+n,sg,bs.map(x=>x.name)));
   if(i!==1)eq("public.body_literal."+n,H.block(s,n),H.block(old,n));
   pubTypes.push({name:n,arity:arity[i],header:sg.header,result:sg.result});
  });
  let residueInverse=H.block(s,pub[1]);for(const p of delta.spans.slice(1))residueInverse=residueInverse.replace(p.new,p.old);
  eq("public.residue_inverse",residueInverse,H.block(old,pub[1]));
  const residueHeader=H.binders(H.signature(s,pub[1]).header,pub[1]).find(x=>x.name==="hResidue").type;
  same("residue.two_actual_guards",residueHeader,"s i%5≠2 ∧ s i%5≠3");
  for(const[v,res,h]of[[7,2,"hSeven"],[8,3,"hEight"]]){
   eq("residue.closed_value."+v,v%5,res);
   has("residue.simp_leaf."+v,H.block(s,pub[1]),"exact hResidue."+(v===7?1:2)+" (by simp ["+h+"])");
  }
  const prefixFacts=hbs.slice(13).map(x=>x.type),cases=[];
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


  prove("new_en_binary",[X.project(EC,[1])],"en=0 ∨ en=1");
  prove("new_fn_binary",[X.project(FC,[1])],"fn=0 ∨ fn=1");
  const mapEM=hbs.find(x=>x.name==="_hEM").type;
  prove("new_en_zero_E_class",[EC,mapEM,guard,"3≤e ∧ e≤13","en=0"],"e=3");
  prove("new_en_one_E_class",[EC,mapEM,guard,"3≤e ∧ e≤13","en=1"],"e=10 ∨ e=11 ∨ e=12");
  const AC=hbs.find(x=>x.name==="_hAC").type,mapAM=hbs.find(x=>x.name==="_hAM").type,mapFM=hbs.find(x=>x.name==="_hFM").type,portStages=[];
  function flatConj(raw){try{const p=X.split(raw,"∧");return flatConj(p[0]).concat(flatConj(p[1]));}catch(e){if(!String(e).includes("Missing top-level"))throw e;return[norm(raw)];}}
  for(const e of[3,10,11,12]){
   const av=e-3,dv=e===3?4:e-8,env=e===3?0:1,ebv=e===3?0:1;
   const ePorts="d="+dv+" ∧ en="+env+" ∧ eb="+ebv,aPorts="a="+av+" ∧ ab=0";
   prove("new_E"+e+"_ports",[EC,mapEM,guard,"e="+e],ePorts);
   prove("new_E"+e+"_Aports",[AC,mapAM,"an=0","a≤9","e="+e],aPorts);
   portStages.push({e,e_ports:ePorts,a_ports:aPorts});
   for(const fn of[0,1]){
    const rowIndex=e===3?(fn===1?3:-1):(fn===0?e-10:-1),fv=av+10*fn-1;
    const fTarget=rowIndex<0?"0=1":"fb=0 ∧ f="+fv;
    prove("new_terminal_E"+e+"_FN"+fn,[FC,mapFM,"f≤11","a="+av,"fn="+fn],fTarget);
    const target=rowIndex<0?"0=1":"fb=0 ∧ ab=0 ∧ ("+expectedRows[rowIndex]+")",available=flatConj(ePorts+" ∧ "+aPorts+" ∧ ("+fTarget+") ∧ e="+e+" ∧ fn="+fn);
    if(rowIndex>=0)for(const atom of flatConj(target))ck("new.assembled_E"+e+"_FN"+fn+"."+atom,available.includes(atom),{atom,available});
    cases.push({e,fn,classification:rowIndex<0?"CONTRADICTION":"EXACT_CORRELATED_ROW",row_index:rowIndex,target,established_E_ports:ePorts,established_A_ports:aPorts,proved_F_target:fTarget});
   }
  }
  eq("new.complete_terminal_count",cases.length,8);eq("new.valid_terminal_count",cases.filter(x=>x.row_index>=0).length,4);
  findings.push(
   {id:"scope",detail:"Exact three-span repair of ce9099: one private carry partition block and two public residue proof leaves. No parent suite or author program was executed."},
   {id:"inverse",detail:"The full forward and inverse transformations are byte-exact. All ten private headers and three public headers, all other private bodies, and the complete imported audit remain unchanged."},
   {id:"en_binary",detail:"The new en split is justified by the first actual _hEC conjunct en≤1. The two branches give exactly E3 or E10/11/12 under the unchanged conditional D2..4 guard."},
   {id:"fn_binary",detail:"The new fn split is justified by _hFC.1. It fixes only the actual next low carry and introduces no caller premise or reflected-carry restriction."},
   {id:"terminal_cases",detail:"The four E alternatives crossed with both fn values form eight complete terminal branches. Four yield the exact original correlated rows and four contradict the existing scalar hypotheses."},
   {id:"guard_preservation",detail:"D2..4 remains conclusion-side. The unconditional A/E/D bounds and A next-low0 prelude are literal and reused from the1167/18 review."},
   {id:"residue_seven",detail:"The first changed leaf rewrites the same S coefficient to7 and evaluates7%5=2 before applying the original first residue exclusion."},
   {id:"residue_eight",detail:"The second changed leaf rewrites the same S coefficient to8 and evaluates8%5=3 before applying the original second residue exclusion. No linter suppression is introduced."},
   {id:"full_audits",detail:"All full21/27/15 imported examples retain literal complete types and explicitly apply every argument."},
   {id:"history",detail:"The supplied native failure db9c and exact charged/remaining180+5 resource ledger remain unchanged. No native or custody review was performed."},
   {id:"reuse",detail:"Prior1167/18 mathematical/API review is retained as historical source coverage, without native promotion or rerun."},
   {id:"qualification",detail:"PASS_SOURCE_ONLY_UNCOMPILED: no claim of Lean elaboration, kernel acceptance, runtime performance, admission, or original24/actual196 application."}
  );
  return{schema:"p196.independent.ten63-bits-simp.report.v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",selected:{source:U.pin(s),audit:U.pin(a)},parent_source:U.pin(old),check_count:checks.length,finding_count:findings.length,checks,findings,public_types:pubTypes,complete_audit:a,audit_applications:apps,new_terminal_cases:cases,new_arithmetic:{implications:mathChecks.length,clauses:mathChecks.reduce((n,x)=>n+x.runs.length,0),certificates:mathChecks},reuse:{checks:1167,findings:18,reproduction:U.pin(F.parentReproduction),executed:false},native_history:I.native_history,resource_scope:I.resource_scope,limits:I.limits};
}
