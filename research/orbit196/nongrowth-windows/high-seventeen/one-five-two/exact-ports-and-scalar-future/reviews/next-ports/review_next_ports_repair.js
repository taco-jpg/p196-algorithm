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
function reviewNextPortsProofRepair(I){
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


  const apps=[],mathChecks=[],projections=[],simpaChecks=[],scalarContracts=[];
  for(const[k,v]of Object.entries(I.files)){const p=U.pin(v.raw);for(const t of["bytes","sha256","git_blob"])eq("identity."+k+"."+t,p[t],v.pin[t]);F[k]=v.raw;}
  const s=F.source,o=F.oldSource,a=F.audit,mod="P196.Direct196Nongrowth.OneFiveTwoNextPorts";
  const names=["ten_zero_nine_ten_ports","low_one_three_high_small_profiles"],newNames=["narrow_ten_zero_ports","narrow_high_small_profiles"],oldNames=["back_bit","nongrowing_balance","column_constraints"];
  eq("selected.source",U.pin(s).git_blob,"d0d83543189ecef7d3ec3ef15c90d3fffcbea4ed");
  eq("selected.old_source",U.pin(o).git_blob,"2b1063defaaf687d2a69a3171478c5a3614f6410");
  eq("selected.audit",U.pin(a).git_blob,"57269df0453b96df08c9a58639c01e2e53afc04a");
  eq("foundation.exact",U.pin(F.foundation).git_blob,"8a865176625283648a8a20dd2411ed77670eb0a2");
  eq("imports",imports(s),["P196.Foundations.LychrelDigitSums"]);eq("publics",publics(s),names);eq("privates",privates(s),oldNames.concat(newNames));
  eq("options",s.match(/^set_option .+$/gm),o.match(/^set_option .+$/gm));eq("opens",s.match(/^open .+$/gm),o.match(/^open .+$/gm));
  ck("source.no_escape",!/\b(sorry|admit|native_decide|unsafe|implemented_by|by_contra)\b|^axiom\s/m.test(s));
  for(const n of oldNames)eq("old_helper.literal."+n,H.block(s,n),H.block(o,n));
  const tx=JSON.parse(F.transformation),insert=s.slice(s.indexOf("private theorem "+newNames[0]),s.indexOf("theorem "+names[0]+"\n"));
  eq("delta.insert",insert,tx.scalars);eq("delta.source_pin",U.pin(s),tx.current);eq("delta.old_pin",U.pin(o),tx.old);eq("delta.audit_pin",U.pin(a),tx.unchanged_audit);
  let inv=s.replace(insert,"");for(const n of names)inv=inv.replace(H.block(inv,n),H.block(o,n));eq("delta.whole_inverse",inv,o);
  for(let i=0;i<2;i++){const n=names[i],sig=H.signature(s,n),old=H.signature(o,n);eq("public."+n+".whole_header",sig.header,old.header);eq("public."+n+".result",sig.result,old.result);eq("public."+n+".arity",H.binders(sig.header,n).length,[25,23][i]);same("delta.body."+n,body(s,n),":= "+tx["body"+(i+1)]);ck("public."+n+".no_omega",!/\bomega\b/.test(body(s,n)));ck("old."+n+".omega",/\bomega\b/.test(body(o,n)));}
  const examples=auditExamples(a);eq("audit.count",examples.length,2);eq("audit.import",imports(a),[mod]);
  for(let i=0;i<2;i++){const n=names[i],sig=H.signature(s,n),ax=H.signature(examples[i],"",true),bs=H.binders(sig.header,n);same("audit."+n+".all_binders",ax.binders,sig.binders);same("audit."+n+".whole_result",ax.result,sig.result);same("audit."+n+".complete_application",examples[i].slice(ax.header.length),":= by exact "+mod+"."+n+" "+bs.map(x=>x.name).join(" "));has("audit."+n+".axioms",a,"#print axioms "+mod+"."+n);apps.push(application("audit."+n,examples[i],mod+"."+n,sig,bs.map(x=>x.name)));}
  const prior=JSON.parse(F.priorPeer),oldReport=JSON.parse(F.priorReport);
  eq("reuse.peer_pin",U.pin(F.priorPeer).git_blob,I.reuse.reproduction);eq("reuse.report_pin",U.pin(F.priorReport).git_blob,I.reuse.report);eq("reuse.checks",prior.expected.checks,620);eq("reuse.findings",prior.expected.findings,16);eq("reuse.report_checks",oldReport.check_count,620);eq("reuse.report_findings",oldReport.finding_count,16);eq("reuse.old_source",prior.selected.source,U.pin(o));eq("reuse.audit",prior.selected.audit,U.pin(a));eq("reuse.execution",I.reuse.execution,"NOT_REPLAYED");
  const specs={
    narrow_ten_zero_ports:{v:["c","b","f","kn","jn","cn","bn","kb","jb","cb","bb"],p:[["_hKB","kb≤1"],["_hJB","jb≤1"],["_hCB","cb≤1"],["_hBB","bb≤1"],["_hKMap","10*(kn+1)=20+kb"],["_hJMap","c+10*jn=jb"],["_hCMap","b+10*cn=2*c+1+cb"],["_hBMap","f+10*bn=2*b+1+bb"],["_hF","f=9 ∨ f=10"]],r:"c=1 ∧ b=4 ∧ kn=1 ∧ jn=0 ∧ cn=0 ∧ bn=0 ∧ kb=0 ∧ jb=1 ∧ cb=1 ∧ bb+9=f",proof:":= by rcases _hF with hNine | hTen <;> omega"},
    narrow_high_small_profiles:{v:["k","j","c","b","f","kn","jn","cn","bn","kb","jb","cb","bb"],p:[["_hK","k≤9 ∧ kb≤1 ∧ 10*kn≤k+1 ∧ k+1≤10*kn+9 ∧ k+kb≤9"],["_hJ","j≤18 ∧ jb≤1 ∧ 10*jn≤j ∧ j≤10*jn+9 ∧ 10≤j+jb ∧ j+jb≤19"],["_hC","c≤18 ∧ cb≤1 ∧ 10*cn≤c ∧ c≤10*cn+9 ∧ 10≤c+cb ∧ c+cb≤19"],["_hB","b≤18 ∧ bb≤1 ∧ 10*bn≤b ∧ b≤10*bn+9 ∧ 10≤b+bb ∧ b+bb≤19"],["_hKMap","j+10*kn=2*k+1+kb"],["_hJMap","c+10*(jn+1)=2*j+jb"],["_hCMap","b+10*(cn+1)=2*c+cb"],["_hBMap","f+10*(bn+1)=2*b+bb"]],r:"f≤11 ∧ ((k=4 ∧ j=9 ∧ c=9 ∧ b=9 ∧ f=9) ∨ (k=6 ∧ j=14 ∧ c=9 ∧ b=9 ∧ f=9) ∨ (k=8 ∧ (j=17 ∨ j=18) ∧ 14≤c ∧ c≤17 ∧ 9≤b ∧ b≤15) ∨ (k=9 ∧ j=9 ∧ c=9 ∧ b=9 ∧ f=9))",proof:":= by have hKCases : k=4 ∨ k=6 ∨ k=8 ∨ k=9 := by omega rcases hKCases with hFour | hSix | hEight | hNine <;> omega"}
  };
  for(const[n,c]of Object.entries(specs)){const raw=H.block(s,n).replace(/^private /,""),sig=typecheck("scalar."+n,raw,n,c.v.map(x=>[x,"Nat"]).concat(c.p),c.r).sig;same("scalar."+n+".proof",body(raw,n),c.proof);ck("scalar."+n+".proof_binders",c.p.length>0&&c.p.every(x=>x[0].startsWith("_")));scalarContracts.push({name:n,arguments:H.binders(sig.header,n),result:sig.result});}

  function scalarize(t){t=norm(t);for(const q of["k","j","c","b"]){t=t.split("backCarry"+q+"L(i+1)").join(q+"b").split("carry"+q+"(i+1)").join(q+"n").split("backCarry"+q+"Li").join("p"+q).split("carry"+q+"i").join("l"+q);}for(const q of["k","j","c","b","f"])t=t.split(q+"i").join(q);for(let z=0;z<5;z++)t=t.replace(/\(([A-Za-z_][A-Za-z0-9_]*)\)/g,"$1");return t;}
  function exprTree(raw){
    const t=raw.match(/[A-Za-z_][A-Za-z0-9_]*|\d+|[()+*]/g)||[];if(t.join("")!==raw)throw Error("Expression token "+raw);let at=0;
    const num=x=>typeof x==="string"&&/^\d+$/.test(x);
    function reduce(op,a,b){if(num(a)&&num(b))return String(op==="+"?BigInt(a)+BigInt(b):BigInt(a)*BigInt(b));if(op==="+"){if(a==="0")return b;if(b==="0")return a;}if(op==="*"){if(a==="0"||b==="0")return"0";if(a==="1")return b;if(b==="1")return a;}return[op,a,b];}
    function atom(){const x=t[at++];if(x==="("){const y=sum();if(t[at++]!==")")throw Error("Expression close");return y;}if(!x||!/^[A-Za-z_0-9]/.test(x))throw Error("Expression atom");return x;}
    function prod(){let a=atom();while(t[at]==="*"){at++;a=reduce("*",a,atom());}return a;}
    function sum(){let a=prod();while(t[at]==="+"){at++;a=reduce("+",a,prod());}return a;}
    const r=sum();if(at!==t.length)throw Error("Expression tail");return r;
  }
  function propTree(raw){raw=X.strip(raw);for(const op of["∨","∧"]){let p;try{p=X.split(raw,op);}catch(e){if(!String(e).includes("Missing top-level"))throw e;}if(p)return[op,propTree(p[0]),propTree(p[1])];}let dep=0;for(let i=0;i<raw.length;i++){const ch=raw[i];if(ch==="(")dep++;else if(ch===")")dep--;else if(dep===0&&["=","≤","<"].includes(ch))return[ch,exprTree(raw.slice(0,i)),exprTree(raw.slice(i+1))];}throw Error("Proposition "+raw);}
  function sameProp(id,a,b){eq(id,propTree(scalarize(a)),propTree(scalarize(b)));}
  function generalSig(n){let block=H.block(s,n).replace(/^private /,"");if(n==="back_bit")block=block.replace(":=\n  carry_bounded",":= by\n  exact carry_bounded");return H.signature(block,n);}
  const contexts={};
  function reviewBody(n,which){
    const sig=H.signature(s,n),bs=H.binders(sig.header,n),main=body(s,n),ctx=Object.fromEntries(bs.map(x=>[x.name,x.type]));
    function resolve(arg){const m=/^([A-Za-z_][A-Za-z0-9_]*)(\.[12])*$/.exec(arg);if(!m||!ctx[m[1]])throw Error("Missing actual fact "+arg);const path=arg.slice(m[1].length).split(".").filter(Boolean).map(Number),t=path.length?X.project(ctx[m[1]],path):ctx[m[1]];if(path.length)projections.push({endpoint:n,argument:arg,type:t});return t;}
    function typed(label){const start=main.indexOf("have "+label+" :");if(start<0)throw Error("Missing typed "+label);const a=main.indexOf(":",start),z=main.indexOf(":=",a);return main.slice(a+1,z).trim();}
    function sameType(id,a,b){if(norm(a).startsWith("Admissible"))same(id,a,b);else sameProp(id,a,b);}
    function prim(label,name,actualArgs,fragment){
      const sg=generalSig(name),args=application(n+".call."+label,fragment||main.slice(main.indexOf("have "+label+" :=")),name,sg,actualArgs);apps.push(args);const decl=H.binders(sg.header,name),sub={};for(let j=0;j<decl.length;j++){const v=decl[j],arg=actualArgs[j];if(v.type!=="Nat"&&v.type!=="Nat → Nat")sameType(n+".calltype."+label+"."+v.name,resolve(arg),X.subst(v.type,sub));sub[v.name]=/^[A-Za-z_][A-Za-z0-9_]*$|^\d+$/.test(X.strip(arg))?X.strip(arg):arg;}ctx[label]=X.subst(sg.result,sub);return ctx[label];
    }
    if(which===2)for(const [label,q,hq]of[["hK","k","hk"],["hJ","j","hj"],["hC","c","hc"],["hB","b","hb"]])prim(label,"column_constraints",[q,"L","i",hq,"hi"]);
    for(const [label,q,hq,g,map,out]of[["hKMap","k","hk","hKNG","hKJ","j"],["hJMap","j","hj","hJNG","hJC","c"],["hCMap","c","hc","hCNG","hCB","b"],["hBMap","b","hb","hBNG","hBF","f"]]){
      prim(label,"nongrowing_balance",[q,"L","i",hq,"hi",g]);has(n+".maprw."+label,main,"rw ["+map+"] at "+label);same(n+".maptype."+label,resolve(map),"nextColumns "+q+" L i="+out+" i");ctx[label]=ctx[label].replace("nextColumns "+q+" L i",out+" i");
    }
    const facts=which===1?[
      ["hKN","hKMap",["hKTen","hJZero","hLow.1","hBack.1"],["Nat.add_zero","Nat.zero_add"],"10*(carry k (i+1)+1)=20+backCarry k L (i+1)"],
      ["hJN","hJMap",["hJZero","hLow.2.1","hBack.2.1"],["Nat.add_zero","Nat.zero_add","Nat.mul_zero"],"c i+10*carry j (i+1)=backCarry j L (i+1)"],
      ["hCN","hCMap",["hLow.2.2.1","hBack.2.2.1"],["Nat.add_zero"],"b i+10*carry c (i+1)=2*c i+1+backCarry c L (i+1)"],
      ["hBN","hBMap",["hLow.2.2.2","hBack.2.2.2"],["Nat.add_zero"],"f i+10*carry b (i+1)=2*b i+1+backCarry b L (i+1)"]
    ]:[
      ["hKN","hKMap",["hLow.1","hBack.1"],["Nat.add_zero"],"j i+10*carry k (i+1)=2*k i+1+backCarry k L (i+1)"],
      ["hJN","hJMap",["hLow.2.1","hBack.2.1"],["Nat.add_zero"],"c i+10*(carry j (i+1)+1)=2*j i+backCarry j L (i+1)"],
      ["hCN","hCMap",["hLow.2.2.1","hBack.2.2.1"],["Nat.add_zero"],"b i+10*(carry c (i+1)+1)=2*c i+backCarry c L (i+1)"],
      ["hBN","hBMap",["hLow.2.2.2","hBack.2.2.2"],["Nat.add_zero"],"f i+10*(carry b (i+1)+1)=2*b i+backCarry b L (i+1)"]
    ];
    for(const[label,from,rws,arithRules,target]of facts){same(n+".typed."+label,typed(label),target);let raw=scalarize(ctx[from]);const sub={};for(const r of rws){const[l,v]=X.split(resolve(r),"=");sub[scalarize(l)]=scalarize(v);}const got=X.subst(raw,sub);eq(n+".simpa."+label,propTree(got),propTree(scalarize(target)));has(n+".simpa_text."+label,main,"simpa only ["+rws.concat(arithRules).join(",")+"] using "+from);ctx[label]=target;simpaChecks.push({endpoint:n,label,source:ctx[from],rewrites:rws.concat(arithRules),target});}
    const sn=newNames[which-1],sp=specs[sn],natArgs=sp.v.map(v=>["k","j","c","b","f"].includes(v)?"("+v+" i)":v.endsWith("n")?"(carry "+v[0]+" (i+1))":"(backCarry "+v[0]+" L (i+1))"),sub=Object.fromEntries(sp.v.map((v,i)=>[v,X.strip(natArgs[i])])),sg=generalSig(sn);

    if(which===1){
      const backArgs=["k","j","c","b"].map(q=>"(back_bit "+q+" L (i+1) h"+q+")"),allArgs=natArgs.concat(backArgs,["hKN","hJN","hCN","hBN","hF"]);
      apps.push(application(n+".scalar_complete",main.slice(main.indexOf("exact "+sn)),sn,sg,allArgs));eq(n+".scalar_full20",allArgs.length,20);
      for(let i=0;i<4;i++){const q=["k","j","c","b"][i],label="_back"+q;prim(label,"back_bit",[q,"L","(i+1)","h"+q],X.strip(backArgs[i]));sameProp(n+".scalar_backtype."+q,ctx[label],X.subst(sp.p[i][1],sub));}
      for(let i=4;i<sp.p.length;i++)sameProp(n+".scalar_prooftype."+sp.p[i][0],resolve(allArgs[sp.v.length+i]),X.subst(sp.p[i][1],sub));
      sameProp(n+".exact_result",X.subst(sp.r,sub),sig.result);
    }else{
      const got=argsAt(main.slice(main.indexOf("apply "+sn)),sn,natArgs.length);eq(n+".scalar_nat_args",got,natArgs);eq(n+".scalar_full21",H.binders(sg.header,sn).length,21);
      const field=(label,index)=>label+"."+(index===8?Array(8).fill(2):[...Array(index).fill(2),1]).join(".");
      const start=main.indexOf("  · refine");let expectedTail="";
      const bundles=[];
      for(let z=0;z<4;z++){const q=["k","j","c","b"][z],label="h"+q.toUpperCase(),low=["hLow.1","hLow.2.1","hLow.2.2.1","hLow.2.2.2"][z],back=["hBack.1","hBack.2.1","hBack.2.2.1","hBack.2.2.2"][z],targetFields=H.chain(X.subst(sp.p[z][1],sub));
        const terms=z===0?["hKBound",field(label,4),field(label,5),field(label,6),field(label,8)]:[field(label,0),field(label,4),field(label,5),field(label,6),field(label,7),field(label,8)];
        const rules=z===0?[[],[],[low],[low],[back,"Nat.mul_zero","Nat.zero_add"]]:[[],[],[low,"Nat.add_zero"],[low,"Nat.add_zero"],[back,"Nat.mul_one"],[back,"Nat.mul_one"]];
        eq(n+".bundle_size."+q,terms.length,targetFields.length);
        expectedTail+="  · refine ⟨"+terms[0]+","+terms[1]+","+Array(terms.length-2).fill("?_").join(",")+"⟩\n";
        const details=[];
        for(let j=0;j<terms.length;j++){let raw=scalarize(resolve(terms[j]));const substitutions={};for(const rule of rules[j])if(!rule.startsWith("Nat.")){const[l,r]=X.split(resolve(rule),"=");substitutions[scalarize(l)]=scalarize(r);}raw=X.subst(raw,substitutions);eq(n+".bundle."+q+"."+j,propTree(raw),propTree(scalarize(targetFields[j])));if(j>=2)expectedTail+="    · simpa only ["+rules[j].join(",")+"] using "+terms[j]+"\n";details.push({term:terms[j],rewrites:rules[j],target:targetFields[j]});if(rules[j].length)simpaChecks.push({endpoint:n,label:sp.p[z][0]+"."+j,source:resolve(terms[j]),rewrites:rules[j],target:targetFields[j]});}
        bundles.push({name:sp.p[z][0],target:X.subst(sp.p[z][1],sub),components:details});
      }
      expectedTail+=["hKN","hJN","hCN","hBN"].map(x=>"  · exact "+x).join("\n");eq(n+".whole_apply_tail",main.slice(start),expectedTail);
      for(let z=4;z<8;z++)sameProp(n+".scalar_maptype."+sp.p[z][0],resolve(["hKN","hJN","hCN","hBN"][z-4]),X.subst(sp.p[z][1],sub));
      sameProp(n+".apply_result",X.subst(sp.r,sub),sig.result);
      apps.push({call:sn,arity:21,natural_arguments:natArgs,constructed_proof_bundles:bundles,map_proof_arguments:["hKN","hJN","hCN","hBN"],return_type:sig.result});
    }
    contexts[n]={public_binders:bs,actual_facts:ctx};
  }
  reviewBody(names[0],1);reviewBody(names[1],2);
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


  const first=specs.narrow_ten_zero_ports,second=specs.narrow_high_small_profiles;
  prove("new_weaker_ten_zero_contract",first.p.map(x=>x[1]),first.r);
  const base=second.p.flatMap(x=>H.chain(x[1])),bounded=base.slice();
  function derived(id,from,target){for(const f of from)ck("derived."+id+".premise."+norm(f),bounded.some(x=>norm(x)===norm(f)),{fact:f});prove(id,from,target);bounded.push(target);}
  derived("new_weaker_kn_bound",["k≤9","10*kn≤k+1"],"kn≤1");
  derived("new_weaker_jn_bound",["j≤18","10*jn≤j"],"jn≤1");
  derived("new_weaker_cn_bound",["c≤18","10*cn≤c"],"cn≤1");
  derived("new_weaker_bn_bound",["b≤18","10*bn≤b"],"bn≤1");
  const kCases="k=4 ∨ k=6 ∨ k=8 ∨ k=9";
  prove("new_weaker_complete_k_cases",bounded,kCases,["kn","jn","cn","bn"]);
  prove("new_weaker_f_upper",bounded,"f≤11",["jn","cn","bn"]);
  const rows=[
    [4,"k=4 ∧ j=9 ∧ c=9 ∧ b=9 ∧ f=9"],
    [6,"k=6 ∧ j=14 ∧ c=9 ∧ b=9 ∧ f=9"],
    [8,"k=8 ∧ (j=17 ∨ j=18) ∧ 14≤c ∧ c≤17 ∧ 9≤b ∧ b≤15"],
    [9,"k=9 ∧ j=9 ∧ c=9 ∧ b=9 ∧ f=9"]
  ];
  for(const[k,result]of rows)prove("new_weaker_k_"+k+"_whole_row",bounded.concat("k="+k),result,["kn","jn","cn","bn"]);
  same("new_weaker.whole_result_assembly",second.r,"f≤11 ∧ ("+rows.map(x=>"("+x[1]+")").join(" ∨ ")+")");
  eq("new_weaker.complete_cases",rows.map(x=>x[0]),[4,6,8,9]);
  findings.push(
    {id:"scope",statement:"Only the two new pure-Nat scalar contracts and replacement public proofs are reviewed. Prior620+16 and its three primitive proofs are reused unchanged and are not executed."},
    {id:"inverse",statement:"Removing the two inserted private declarations and restoring exactly the two old public proof bodies reproduces the complete original4959-byte source."},
    {id:"public_types",statement:"Both full25/full23 domains and entire correlated conclusions remain literal; no caller, room, map, carry or admissibility premise is added."},
    {id:"audit",statement:"The complete2379-byte imported audit remains literal and explicitly supplies every25/23 argument to the qualified theorem."},
    {id:"first_weaker_contract",statement:"The new ten-zero scalar lemma assumes only actual following reflected-bit bounds, four balances and F9or10. It does not assume bounds for the following low carries or any coefficient."},
    {id:"first_result",statement:"That weaker Nat contract still implies C1/B4, following lows1000, following reflected K/J/C011, and reflectedB+9=F, retaining both F modes."},
    {id:"second_weaker_contract",statement:"The new high-small scalar lemma uses five K facts and six facts for each J/C/B, plus four balances. All following-low≤1 facts used by this review are derived from those exact hypotheses."},
    {id:"complete_k_partition",statement:"A complete universal binary partition on the derived low-bit bounds proves K4or6or8or9. Each of the four entire returned rows and F≤11 is independently certified from the exact new contract."},
    {id:"actual_applications",statement:"All primitive calls and the two scalar applications are checked with actual supplied rows and actual carry atoms. Every proof argument is checked after substitution."},
    {id:"projection_integrity",statement:"The second scalar application's four bundles use the correct column-constraint projections. Every conjunction field and actual low/reflected substitution is checked."},
    {id:"normalizations",statement:"All eight named map normalizations and15 bundled inequality simplifications use the source's explicit rewrite lists. Closed numeral reductions such as2*10 and10+9 preserve the exact target."},
    {id:"room_boundary",statement:"Both public endpoints retain only i<L. Following back_bit uses admissibility at the actual reflected index and adds no i+1<L requirement."},
    {id:"free_ports",statement:"The high-small endpoint retains the original K8 interval alternative and all unassigned actual reflected-after bits; no external bit, fabricated equality or198 shortcut is introduced."},
    {id:"proof_organization",statement:"Neither public body contains omega. The three inherited private primitives stay literal; the two new pure-Nat helpers contain the only newly added arithmetic tactics."},
    {id:"mathematics",statement:"The independent checker uses exact Nat affine implications and complete justified binary partitions. It does not execute author programs, old suites, word searches or DATA/census producers."},
    {id:"custody",statement:"Code and complete inputs are remotely created before execution. Publication status distinguishes exact server-create acknowledgments from pending or later whole Git readback."},
    {id:"native_limit",statement:"PASS_SOURCE_ONLY_UNCOMPILED. This proof reorganization establishes neither runtime improvement nor Lean/kernel acceptance; no native failure is claimed for this pair."},
    {id:"consumer_limit",statement:"Actual196 consumers, their width obligations and all separate native admissions retain their existing scopes. This report adds no actual orbit or reachability claim."}
  );
  return {schema:"p196-independent-next-ports-proof-repair-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",check_count:checks.length,finding_count:findings.length,counts:{public_endpoints:2,explicit_arguments:48,new_scalar_helpers:2,old_private_declarations_reused:3,complete_calls:apps.length,projection_uses:projections.length,simpa_steps:simpaChecks.length,universal_implications:mathChecks.length,counterexample_clauses:mathChecks.reduce((n,x)=>n+x.runs.length,0)},selected:{source:U.pin(s),audit:U.pin(a)},checks,applications:apps,scalar_contracts:scalarContracts,projections,simpa_checks:simpaChecks,actual_contexts:contexts,mathematical_certificates:mathChecks,findings,reuse:I.reuse,custody:I.custody,native_history:I.native_history,limits:I.limits,execution:I.execution};
}
