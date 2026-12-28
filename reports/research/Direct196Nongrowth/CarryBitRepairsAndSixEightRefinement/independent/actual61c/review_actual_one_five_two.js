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

function reviewOneFiveTwoActual24(I){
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




  const apps=[],mathChecks=[],projections=[];
  for(const [key,v]of Object.entries(I.files)){for(const q of ["bytes","sha256","git_blob"])eq("identity."+key+"."+q,U.pin(v.raw)[q],v.pin[q]);F[key]=v.raw;}
  const name="actual196_older_third_seventeen_one_five_two",
    oldName="actual196_older_third_seventeen_thirteenth_not_twelve",
    mod="P196.Direct196Nongrowth.ActualElevenOlderThirdSeventeenOneFiveTwo",
    oldMod="P196.Direct196Nongrowth.ActualElevenOlderThirdSeventeenNoTwelve",
    s=F.source,a=F.audit,p=F.parentSource,pa=F.parentAudit,
    cs=H.signature(s,name),ps=H.signature(p,oldName),b=body(s,name);
  function oneReplace(s,from,to,id){eq(id+".count",s.split(from).length-1,1);return s.replace(from,to);}
  function existsPart(s){s=X.strip(s);if(!s.startsWith("∃ "))throw Error("Missing existential");const p=X.split(s.slice(2),",");return{binders:p[0],result:X.strip(p[1])};}
  function contract(s){const base=X.project(s,[1]),outer=implications(X.project(s,[2]),3),ex=existsPart(outer.result),fields=seq(ex.result,12),inner=implications(fields[11],3),stop=existsPart(inner.result),stopFields=seq(stop.result,8),pal=implications(stopFields[7],1);return{base,outer,ex,fields,inner,stop,stopFields,pal,palText:stopFields[7]};}
  function defNorm(s){s=s.replace(/\((columnSum\s+[a-z]\s+[A-Z])\)/g,"$1");for(let j=0;j<4;j++)s=s.replace(/\((\d+)\s*([+-])\s*(\d+)\)/g,(_,a,o,b)=>String(o==="+"?+a + +b:Math.max(+a - +b,0)));return norm(s);}
  function dsame(id,a,b){eq(id,defNorm(a),defNorm(b));}
  function proj(id,s,path,expected){const t=X.project(s,path);if(expected!==undefined)dsame(id,t,expected);projections.push({id,path,type:t});return t;}
  function forallPart(ex){const sig=H.signature(ex,"",true),r=X.strip(sig.result);ck("audit.is_universal."+sig.result.length,r.startsWith("∀ "));const z=X.split(r.slice(2),",");return{sig,binders:z[0],result:z[1]};}
  function typedHave(label){const start=b.indexOf("have "+label+" :");if(start<0)throw Error("Missing typed "+label);const q=b.indexOf(":",start),end=b.indexOf(":=",q);return b.slice(q+1,end).trim();}
  function reused(key,sourceKey,auditKey,count,findings){
    const r=JSON.parse(F[key]),selection=r.selected||r;
    const metrics=r.review||r;eq("reuse."+key+".status",r.status,"PASS_SOURCE_ONLY_UNCOMPILED");eq("reuse."+key+".checks",metrics.checks,count);eq("reuse."+key+".findings",metrics.findings,findings);
    const ss=selection.source||selection.actualSource,aa=selection.audit||selection.actualAudit;
    for(const k of["git_blob","bytes","sha256"]){eq("reuse."+key+".source."+k,ss[k],U.pin(F[sourceKey])[k]);eq("reuse."+key+".audit."+k,aa[k],U.pin(F[auditKey])[k]);}
  }

  const names="t c b f a e d C B U V W L r hc hb hf ha he hd hL hr0 hr1 hcurrent".split(" "),
    bs=H.binders(cs.header,name),pbs=H.binders(ps.header,oldName);
  eq("source.selection",U.pin(s).git_blob,"61c925535fe09f36184774aa1c1b340b774495d2");
  eq("audit.selection",U.pin(a).git_blob,"cc8af01da7f6dbd8948a99c0ec9ff1da893f86e4");
  eq("parent.selection",U.pin(p).git_blob,"6b39fe3ab83671a412fd309ea274a24e55b50626");
  eq("domain.arity",bs.length,24);eq("domain.names",bs.map(x=>x.name),names);
  eq("domain.whole_literal",cs.binders,ps.binders);eq("domain.types_literal",bs,pbs);
  eq("imports.exact",imports(s),[oldMod,
    "P196.Direct196Nongrowth.HighSeventeenOneFiveTwoSmall",
    "P196.Direct196Nongrowth.HighSeventeenOneTwoNineTen",
    "P196.Direct196Nongrowth.HighSeventeenReflectedOneZeroOneFuture",
    "P196.Direct196Nongrowth.HighSeventeenZeroForwardGuard",
    "P196.Direct196Nongrowth.HighSeventeenZeroActualGuard",
    "P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"]);
  eq("public.inventory",publics(s),[name]);
  const helperNames=["same_canonical_next_columns","same_canonical_next_width","same_actual_previous_step","equal_next_width_carry_zero","growing_next_width_carry_one"];
  eq("private.inventory",privates(s),helperNames);
  for(const n of helperNames)eq("private.literal_reviewed406c."+n,H.block(s,n),H.block(F.priorActualSource,n));
  const opens=t=>[...t.matchAll(/^open (.+)$/gm)].map(m=>m[1]);
  eq("namespace.openings",opens(s),opens(p));eq("options",s.match(/^set_option.*$/gm),p.match(/^set_option.*$/gm));
  const pc=contract(ps.result),cc=contract(cs.result);
  eq("return.entire_first_conjunct",cc.base,pc.base);
  eq("return.outer_guards",cc.outer.guards,pc.outer.guards);
  eq("return.same_eight_witnesses",cc.ex.binders,pc.ex.binders);
  same("return.witnesses_exact",cc.ex.binders,"(j k m w : Nat → Nat) (J K N Q : Nat)");
  const tuple=["Canonical (orbit 196 (t-6)) j J","Canonical (orbit 196 (t-7)) k K","Canonical (orbit 196 (t-8)) m N","Canonical (orbit 196 (t-11)) w Q","J=N+1","K=N+1","C=N+1","B=N+1","U=N+1","L=N+4","wordPrefix (columnSum f U) 5=[18,16,13,5,17]"];
  tuple.forEach((x,j)=>{same("return.witness_field."+j,cc.fields[j],x);eq("return.witness_field_literal."+j,cc.fields[j],pc.fields[j]);});
  eq("return.inner_guards",cc.inner.guards,pc.inner.guards);
  same("return.inner_guard_values",cc.inner.guards.join("→"),"columnSum m N 1=11 → wordPrefix (columnSum w Q) 6=[1,6,8,5,6,14] → columnSum f U 5=6");
  eq("return.stop_binder",cc.stop.binders,pc.stop.binders);eq("return.stop_name",cc.stop.binders,"matchedStop");
  for(let j=0;j<7;j++)eq("return.retained_stop_field."+j,cc.stopFields[j],pc.stopFields[j]);
  eq("return.pal_guard",cc.pal.guards,pc.pal.guards);same("return.pal_clock",cc.pal.guards[0],"Palindrome (orbit 196 (t+7))");
  const split=X.split(cc.pal.result,"∧"),extra=implications(split[1],6);
  eq("return.complete_old_pal",X.strip(split[0]),pc.pal.result);
  const sixGuards=["columnSum f U 7=17","columnSum f U 9=0","columnSum f U 11=1","columnSum f U 12=4","columnSum f U 13=5","columnSum f U 14=2"];
  sixGuards.forEach((g,j)=>same("return.new_guard."+j,extra.guards[j],g));
  const results=seq(extra.result,3),futureLets=peelLets(results[2]),futurePair=X.split(futureLets.rest,"∧");
  same("return.new_F15_choice",results[0],"columnSum f U 15=9 ∨ columnSum f U 15=10");
  eq("return.whole_old_inverse",oneReplace(cs.result,cc.palText,pc.palText,"return.inverse"),ps.result);
  const expectedLets=["let ff := columnSum f U","let aa := nextColumns ff U","let ee := nextColumns aa (U+1)","let dd := nextColumns ee (U+2)","let uu := nextColumns dd (U+3)","let rr := nextColumns uu (U+3)","let qq := nextColumns rr (U+3)","let ss := nextColumns qq (U+3)","let vv := nextColumns ss ((U+3)+1)"];
  eq("return.alias_count",futureLets.lets.length,9);futureLets.lets.forEach((x,j)=>same("return.same_alias."+j,x,expectedLets[j]));
  expectedLets.forEach((x,j)=>has("proof.same_alias."+j,b,"  "+x));
  const oldSig=H.signature(F.olderSource,"high_seventeen_one_five_two_small"),
    growSig=H.signature(F.growingCurrentSource,"three_growing_two_small_nine_ten"),
    sharedSig=H.signature(F.sharedSource,"after_twelve_thirteen_guarded_profiles");
  eq("growing22.current_header_literal",growSig.header,H.signature(F.growingSource,"three_growing_two_small_nine_ten").header);
  const olderMap={m:"(columnSum m N)",k:"(columnSum k K)",j:"(columnSum j J)",c:"(columnSum c C)",b:"(columnSum b B)",f:"(columnSum f U)",N:"N",i:"13"},
    growMap={f:"ff",a:"aa",e:"ee",d:"dd",N:"U",i:"15"},
    sharedMap={d:"dd",u:"uu",r:"rr",q:"qq",s:"ss",v:"vv",N:"(U+3)",i:"15"};
  dsame("return.entire_older30",results[1],X.subst(oldSig.result,olderMap));
  dsame("return.entire_growing22",futurePair[0],X.subst(growSig.result,growMap));
  dsame("return.entire_shared30",futurePair[1],X.subst(sharedSig.result,sharedMap));
  const aes=auditExamples(a),pas=auditExamples(pa);eq("audit.single",aes.length,1);eq("audit.parent_single",pas.length,1);
  const ax=forallPart(aes[0]),px=forallPart(pas[0]),ac=contract(ax.result),pac=contract(px.result);
  same("audit.all24",ax.binders,cs.binders);eq("audit.literal_parent_binders",ax.binders,px.binders);
  eq("audit.complete_old_pal",X.project(ac.pal.result,[1]),pac.pal.result);
  same("audit.new_result",X.project(ac.pal.result,[2]),split[1]);
  eq("audit.expanded_inverse",oneReplace(ax.result,ac.palText,pac.palText,"audit.inverse"),px.result);
  let rebuilt=pa.split(oldMod).join(mod).split(oldName).join(name);
  rebuilt=oneReplace(rebuilt,pac.palText,ac.palText,"audit.raw");
  eq("audit.whole_reconstruction",rebuilt,a);
  same("audit.complete_application",aes[0].slice(ax.sig.header.length),":= by intro "+names.join(" ")+" exact "+mod+"."+name+" "+names.join(" "));
  has("audit.axioms",a,"#print axioms "+mod+"."+name);
  const parentArgs=names;
  apps.push(application("call.parent24",b,"ActualElevenOlderThirdSeventeenNoTwelve."+oldName,ps,parentArgs));
  const expectedPrefix=":= by\n  have hParent :=\n    ActualElevenOlderThirdSeventeenNoTwelve."+oldName+"\n      "+names.join(" ")+"\n  refine ⟨hParent.1,?_⟩\n  intro hr6 hD5 hThird\n  obtain ⟨j,k,m,w,J,K,N,Q,hj,hk,hm,hw,\n    hJN,hKN,hCN,hBN,hUN,hLN,hFPrefix,hExtra⟩ :=\n    hParent.2 hr6 hD5 hThird\n  refine ⟨j,k,m,w,J,K,N,Q,hj,hk,hm,hw,\n    hJN,hKN,hCN,hBN,hUN,hLN,hFPrefix,?_⟩\n  intro hM11 hGroup hF6\n  obtain ⟨matchedStop,hRich,hMid,hAdmF,hPrefixSix,\n    hNine,hRoomF,hSelected,hCut⟩ := hExtra hM11 hGroup hF6\n  refine ⟨matchedStop,hRich,hMid,hAdmF,hPrefixSix,\n    hNine,hRoomF,hSelected,?_⟩\n  intro hPal\n  have hExisting := hCut hPal\n  refine ⟨hExisting,?_⟩\n\n  intro hF17 hF9 hF11One hF12Four hF13Five hF14Two\n";
  eq("proof.complete_same_witness_prefix",b.slice(0,b.indexOf("  have hBase :=")),expectedPrefix);
  const ledger=JSON.parse(F.ledger),base=proj("parent.base",pc.pal.result,ledger.paths.base);
  const room=implications(proj("parent.N16",base,[1,1,2]),1);
  same("parent.N16.guard",room.guards[0],sixGuards[0]);proj("parent.N16.value",room.result,[1],"16≤N");
  const high=implications(proj("parent.high",pc.pal.result,ledger.paths.high),1);
  same("parent.high.guard",high.guards[0],sixGuards[0]);proj("parent.F8zero",high.result,[1],"columnSum f U 8=0");
  const third=implications(proj("parent.third",pc.pal.result,ledger.paths.third),2);
  third.guards.forEach((g,j)=>same("parent.third.guard."+j,g,sixGuards[j]));proj("parent.F10nine",third.result,[2,1],"columnSum f U 10=9");
  const one=implications(proj("parent.one",base,[1,1,1,1,1,1,1,2]),3);
  one.guards.forEach((g,j)=>same("parent.one.guard."+j,g,sixGuards[j]));
  const oneOlder=proj("parent.one_older",one.result,[2,1]),oneFields=seq(oneOlder,10),
    oneNames=["_hK12","hM12","_hMatched12","_hML13","hKL13","hJL13","hCL13","hBL13","hJB13","hCases"];
  const expectedOne=["columnSum k K 12=12","columnSum m N 12=4 ∨ columnSum m N 12=13","columnSum m N 12=4+9*backCarry (columnSum m N) N 12","carry (columnSum m N) 13=backCarry (columnSum m N) N 12","carry (columnSum k K) 13=1","carry (columnSum j J) 13=0","carry (columnSum c C) 13=1","carry (columnSum b B) 13=0","backCarry (columnSum j J) (N+1) 13=1"];
  expectedOne.forEach((x,j)=>dsame("parent.one_field."+oneNames[j],oneFields[j],x));
  has("proof.one_obtain",norm(b),norm("obtain ⟨"+oneNames.join(",")+"⟩ := hOne.2.1"));
  const cases=[];let ct=oneFields[9];for(let j=0;j<3;j++){const q=X.split(ct,"∨");cases.push(X.strip(q[0]));ct=q[1];}cases.push(X.strip(ct));
  [3,4,12,13].forEach((v,j)=>dsame("parent.one_case."+j,X.project(cases[j],[1]),"columnSum f U 12="+v));
  const four=seq(cases[1],7),backExpected=["backCarry (columnSum k K) (N+1) 13=0","backCarry (columnSum j J) (N+1) 13=1","backCarry (columnSum c C) (N+1) 13=1","backCarry (columnSum b B) (N+1) 13=0"];
  [four[4],oneFields[8],four[5],four[6]].forEach((x,j)=>dsame("parent.four_back."+j,x,backExpected[j]));
  same("proof.back_tuple",typedHave("hBack"),backExpected.join("∧"));
  has("proof.complete_fourway",b,"rcases hCases with hThree | hFour | hTwelve | hThirteen");
  has("proof.four_return",b,"exact ⟨hKB13,hJB13,hCB13,hBB13⟩");
  for(const v of [3,12,13])has("proof.excluded_F12_"+v,b,"change columnSum f U 12="+v+" at hBad");
  const lowerType=seq(oldSig.result,12);dsame("older.F15.lower",X.subst(lowerType[10],olderMap),"3≤columnSum f U 15");
  dsame("older.F15.upper",X.subst(lowerType[11],olderMap),"columnSum f U 15≤10");
  has("older.lower_projection",b,"hOlder.2.2.2.2.2.2.2.2.2.2.1");has("older.upper_projection",b,"hOlder.2.2.2.2.2.2.2.2.2.2.2");

  const admSig=H.signature(F.foundation,"canonical_admissible"),
    widthSig=H.signature(F.foundation,"numeric196_width_bounds"),
    agreeSig=H.signature(F.prefixObstruction,"canonical_columns_agree"),
    localMapSig=psig(s,"same_canonical_next_columns"),localWidthSig=psig(s,"same_canonical_next_width"),
    localStepSig=psig(s,"same_actual_previous_step"),localNGSig=psig(s,"equal_next_width_carry_zero"),localGSig=psig(s,"growing_next_width_carry_one");
  apps.push(application("call.width_bounds",b,"DecimalWidthGrowth.numeric196_width_bounds",widthSig,["t"]));
  apps.push(application("call.canonical_width",b,"DecimalPrefixObstruction.canonical_columns_agree",agreeSig,["(orbit 196 t)","d","z","L","Z","hd","hz"]));
  same("clock.width_upper_contract",widthSig.result,"∃ e W, Canonical (Lychrel196.orbit 196 K) e W ∧ K+11≤4*W ∧ 2*W≤K+7");
  same("clock.t_bound",typedHave("ht"),"8≤t");
  const rowSpecs=[["m","N",8,"hm","hmA",null],["k","K",7,"hk","hkA","hKN"],["j","J",6,"hj","hjA","hJN"],["c","C",5,"hc","hcA","hCN"],["b","B",4,"hb","hbA","hBN"]];
  for(const [q,w,time,can,adm,widthEq]of rowSpecs){
    const st=b.indexOf("have "+adm),en=b.indexOf("\n  have ",st+5),frag=b.slice(st,en<0?b.length:en);
    apps.push(application("call.admissible."+q,frag,"NormalizationBridge.canonical_admissible",admSig,["(orbit 196 (t-"+time+"))",q,w,can]));
    same("admissible."+q+".target",typedHave(adm),"Admissible "+(q==="m"?"N":"(N+1)")+" (columnSum "+q+" "+w+")");
    if(widthEq)has("admissible."+q+".width_rewrite",frag,"simpa only ["+widthEq+"]");
  }
  const edges=[
    {a:"m",aw:"N",ca:"hm",z:"k",zw:"K",cz:"hk",s:8,step:"hKStep",raw:"hMKRaw",map:"hMK",width:"hMGrowWidth",carry:"hMGrow",eqs:["hKN"],adm:"hmA",grow:true},
    {a:"k",aw:"K",ca:"hk",z:"j",zw:"J",cz:"hj",s:7,step:"hJStep",raw:"hKJRaw",map:"hKJ",width:"hKNGWidth",carry:"hKNG",eqs:["hKN","hJN"]},
    {a:"j",aw:"J",ca:"hj",z:"c",zw:"C",cz:"hc",s:6,step:"hCStep",raw:"hJCRaw",map:"hJC",width:"hJNGWidth",carry:"hJNG",eqs:["hJN","hCN"]},
    {a:"c",aw:"C",ca:"hc",z:"b",zw:"B",cz:"hb",s:5,step:"hBStep",raw:"hCBRaw",map:"hCB",width:"hCNGWidth",carry:"hCNG",eqs:["hCN","hBN"]},
    {a:"b",aw:"B",ca:"hb",z:"f",zw:"U",cz:"hf",s:4,step:"hFStep",raw:"hBFRaw",map:"hBF",width:"hBNGWidth",carry:"hBNG",eqs:["hBN","hUN"]}
  ];
  for(const E of edges){
    const from=b.indexOf("  have "+E.step),next=b.indexOf("\n  have ",b.indexOf("have "+E.carry+" :",from)+5),frag=b.slice(from,next);
    same("edge."+E.map+".step_type",typedHave(E.step),"Canonical (step (orbit 196 (t-"+E.s+"))) "+E.z+" "+E.zw);
    apps.push(application("call.step."+E.map,frag,"same_actual_previous_step",localStepSig,["t",String(E.s),"(by decide)","(by omega)"]));
    has("edge."+E.map+".canonical_rewrite",frag,"simpa only [hTime] using "+E.cz);
    const args=["(orbit 196 (t-"+E.s+"))",E.a,E.z,E.aw,E.zw,E.ca,E.step];
    apps.push(application("call.columns."+E.map,frag,"same_canonical_next_columns",localMapSig,args));
    apps.push(application("call.width."+E.map,frag,"same_canonical_next_width",localWidthSig,args));
    const width=E.grow?"N":"(N+1)";
    same("edge."+E.map+".whole_map",typedHave(E.map),"∀ i, i<N+1 → nextColumns (columnSum "+E.a+" "+E.aw+") "+width+" i=(columnSum "+E.z+" "+E.zw+") i");
    same("edge."+E.map+".next_width",typedHave(E.width),"nextWidth (columnSum "+E.a+" "+E.aw+") "+width+"=N+1");
    has("edge."+E.map+".width_equalities",frag,"simpa only ["+E.eqs.join(",")+"]");
    same("edge."+E.map+".carry",typedHave(E.carry),"carry (columnSum "+E.a+" "+E.aw+") "+width+"="+(E.grow?1:0));
    if(E.grow)apps.push(application("call.growing_carry",frag,"growing_next_width_carry_one",localGSig,["(columnSum m N)","N","hmA","hMGrowWidth"]));
    else apps.push(application("call.nongrowing_carry."+E.map,frag,"equal_next_width_carry_zero",localNGSig,["(columnSum "+E.a+" "+E.aw+")","(N+1)",E.width]));
  }
  same("room.strict_internal",typedHave("hNMore"),"16<N");
  has("room.no_extra_assumption",b,"apply Classical.byContradiction\n    intro hNot");
  same("room.N16",typedHave("hNEq"),"N=16");same("room.U17",typedHave("hUEq"),"U=17");
  has("room.same_admissible_symmetry",b,"have hSym := hAdmF.2.2.2.1 2 (by omega)");
  same("room.mirror_index",typedHave("hIndex"),"U-1-2=14");
  same("room.prefix_F2",typedHave("hF2"),"columnSum f U 2=13");
  has("room.prefix_projection",b,"(List.cons.inj (List.cons.inj (List.cons.inj hPrefixSix).2).2).1");
  has("room.symmetry_rewrite",b,"rw [hIndex] at hSym");
  const olderArgs=["(columnSum m N)","(columnSum k K)","(columnSum j J)","(columnSum c C)","(columnSum b B)","(columnSum f U)","N","13","hmA","hkA","hjA","hcA","hbA","(by decide)","(by omega)","hMGrow","hKNG","hJNG","hCNG","hBNG","(fun r hr => hMK r (by omega))","hKJ","hJC","hCB","hBF","hM12","⟨hKL13,hJL13,hCL13,hBL13⟩","hBack","hF13Five","hF14Two"];
  apps.push(application("call.older30",b,"HighSeventeenOneFiveTwoSmall.high_seventeen_one_five_two_small",oldSig,olderArgs));
  const olderTypes=Object.fromEntries(H.binders(oldSig.header,"high_seventeen_one_five_two_small").map(x=>[x.name,X.subst(x.type,olderMap)]));
  for(const[k,t]of[["hRoom","13+3<N"],["hMPrev","columnSum m N 12=4 ∨ columnSum m N 12=13"],["hF","columnSum f U 13=5"],["hNextF","columnSum f U 14=2"],["hLow","carry (columnSum k K) 13=1 ∧ carry (columnSum j J) 13=0 ∧ carry (columnSum c C) 13=1 ∧ carry (columnSum b B) 13=0"],["hBack",backExpected.join("∧")]])dsame("older.supplied."+k,olderTypes[k],t);
  same("stop.prefixSix",pc.stopFields[3],"[columnSum f U 0,columnSum f U 1,columnSum f U 2,columnSum f U 3,columnSum f U 4,columnSum f U 5]=[18,16,13,5,17,6]");
  same("stop.nine_interval",pc.stopFields[4],"∀ i,6≤i → i<matchedStop → columnSum f U i=9");
  proj("stop.lower",pc.stopFields[0],[1,1],"7≤matchedStop");
  has("prefix.F6",b,"hNine 6 (by decide) (by omega)");
  has("prefix.append",b,"congrArg (fun xs : List Nat => xs ++ [columnSum f U 6]) hPrefixSix");
  same("prefix7.target",typedHave("hPrefix7"),"[columnSum f U 0,columnSum f U 1,columnSum f U 2,columnSum f U 3,columnSum f U 4,columnSum f U 5,columnSum f U 6]=[18,16,13,5,17,6,9]");
  const frameSig=H.signature(F.frameSource,"high_seventeen_zero_full_frame"),
    frame=seq(peelLets(frameSig.result).rest,19),frameMap={N:"(U+3)",L:"U",f:"ff",a:"aa",e:"ee",d:"dd",u:"uu",r:"rr",q:"qq",s:"ss",v:"vv"};
  apps.push(application("call.frame7",b,"HighSeventeenZeroForwardGuard.high_seventeen_zero_full_frame",frameSig,["ff","U","hAdmF","(by omega)","hPrefix7","hF17","hF8"]));
  const frameNames=["_hIter","hFG","hAG","hEG","hDNG","hUNG","hRNG","hQG","hAA","hEA","hDA","hUA","hRA","hQA","hSA","hVA","hSNG","_hVNG","_hWNG"];
  has("frame.full_unpack",norm(b),norm("obtain ⟨"+frameNames.join(",")+"⟩ := hFrame"));
  const frameTypes=["iterPairs ff U 7=((U+3)+1,ss)","carry ff U=1","carry aa (U+1)=1","carry ee (U+2)=1","carry dd (U+3)=0","carry uu (U+3)=0","carry rr (U+3)=0","carry qq (U+3)=1","Admissible (U+1) aa","Admissible (U+2) ee","Admissible (U+3) dd","Admissible (U+3) uu","Admissible (U+3) rr","Admissible (U+3) qq","Admissible ((U+3)+1) ss","Admissible ((U+3)+1) vv","carry ss ((U+3)+1)=0","carry vv ((U+3)+1)=0","carry (nextColumns vv ((U+3)+1)) ((U+3)+1)=0"];
  frameTypes.forEach((x,j)=>same("frame.exact."+frameNames[j],X.subst(frame[j],frameMap),x));
  const guardSig=H.signature(F.allguardsSource,"actual_high_seventeen_zero_all_guards");
  apps.push(application("call.allguards7",b,"HighSeventeenZeroActualGuard.actual_high_seventeen_zero_all_guards",guardSig,["t","U","f","(by omega)","hf","(by omega)","hPrefix7"]));
  has("call.allguards7.conclusion_guards",b,"hPrefix7 hPal hF17 hF8");
  const guardRest=implications(guardSig.result,3),guardLets=peelLets(guardRest.result);
  same("allguards.result_contract",guardLets.rest,"∀ i, i<N+1 → _root_.Direct196Nongrowth.DoubleLowGuard (s i) (carry s i+carry s (N+1-1-i)) (carry v i+carry v (N+1-1-i))");
  const physicalName="high_seventeen_one_five_fourteen_next_candidates",physicalSig=H.signature(F.frameSource,physicalName);
  eq("physical12.literal_reviewed_parent",H.block(F.frameSource,physicalName),H.block(F.frameParentSource,physicalName));
  apps.push(application("call.physical12",b,"HighSeventeenZeroForwardGuard."+physicalName,physicalSig,["ff","U","hAdmF","(by omega)","hPrefix7","hF17","hF8","hF9","hF10","hF11One","hF12Four","(Or.inl hF13Five)"]));
  const physicalResult=peelLets(physicalSig.result),physicalFields=seq(physicalResult.rest,6),guarded=implications(physicalFields[5],5);
  [7,8,10,11,13].forEach((j,q)=>{
    const exp="_root_.Direct196Nongrowth.DoubleLowGuard (s "+j+") (carry s "+j+"+carry s (N+1-1-"+j+")) (carry v "+j+"+carry v (N+1-1-"+j+"))";
    same("physical.guard."+j,guarded.guards[q],exp);has("physical.guard_application."+j,b,"(hGuards "+j+" (by omega))");
  });
  has("physical.guarded_projection",b,"have hDetails := hPhysical.2.2.2.2.2");
  const details=seq(guarded.result,2),ret=seq(details[0],10),growDetails=seq(details[1],9);
  const returnNames=["_hS14","_hV14","hSB15","hVB15","hDL15","hUL15","hRL15","hSL15","hVL15","hModes"];
  has("physical.return_unpack",norm(b),norm("obtain ⟨"+returnNames.join(",")+"⟩ := hReturn"));
  const expectedRet=["ss 14=9","vv 14=9","backCarry ss ((U+3)+1) 15=0","backCarry vv ((U+3)+1) 15=0","carry dd 15=1","carry uu 15=0","carry rr 15=1","carry ss 15=1","carry vv 15=1"];
  expectedRet.forEach((x,j)=>same("physical.return_port."+returnNames[j],X.subst(ret[j],frameMap),x));
  const gdNames=["_hF14Choice","_hAChoice","hEForm","hDForm","hARef","hERef","hALow","hELow","hFCarry"];
  has("physical.growing_unpack",norm(b),norm("obtain ⟨"+gdNames.join(",")+"⟩ := hDetails.2"));
  const gdExpected=["ff 14=2 ∨ ff 14=3 ∨ ff 14=11 ∨ ff 14=12","aa 14=7 ∨ aa 14=8","ee 14=aa 14+9","dd 14=aa 14+5","backCarry aa (U+1) 14=0","backCarry ee (U+2) 14=1","carry aa 15=0","carry ee 15=1","carry ff 15=backCarry ff U 14"];
  gdExpected.forEach((x,j)=>same("physical.growing_port."+gdNames[j],X.subst(growDetails[j],frameMap),x));

  const backBoundSig=H.signature(F.foundation,"backCarry_bounded"),
    backEqSig=H.signature(F.foundation,"back_column_equation"),
    lowBoundSig=H.signature(F.foundation,"carry_bounded"),
    lowEqSig=H.signature(F.foundation,"column_equation"),
    growingEqSig=H.signature(F.foundation,"next_column_overflow_interior");
  apps.push(application("call.Fback15_bound",b,"backCarry_bounded",backBoundSig,["ff","U","15","hAdmF.2.2.1"]));
  for(const i of [14,13]){
    const start=b.indexOf("  have hFEq"+i),end=b.indexOf("\n  have ",start+5),frag=b.slice(start,end);
    apps.push(application("call.Fback_equation."+i,frag,"back_column_equation",backEqSig,["ff","U",String(i),"hAdmF.2.2.2.1","(by omega)"]));
    has("normalization.Fback_equation."+i,b,"change backOutput ff U "+i+"+10*backCarry ff U "+i+"=\n    ff "+i+"+backCarry ff U "+(i+1)+" at hFEq"+i);
  }
  const lowApp=application("call.Flow13_bound",b,"carry_bounded",lowBoundSig,["ff","U","hAdmF.2.2.1"]);
  same("call.Flow13_bound.returned_forall",lowBoundSig.result,"∀ i, i≤L → carry q i≤1");
  eq("call.Flow13_bound.all_five_arguments",argsAt(b,"carry_bounded",5),["ff","U","hAdmF.2.2.1","13","(by omega)"]);
  apps.push({...lowApp,returned_arguments:[{binder:"i",type:"Nat",argument:"13"},{binder:"hi",type:"13≤U",argument:"(by omega)"}],total_arguments:5});
  apps.push(application("call.Flow13_equation",b,"column_equation",lowEqSig,["ff","13"]));
  has("normalization.Flow13_equation",b,"change output ff 13+10*carry ff 14=ff 13+carry ff 13 at hFLEq13");
  apps.push(application("call.Fgrow14_equation",b,"next_column_overflow_interior",growingEqSig,["ff","U","14","(by decide)","(by omega)","hAdmF.2.2.2.1","hFG"]));
  has("normalization.Fgrow14_mirror",b,"have hIndex : U-14+1=U-13 := by omega\n  rw [hIndex] at hFA14");
  has("normalization.Fgrow14",b,"change aa 14+10*(carry ff 15+backCarry ff U 13)=\n    ff 14+ff 13+carry ff 14+backCarry ff U 14 at hFA14");
  for(const [label,t]of [["hF13Value","ff 13=5"],["hF14Value","ff 14=2"],["hFRef","backCarry ff U 14=0"],["hFCarryExact","carry ff 15=backCarry ff U 14"],["hFLow","carry ff 15=0"],["hFBack13","backCarry ff U 13=0"],["hFLow14","carry ff 14=0"],["hAValue","aa 14=7"],["hEExact","ee 14=aa 14+9"],["hDExact","dd 14=aa 14+5"],["hEValue","ee 14=16"],["hDValue","dd 14=12"]])same("proof.typed."+label,typedHave(label),t);
  const modes=X.split(ret[9],"∨"),twelve=seq(modes[0],9).map(x=>X.subst(x,frameMap)),thirteen=seq(modes[1],9).map(x=>X.subst(x,frameMap));
  const modeExpected="qq 14=3 ∧ carry qq 15=0 ∧ backCarry dd (U+3) 15=0 ∧ backCarry uu (U+3) 15=1 ∧ backCarry rr (U+3) 15=1";
  same("mode.target",typedHave("hMode"),modeExpected);
  [3,8,4,5,6].forEach((i,j)=>dsame("mode.actual_field."+j,twelve[i],seq(modeExpected,5)[j]));
  dsame("mode.other_D",thirteen[0],"dd 14=13");
  has("mode.complete_split",b,"rcases hModes with hTwelve | hThirteen");
  has("mode.selected_construct",b,"exact ⟨hQ14,hQL15,hDB15,hUB15,hRB15⟩");
  has("mode.rejected_same_D",b,"change dd 14=13 at hBad");
  const guard15="_root_.Direct196Nongrowth.DoubleLowGuard (ss 15) (carry ss 15+carry ss ((U+3)+1-1-15)) (carry vv 15+carry vv ((U+3)+1-1-15))";
  same("guard15.same_rows",typedHave("hGuard15"),guard15);
  has("guard15.internally_supplied",b,"hGuards 15 (by omega)");
  same("guard15.current_low",typedHave("hSLow15"),"carry ss 15=1");
  has("guard15.low_from_retained",b,"have hSLow15 : carry ss 15=1 := hSL15");
  same("guard15.residue_target",typedHave("hResidue15"),"ss 15%5≠2 ∧ ss 15%5≠3");
  has("guard15.complete_fourway",b,"rcases hGuard15 with hZero | hOne | hTwo | hFour <;> omega");
  has("guard15.actual_definition",F.double,"(a % 5 = 2 ∧ s = 0 ∧ t ≤ 1)");
  const sharedArgs=["dd","uu","rr","qq","ss","vv","(U+3)","15","hDA","hUA","hRA","hQA","hSA","hVA","(by decide)","(by omega)","hDNG","hUNG","hRNG","hQG","hSNG","(fun _ _ => rfl)","(fun _ _ => rfl)","(fun _ _ => rfl)","(fun _ _ => rfl)","(fun _ _ => rfl)","⟨hDL15,hUL15,hRL15,hSL15,hVL15⟩","⟨hSB15,hVB15⟩","(Or.inl hMode)","hResidue15"];
  apps.push(application("call.shared30",b,"HighSeventeenReflectedOneZeroOneFuture.after_twelve_thirteen_guarded_profiles",sharedSig,sharedArgs));
  const sharedTypes=Object.fromEntries(H.binders(sharedSig.header,"after_twelve_thirteen_guarded_profiles").map(x=>[x.name,X.subst(x.type,sharedMap)]));
  for(const [n,t]of [["hLow","carry dd 15=1 ∧ carry uu 15=0 ∧ carry rr 15=1 ∧ carry ss 15=1 ∧ carry vv 15=1"],["hBack","backCarry ss ((U+3)+1) 15=0 ∧ backCarry vv ((U+3)+1) 15=0"],["hResidue","ss 15%5≠2 ∧ ss 15%5≠3"]])dsame("shared.actual_premise."+n,sharedTypes[n],t);
  const smode=X.split(sharedTypes.hMode,"∨");dsame("shared.mode_left_actual",smode[0],modeExpected);
  same("shared.room",sharedTypes.hRoom,"15+1<(U+3)");
  const maps=[["hDU","uu","dd","(U+3)"],["hUR","rr","uu","(U+3)"],["hRQ","qq","rr","(U+3)"],["hQS","ss","qq","(U+3)"],["hSV","vv","ss","((U+3)+1)"]];
  for(const[n,out,q,w]of maps){
    has("shared.definitional_map."+n,expectedLets.join("\n"),"let "+out+" := nextColumns "+q+" "+w);
    same("shared.actual_map_type."+n,sharedTypes[n],"∀ j, j<"+(n==="hSV"?"(U+3)+1":"(U+3)")+" → nextColumns "+q+" "+w+" j="+out+" j");
  }
  const drange=implications(X.project(sharedSig.result,[2,2,2,2,2,1]),1);
  dsame("shared.selected_q_guard",X.subst(drange.guards[0],sharedMap),"qq 14=3");
  dsame("shared.selected_D_lower",X.subst(X.project(drange.result,[1]),sharedMap),"7≤dd 15");
  dsame("shared.selected_D_upper",X.subst(X.project(drange.result,[2,1]),sharedMap),"dd 15≤8");
  has("shared.correct_range_projection",b,"have hDRange := hForward.2.2.2.2.2.1 hMode.1");
  same("growing.D_choice",typedHave("hDChoice"),"dd 15=7 ∨ dd 15=8");
  const growArgs=["ff","aa","ee","dd","U","15","hAdmF","hAA","hEA","(by decide)","(by omega)","hFG","hAG","hEG","rfl","rfl","rfl","⟨hF14Value,hAValue,hEValue⟩","⟨hFLow,hALow,hELow⟩","⟨hFRef,hARef,hERef⟩","hDChoice","⟨hFLower,hFUpper⟩"];
  apps.push(application("call.growing22",b,"HighSeventeenOneTwoNineTen.three_growing_two_small_nine_ten",growSig,growArgs));
  const growTypes=Object.fromEntries(H.binders(growSig.header,"three_growing_two_small_nine_ten").map(x=>[x.name,X.subst(x.type,growMap)]));
  for(const[n,t]of [["hf","Admissible U ff"],["ha","Admissible (U+1) aa"],["he","Admissible (U+2) ee"],["hi0","0<15"],["hi","15<U"],["hFG","carry ff U=1"],["hAG","carry aa (U+1)=1"],["hEG","carry ee (U+2)=1"],["hFA","nextColumns ff U 15=aa 15"],["hAE","nextColumns aa (U+1) 15=ee 15"],["hED","nextColumns ee (U+2) 15=dd 15"],["hPrev","ff 14=2 ∧ aa 14=7 ∧ ee 14=16"],["hLow","carry ff 15=0 ∧ carry aa 15=0 ∧ carry ee 15=1"],["hBackPrev","backCarry ff U 14=0 ∧ backCarry aa (U+1) 14=0 ∧ backCarry ee (U+2) 14=1"],["hD","dd 15=7 ∨ dd 15=8"],["hF","3≤ff 15 ∧ ff 15≤10"]])dsame("growing.actual_premise."+n,growTypes[n],t);
  const growCases=X.project(growSig.result,[2,2,2]);let gr=growCases,rows=[];for(let j=0;j<2;j++){const q=X.split(gr,"∨");rows.push(q[0]);gr=q[1];}rows.push(gr);
  [9,9,10].forEach((value,j)=>dsame("growing.correlated_F_case."+j,X.subst(X.project(rows[j],[1]),growMap),"ff 15="+value));
  has("growing.complete_case_split",b,"rcases hPoint.2.2.2 with hNineLow | hNineHigh | hTen");
  has("growing.first_nine",b,"exact Or.inl hNineLow.1");has("growing.second_nine",b,"exact Or.inl hNineHigh.1");has("growing.ten",b,"exact Or.inr hTen.1");
  ck("proof.whole_final_tuple",b.trimEnd().endsWith("exact ⟨hFChoice,hOlder,hPoint,hForward⟩"));
  same("ledger.domain",ledger.domain,cs.binders);same("ledger.new_result",ledger.extra,split[1]);
  eq("ledger.same_witnesses",ledger.same_witnesses,["j","k","m","w","J","K","N","Q","matchedStop"]);
  eq("ledger.no_new_premise",ledger.new_actual_premises,[]);eq("ledger.no_new_guard",ledger.new_future_guards,[]);
  eq("ledger.indices",[ledger.older_index,ledger.growing_index],[13,15]);
  const metadata=JSON.parse(F.metadata),status=JSON.parse(F.status);
  eq("metadata.source",metadata.source.git_blob,U.pin(s).git_blob);eq("metadata.audit",metadata.audit.git_blob,U.pin(a).git_blob);
  same("metadata.complete_public_type",metadata.endpoints[0].complete_type,"∀ "+cs.binders+", "+cs.result);
  same("metadata.complete_expanded_audit",metadata.endpoints[0].expanded_audit_type,ax.sig.result);
  eq("status.original_author_counts",[status.author.checks,status.author.findings],[133,16]);
  eq("status.unchanged_source_edits",status.history.source_corrections,0);
  eq("status.unchanged_audit_edits",status.history.audit_corrections,0);
  eq("scope.no_native",status.execution.native,0);
  for(const bad of[/\bsorry\b/,/\badmit\b/,/\bnative_decide\b/,/^axiom\s/m])ck("source.no_escape."+bad,!bad.test(s));
  for(const key of ["olderIndependentReproduction","growingIndependentReproduction","growingRepairReproduction","sharedIndependentReproduction","allguardsIndependentReproduction","frameIndependentReproduction","frameParentIndependentReproduction","parentIndependentReproduction","priorActualIndependentReproduction"]){
    const R=JSON.parse(F[key]);eq("reuse."+key+".status",R.status,"PASS_SOURCE_ONLY_UNCOMPILED");
  }
  const parentPeer=JSON.parse(F.parentIndependentReproduction),olderPeer=JSON.parse(F.olderIndependentReproduction),growPeer=JSON.parse(F.growingIndependentReproduction),repairPeer=JSON.parse(F.growingRepairReproduction),priorPeer=JSON.parse(F.priorActualIndependentReproduction),frameParentPeer=JSON.parse(F.frameParentIndependentReproduction);
  eq("reuse.parent460",parentPeer.review.checks,460);eq("reuse.older792",olderPeer.review.checks,792);
  eq("reuse.growing738",growPeer.review.checks,738);eq("reuse.repair326",repairPeer.review.checks,326);
  eq("reuse.private452",priorPeer.review.checks,452);eq("reuse.physical950",frameParentPeer.checks,950);
  eq("reuse.physical12.source",frameParentPeer.source_scope.physical.git_blob,U.pin(F.frameParentSource).git_blob);
  eq("scope.parent_e80a_unpromoted",I.dependency_qualification.inherited.parent.independent_receipt_held,false);
  has("scope.support195_pending",I.dependency_qualification.inherited.support195.status,"AUTHOR146+16");
  has("scope.growing22_timeout",I.dependency_qualification.growing22_history,"stalled declaration UNKNOWN");
  eq("scope.shared_later_custody_not_reviewed",I.dependency_qualification.shared30_later.native_evidence_reviewed,false);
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


  prove("new_clock_room_internal",["16≤N","L=N+4","L=Z","2*Z≤t+7"],"8≤t");
  prove("new_width16_contradiction",["N=16","U=N+1","F2=13","F14=2","F2=F14"],"0=1");
  prove("new_strict_room_all_needed",["16<N","U=N+1"],"13+3<N ∧ 15<U ∧ 16<U+3 ∧ 13≤U ∧ 9≤U ∧ 14<U");
  for(const shift of [4,5,6,7,8])prove("canonical_time_"+shift,["t=a+"+shift],"a+1+"+(shift-1)+"=t");
  for(const value of [3,12,13])prove("new_F12_case_exclusion_"+value,["F12=4","F12="+value],"0=1");
  prove("new_F14_reflected_zero",["B15≤1","O14+10*B14=2+B15"],"B14=0");
  prove("new_F15_low_zero",["L15=B14","B14=0"],"L15=0");
  prove("new_F13_reflected_zero",["O13+10*B13=5+B14","B14=0"],"B13=0");
  prove("new_F14_low_zero",["L13≤1","O13+10*L14=5+L13"],"L14=0");
  prove("new_A14_seven",["A14+10*(L15+B13)=F14+F13+L14+B14","F14=2","F13=5","L15=0","B13=0","L14=0","B14=0"],"A14=7");
  prove("new_E14_sixteen",["A14=7","E14=A14+9"],"E14=16");
  prove("new_D14_twelve",["A14=7","D14=A14+5"],"D14=12");
  prove("new_mode13_exclusion",["D14=12","D14=13"],"0=1");
  prove("new_D15_disjunction",["7≤D15","D15≤8"],"D15=7 ∨ D15=8");
  prove("new_actual_guard15_remainders",["S=1+H","Z=0 ∨ Z=1 ∨ (Z=2 ∧ S=0) ∨ Z=4"],"Z=0 ∨ Z=1 ∨ Z=4");
  prove("new_final_F15_union",["F=9 ∨ F=9 ∨ F=10"],"F=9 ∨ F=10");
  findings.push(
    {id:"scope",statement:"Focused new61c composition only. Parent460, older792, growing738/repair326, shared2702, allguards175, frame237 and physical950 are reused without executing prior checkers or producers."},
    {id:"callers",statement:"All24 original caller arguments and canonical c/b/f/a/e/d times remain literal. New six branch equalities and future Palindrome are conclusion-side."},
    {id:"whole_parent",statement:"The complete6b39 source return and expanded imported audit invert exactly after removing the new palindrome-side conjunct."},
    {id:"same_witnesses",statement:"The original j/k/m/w,J/K/N/Q and matchedStop are unpacked once and returned unchanged, including all rich, midpoint, interval and selected-frame fields."},
    {id:"same_maps",statement:"Five canonical transitions at t−8 through t−3 yield the SAME M→K→J→C→B→F maps and widths; only M grows. The growing map remains valid up to N+1, and its supplied older30 restriction to N is justified."},
    {id:"time_room",statement:"The existing width bound and L=N+4 derive 8≤t internally. Every actual time subtraction is justified under that room."},
    {id:"older_ports",statement:"The exact retained one-arm record supplies M12=4/13 and lower K/J/C/B13=1/0/1/0. F12=4 selects the correlated reflected bits0/1/1/0; all other listed F12 cases contradict the same equality."},
    {id:"strict_width",statement:"N≥16 is inherited. N=16 would give U=17 and symmetry F2=F14, contrary to the original prefix F2=13 and current F14=2. Thus16<N is internal."},
    {id:"older30",statement:"All30 arguments are supplied on SAME rows at13. Its complete result, including3≤F15≤10, is preserved in the new conclusion."},
    {id:"prefix_frame",statement:"The SAME nine interval supplies F6=9, and the retained prefix6 yields prefix7. Exact physical7 provides all actual admissibilities and F/A/E growing, D/U/R nongrowing, Q growing and S nongrowing clocks."},
    {id:"full12",statement:"The reviewed five/fourteen physical12 is selected through its F13=5 arm. Existing actual guards7/8/10/11/13 supply its complete conditional return, with no extra caller premise."},
    {id:"new_forward_values",statement:"Actual low/back equations at13/14 derive F-back14=0, F-low15=0, F-back13=0, F-low14=0 and A14=7. Retained E=A+9 and D=A+5 then give E14=16,D14=12."},
    {id:"mode_selection",statement:"D14=12 selects the exact Q14=3/current Q-low15=0/D-U-R-back15=0/1/1 mode. The D14=13 alternative is excluded on the same row."},
    {id:"actual_guard15",statement:"Allguards7 supplies the actual S15 guard. Since S-low15=1, residue2's inlet-sum0 arm is impossible; residue3 is absent from the full guard. No residue guard is added publicly."},
    {id:"shared30",statement:"All30 explicit arguments use SAME D/U/R/Q/S/V at15 and five definitional nextColumns maps. The entire eight-profile return is retained; Q14=3 gives D15=7 or8."},
    {id:"growing22",statement:"All22 explicit arguments use SAME F/A/E/D at15, previous values2/7/16, lower001 and reflected previous001. All three correlated rows remain; their F15 fields give9 or10."},
    {id:"audit",statement:"The fully expanded universal imported audit retains all24 arguments, the complete parent, all new result fields and a complete qualified application."},
    {id:"visibility",statement:"The five local canonical helpers are literal copies of the reviewed406c helpers. Public Foundation and PrefixObstruction APIs are checked in their exact source context; no imported private helper is invoked."},
    {id:"coverage",statement:I.dependency_qualification.meaning,details:I.dependency_qualification.inherited},
    {id:"native_history",statement:I.dependency_qualification.growing22_history,shared30_later:I.dependency_qualification.shared30_later},
    {id:"limits",statement:"PASS_SOURCE_ONLY_UNCOMPILED for this exact composition. No Lean/native/runtime/object admission, actual196 occurrence, full parent closure, search or old suite replay is claimed."}
  );
  return{schema:"p196.independent.one-five-two-actual24.report.v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",
    scope:"NEW_ACTUAL24_COMPOSITION_WITH_EXPLICIT_ANCESTOR_QUALIFICATIONS",
    source:U.pin(s),audit:U.pin(a),parent_source:U.pin(p),parent_audit:U.pin(pa),
    check_count:checks.length,finding_count:findings.length,
    counts:{full_endpoints:1,explicit_arguments:24,complete_calls:apps.length,projections:projections.length,universal_implications:mathChecks.length,counterexample_clauses:mathChecks.reduce((n,x)=>n+x.runs.length,0)},
    checks,findings,applications:apps.map(x=>({...x,return_type:x.return_type.length>12000?{pin:U.pin(x.return_type),complete_type_in_input:true}:x.return_type})),
    parent_projections:projections.map(x=>({...x,type:x.type.length>12000?{pin:U.pin(x.type),complete_type_in_input:true}:x.type})),
    full_public_type:cs.type,mathematical_certificates:mathChecks,reused_scopes:I.reuse,
    dependency_qualification:I.dependency_qualification,reviewer_corrections:2,source_corrections:0,execution:I.execution};
}
