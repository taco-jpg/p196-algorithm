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
function reviewCutEightSixteenActual24(I){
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
    return{call:name,arguments:bs.map((b,i)=>({position:i+1,name:b.name,type:b.type,argument:got[i]})),return_type_pin:U.pin(signature.result)};
  }

  function seq(s,n){const out=[];for(let i=0;i<n-1;i++){const p=X.split(s,"∧");out.push(X.strip(p[0]));s=p[1];}out.push(X.strip(s));return out;}
  function peelLets(s){const lets=[];s=s.trim();while(s.startsWith("let ")){const end=s.indexOf("\n");if(end<0)throw Error("Unterminated let");lets.push(s.slice(0,end).trim());s=s.slice(end+1).trim();}return{lets,rest:s};}
  function implications(s,n){const guards=[];for(let i=0;i<n;i++){const z=X.split(s,"→");guards.push(X.strip(z[0]));s=z[1];}return{guards,result:X.strip(s)};}
  function psig(s,n){return H.signature(H.block(s,n).replace(/^private /,""),n);}
  function span(s,a,b){const x=s.indexOf(a),y=s.indexOf(b,x);if(x<0||y<x)throw Error("Missing span");return s.slice(x,y);}
  function specialized(s,i){s=X.subst(s,{i:String(i)});for(let j=0;j<3;j++)s=s.replace(/\((\d+)\s*([+-])\s*(\d+)\)/g,(_,a,op,b)=>String(op==="+"?Number(a)+Number(b):Math.max(Number(a)-Number(b),0)));return s;}



  function oneReplace(s,from,to,id){eq(id+".count",s.split(from).length-1,1);return s.replace(from,to);}
  function existsPart(s){s=X.strip(s);if(!s.startsWith("∃ "))throw Error("Missing existential");const p=X.split(s.slice(2),",");return{binders:p[0],result:X.strip(p[1])};}
  function contract(s){const base=X.project(s,[1]),outer=implications(X.project(s,[2]),3),ex=existsPart(outer.result),fields=seq(ex.result,12),inner=implications(fields[11],3),stop=existsPart(inner.result),stopFields=seq(stop.result,8),pal=implications(stopFields[7],1);return{base,outer,ex,fields,inner,stop,stopFields,pal,palText:stopFields[7]};}
  function defNorm(s){s=s.replace(/\((columnSum\s+[a-z]\s+[A-Z])\)/g,"$1");for(let j=0;j<4;j++)s=s.replace(/\((\d+)\s*([+-])\s*(\d+)\)/g,(_,a,o,b)=>String(o==="+"?+a + +b:Math.max(+a - +b,0)));return norm(s);}
  function dsame(id,a,b){eq(id,defNorm(a),defNorm(b));}
  function proj(id,s,path,expected){const t=X.project(s,path);if(expected!==undefined)dsame(id,t,expected);projections.push({id,path,type:t});return t;}
  function forallPart(ex){const sig=H.signature(ex,"",true),r=X.strip(sig.result);ck("audit.is_universal."+sig.result.length,r.startsWith("∀ "));const z=X.split(r.slice(2),",");return{sig,binders:z[0],result:z[1]};}
  function typedHave(label){const start=b.indexOf("have "+label+" :");if(start<0)throw Error("Missing typed "+label);const q=b.indexOf(":",start),end=b.indexOf(":=",q);return b.slice(q+1,end).trim();}

  const apps=[],projections=[],mathChecks=[];
  for(const[k,v]of Object.entries(I.files)){
    eq("input."+k+".identity",U.pin(v.raw),v.pin);F[k]=v.raw;
  }
  const s=F.source,a=F.audit,p=F.parentSource,pa=F.parentAudit,
    name="actual196_older_third_cut_eight_sixteen_free_ports",
    oldName="actual196_older_third_seventeen_one_five_two",
    mod="P196.Direct196Nongrowth.ActualElevenOlderThirdCutEightSixteenFreePorts",
    oldMod="P196.Direct196Nongrowth.ActualElevenOlderThirdSeventeenOneFiveTwo",
    cs=H.signature(s,name),ps=H.signature(p,oldName),b=body(s,name),pb=body(p,oldName),
    ledger=JSON.parse(F.ledger),status=JSON.parse(F.status),peer=JSON.parse(F.parentIndependentReproduction);
  eq("selection.source",U.pin(s).git_blob,"1aec83935de7fcf74d795ec68c81ff88298623ee");
  eq("selection.audit",U.pin(a).git_blob,"b5ebe778976eec25aa42531f3a7d539a09efbc8d");
  eq("selection.parent",U.pin(p).git_blob,"61c925535fe09f36184774aa1c1b340b774495d2");
  eq("parent.peer.status",peer.status,"PASS_SOURCE_ONLY_UNCOMPILED");
  eq("parent.peer.exact_source",peer.source,U.pin(p));eq("parent.peer.exact_audit",peer.audit,U.pin(pa));
  eq("parent.peer.scope",[peer.review.checks,peer.review.findings],[902,21]);
  eq("parent.peer.no_replay",I.reuse.parent.replayed,false);
  const names="t c b f a e d C B U V W L r hc hb hf ha he hd hL hr0 hr1 hcurrent".split(" "),
    bs=H.binders(cs.header,name),pbs=H.binders(ps.header,oldName);
  eq("domain.arity",bs.length,24);eq("domain.names",bs.map(x=>x.name),names);
  eq("domain.whole_literal",cs.binders,ps.binders);eq("domain.all_types_literal",bs,pbs);
  same("domain.ledger_whole",cs.binders,ledger.domain);
  eq("public.inventory",publics(s),[name]);
  eq("imports.exact",imports(s),[oldMod,
    "P196.Direct196Nongrowth.GroupThreeMatchedSevenThreeFourSixteenZeroNoEighteen",
    "P196.Direct196Nongrowth.GroupThreeCutEightActualThreeFourSixteenZeroNoSeventeen",
    "P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"]);
  eq("imports.no_rejected198",imports(s).some(x=>/ThreeFourSixteenZeroFollowing|Rejected198/.test(x)),false);
  const helpers=["same_canonical_next_columns","same_canonical_next_width","same_actual_previous_step","equal_next_width_carry_zero","growing_next_width_carry_one"];
  eq("private.inventory",privates(s),helpers);
  for(const n of helpers)eq("private.literal_reviewed_parent."+n,H.block(s,n),H.block(p,n));
  eq("options.literal",s.match(/^set_option.*$/gm),p.match(/^set_option.*$/gm));
  eq("openings.literal",s.match(/^open .*$/gm),p.match(/^open .*$/gm));
  has("namespace.current",s,"namespace "+mod);has("namespace.close",s,"end "+mod);
  ck("source.no_undefined_or_proof_holes",!/\b(undefined|sorry|admit|native_decide|axiom)\b/.test(s));
  const pc=contract(ps.result),cc=contract(cs.result);
  eq("return.entire_parent_first",cc.base,pc.base);
  eq("return.outer_guards",cc.outer.guards,pc.outer.guards);
  same("return.outer_guard_values",cc.outer.guards.join("→"),"r=6 → columnSum d L 5=14 → wordPrefix (columnSum c C) 5=[4,14,2,16,8]");
  eq("return.same_witness_binders",cc.ex.binders,pc.ex.binders);
  same("return.witness_binders",cc.ex.binders,"(j k m w : Nat → Nat) (J K N Q : Nat)");
  const tuple=["Canonical (orbit 196 (t-6)) j J","Canonical (orbit 196 (t-7)) k K","Canonical (orbit 196 (t-8)) m N","Canonical (orbit 196 (t-11)) w Q","J=N+1","K=N+1","C=N+1","B=N+1","U=N+1","L=N+4","wordPrefix (columnSum f U) 5=[18,16,13,5,17]"];
  tuple.forEach((v,i)=>{same("return.SAME_field."+i,cc.fields[i],v);eq("return.literal_field."+i,cc.fields[i],pc.fields[i]);});
  eq("return.inner_guards",cc.inner.guards,pc.inner.guards);
  same("return.inner_guard_values",cc.inner.guards.join("→"),"columnSum m N 1=11 → wordPrefix (columnSum w Q) 6=[1,6,8,5,6,14] → columnSum f U 5=6");
  eq("return.same_stop_binder",cc.stop.binders,pc.stop.binders);eq("return.stop_name",cc.stop.binders,"matchedStop");
  for(let j=0;j<7;j++)eq("return.complete_stop_field."+j,cc.stopFields[j],pc.stopFields[j]);
  eq("return.palindrome_guard",cc.pal.guards,pc.pal.guards);
  same("return.palindrome_clock",cc.pal.guards[0],"Palindrome (orbit 196 (t+7))");
  const split=X.split(cc.pal.result,"∧"),extra=implications(split[1],6),aliases=peelLets(extra.result),tail=implications(aliases.rest,4),results=seq(tail.result,3),zero=implications(results[2],1),zeroFields=seq(zero.result,3);
  eq("return.entire_previous_pal_consequence",X.strip(split[0]),pc.pal.result);
  same("return.ledger_delta",split[1],ledger.extra);
  const guards=["matchedStop=8","columnSum f U 8=10","columnSum f U 9=7","columnSum f U 11=3","columnSum f U 12=2","columnSum f U 13=15"];
  guards.forEach((v,j)=>same("return.new_guard."+j,extra.guards[j],v));
  const expectedAliases=["let cutF := columnSum f U","let cutA := nextColumns cutF U","let cutE := nextColumns cutA (U+1)","let cutD := nextColumns cutE (U+2)","let cutU := nextColumns cutD (U+3)","let cutR := nextColumns cutU (U+3)","let cutQ := nextColumns cutR (U+3)","let cutS := nextColumns cutQ (U+3)"];
  eq("return.alias_count",aliases.lets.length,8);
  aliases.lets.forEach((v,j)=>{same("return.SAME_alias."+j,v,expectedAliases[j]);has("proof.SAME_alias."+j,b,expectedAliases[j]);});
  ["backCarry cutR (U+3) 13=1","cutS 13=0","columnSum f U 14=4","columnSum f U 15=16"].forEach((v,j)=>same("return.later_guard."+j,tail.guards[j],v));
  same("return.F16_set",results[0],"columnSum f U 16=0 ∨ columnSum f U 16=1 ∨ columnSum f U 16=2 ∨ columnSum f U 16=3 ∨ columnSum f U 16=6 ∨ columnSum f U 16=7");
  same("return.zero_conditional",zero.guards[0],"columnSum f U 16=0");
  same("return.F17_lower",zeroFields[0],"9≤columnSum f U 17");
  same("return.F17_upper",zeroFields[1],"columnSum f U 17≤16");
  eq("return.exact_parent_inverse",oneReplace(cs.result,"("+cc.palText+")",pc.palText,"source.result_inverse"),ps.result);
  const aes=auditExamples(a),pas=auditExamples(pa);eq("audit.count",aes.length,1);eq("audit.parent_count",pas.length,1);
  const ax=forallPart(aes[0]),px=forallPart(pas[0]),ac=contract(ax.result),pac=contract(px.result);
  same("audit.full24_domain",ax.binders,cs.binders);eq("audit.parent_domain_literal",ax.binders,px.binders);
  eq("audit.old_pal_literal",X.project(ac.pal.result,[1]),pac.pal.result);
  same("audit.new_delta",X.project(ac.pal.result,[2]),split[1]);
  eq("audit.complete_parent_inverse",oneReplace(ax.result,"("+ac.palText+")",pac.palText,"audit.result_inverse"),px.result);
  let rebuilt=pa.split(oldMod).join(mod).split(oldName).join(name);
  rebuilt=oneReplace(rebuilt,pac.palText,"("+ac.palText+")","audit.raw_inverse");eq("audit.whole_raw_reconstruction",rebuilt,a);
  same("audit.full_application",aes[0].slice(ax.sig.header.length),":= by intro "+names.join(" ")+" exact "+mod+"."+name+" "+names.join(" "));
  has("audit.axioms_request",a,"#print axioms "+mod+"."+name);
  apps.push(application("call.parent24",b,"ActualElevenOlderThirdSeventeenOneFiveTwo."+oldName,ps,names));
  const prefixStop="  intro hStop hF8 hF9 hF11 hF12 hF13";
  const parentPrefixEnd=pb.indexOf("  intro hF17 hF9 hF11One hF12Four hF13Five hF14Two");
  const newPrefix=b.slice(0,b.indexOf(prefixStop));
  let oldPrefix=pb.slice(0,parentPrefixEnd).replace("ActualElevenOlderThirdSeventeenNoTwelve.actual196_older_third_seventeen_thirteenth_not_twelve","ActualElevenOlderThirdSeventeenOneFiveTwo."+oldName);
  eq("proof.SAME_witness_reuse_prefix",newPrefix,oldPrefix);
  has("proof.new_guard_intro",b,prefixStop);
  const recordRaw=proj("parent.stop_record",pc.pal.result,ledger.paths.record),
    rec=implications(recordRaw,1),recordFields=seq(rec.result,4),carryFields=seq(recordFields[0],11),
    ten=implications(recordFields[3],1);
  same("parent.record_guard",rec.guards[0],"matchedStop=8");
  has("proof.record_projection",b,"hExisting"+ledger.paths.record.map(x=>"."+x).join("")+" hStop");
  const carryNames=["_hK8","_hJ8","_hC8","_hB8","hF8Form","hKL9","hJL9","hCL9","hBL9","hKB9","hJB9"];
  const carryExpected=["columnSum k K 8=6","columnSum j J 8=13","columnSum c C 8=7","columnSum b B 8=15+backCarry (columnSum c C) (N+1) 9","columnSum f U 8=10+2*backCarry (columnSum c C) (N+1) 9+backCarry (columnSum b B) (N+1) 9","carry (columnSum k K) 9=0","carry (columnSum j J) 9=1","carry (columnSum c C) 9=0","carry (columnSum b B) 9=1","backCarry (columnSum k K) (N+1) 9=0","backCarry (columnSum j J) (N+1) 9=1"];
  carryExpected.forEach((v,j)=>dsame("parent.record_field."+carryNames[j],carryFields[j],v));
  has("proof.record_unpack",norm(b),norm("obtain ⟨"+carryNames.join(",")+"⟩ := hStopRecord.1"));
  dsame("parent.ten_guard",ten.guards[0],guards[1]);
  proj("parent.ten_K",ten.result,[1],"columnSum k K 9=5");
  proj("parent.ten_M",ten.result,[2,2,1],"columnSum m N 9=5+9*backCarry (columnSum m N) N 9");
  same("proof.hMatched_type",typedHave("hMatched"),"columnSum m N 9=columnSum k K 9+9*backCarry (columnSum m N) N 9");
  const f10=implications(proj("parent.F10_consequence",pc.pal.result,ledger.paths.F10),3);
  f10.guards.forEach((v,j)=>same("parent.F10_guard."+j,v,guards[j]));
  proj("parent.F10_value",f10.result,[2,2,1],"columnSum f U 10=18");
  has("proof.F10_projection",b,"(hExisting"+ledger.paths.F10.map(x=>"."+x).join("")+" hStop hF8 hF9).2.2.1");
  same("proof.current_low_tuple",typedHave("hLow"),carryExpected.slice(5,9).join("∧"));
  const backExpected=[carryExpected[9],carryExpected[10],"backCarry (columnSum c C) (N+1) 9=0","backCarry (columnSum b B) (N+1) 9=0"];
  same("proof.current_back_tuple",typedHave("hBack"),backExpected.join("∧"));
  has("proof.low_assembly",b,"⟨hKL9,hJL9,hCL9,hBL9⟩");has("proof.back_assembly",b,"⟨hKB9,hJB9,hCB9,hBB9⟩");
  same("stop.prefixSix",pc.stopFields[3],"[columnSum f U 0,columnSum f U 1,columnSum f U 2,columnSum f U 3,columnSum f U 4,columnSum f U 5]=[18,16,13,5,17,6]");
  same("stop.nine_interval",pc.stopFields[4],"∀ i,6≤i → i<matchedStop → columnSum f U i=9");
  same("stop.strict_Froom",pc.stopFields[5],"2*matchedStop<U");
  const valueNames=["hZero","hOne","hTwo","hThree","hFour","hFive"],vals=[18,16,13,5,17,6];
  valueNames.forEach((n,j)=>{same("prefix.exact_"+j,typedHave(n),"columnSum f U "+j+"="+vals[j]);const st=b.indexOf("have "+n+" :"),en=b.indexOf("\n  have ",st+5),frag=b.slice(st,en);eq("prefix.cons_count_"+j,(frag.match(/List.cons.inj/g)||[]).length,j+1);has("prefix.cons_origin_"+j,frag,"hPrefixSix");});
  has("prefix.six_nine",b,"hNine 6 (by decide) (by omega)");has("prefix.seven_nine",b,"hNine 7 (by decide) (by omega)");
  same("prefix.eight",typedHave("hPrefixEight"),"[columnSum f U 0,columnSum f U 1,columnSum f U 2,columnSum f U 3,columnSum f U 4,columnSum f U 5,columnSum f U 6,columnSum f U 7]=[18,16,13,5,17,6,9,9]");
  has("prefix.eight_proof",b,"simp only [hZero,hOne,hTwo,hThree,hFour,hFive,hSix,hSeven]");
  const admSig=H.signature(F.foundation,"canonical_admissible"),
    widthSig=H.signature(F.foundation,"numeric196_width_bounds"),agreeSig=H.signature(F.prefixObstruction,"canonical_columns_agree"),
    localMapSig=psig(s,"same_canonical_next_columns"),localWidthSig=psig(s,"same_canonical_next_width"),
    localStepSig=psig(s,"same_actual_previous_step"),localNGSig=psig(s,"equal_next_width_carry_zero"),localGSig=psig(s,"growing_next_width_carry_one");
  apps.push(application("call.width_bounds",b,"DecimalWidthGrowth.numeric196_width_bounds",widthSig,["t"]));
  apps.push(application("call.canonical_width",b,"DecimalPrefixObstruction.canonical_columns_agree",agreeSig,["(orbit 196 t)","d","z","L","Z","hd","hz"]));
  same("clock.width_bound_type",widthSig.result,"∃ e W, Canonical (Lychrel196.orbit 196 K) e W ∧ K+11≤4*W ∧ 2*W≤K+7");
  same("room.minimum_U",typedHave("hURoom"),"17≤U");
  same("clock.internal_time",typedHave("ht"),"8≤t");
  eq("proof.whole_reviewed_canonical_bridge",span(b,"  obtain ⟨z,Z,hz,_hLower,hUpper⟩","  have hStopRecord :="),span(pb,"  obtain ⟨z,Z,hz,_hLower,hUpper⟩","  have hOne := hBase."));

  const supplierSpec=[
    ["small42","GroupThreeMatchedSevenThreeFourSixteenSmall","matched_seven_three_four_sixteen_following_small",42,"a0cad3ade0db80717015b9b8368b79c6c0e5916b","9cbbf674b2612883031e50386565d246e55ab59f"],
    ["room19","GrowingZeroZeroSixteenFollowingSmall","fourteenth_four_following_room",7,"f3762d530309c6cfdc4d8e6cdbe4afff1ff846d9","8c568959e07cbd2b5b7607fd16665306d8c008ac"],
    ["free43","GroupThreeMatchedSevenThreeFourSixteenZeroFreePorts","matched_seven_three_four_sixteen_zero_free_ports",43,"add43420529c9ac20a96f7078c23779f643680d9","c884ce0bdcdef97c7fe10486d11a01541a332407"],
    ["future7","GroupThreeCutEightActualThreeFourSixteenZeroNoSeventeen","actual_eighth_ten_ninth_seven_three_four_sixteen_zero_not_seventeen",7,"b28950f320b270b495b84af16af5f649ad82f571","c0f6e4fc780783c2634c421b5d8b58c602962991"],
    ["no18","GroupThreeMatchedSevenThreeFourSixteenZeroNoEighteen","matched_seven_three_four_sixteen_zero_not_eighteen",44,"d72f7aef0e99762c12978e5c663fbe8ace030bd7","e7a1d8c4d18e9e9d5f03ba2d282b52dc9cc9070d"],
    ["room20","GrowingZeroZeroSixteenZeroNoEighteen","eighteen_following_room",6,"b8b3670a336814d20401009bbc82a2bc28e9570a","209476a3998a0d12197caf8747d5a7f80028fd64"]
  ], sigs={};
  for(const[k,mn,n,arity,sp,ap]of supplierSpec){
    const ss=F[k+"Source"],aa=F[k+"Audit"],sig=H.signature(ss,n),q=H.binders(sig.header,n),fq="P196.Direct196Nongrowth."+mn+"."+n;sigs[k]=sig;
    eq("supplier."+k+".source_pin",U.pin(ss).git_blob,sp);eq("supplier."+k+".audit_pin",U.pin(aa).git_blob,ap);
    eq("supplier."+k+".arity",q.length,arity);has("supplier."+k+".public_namespace",ss,"namespace P196.Direct196Nongrowth."+mn);
    const exs=auditExamples(aa).filter(z=>z.includes("@"+fq+" "));eq("supplier."+k+".audit_example",exs.length,1);
    const axx=H.signature(exs[0],"",true);
    same("supplier."+k+".full_binders",axx.binders,sig.binders);same("supplier."+k+".full_result",axx.result,sig.result);
    same("supplier."+k+".full_applied_audit",exs[0].slice(axx.header.length),":= by exact @"+fq+" "+q.map(x=>x.name).join(" "));
    has("supplier."+k+".axioms",aa,"#print axioms "+fq);
  }
  const free=sigs.free43,small=sigs.small42,no18=sigs.no18,future=sigs.future7;
  same("supplier.free43.entire_small42_type",X.project(free.result,[1]),small.result);
  same("supplier.no18.entire_free43_type",X.project(no18.result,[1]),free.result);
  const fb=H.binders(free.header,"matched_seven_three_four_sixteen_zero_free_ports"),nb=H.binders(no18.header,"matched_seven_three_four_sixteen_zero_not_eighteen");
  fb.forEach((v,j)=>{eq("supplier.no18.prefix_arg_name."+j,nb[j].name,v.name);same("supplier.no18.prefix_arg_type."+j,nb[j].type,v.type);});
  eq("supplier.no18.new_room_name",nb[43].name,"hNinthRoom");same("supplier.no18.new_room_type",nb[43].type,"i+9<N");
  const M={m:"(columnSum m N)",k:"(columnSum k K)",j:"(columnSum j J)",c:"(columnSum c C)",b:"(columnSum b B)",f:"(columnSum f U)",N:"N",i:"9"};
  const expectedFreeTypes=[
    "Nat → Nat","Nat → Nat","Nat → Nat","Nat → Nat","Nat → Nat","Nat → Nat","Nat","Nat",
    "Admissible N (columnSum m N)","Admissible (N+1) (columnSum k K)","Admissible (N+1) (columnSum j J)","Admissible (N+1) (columnSum c C)","Admissible (N+1) (columnSum b B)","9+1<N",
    "carry (columnSum m N) N=1","carry (columnSum k K) (N+1)=0","carry (columnSum j J) (N+1)=0","carry (columnSum c C) (N+1)=0","carry (columnSum b B) (N+1)=0",
    "nextColumns (columnSum m N) N 10=columnSum k K 10",
    "∀ r,r<N+1 → nextColumns (columnSum k K) (N+1) r=columnSum j J r",
    "∀ r,r<N+1 → nextColumns (columnSum j J) (N+1) r=columnSum c C r",
    "∀ r,r<N+1 → nextColumns (columnSum c C) (N+1) r=columnSum b B r",
    "nextColumns (columnSum b B) (N+1) 9=columnSum f U 9",
    carryExpected.slice(5,9).join("∧"),backExpected.join("∧"),
    "columnSum k K 9=5","columnSum m N 9=columnSum k K 9+9*backCarry (columnSum m N) N 9",
    "nextColumns (columnSum b B) (N+1) 10=columnSum f U 10","9+2<N",
    "∀ r,r<N+1 → nextColumns (columnSum m N) N r=columnSum k K r",
    "nextColumns (columnSum b B) (N+1) 11=columnSum f U 11","9+3<N",
    "nextColumns (columnSum b B) (N+1) 12=columnSum f U 12","9+4<N",
    "nextColumns (columnSum b B) (N+1) 13=columnSum f U 13","9+5<N","9+6<N",
    "nextColumns (columnSum b B) (N+1) 14=columnSum f U 14",
    "nextColumns (columnSum b B) (N+1) 15=columnSum f U 15",
    "nextColumns (columnSum b B) (N+1) 16=columnSum f U 16","9+8<N",
    "nextColumns (columnSum b B) (N+1) 17=columnSum f U 17"
  ];
  eq("specialization.full43_count",expectedFreeTypes.length,43);
  fb.forEach((v,j)=>dsame("specialization.free43.arg"+(j+1)+"."+v.name,X.subst(v.type,M),expectedFreeTypes[j]));
  const freeArgs=["(columnSum m N)","(columnSum k K)","(columnSum j J)","(columnSum c C)","(columnSum b B)","(columnSum f U)","N","9","hmA","hkA","hjA","hcA","hbA","(by omega)","hMGrow","hKNG","hJNG","hCNG","hBNG","(hMK 10 (by omega))","hKJ","hJC","hCB","(hBF 9 (by omega))","hLow","hBack","hKFive","hMatched","(hBF 10 (by omega))","(by omega)","hMK","(hBF 11 (by omega))","(by omega)","(hBF 12 (by omega))","(by omega)","(hBF 13 (by omega))","(by omega)","(by omega)","(hBF 14 (by omega))","(hBF 15 (by omega))","(hBF 16 (by omega))","(by omega)","(hBF 17 (by omega))"];
  eq("application.ledger43_independent",ledger.args43,freeArgs);
  apps.push(application("call.free43",b,"GroupThreeMatchedSevenThreeFourSixteenZeroFreePorts.matched_seven_three_four_sixteen_zero_free_ports",free,freeArgs));
  apps.push(application("call.no18_full44",b,"GroupThreeMatchedSevenThreeFourSixteenZeroNoEighteen.matched_seven_three_four_sixteen_zero_not_eighteen",no18,[...freeArgs,"(by omega)"]));
  const sm=implications(X.subst(X.project(free.result,[1,2]),M),6),fr=implications(X.subst(X.project(free.result,[2]),M),7),no=implications(X.subst(X.project(no18.result,[2]),M),7);
  const laterGuards=["columnSum f U 9=7","columnSum f U 11=3","columnSum f U 12=2","columnSum f U 13=15","columnSum f U 14=4","columnSum f U 15=16"];
  laterGuards.forEach((v,j)=>{dsame("small.consequence_guard."+j,sm.guards[j],v);dsame("free.consequence_guard."+j,fr.guards[j],v);dsame("no18.consequence_guard."+j,no.guards[j],v);});
  dsame("free.zero_guard",fr.guards[6],"columnSum f U 16=0");dsame("no18.zero_guard",no.guards[6],"columnSum f U 16=0");
  dsame("no18.exact_forbidden",no.result,"columnSum f U 17≠18");
  dsame("return.complete_small_ports",results[1],sm.result);dsame("return.complete_free_ports",zeroFields[2],fr.result);
  const sl=peelLets(sm.result),fl=peelLets(fr.result);
  same("small.alias",sl.lets[0],"let p := 9+7");same("free.alias",fl.lets[0],"let p := 9+8");
  const stype=X.subst(sl.rest,{p:"16"}),ftype=X.subst(fl.rest,{p:"17"});
  proj("small.F16_bound",stype,[2,2,2,2,2,2,2,2,2,1],"columnSum f U 16≤7");
  proj("free.F17_lower",ftype,[2,2,2,2,2,2,1],"8≤columnSum f U 17");
  proj("free.F17_upper",ftype,[2,2,2,2,2,2,2,1],"columnSum f U 17≤18");
  has("proof.small_application",b,"hMatchedFree.1.2 hF9 hF11 hF12 hF13 hF14 hF15");
  has("proof.free_application",b,"hMatchedFree.2 hF9 hF11 hF12 hF13 hF14 hF15 hF16");
  has("proof.no18_application",b,"hNoEighteen.2 hF9 hF11 hF12 hF13 hF14 hF15 hF16 hEighteen");
  const room19Args=["(columnSum f U)","U","hAdmF","hURoom","hTwo","hThree","hF14"],room20Args=["(columnSum f U)","U","hAdmF","hURoom19","hOne","hEighteen"];
  apps.push(application("call.room19_full7",b,"GrowingZeroZeroSixteenFollowingSmall.fourteenth_four_following_room",sigs.room19,room19Args));
  apps.push(application("call.room20_full6",b,"GrowingZeroZeroSixteenZeroNoEighteen.eighteen_following_room",sigs.room20,room20Args));
  const r19Types=["Nat → Nat","Nat","Admissible U (columnSum f U)","17≤U","columnSum f U 2=13","columnSum f U 3=5","columnSum f U 14=4"],r20Types=["Nat → Nat","Nat","Admissible U (columnSum f U)","19≤U","columnSum f U 1=16","columnSum f U 17=18"];
  for(const[k,n,ex]of[["room19","fourteenth_four_following_room",r19Types],["room20","eighteen_following_room",r20Types]])H.binders(sigs[k].header,n).forEach((v,j)=>dsame("room."+k+".arg"+j,X.subst(v.type,{f:"(columnSum f U)",W:"U"}),ex[j]));
  same("room.N17_internal",typedHave("hNRoom"),"17<N");same("room.N18_internal",typedHave("hNRoom18"),"18<N");
  has("room20.only_contradiction_branch",b,"have hNotEighteen : columnSum f U 17≠18 := by\n    intro hEighteen\n    have hURoom20");
  const fArgs=["t","U","f","(by omega)","hf","(by omega)","hPrefixEight"];
  apps.push(application("call.future7",b,"GroupThreeCutEightActualThreeFourSixteenZeroNoSeventeen.actual_eighth_ten_ninth_seven_three_four_sixteen_zero_not_seventeen",future,fArgs));
  const fTypes=["Nat","Nat","Nat → Nat","3≤t","Canonical (orbit 196 (t-3)) f U","9≤U",typedHave("hPrefixEight")];
  H.binders(future.header,"actual_eighth_ten_ninth_seven_three_four_sixteen_zero_not_seventeen").forEach((v,j)=>same("future7.arg"+j,X.subst(v.type,{W:"U"}),fTypes[j]));
  const futureAliases=["let N := U+3","let a := nextColumns (columnSum f U) U","let e := nextColumns a (U+1)","let d := nextColumns e (U+2)","let u := nextColumns d N","let r := nextColumns u N","let q := nextColumns r N","let s := nextColumns q N"];
  const fguards=["Palindrome (orbit 196 (t+7))","columnSum f U 8=10","columnSum f U 9=7","columnSum f U 10=18","columnSum f U 11=3","columnSum f U 12=2","columnSum f U 13=15"];
  for(const [tag,path,zg,res]of[
    ["notFourFive",[1,1,2],false,"columnSum f U 16≠4 ∧ columnSum f U 16≠5"],
    ["notEight",[1,2],true,"columnSum f U 17≠8"],
    ["notSeventeen",[2],true,"columnSum f U 17≠17"]
  ]){
    const base=X.subst(X.project(future.result,path),{W:"U"}),fg=implications(base,7),lets=peelLets(fg.result),tail2=implications(lets.rest,zg?5:4);
    fguards.forEach((v,j)=>same("future."+tag+".guard"+j,fg.guards[j],v));eq("future."+tag+".aliascount",lets.lets.length,8);
    futureAliases.forEach((v,j)=>same("future."+tag+".alias"+j,lets.lets[j],v));
    tail2.guards.forEach((v,j)=>same("future."+tag+".tailguard"+j,X.subst(v,{r:"cutR",s:"cutS",N:"(U+3)"}),j<4?tail.guards[j]:"columnSum f U 16=0"));
    same("future."+tag+".result",tail2.result,res);
    has("proof.future."+tag,b,"hFuture"+path.map(x=>"."+x).join("")+" hPal hF8 hF9 hF10 hF11 hF12 hF13 hRBack hSZero hF14 hF15"+(zg?" hF16":""));
  }
  has("proof.final_same_small_frame",b,"refine ⟨hChoice,hSmall,?_⟩");
  has("proof.final_same_free_frame",b,"exact ⟨by omega,by omega,hFree⟩");
  for(const v of ["backCarry (columnSum k K) (N+1) (p+1)","backCarry (columnSum j J) (N+1) (p+1)","backCarry (columnSum c C) (N+1) (p+1)","backCarry (columnSum b B) (N+1) (p+1)"])has("free_retained."+v,zeroFields[2],v);
  eq("status.historical_parent_not_rewritten",status.supplier_coverage.parent,"61c925 author133+16; independent queued; earlier fe2e/fefaa qualifications retained.");
  for(const key of["small42","free43","future7","no18"])ck("qualification."+key,status.supplier_coverage[key].includes("independent/native pending."),{status:status.supplier_coverage[key]});
  const correction=JSON.parse(F.correction);
  eq("history.R0_status",correction.status,"R0_STATIC_BLOCKED_NOT_NATIVE_TESTED");
  eq("history.R0_audit_unchanged",correction.original.audit.git_blob,U.pin(a).git_blob);
  eq("history.native",correction.native,0);eq("no_new_actual_premises",ledger.new_actual_premises,[]);eq("no_new_future_guards",ledger.new_future_guards,[]);
  eq("no_rejected198",ledger.rejected198_imported,false);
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


  prove("new.stop8_room17",["stop=8","2*stop<u"],"17≤u");
  prove("new.actual_time8",["17≤u","u=n+1","l=n+4","l=z","2*z≤t+7"],"8≤t");
  prove("new.future_time3",["8≤t"],"3≤t");
  prove("new.future_width9",["17≤u"],"9≤u");
  prove("new.room17_in_N",["19≤u","u=n+1"],"17<n");
  prove("new.room18_in_N",["20≤u","u=n+1"],"18<n");
  prove("new.matched_M9",["k=5","m=5+9*bm"],"m=k+9*bm");
  prove("new.zero_C_B_reflected9",["f=10","f=10+2*bc+bb"],"bc=0 ∧ bb=0");
  prove("new.nine_prefix6",["stop=8"],"6≤6 ∧ 6<stop");
  prove("new.nine_prefix7",["stop=8"],"6≤7 ∧ 7<stop");
  for(const j of[10,11,12,13,14,15,17])prove("new.free43.room_"+j,["17<n"],j+"<n");
  for(const j of[9,10,11,12,13,14,15,16,17])prove("new.B_map_room_"+j,["17<n"],j+"<n+1");
  prove("new.no18.strict_ninth",["18<n"],"9+9<n");
  prove("new.F16_complete_choice",["x≤7","x<4 ∨ 4<x","x<5 ∨ 5<x"],"x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=6 ∨ x=7");
  prove("new.F17_lower9",["8≤x","x<8 ∨ 8<x"],"9≤x");
  prove("new.F17_upper16",["x≤18","x<17 ∨ 17<x","x<18 ∨ 18<x"],"x≤16");

  findings.push(
    {id:"scope",result:"One new actual24 composition only; complete original caller domain retained."},
    {id:"parent",result:"The exact later 902+21 receipt binds 61c925; no old checker or source producer was run."},
    {id:"witnesses",result:"All eight existential rows/widths and the same matchedStop are preserved by the literal conclusion inverse."},
    {id:"guards",result:"Only existing conclusion-side palindrome, stop8, F8/F9/F11/F12/F13/R-back/S13/F14/F15 guards select this new branch."},
    {id:"whole_parent",result:"The entire previous result and all original F/M alternatives remain in the first conjunct."},
    {id:"audit",result:"The complete universal full24 imported audit reconstructs exactly and applies all 24 arguments."},
    {id:"visibility",result:"Five local private helpers are exact copies of the reviewed parent, with all required direct/transitive supplier paths."},
    {id:"clock",result:"Canonical rows at t-8 through t-3 provide the SAME inclusive M-growing map and four nongrowing maps; the whole bridge is literal."},
    {id:"projection",result:"The stop record gives K9=5, exact matched M9, lower0101/back0100, and the prior F10=18 consequence."},
    {id:"room",result:"Stop8 gives U>=17; the full7 symmetry API gives U>=19/17<N. Only temporary F17=18 invokes full6 U>=20/18<N."},
    {id:"interfaces",result:"Complete 43/44/7/7/6 applications and the retained42 interface are checked against exact source and fully applied audits."},
    {id:"same_future",result:"The future7 local lets are alpha-aligned to the SAME cutA/cutE/cutD/cutU/cutR/cutQ/cutS; no independent future row is selected."},
    {id:"F16",result:"The retained small-frame bound <=7 and exact future exclusions4/5 yield 0/1/2/3/6/7, including zero."},
    {id:"F17",result:"Under F16=0, original 8..18 plus exact exclusions8/17/18 yield9..16 and preserve the complete free-port record."},
    {id:"free_bits",result:"All four actual next reflected bits remain variables; only the two explicit conditional correlations are retained."},
    {id:"rejected198",result:"Rejected198 is not imported or used; no fixed-bit shortcut was introduced."},
    {id:"supplier_gap",result:"196/200/201/202 and their room suppliers remain author-only in mathematical/native coverage. This review checks their interfaces and use, not their proof validity."},
    {id:"history",result:"The missing-helper R0 and its exact unchanged audit remain historical; current helpers are independently compared to the reviewed parent. No native failure is inferred."},
    {id:"arithmetic",result:"Only new wrapper room/index/selection implications are independently verified over all natural-number values; no old census, supplier checker, or graph is run."},
    {id:"execution_limit",result:"No Lean process, host/native task, provider intake, activation, or ref operation was performed. Elaboration, linter performance, and kernel admission remain unverified."}
  );
  return{
    schema:"p196.independent.actual-cut8-sixteen-free.report.v1",
    status:"PASS_SOURCE_ONLY_UNCOMPILED",
    scope:"NEW_ACTUAL24_COMPOSITION_ONLY_WITH_EXPLICIT_SUPPLIER_GAPS",
    selected:{source:U.pin(s),audit:U.pin(a),parent_source:U.pin(p),parent_audit:U.pin(pa)},
    review:{checks:checks.length,findings:findings.length,full_endpoints:1,explicit_arguments:24,
      complete_applications:apps.length,projections:projections.length,
      universal_implications:mathChecks.length,counterexample_clauses:mathChecks.reduce((n,x)=>n+x.runs.length,0),
      source_corrections:0,reviewer_corrections:I.reviewer_history?.length||0},
    reused:I.reuse,
    dependency_qualification:I.dependency_qualification,
    exact_new_statement:split[1],
    exact_domain:cs.binders,
    supplier_interfaces:supplierSpec.map(([k,m,n])=>({key:k,module:m,endpoint:n,
      source:U.pin(F[k+"Source"]),audit:U.pin(F[k+"Audit"]),full_type:sigs[k].type,
      proof_status:"AUTHOR_ONLY_NOT_REVIEWED_HERE"})),
    checks,findings,applications:apps,projections,new_linear_certificates:mathChecks,
    execution:{pure_javascript_review:true,host:0,native:0,author_program_replay:0,old_suite_replay:0,graph_or_census_replay:0,ref_mutations:0}
  };
}
