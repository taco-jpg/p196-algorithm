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


function reviewSevenThirteenTwoGuards(raw){
 const input=JSON.parse(raw),f=input.files,checks=[],findings=[],evidence={};
 const N=s=>s.replace(/\s+/g," ").trim(),Q=s=>s.replace(/\s+/g,""),C=(id,ok,data)=>{if(!ok)throw Error(id+": "+JSON.stringify(data));checks.push({id,status:"PASS",...(data===undefined?{}:{evidence:data})});};
 const eq=(id,a,b)=>C(id,JSON.stringify(a)===JSON.stringify(b),{actual:a,expected:b}),has=(id,s,t)=>C(id,Q(s).includes(Q(t)),{required:t});
 const expected={source:"e7ff55f3283b44420169b0b65a574f5e663fb715",audit:"a72b7af88e205553f003d9b172526d81fedc42d8",metadata:"d113d0d19c8df0e5733fe3be67a180a0e770b5fe",packet:"920a925edd033cefbbdba233cc1bc301653e15cf",authorRepro:"d28f8b88f5bf42f72291d2d34d6e7dcde7c84948",delta:"90db467b6378ba3b7ed1b9d406b5274b10cbc56a",ledger:"bb3622ed89160ba779109b9218e35b3d26a5bcb2",authorHistory:"d783bd08c0e95c2227c1e06856f442d8637c7fe4",baseSource:"d32aa2ee1e834e534476fdb2f33e2676235088b6",baseAudit:"09e0fc819a66c1524b625a6e9d986e4f20de5747",baseMetadata:"5109e981ba72aa6cfc2973bed31ab6ebb0f62619",baseReport:"82ab762573b3b4114336a88f16baf590307a2f57",baseRepro:"ccfcbcc584d8efaf4f4e71bdf98644d7c76591d7",foundation:"8a865176625283648a8a20dd2411ed77670eb0a2",double:"a10df83304707039c299ff7737d31a057e5f1749",zeroSource:"19147a9642417e7457ad230704cc157212655db8"};
 eq("input.schema",input.schema,"p196-independent-seven-thirteen-two-guards-input-v1");eq("input.files",Object.keys(f).sort(),Object.keys(expected).sort());
 for(const[k,id]of Object.entries(expected)){eq("identity."+k,U.pin(f[k].raw),f[k].pin);eq("authority."+k,f[k].pin.git_blob,id);}
 const s=f.source.raw,a=f.audit.raw,old=f.baseSource.raw,oa=f.baseAudit.raw,m=JSON.parse(f.metadata.raw),delta=JSON.parse(f.delta.raw),ledger=JSON.parse(f.ledger.raw),base=JSON.parse(f.baseReport.raw);
 eq("base.review_status",base.status,"PASS_SOURCE_ONLY_UNCOMPILED");eq("base.checks",base.checks_passed,1132);eq("base.findings",base.findings_count,22);eq("base.actual_source",base.candidate.actual.git_blob,"a0702701832fe640cdee7cf03cb1429f87ed06cb");
 const cut=old.lastIndexOf("\nend P196."),prefix=old.slice(0,cut),end=old.slice(cut),insert=s.slice(prefix.length,s.length-end.length);
 C("inverse.original_source_prefix",s.startsWith(prefix));C("inverse.original_namespace_end",s.endsWith(end));eq("inverse.source",s.slice(0,prefix.length)+s.slice(s.length-end.length),old);
 eq("delta.source_prefix_bytes",U.pin(prefix).bytes,delta.source_prefix_bytes);eq("delta.inserted_source",U.pin(insert),delta.inserted_source);
 for(const[k,file]of [["parent_source","baseSource"],["current_source","source"],["parent_audit","baseAudit"],["current_audit","audit"]])eq("delta."+k,delta[k],f[file].pin);
 C("inverse.original_whole_audit_prefix",a.startsWith(oa));eq("inverse.audit",a.slice(0,oa.length),oa);
 const pn="seven_thirteen_future_guard_restriction",nn="seven_thirteen_future_guard_obstruction",ps=H.signature(s,pn),ns=H.signature(s,nn),np=H.block(s,nn);
 eq("original.public_declaration_literal",H.block(s,pn),H.block(old,pn));eq("original.public_header_literal",ps.header,H.signature(old,pn).header);
 const oldNames=[...old.matchAll(/^(?:private )?theorem ([A-Za-z0-9_]+)/gm)].map(x=>x[1]);
 for(const n of oldNames)eq("original.declaration."+n,H.block(s,n),H.block(old,n));
 eq("new_declarations",[...insert.matchAll(/^(?:private )?theorem ([A-Za-z0-9_]+)/gm)].map(x=>x[1]),["frame_R_eleven_two_nines","r_eleven_two_nines_guard",nn]);
 eq("public.count",(s.match(/^theorem /gm)||[]).length,2);
 eq("imports.literal",s.match(/^import .+$/gm),old.match(/^import .+$/gm));
 eq("namespace.opens.literal",s.match(/^open .+$/gm),old.match(/^open .+$/gm));
 eq("options.literal",s.match(/^set_option .+$/gm),old.match(/^set_option .+$/gm));
 C("source.no_kernel_bypass",!/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"")));
 eq("full5.same_binders",ns.binders,ps.binders);
 for(const [j,sig]of [ps,ns].entries()){
  eq("metadata.arity."+j,H.binders(sig.header,[pn,nn][j]).length,5);
  eq("metadata.header."+j,sig.header.trimEnd(),m.endpoints[j].header);
  eq("metadata.type."+j,Q(m.endpoints[j].complete_type),Q("∀ "+sig.binders.trim()+", "+sig.result));
 }
 const examples=a.split("example :").slice(1);eq("audit.count",examples.length,2);
 for(const [j,e]of examples.entries()){
  const i=e.indexOf(" := @"),sig=[ps,ns][j],fq="P196.Direct196Nongrowth.GroupThreeSevenThirteenFuture."+[pn,nn][j];
  eq("audit.complete_type."+j,Q(e.slice(0,i)),Q("∀ "+sig.binders.trim()+", "+sig.result));
  eq("audit.universal_term."+j,e.slice(i+4).split("\n")[0].trim(),"@"+fq);
  has("audit.axiom_query."+j,e,"#print axioms "+fq);
 }
 eq("metadata.source",m.source,f.source.pin);eq("metadata.audit",m.audit,f.audit.pin);
 const chainN=(t,n)=>{const z=[];for(let i=0;i<n-1;i++){const q=X.split(t,"∧");z.push(X.strip(q[0]));t=q[1];}z.push(X.strip(t));return z;};
 const of=chainN(ps.result.slice(ps.result.indexOf("(iterPairs f L 7).1")),6),nf=chainN(ns.result.slice(ns.result.indexOf("(iterPairs f L 7).1")),6);
 for(let j=0;j<5;j++)eq("new.unconditional_field."+j,Q(X.subst(nf[j],{t:"(nextColumns s (L+4))"})),Q(of[j]));
 has("new.same_s",ns.result,"let s := (iterPairs f L 7).2");has("new.same_t",ns.result,"let t := nextColumns s (L+4)");
 const guardPair=X.split(nf[5],"→"),g6="Direct196Nongrowth.DoubleLowGuard (s 6) (carry s 6 + carry s (L+4-1-6)) (carry t 6 + carry t (L+4-1-6))";
 const g7="¬ Direct196Nongrowth.DoubleLowGuard (s 7) (carry s 7 + carry s (L+4-1-7)) (carry t 7 + carry t (L+4-1-7))";
 eq("new.guard6_exact",Q(guardPair[0]),Q(g6));eq("new.not_guard7_exact",Q(guardPair[1]),Q(g7));
 const rn="frame_R_eleven_two_nines",rb=H.block(s,rn),rs=H.signature(rb.replace(/^private /,""),rn);
 const coeff=[5,11,3,8,8,17,11,9,9],low=[0];for(const x of coeff)low.push(Math.floor((x+low[low.length-1])/10));
 const back=[0,1,0,0,0,1,1],out=[11,2,7,16,17,15];
 eq("R.ledger_prefix",ledger.frame.prefix,coeff);eq("R.ledger_low",ledger.frame.low,low);eq("R.ledger_fixed_back",ledger.frame.back,back);eq("R.ledger_output",ledger.frame.out,out);
 eq("R.room",Q(H.binders(rs.header,rn)[3].type),"9≤L");
 for(let j=0;j<9;j++){has("R.prefix."+j,rb,"have hp"+j+" : q "+j+" = "+coeff[j]+" := by");has("R.prefix_projection."+j,rb,"xs["+j+"]?.getD 0) hp");}
 for(let j=0;j<low.length;j++){has("R.low."+j,rb,"have hl"+j+" : carry q "+j+" = "+low[j]);if(j)has("R.low_index."+j,rb,"change (q "+(j-1)+" + carry q "+(j-1)+") / 10 = "+low[j]);}
 for(let j=0;j<back.length;j++){
  const range=[Math.floor(coeff[j]/10),Math.floor((coeff[j]+1)/10)];eq("R.back."+j,range,[back[j],back[j]]);
  has("R.back_claim."+j,rb,"have hb"+j+" : backCarry q L "+j+" = "+back[j]);
  has("R.back_API."+j,rb,(coeff[j]>=10?"back_high":"back_small")+" q L "+j+" hq");
 }
 for(let j=0;j<out.length;j++){
  eq("R.output."+j,2*coeff[j]+low[j]+back[j+1]-10*(low[j+1]+back[j]),out[j]);
  has("R.output_equation."+j,rb,"change nextColumns q L "+j+" + 10 * (carry q "+(j+1)+" + backCarry q L "+j+") = 2 * q "+j+" + carry q "+j+" + backCarry q L "+(j+1)+" at he");
  has("R.output_rewrites."+j,rb,"rw [hp"+j+", hl"+(j+1)+", hb"+j+", hl"+j+", hb"+(j+1)+"] at he");
 }
 has("R.clock_actual",rb,"simpa only [backCarry, Nat.sub_zero] using hb0");has("R.admissibility",rb,"NormalizationBridge.admissible_next q L hq");
 for(let j=7;j<=8;j++){has("R.nine_recurrence."+j,rb,"back_nine_step q L "+j+" hq (by omega) hp"+j);has("R.nine_index."+j,rb,"change backCarry q L "+j+" = backCarry q L "+(j+1)+" at hBack"+j);}
 for(let j=6;j<=8;j++)has("R.tail_equation."+j,rb,"change nextColumns q L "+j+" + 10 * (carry q "+(j+1)+" + backCarry q L "+j+") = 2 * q "+j+" + carry q "+j+" + backCarry q L "+(j+1)+" at he");
 has("R.complete_tail_tuple",rb,"hSix, hSeven, hEight⟩");
 const branchEvidence=[];
 for(const delta of [0,1]){
  const b=[...back,delta,delta,delta],y=coeff.map((z,j)=>2*z+low[j]+b[j+1]-10*(low[j+1]+b[j]));
  eq("R.delta"+delta+".Q678",y.slice(6),delta===0?[3,9,9]:[4,0,0]);
  eq("R.delta"+delta+".Q6",y[6],3+delta);eq("R.delta"+delta+".Q7_affine",y[7]+9*delta,9);eq("R.delta"+delta+".Q8_affine",y[8]+9*delta,9);
  branchEvidence.push({actual_R_back7_8_9:delta,Q_prefix:y});
 }
 const gn="r_eleven_two_nines_guard",gb=H.block(s,gn),gs=H.signature(gb.replace(/^private /,""),gn);
 eq("guard_helper.full5",H.binders(gs.header,gn).length,5);
 has("guard_helper.same_row",gs.result,"let q := nextColumns r N let s := nextColumns q N let t := nextColumns s (N+1)");
 has("guard_helper.frame_call",gb,"frame_R_eleven_two_nines r N hr hRoom hPrefix");
 has("guard_helper.Q_frame_reuse",gb,"frame_Q_one_four q N hQ (by omega) hQPrefix hQ6");
 has("guard_helper.Q_take5",gb,"congrArg (fun xs : List Nat => xs.take 5) hQPrefix");
 has("guard_helper.three_clocks_reuse",gb,"GroupThreeEightPrefixBackZeroFuture.q_five_prefix_three_nongrowth q N hQ (by omega) hQPrefix5");
 has("guard_helper.actual_bit_split",gb,"by_cases hZero : backCarry r N 7=0");
 has("guard_helper.actual_bit_bound",gb,"have hRBit := back_bit r N 7 hr");
 eq("guard_helper.Q_low7_bound",[Math.floor((3+0)/10),Math.floor((4+1)/10)],[0,0]);
 has("guard_helper.Q_low7_index",gb,"change (q 6 + carry q 6) / 10=0");
 has("guard_helper.Q_back6",gb,"back_small q N 6 hQ (by omega) (by omega)");
 eq("delta0.Q_low8",Math.floor((9+0)/10),0);
 eq("delta0.S7_interval",[9+3+0+0,9+3+0+1],[12,13]);
 eq("delta0.S6",3+6,9);eq("delta0.S_low7",Math.floor((9+1)/10),1);
 has("delta0.S7_actual_equation",gb,"change s 7 + 10 * (carry q 8 + backCarry q N 6) = q 7 + q 6 + carry q 7 + backCarry q N 7 at he");
 has("delta0.S7_cases",gb,"have hS7 : s 7=12 ∨ s 7=13 := by omega");
 has("delta0.S_low7_actual",gb,"change (s 6 + carry s 6) / 10=1 rw [hS6,hSLow6]");
 eq("delta0.twelve_residue",12%5,2);eq("delta0.thirteen_residue",13%5,3);C("delta0.actual_inlet_positive",1+0>0);
 has("delta0.twelve_guard",gb,"rw [hTwelve,hSLow7] at hGuard unfold Direct196Nongrowth.DoubleLowGuard at hGuard");
 has("delta0.thirteen_guard",gb,"rw [hThirteen,hSLow7] at hGuard unfold Direct196Nongrowth.DoubleLowGuard at hGuard");
 const q1=[11,2,7,16,17,15,4,0,0],lq=[0];for(const x of q1)lq.push(Math.floor((x+lq[lq.length-1])/10));
 const bqI=Array(10);bqI[9]=[0,1];for(let j=8;j>=0;j--)bqI[j]=bqI[j+1].map(v=>Math.floor((q1[j]+v)/10));for(let j=0;j<=8;j++)eq("delta1.Q_back_point."+j,bqI[j][0],bqI[j][1]);const bq=bqI.map(v=>v[0]);
 const sgrow=q1.map((x,j)=>j===0?x+1-10*lq[1]:x+q1[j-1]+lq[j]+bq[j]-10*(lq[j+1]+bq[j-1]));
 eq("delta1.Q_low789",lq.slice(7),[0,0,0]);eq("delta1.Q_back678",bq.slice(6,9),[0,0,0]);eq("delta1.S678",sgrow.slice(6),[10,4,0]);
 const ls=[0];for(const x of sgrow)ls.push(Math.floor((x+ls[ls.length-1])/10));
 eq("delta1.S_low6789",ls.slice(6),[1,1,0,0]);
 eq("delta1.S_back678_bounds",[10,4,0].map(x=>[Math.floor(x/10),Math.floor((x+1)/10)]),[[1,1],[0,0],[0,0]]);
 eq("delta1.T6",2*10+1+0-10*(1+1),1);
 eq("delta1.T_low7_range",[Math.floor((1+0)/10),Math.floor((1+1)/10)],[0,0]);
 eq("delta1.T8_range",[2*0+0+0,2*0+0+1],[0,1]);
 eq("delta1.T_back8_range",[Math.floor((0+0)/10),Math.floor((1+1)/10)],[0,0]);
 for(const [name,claim]of [["S6","s 6=10"],["S7","s 7=4"],["S8","s 8=0"],["T6","t 6=1"],["T8","t 8≤1"]])has("delta1.claim."+name,gb,"have h"+name+" : "+claim);
 has("delta1.S8_equation",gb,"change s 8 + 10 * (carry q 9 + backCarry q N 7) = q 8 + q 7 + carry q 8 + backCarry q N 8 at he");
 has("delta1.T6_equation",gb,"change t 6 + 10 * (carry s 7 + backCarry s (N+1) 6) = 2 * s 6 + carry s 6 + backCarry s (N+1) 7 at he");
 has("delta1.T8_equation",gb,"change t 8 + 10 * (carry s 9 + backCarry s (N+1) 8) = 2 * s 8 + carry s 8 + backCarry s (N+1) 9 at he");
 has("delta1.T_back8_API",gb,"back_small t (N+1) 8 hT (by omega) (by omega)");
 has("delta1.mirror_identity",gb,"have hMirror : N+1-1-7=N+1-8 := by omega");
 has("delta1.guard_exact_back8",gb,"change Direct196Nongrowth.DoubleLowGuard (s 7) (carry s 7 + backCarry s (N+1) 8) (carry t 7 + backCarry t (N+1) 8) at hGuard");
 has("delta1.guard_rewrites",gb,"rw [hS7,hSLow7,hSBack8,hTLow7,hTBack8] at hGuard");
 const guard=(a,s,t)=>a%5===0||(a%5===1&&2*s+t<=5)||(a%5===2&&s===0&&t<=1)||(a%5===4&&(s===2||(s===1&&t>=1)));
 eq("delta1.guard4_1_0",guard(4,1,0),false);
 const def=H.block(f.double.raw,"DoubleLowGuard").split("\n\n/--")[0].trimEnd();
 has("DoubleLowGuard.definition",def,"a % 5 = 0 ∨ (a % 5 = 1 ∧ 2 * s + t ≤ 5) ∨ (a % 5 = 2 ∧ s = 0 ∧ t ≤ 1) ∨ (a % 5 = 4 ∧ (s = 2 ∨ (s = 1 ∧ 1 ≤ t)))");
 for(const [j,claim]of ["hQSix : q 6=4","hQSeven : q 7=0","hQEight : q 8=0"].entries())has("delta1.same_Q."+j,gb,"have "+claim+" := by omega");
 has("public.parent_full5_call",np,"have hParent := seven_thirteen_future_guard_restriction f L hf hRoom hPrefix");
 has("public.all_unconditional_projections",np,"refine ⟨hParent.1,hParent.2.1,hParent.2.2.1,hParent.2.2.2.1,hParent.2.2.2.2.1,?_⟩");
 has("public.guard6_application",np,":= hParent.2.2.2.2.2 hGuard6");
 has("public.same_correlated_unpack",np,"obtain ⟨hUBack7,hU7,hUBack8,_hDBack8,_hD8,hU8,_hDBack9,hUBack9,_hE8,_hA8,_hF8⟩");
 for(const [j,l]of ["let a := nextColumns f L","let e := nextColumns a (L+1)","let d := nextColumns e (L+2)","let u := nextColumns d (L+3)","let r := nextColumns u (L+3)","let q := nextColumns r (L+3)","let s := nextColumns q (L+3)"].entries())has("public.same_alias."+j,np,l);
 has("public.R6_from_actual_back",np,"change r 6=10+backCarry u (L+3) 7 at hR6eq");eq("public.R6",10+1,11);
 eq("public.U_low7_bound",[Math.floor(5/10),Math.floor(6/10)],[0,0]);eq("public.U_nine_low",[Math.floor((9+0)/10),Math.floor((9+0)/10)],[0,0]);
 has("public.U_low7_actual",np,"change (u 6 + carry u 6) / 10=0 rw [hU6]");
 for(const j of [7,8]){
  eq("public.R"+j,2*9+0+1-10*(0+1),9);
  has("public.R_equation."+j,np,"change r "+j+" + 10 * (carry u "+(j+1)+" + backCarry u (L+3) "+j+") = 2 * u "+j+" + carry u "+j+" + backCarry u (L+3) "+(j+1)+" at he");
 }
 has("public.R_prefix_same_suffix",np,"congrArg (fun xs : List Nat => xs ++ [r 6,r 7,r 8]) hRPrefix");
 has("public.R_prefix_rewrites",np,"rw [hR6,hR7,hR8] at he ⊢ exact he");
 has("public.R_frame_call",np,"frame_R_eleven_two_nines r (L+3) hR (by omega) hRPrefix9");
 has("public.Q_width_projection",np,"have hwQ : nextWidth q (L+3)=L+4 := hQClock.2.1");
 has("public.SAME_seven_identity",np,"have hSeven : iterPairs f L 7=(L+4,s) := by simp only [iterPairs,hwF,hwA,hwE,hwD,hwU,hwR,hwQ]");
 has("public.same_R_guard_application",np,"have hImpossible := r_eleven_two_nines_guard r (L+3) hR (by omega) hRPrefix9");
 has("public.same_guard7_rewrite",np,"rw [hSeven] at hGuard7 exact hImpossible hGuard7");
 C("public.index8_room",8<9+3);C("public.guard7_room",7<9+4);
 eq("scope.arities",input.scope.arities,[5,5]);for(const k of ["native","host","provider_original","refs","author_builder","old_suite","census"])eq("scope."+k,input.scope[k],0);
 eq("historical_author_peer_pending",JSON.parse(f.packet.raw).parent.parent_independent_status,"PENDING");
 findings.push(
 {id:"literal_extension",statement:"Removing the single appended block recovers the entire prior source; the complete original imported audit is a literal prefix. All old private/public declarations remain unchanged."},
 {id:"domain",statement:"The new endpoint has the same five callers, first8 ending13, and room9. Both guards remain in the conclusion."},
 {id:"unconditional",statement:"SAME iterPairs7 width, admissibility, and all three nongrowth clocks are retained before G6 implies not G7."},
 {id:"parent_reuse",statement:"The 1132/22 physical/actual review is reused without replay. Its eleven correlated conclusions supply actual U7=U8=9 and actual backU7/8/9=1."},
 {id:"actual_R",statement:"The low U carries at7/8/9 are0; actual nongrowing balances yield R6/7/8=11/9/9 while retaining the complete earlier R prefix."},
 {id:"R_frame",statement:"The new R frame has exact low carries and two consecutive reflected nine identities. It returns Q6=3+delta and Q7=Q8=9-9delta for the SAME delta=backR7."},
 {id:"delta_split",statement:"The split uses the bound on the actual reflected carry. No independent branch witness is selected."},
 {id:"delta_zero",statement:"Delta0 gives Q6/7/8=3/9/9, S6=9, lowS7=1 and S7=12 or13. Residue2 with positive inlet or residue3 contradicts G7."},
 {id:"delta_one",statement:"Delta1 gives Q6/7/8=4/0/0 and S6/7/8=10/4/0. The proof retains the resulting low and reflected carries."},
 {id:"next_row",statement:"With SAME S nongrowing, T6=1 and T8<=1 force lowT7=backT8=0; S has lowS7=1 and backS8=0."},
 {id:"mirror",statement:"The explicit natural-index identity changes the mirrored guard index to backCarry at8. G7 is exactly DoubleLowGuard4 1 0, which fails."},
 {id:"index_normalization",statement:"Every new specialized balance uses explicit numerical indices before rewriting or omega; reflected-boundary arithmetic is guarded by room9."},
 {id:"same_guard",statement:"The final hSeven identity rewrites the original G7 to the SAME local S/T rows used by the obstruction; no row or width substitution is assumed."},
 {id:"audits",statement:"Both imported examples quantify all five binders before the unapplied @ theorem term. Full types and metadata agree, with both axiom queries retained."},
 {id:"visibility",statement:"The two new private helpers are local in the same module as the retained primitive and Q-frame helpers. Imports, openings, and options are unchanged."},
 {id:"frozen_history",statement:"The author's earlier peer-pending label is retained as history and supplemented with the genuine1132/22 review; it is not rewritten."},
 {id:"scope",statement:"No actual196 impossibility wrapper is authored here. The result is the physical SAME-row G6->notG7 restriction."},
 {id:"status",statement:"Source/API/arithmetic review only; no native, host, original intake, author builder, graph/census, old suite, ref, or activation action."}
 );
 evidence.delta_inverse={prefix:U.pin(prefix),insert:U.pin(insert),namespace_end:end};
 evidence.new_R_frame={header:rs.header,complete_proof:rb,coefficients:coeff,actual_low:low,actual_fixed_back:back,first_six_outputs:out,branches:branchEvidence};
 evidence.new_guard_helper={header:gs.header,complete_proof:gb,delta_one:{Q:q1,Q_low:lq,Q_back_intervals:bqI,S:sgrow,S_low:ls,T6:1,T8_range:[0,1]}};
 evidence.guard_definition=def;evidence.old_fields=of;evidence.new_fields=nf;
 return JSON.stringify({schema:"p196-independent-seven-thirteen-two-guards-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks_passed:checks.length,findings_count:findings.length,candidate:{source:f.source.pin,audit:f.audit.pin},checks,findings,complete_public_headers:[ps.header,ns.header],new_complete_public_proof:np,complete_literal_audit:a,evidence,reused_review:{report:f.baseReport.pin,reproduction:f.baseRepro.pin,replayed:false},reviewer_history:input.reviewer_history,operations:input.scope},null,2)+"\n";
}
