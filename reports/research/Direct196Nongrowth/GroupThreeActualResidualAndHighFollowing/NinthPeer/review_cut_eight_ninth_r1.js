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


function reviewCutEightNinthR1(raw){
 const input=JSON.parse(raw),f=input.files,checks=[],findings=[];
 const Q=s=>s.replace(/\s+/g,"");
 const C=(id,ok,e)=>{if(!ok)throw Error(id+": "+JSON.stringify(e));checks.push({id,status:"PASS",...(e===undefined?{}:{evidence:e})});};
 const eq=(id,a,b)=>C(id,JSON.stringify(a)===JSON.stringify(b),{actual:a,expected:b});
 const has=(id,s,t)=>C(id,Q(s).includes(Q(t)),{required:t});
 const pins={
 source:"96bf5d91c3a7aba836c95746213fec8df2bd2016",audit:"3096d28cc56f2a4d9a7fd7802fb70ff753edaf1c",metadata:"49d8143242980ea8d01181c7ea307c0a7b52f635",
 actualSource:"1fa58a1e507c2aade5c42ae102b74111729b0572",actualAudit:"70a344adca3fc1bfcb0eae07a8ade8f5728ec386",actualMetadata:"f2ba3926cd7955d6d44a84d39f051f0fbeda07dd",
 normalization:"aea3265b736105f3e384e04aa110b985354dd42b",packet:"e95ac885411eca6f4a22a7e8cc6aad47a1e1f752",authorRepro:"bcc5d8c2bf609ebaf2c151a093bdfdb31d8d1e6f",
 originalSource:"4e2e41afe371f33e71d0b58bf58032399d04d020",originalPacket:"57178b454659ab45483fe2b06b23b7772742e591",originalRepro:"c7c4633f0ed894a8b7cff4946a058d2670d1db1c",
 guardReview:"fa6de390dde81b580a25c700d2bac965e47972ea",actualParentReview:"ce21db1b0f32466c4e709528152b91f594589641",
 foundation:"8a865176625283648a8a20dd2411ed77670eb0a2",helperSource:"60a36d598cb38e1036cb4195067e540a844eaff5",
 guardSource:"c7ae069e5438ea34ef2200388c0507feeb39c41c",guardMetadata:"3b6f8b9cc62b34c0d0283c78cd61f226149e869d",
 actualParent:"3a40b0df50e8c2019a4e99bc43d150a074fc55d4",actualParentMetadata:"ad7ef73da032f1005dfcc4ee62f8a36fb05a4c25",
 guardRepro:"51cc5f60214890d75d3b3b91255aa9f88ecf8cca",actualParentRepro:"5dfd5aac6959e1890452043d531ac94cf3a8c92e",
 double:"a10df83304707039c299ff7737d31a057e5f1749",guardAudit:"9285dff189609752e0f41a57fa030ee8005420cb",actualParentAudit:"a000980e78a8400ea6256d1cad6bd684763645d4"
 };
 eq("input.schema",input.schema,"p196-independent-cut-eight-ninth-r1-input-v1");
 eq("input.complete_file_set",Object.keys(f).sort(),Object.keys(pins).sort());
 for(const[k,id]of Object.entries(pins)){eq("pin."+k,U.pin(f[k].raw),f[k].pin);eq("authority."+k,f[k].pin.git_blob,id);}
 const s=f.source.raw,old=f.originalSource.raw,a=f.actualSource.raw;
 const names=["lower_ninth_three_twelve_excluded","nongrowing_three_twelve_output_restricts_back_bit","actual_lower_ninth_three_twelve_excluded"];
 const sigs=[H.signature(s,names[0]),H.signature(s,names[1]),H.signature(a,names[2])];
 const parsed=sigs.map((z,i)=>H.binders(z.header,names[i]));
 const expectedNames=[["f","L","hf","hL","hp","h8lo","h8hi"],["b","f","L","i","hb","hRoom","hNG","hBF","hLow","hForbidden"],["t","W","f","ht","hf","hRoom","hPrefix"]];
 for(let i=0;i<3;i++){eq("endpoint."+i+".arguments",parsed[i].map(x=>x.name),expectedNames[i]);eq("endpoint."+i+".arity",parsed[i].length,[7,10,7][i]);}
 eq("generic.public_declarations",[...s.matchAll(/^theorem ([A-Za-z0-9_]+)/gm)].map(x=>x[1]),names.slice(0,2));
 eq("actual.public_declarations",[...a.matchAll(/^theorem ([A-Za-z0-9_]+)/gm)].map(x=>x[1]),names.slice(2));
 eq("generic.imports",s.match(/^import .+$/gm),["import P196.Foundations.LychrelDigitSums","import P196.Direct196Nongrowth.GroupThreeCutEightLowerGuard"]);
 eq("actual.imports",a.match(/^import .+$/gm),["import P196.Direct196Nongrowth.GroupThreeCutEightActualLowerFrame","import P196.Direct196Nongrowth.GroupThreeCutEightNinthObstruction"]);
 for(const[k,t]of [["generic",s],["actual",a]]){
  has(k+".lexical_backCarry_scope",t,"open "+(k==="actual"?"Lychrel196 ":"")+"DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization");
  for(const opt of["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"])has(k+".option."+opt,t,"set_option "+opt);
  C(k+".no_unproved_or_native_bypass",!/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(t.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"")));
  has(k+".status",t,"SOURCE_ONLY_UNCOMPILED");
 }
 const gm=JSON.parse(f.metadata.raw),am=JSON.parse(f.actualMetadata.raw);
 eq("generic.metadata.source",gm.source,f.source.pin);eq("generic.metadata.audit",gm.audit,f.audit.pin);
 eq("actual.metadata.source",am.source,f.actualSource.pin);eq("actual.metadata.audit",am.audit,f.actualAudit.pin);
 eq("metadata.endpoint_counts",[gm.endpoints.length,am.endpoints.length],[2,1]);
 const metas=[...gm.endpoints,...am.endpoints];
 const audits=[f.audit.raw,f.actualAudit.raw];
 const exampleParts=t=>[...t.matchAll(/^example\b/gm)].map((m,i,all)=>t.slice(m.index,all[i+1]?.index??t.length));
 const examples=[...exampleParts(audits[0]),...exampleParts(audits[1])];
 eq("audit.complete_example_count",examples.length,3);
 const guardDef=H.block(f.double.raw,"DoubleLowGuard").split("\n\n/--")[0].trimEnd();
 const guardBody=guardDef.slice(guardDef.indexOf(":=")+2).trim();
 eq("guard.definition",Q(guardBody),Q("a % 5 = 0 ∨ (a % 5 = 1 ∧ 2*s+t≤5) ∨ (a % 5 = 2 ∧ s=0 ∧ t≤1) ∨ (a % 5 = 4 ∧ (s=2 ∨ (s=1 ∧ 1≤t)))"));
 function expandGuards(t){
  const name="_root_.Direct196Nongrowth.DoubleLowGuard";let count=0,pos=0;
  for(;;){const at=t.indexOf(name,pos);if(at<0)break;let end=at+name.length;const args=[];
   for(let k=0;k<3;k++){while(/\s/.test(t[end]||""))end++;const start=end;C("guard.argument_group."+count+"."+k,t[end]==="(");let depth=0;do{if(t[end]==="(")depth++;if(t[end]===")")depth--;end++;if(end>t.length)throw Error("Guard argument unterminated");}while(depth);args.push(t.slice(start,end));}
   const replacement="("+X.subst(guardBody,{a:args[0],s:args[1],t:args[2]})+")";
   t=t.slice(0,at)+replacement+t.slice(end);pos=at+replacement.length;count++;
  }return {text:t,count};
 }
 const completeEndpoints=[];
 for(let i=0;i<3;i++){
  const sg=sigs[i],meta=metas[i],ex=examples[i],es=H.signature(ex.replace(/:=\s*@/,":= by\n exact @"),"",true),expanded=expandGuards(sg.type);
  eq("metadata."+i+".name",meta.name,names[i]);eq("metadata."+i+".argument_count",meta.argument_count,parsed[i].length);
  eq("metadata."+i+".argument_names",meta.arguments,expectedNames[i]);eq("metadata."+i+".full_type",Q(meta.complete_type),Q(sg.type));
  eq("audit."+i+".full_expansion",Q(es.type),Q(expanded.text));
  eq("audit."+i+".metadata_full_expansion",Q(meta.expanded_audit_type),Q(es.type));
  eq("audit."+i+".guard_count",expanded.count,[2,0,1][i]);
  const application=ex.slice(ex.indexOf(":=",es.header.length)).split("\n#check")[0].replace(/^:=\s*/,"").trim();
  eq("audit."+i+".fully_applied",H.words(application),["@"+meta.fully_qualified_name,...expectedNames[i]]);
  has("audit."+i+".check",ex,"#check @"+meta.fully_qualified_name);
  has("audit."+i+".axioms",ex,"#print axioms "+meta.fully_qualified_name);
  completeEndpoints.push({name:names[i],argument_count:parsed[i].length,complete_header:sg.header,complete_return:sg.result,complete_literal_audit:ex.trim(),guard_expansion_count:expanded.count});
 }
 const helpers=["ng_emission","low_bounds","back_bounds","ng_relation","low_bit","back_bit","growth_identity"];
 eq("generic.private_helper_inventory",[...s.matchAll(/^private theorem (\w+)/gm)].map(x=>x[1]),helpers);
 eq("actual.private_helper_inventory",(a.match(/^private /gm)||[]).length,0);
 for(const n of helpers)eq("helper.literal."+n,H.block(s,n),H.block(f.helperSource.raw,n));
 const apiNames=["Admissible","carry","backCarry","output","nextWidth","nextColumns","column_equation","back_column_equation","output_bounded","carry_bounded","next_column_overflow_interior","admissible_next","canonical_admissible"];
 const apiHeaders={};
 for(const n of apiNames){const b=H.block(f.foundation.raw,n).split("\n\n/--")[0].trimEnd();apiHeaders[n]=b;C("foundation.public."+n,!b.startsWith("private "));}
 has("foundation.column_equation",apiHeaders.column_equation,"output q i + 10 * carry q (i + 1) = q i + carry q i");
 has("foundation.back_column_equation",apiHeaders.back_column_equation,"backOutput q L i + 10 * backCarry q L i = q i + backCarry q L (i + 1)");
 has("foundation.growing_interior",apiHeaders.next_column_overflow_interior,"nextColumns q L i + 10 * (carry q (i + 1) + carry q (L - i + 1)) = q i + q (i - 1) + carry q i + carry q (L - i)");
 has("foundation.admissible_symmetry",apiHeaders.Admissible,"∀ i, i < L → q i = q (L - 1 - i)");
 has("foundation.next_admissible",apiHeaders.admissible_next,"Admissible (nextWidth q L) (nextColumns q L)");
 has("foundation.actual_admissible",apiHeaders.canonical_admissible,"Admissible L (columnSum d L)");
 const history=JSON.parse(f.normalization.raw),edits=history.edits;
 eq("normalization.edit_count",edits.length,22);
 eq("normalization.kind_counts",["literal_low_bounds","literal_back_bounds","literal_column_equation"].map(k=>edits.filter(e=>e.kind===k).length),[10,9,3]);
 eq("normalization.no_native_failure",history.native_failure,false);
 eq("normalization.old_pin",history.original_source,f.originalSource.pin);eq("normalization.current_pin",history.current_source,f.source.pin);
 let forward=old,inverse=s;
 const typedSpecializations=[];
 for(let k=0;k<edits.length;k++){
  const e=edits[k],rhs=e.before.split(":=")[1].trim(),words=H.words(rhs);
  eq("normalization."+k+".single_old",forward.split(e.before).length-1,1);
  eq("normalization."+k+".single_new",inverse.split(e.after).length-1,1);
  eq("normalization."+k+".same_rhs",e.after.split(":=")[1].trim(),rhs);
  const declarationName=/have (\w+)/.exec(e.before)[1];eq("normalization."+k+".same_local_name",/have (\w+)/.exec(e.after)[1],declarationName);
  let expected,type=e.after.slice(e.after.indexOf(":")+1,e.after.indexOf(":=")).trim(),i,q,L;
  if(words[0]==="low_bounds"){q=words[1];i=Number(words[2]);expected="10 * carry "+q+" "+(i+1)+" ≤ "+q+" "+i+" + carry "+q+" "+i+" ∧ "+q+" "+i+" + carry "+q+" "+i+" ≤ 10 * carry "+q+" "+(i+1)+" + 9";}
  else if(words[0]==="back_bounds"){q=words[1];L=words[2];i=Number(words[3]);expected="10 * backCarry "+q+" "+L+" "+i+" ≤ "+q+" "+i+" + backCarry "+q+" "+L+" "+(i+1)+" ∧ "+q+" "+i+" + backCarry "+q+" "+L+" "+(i+1)+" ≤ 10 * backCarry "+q+" "+L+" "+i+" + 9";}
  else if(words[0]==="column_equation"){q=words[1];i=Number(words[2]);expected="output "+q+" "+i+" + 10 * carry "+q+" "+(i+1)+" = "+q+" "+i+" + carry "+q+" "+i;}
  else throw Error("Unexpected normalization RHS");
  C("normalization."+k+".literal_index",i===8||i===9,{i,successor:i+1});
  eq("normalization."+k+".definitionally_specialized_type",Q(type),Q(expected));
  typedSpecializations.push({name:declarationName,call:rhs,type,index:i,successor:i+1});
  forward=forward.replace(e.before,e.after);inverse=inverse.replace(e.after,e.before);
 }
 eq("normalization.whole_forward",U.pin(forward),f.source.pin);eq("normalization.whole_inverse",inverse,old);
 for(let i=0;i<2;i++)eq("normalization.public_header."+i,H.signature(old,names[i]).header,sigs[i].header);
 eq("normalization.second_public_body_literal",H.block(old,names[1]),H.block(s,names[1]));
 const originalPacket=JSON.parse(f.originalPacket.raw),currentPacket=JSON.parse(f.packet.raw);
 for(const[path,key]of [["generic/ImportedAudit.lean.txt","audit"],["actual/GroupThreeCutEightActualNinthObstruction.lean.txt","actualSource"],["actual/ImportedAudit.lean.txt","actualAudit"],["actual/ENDPOINTS.json","actualMetadata"]]){
  const prev=originalPacket.files.find(x=>x.path===path),cur=currentPacket.files.find(x=>x.path===path);
  eq("history.unchanged."+key,prev.git_blob,pins[key]);eq("packet.current."+key,cur.git_blob,pins[key]);
 }
 const gp=H.signature(f.guardSource.raw,"lower_eighth_guard_restrictions"),ap=H.signature(f.actualParent.raw,"actual_lower_eighth_correlated_guards");
 const gpBinders=H.binders(gp.header,"lower_eighth_guard_restrictions"),apBinders=H.binders(ap.header,"actual_lower_eighth_correlated_guards");
 eq("generic.parent_whole_result",Q(X.project(sigs[0].result,[1])),Q(X.strip(gp.result)));
 eq("actual.parent_whole_result",Q(X.project(sigs[2].result,[1])),Q(X.strip(ap.result)));
 for(let i=0;i<7;i++){eq("generic.parent_binder_name."+i,parsed[0][i].name,gpBinders[i].name);if(i!==3)eq("generic.parent_binder_type."+i,Q(parsed[0][i].type),Q(gpBinders[i].type));}
 eq("generic.only_strengthened_interior",Q(parsed[0][3].type),"10≤L");eq("generic.parent_interior",Q(gpBinders[3].type),"9≤L");
 eq("actual.original_seven_callers",parsed[2].map(b=>({name:b.name,type:Q(b.type)})),apBinders.map(b=>({name:b.name,type:Q(b.type)})));
 eq("actual.new_conclusion",Q(X.project(sigs[2].result,[2])),Q("Palindrome (orbit 196 (t+7)) → 10≤W ∧ columnSum f W 9≠3 ∧ columnSum f W 9≠12"));
 const tail=X.project(sigs[0].result,[2]);
 has("generic.same_N",tail,"let N := L+3");has("generic.same_D",tail,"let d := nextColumns e (L+2)");
 has("generic.same_S",tail,"let s := nextColumns q N");
 has("generic.conditional_D_back_zero",tail,"backCarry d N 8=0 →");
 has("generic.actual_Guard8",tail,"DoubleLowGuard (s 8) (carry s 8+carry s (N+1-1-8)) (carry (nextColumns s (N+1)) 8+carry (nextColumns s (N+1)) (N+1-1-8))");
 has("generic.exact_ninth_exclusions",tail,"f 9≠3 ∧ f 9≠12");
 const proof=H.block(s,names[0]),proof2=H.block(s,names[1]),proofA=H.block(a,names[2]);
 has("proof.same_parent_application",proof,"GroupThreeCutEightLowerGuard.lower_eighth_guard_restrictions f L hf (by omega) hp h8lo h8hi");
 has("proof.parent_first",proof,"refine ⟨hGen,?_⟩");
 has("proof.guard_restrictions_application",proof,"have hRestricted := hGen.2 hD0 hGuard");
 has("proof.restriction_tuple",proof,"obtain ⟨_hSLow,_hSLo,_hSHi,_hSVals,_hRNe12,_hR9,hR10,hR14,_hR16,_hR17⟩ := hRestricted");
 const restricted=X.project(gp.result,[2]);
 has("parent.R10_requires_one",restricted,"r 8=10 → backCarry r N 9=1");
 has("parent.R14_requires_zero",restricted,"r 8=14 → backCarry r N 9=0 ∧ backCarry q N 9=0");
 has("parent.x12_requires_Dback9_zero",gp.result,"f 8=12 → backCarry d N 9=0");
 for(const[q,width,adm]of [["f","L","hf"],["a","(L+1)","hAdmA"],["e","(L+2)","hAdmE"]]){
  has("growth."+q+".same_actual_equation",proof,"growth_identity "+q+" "+width+" 9 "+adm);
 }
 for(const[q,ng]of [["d","hDNG"],["u","hUNG"]])has("ng."+q+".same_actual_equation",proof,"ng_relation "+q+" N 9 "+(q==="d"?"hAdmD":"hAdmU")+" (by omega) "+ng);
 for(const[q,next,w]of [["f","a","L"],["a","e","(L+1)"],["e","d","(L+2)"]])has("admissibility."+next,proof,"NormalizationBridge.admissible_next "+q+" "+w);
 const proofSteps=[
 ["F9sum","have hSumFour : output f 9+backCarry f L 9=4"],
 ["A9","have hA9 : a 9+6=f 8"],["E9","have hE9 : e 9+16=2*f 8"],["D9","have hD9 : d 9+25=3*f 8"],
 ["Dzero","have hDBack9 : backCarry d N 9=0"],["Dlow9","have hDLow9 : carry d 9=0"],["Dlow10","have hDLow10 : carry d 10=0"],
 ["U9","have hU9 : u 9=2*d 9+backCarry d N 10"],["Uback9","have hUBack9 : backCarry u N 9=1"],
 ["Ulow9","have hULow9 : carry u 9=1"],["Ulow10","have hULow10 : carry u 10=1"],
 ["R10","have hr10 : r 8=10"],["R14","have hr14 : r 8=14"]
 ];
 for(const[id,t]of proofSteps)has("proof.stage."+id,proof,t);
 has("proof.explicit_growth_F_index",proof,"change a 9+10*backCarry f L 8= output f 9+f 8+backCarry f L 9 at hFA");
 has("proof.explicit_growth_A_index",proof,"change e 9+10*backCarry a (L+1) 8= output a 9+a 8+backCarry a (L+1) 9 at hAE");
 has("proof.explicit_growth_E_index",proof,"change d 9+10*backCarry e (L+2) 8= output e 9+e 8+backCarry e (L+2) 9 at hED");
 has("proof.explicit_ng_D_index",proof,"change u 9+10*(carry d 10+backCarry d N 9)= 2*d 9+carry d 9+backCarry d N 10 at hDU");
 has("proof.explicit_ng_U_index",proof,"change r 9+10*(carry u 10+backCarry u N 9)= 2*u 9+carry u 9+backCarry u N 10 at hUR");
 // Independent interval algebra: split only the three explicit x values and the two rejected F9 values.
 // Each unchosen actual carry remains the whole interval [0,1]; no carry-state enumeration or author replay occurs.
 const I=(lo,hi)=>({lo,hi}),bit=I(0,1),add=(x,y)=>I(x.lo+y.lo,x.hi+y.hi),scale=(c,x)=>c>=0?I(c*x.lo,c*x.hi):I(c*x.hi,c*x.lo),exact=x=>I(x,x);
 const quotient=x=>I(Math.floor(x.lo/10),Math.floor(x.hi/10));
 const stages=[];
 const force=(id,sum,want)=>{const got=quotient(sum);eq(id,got,exact(want));return want;};
 const allX=I(10,12);
 force("interval.lowF9",add(allX,bit),1);force("interval.backF8",add(allX,bit),1);
 force("interval.lowA9",add(I(0,2),bit),0);force("interval.backA8",add(I(0,2),bit),0);
 force("interval.lowE9",add(allX,bit),1);force("interval.backE8",add(allX,bit),1);
 const f9Cases=[];
 for(const y of[3,12]){
  const low10=quotient(exact(y+1)).lo,back9=quotient(add(exact(y),bit));
  eq("interval.F9."+y+".unique_back9",back9,I(y===3?0:1,y===3?0:1));
  const output=y+1-10*low10,sum=output+back9.lo;
  eq("interval.F9."+y+".sum_four",sum,4);
  f9Cases.push({f9:y,lowF9:1,lowF10:low10,backF9:back9.lo,outputF9:output,output_plus_back:sum,backF10_interval:bit});
 }
 for(const x of[10,11,12]){
  const a8=x-10,e8=x,d8=x-3,a9=x-6,e9=2*x-16,d9=3*x-25;
  eq("affine."+x+".A_growth_balance",a9+10,4+x);
  eq("affine."+x+".E_growth_balance",e9,a9+a8);
  eq("affine."+x+".D_growth_balance",d9+10,e9+1+e8);
  force("interval."+x+".backA9",add(exact(a9),bit),0);
  force("interval."+x+".lowA10",exact(a9),0);
  force("interval."+x+".backE9",add(exact(e9),bit),0);
  force("interval."+x+".lowE10",exact(e9+1),0);
  const row={x,a8,e8,d8,a9,e9,d9,free_back10:bit};
  if(x===12){
   const backD9=force("interval.x12.backD9",add(exact(d9),bit),1);
   C("contradiction.x12.retained_Dback9",backD9!==0,{actual_back:backD9,parent_requires:0});
   Object.assign(row,{contradiction:{field:"backCarry d N 9",derived:1,retained:0}});
  }else{
   force("interval."+x+".backD9",add(exact(d9),bit),0);
   force("interval."+x+".lowD9",add(exact(d8),bit),0);
   force("interval."+x+".lowD10",exact(d9),0);
   const u8=2*d8,u9=add(exact(2*d9),bit);
   force("interval."+x+".backU9",add(u9,bit),1);
   force("interval."+x+".lowU9",add(exact(u8),bit),1);
   force("interval."+x+".lowU10",add(u9,exact(1)),1);
   const r8=2*u8+1-19,r9=add(add(scale(2,u9),exact(-19)),bit);
   eq("affine."+x+".R8",r8,x===10?10:14);
   const forcedBack=force("interval."+x+".backR9",add(r9,bit),x===10?0:1),required=x===10?1:0;
   C("contradiction."+x+".retained_R_back",forcedBack!==required,{r8,r9,derived:forcedBack,retained:required});
   Object.assign(row,{u8,u9,r8,r9,contradiction:{field:"backCarry r N 9",derived:forcedBack,retained:required}});
  }
  stages.push(row);
 }
 eq("affine.exhaustive_integer_x_cases",stages.map(r=>r.x),[10,11,12]);
 C("interval.no_carry_assignments",stages.every(r=>r.free_back10.lo===0&&r.free_back10.hi===1));
 const backBitRows=[];
 for(const b of[1,11,5,15]){
  const lowNext=Math.floor((b+1)/10),backCurrent=quotient(add(exact(b),bit));
  C("backbit."+b+".unique_current",backCurrent.lo===backCurrent.hi,backCurrent);
  const constant=2*b+1-10*(lowNext+backCurrent.lo),required=b===1||b===11?1:0;
  eq("backbit."+b+".output_constant",constant,required===1?3:11);
  eq("backbit."+b+".forbidden_wrong_bit",constant+(1-required),required===1?3:12);
  backBitRows.push({b,low:1,lowNext,backCurrent:backCurrent.lo,output:{constant,coefficient_of_next_back:1},required_next_back:required});
 }
 has("backbit.same_low",proof2,"rw [hLow] at hLowBounds");
 has("backbit.same_map",proof2,"rw [hBF,hLow] at hEquation");
 has("backbit.exact_actual_point",proof2,"ng_relation b L i hb hRoom hNG");
 eq("backbit.no_f_admissibility",parsed[1].filter(z=>/Admissible/.test(z.type)).map(z=>z.name),["hb"]);
 has("actual.exact_parent_call",proofA,"GroupThreeCutEightActualLowerFrame.actual_lower_eighth_correlated_guards t W f ht hf hRoom hPrefix");
 has("actual.parent_preserved_first",proofA,"refine ⟨hParent,?_⟩");
 has("actual.future_pal_only_internal",proofA,"intro hPal");
 has("actual.interval_from_parent",proofA,"obtain ⟨hF8lo,hF8hi,_hLower,hForward⟩ := hParent hPal");
 has("actual.exact_canonical_admissibility",proofA,"NormalizationBridge.canonical_admissible (orbit 196 (t-3)) f W hf");
 has("actual.symmetry_projection",proofA,"have hSym := hAdm.2.2.2.1 0 (by omega)");
 has("actual.reflected_index",proofA,"have hIndex : W-1-0=8 := by omega");
 has("actual.explicit_reflection_rewrite",proofA,"rw [hIndex] at hSym");
 eq("actual.width9.reflection",9-1-0,8);
 C("actual.width9.contradiction",18>12,{prefix_F0:18,parent_F8_upper:12,symmetry_at_width:9});
 C("actual.width10.integer_successor",9+1===10);
 has("actual.same_guard_tuple",proofA,"obtain ⟨hD0,hGuards,_hRestrictions⟩ := hForward");
 has("actual.full7_generic_application",proofA,"GroupThreeCutEightNinthObstruction.lower_ninth_three_twelve_excluded (columnSum f W) W hAdm hWidth hPrefix hF8lo hF8hi");
 has("actual.guard8_same_N",proofA,"have hGuard8 := hGuards 8 (by dsimp only [N]; omega)");
 has("actual.same_exclusion",proofA,"have hExclusion := hNew.2 hD0 hGuard8");
 has("actual.final_tuple",proofA,"exact ⟨hWidth,hExclusion.1,hExclusion.2⟩");
 C("actual.guard_interior_minimum",8<10+3+1);
 for(const[key,n,k]of [["guardReview",225,18],["actualParentReview",181,17]]){
  const r=JSON.parse(f[key].raw);eq("reuse."+key+".status",r.status,"PASS_SOURCE_ONLY_UNCOMPILED");
  eq("reuse."+key+".checks",r.checks_passed,n);eq("reuse."+key+".findings",r.findings_count,k);
 }
 findings.push(
 {id:"scope",text:"Three new public endpoints have arities7/10/7. The actual seven caller hypotheses are unchanged; source-only review does not establish compilation or admission."},
 {id:"parent_guard",text:"The complete lower guard theorem result is the first conjunct, including both D-back branches, all clocks, width/admissibility records and every conditional R restriction."},
 {id:"parent_actual",text:"The entire actual lower-frame palindrome implication remains the first conjunct; no original return field or witness is replaced."},
 {id:"conditional_guard",text:"Generic exclusion is conditional on the actual D-back8 zero and DoubleLowGuard at the SAME S8. The actual theorem derives both from its retained parent."},
 {id:"room",text:"Generic interior10 is explicit. Actual width10 follows from old width9 and symmetry: width9 would identify F8 with F0=18, contradicting F8≤12."},
 {id:"first_stage",text:"F8 in10..12 fixes lowF9/backF8=1, lowA9/backA8=0 and lowE9/backE8=1."},
 {id:"F9",text:"Each rejected F9 value3/12 gives outputF9+backF9=4 while retaining arbitrary actual backF10."},
 {id:"growth_chain",text:"Three exact growing balances force A9=x−6,E9=2x−16,D9=3x−25 for x=F8."},
 {id:"x12",text:"At x12, D9=11 forces backD9=1, contradicting the retained lower branch x12→backD9=0."},
 {id:"x10",text:"At x10, D9=5 and U9∈[10,11] force R8=10,R9∈[1,4],backR9=0; the retained guard requires1."},
 {id:"x11",text:"At x11, D9=8 and U9∈[16,17] force R8=14,R9∈[13,16],backR9=1; the retained guard requires0."},
 {id:"backbit",text:"The independent pointwise nongrowing theorem retains actual low1 and maps b1/11 to3+δ, b5/15 to11+δ, forcing the stated next reflected bits."},
 {id:"normalization",text:"Exactly22 inferred result types were made explicit:10 low bounds,9 reflected bounds,3 column equations. Each RHS, all helper bodies, public types and actual source are unchanged."},
 {id:"normalization_status",text:"The successor is preventive. Original57178 remains immutable, and no native failure is asserted for either version."},
 {id:"audits",text:"All three imported examples have their complete literal types, expanded DoubleLowGuard bodies and explicit applications of every7/10/7 argument, followed by #check and #print axioms."},
 {id:"private_scope",text:"All seven required private helpers are present locally as exact copies. Required public Foundation symbols and DecimalZeroGap scope are available."},
 {id:"reuse",text:"The genuine225+18 guard and181+17 actual-parent reviews are bound and reused; their checkers and mathematical suites are not executed."},
 {id:"method",text:"New arithmetic is independently checked by interval algebra over only the explicit x=10,11,12 and rejected F9=3,12 cases. Free carry intervals remain[0,1]; no graph, model search, state census or author producer is run."},
 {id:"limits",text:"No host, Lean/native, provider-original, ref, activation or original intake action occurs. Native verification and final admission remain separate."},
 {id:"same_history",text:"Every a/e/d/u/r/q/s alias is built from the SAME input f/L or actual columnSum f/W; canonical histories and reflected carry indices are not reselected."}
 );
 return JSON.stringify({schema:"p196-independent-cut-eight-ninth-r1-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks_passed:checks.length,findings_count:findings.length,
 candidate:{packet:f.packet.pin,generic_source:f.source.pin,generic_audit:f.audit.pin,actual_source:f.actualSource.pin,actual_audit:f.actualAudit.pin},
 checks,findings,complete_endpoints:completeEndpoints,complete_generic_proofs:[proof,proof2],complete_actual_proof:proofA,
 retained_parent_results:{generic:gp.result,actual:ap.result},guard_definition:guardDef,typed_specializations:typedSpecializations,
 independent_interval_evidence:{free_bit_interval:bit,rejected_F9_cases:f9Cases,three_x_cases:stages,nongrowing_back_bit_cases:backBitRows},
 api_evidence:apiHeaders,reused_reviews:{guard:f.guardReview.pin,actual:f.actualParentReview.pin,replayed:false},
 source_history:{original:f.originalSource.pin,normalization:f.normalization.pin,only_explicit_types:true,native_failure:false},
 reviewer_history:input.reviewer_history,operations:input.operations},null,2)+"\n";
}
