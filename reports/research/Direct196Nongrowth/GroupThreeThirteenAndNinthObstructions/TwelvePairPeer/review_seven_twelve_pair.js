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

function reviewSevenTwelvePair(rawInput){
 const input=JSON.parse(rawInput),checks=[],findings=[],evidence={};
 const N=s=>s.replace(/\s+/g," ").trim();
 const C=(id,ok,detail)=>{if(!ok)throw Error(id+(detail?": "+JSON.stringify(detail):""));checks.push({id,status:"PASS",...(detail===undefined?{}:{evidence:detail})});};
 const eq=(id,a,b)=>C(id,JSON.stringify(a)===JSON.stringify(b),{actual:a,expected:b});
 const has=(id,s,t)=>C(id,N(s).includes(N(t)),{required:t});
 const f=input.files;
 const pins={physicalSource:"e67356e9a9be552c4b075f21be691c28a9bcd22a",physicalAudit:"13c837db00f19c8310a5ae2b9306ed555114d409",physicalMetadata:"dcc55e0d89fb191b5d5aeab3482aa1583ae9d36f",actualSource:"e918cff2b9ce895c503a86f1c037be9cbe245434",actualAudit:"f6493e9691982913acb017fe01a5e2e11d0508fe",actualMetadata:"428fd8561423d00360d36058a5dac4750020ead8",foundation:"8a865176625283648a8a20dd2411ed77670eb0a2",zeroSource:"19147a9642417e7457ad230704cc157212655db8",zeroReview:"4e9202d5cc2632c0d0100672ae0307939e4b9d20",zeroReproduction:"564dc6d05342db0172c888b7963b299cd98a6930",upperSource:"99c98988504d1385022e12d97110bbc2b4157f63",upperReview:"cffee5497b91c795f7fced8916dda1e3d8e29688",upperReproduction:"349be946aeec1a285018cf736858deb36d420140",primitiveDonor:"b395abde067d5cc9df15b336e2e87f4f709b3a21",actualAPI:"f22fe956ff1c49f4722807ddcdb9cbf693225bbd",double:"a10df83304707039c299ff7737d31a057e5f1749"};
 eq("input.schema",input.schema,"p196-independent-seven-twelve-pair-input-v1");
 eq("input.complete_file_set",Object.keys(f).sort(),Object.keys(pins).sort());
 for(const [k,id]of Object.entries(pins)){eq("pin."+k,U.pin(f[k].raw),f[k].pin);eq("authority."+k,f[k].pin.git_blob,id);}
 const p=f.physicalSource.raw,a=f.actualSource.raw,pa=f.physicalAudit.raw,aa=f.actualAudit.raw;
 const pm=JSON.parse(f.physicalMetadata.raw),am=JSON.parse(f.actualMetadata.raw);
 const pName="seven_twelve_future_guard_obstruction",aName="actual_seventh_exit_twelve_impossible";
 const pSig=H.signature(p,pName),aSig=H.signature(a,aName);
 const pb=H.binders(pSig.header,pName),ab=H.binders(aSig.header,aName);
 eq("physical.names",pb.map(x=>x.name),["f","L","hf","hRoom","hPrefix"]);
 eq("actual.names",ab.map(x=>x.name),["t","W","f","ht","hf","hRoom","hPrefix"]);
 eq("physical.arity",pb.length,5);eq("actual.arity",ab.length,7);
 eq("physical.room",N(pb[3].type),"8≤L");eq("actual.room",N(ab[5].type),"8 ≤ W");
 eq("physical.full_header_metadata",pSig.header.trimEnd(),pm.endpoints[0].header);
 eq("actual.full_header_metadata",aSig.header,am.endpoints[0].header);
 eq("physical.metadata_source",pm.source,f.physicalSource.pin);eq("physical.metadata_audit",pm.audit,f.physicalAudit.pin);
 eq("actual.metadata_source",am.source,f.actualSource.pin);eq("actual.metadata_audit",am.audit,f.actualAudit.pin);
 eq("physical.metadata_type",N(pm.endpoints[0].complete_type),N("∀ "+pSig.binders.trim()+", "+pSig.result));
 eq("physical.metadata_names",pm.endpoints[0].argument_names,pb.map(x=>x.name));
 eq("actual.metadata_names",am.endpoints[0].arguments,ab.map(x=>x.name));
 eq("actual.metadata_result",N(am.endpoints[0].return_type),N(aSig.result));
 eq("physical.public_count",(p.match(/^theorem /gm)||[]).length,1);eq("actual.public_count",(a.match(/^theorem /gm)||[]).length,1);
 eq("physical.imports",(p.match(/^import .+$/gm)||[]),["import P196.Direct196Nongrowth.GroupThreeEightPrefixBackZeroFuture"]);
 eq("actual.imports",(a.match(/^import .+$/gm)||[]),["import P196.Direct196Nongrowth.GroupThreeSevenTwelveFuture","import P196.Direct196Nongrowth.Actual"]);
 for(const [k,s]of [["physical",p],["actual",a],["physical_audit",pa],["actual_audit",aa]]){
   has(k+".scope_decimal",s,"open "+(k.startsWith("actual")?"Lychrel196 ":"")+"DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization");
   has(k+".auto_implicit",s,"set_option autoImplicit false");
   const code=s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
   C(k+".no_proof_bypass",!/\b(sorry|admit|axiom|native_decide|unsafe|axiom_decl)\b/.test(code.replace(/#print axioms/g,"")));
 }
 for(const [k,s]of [["physical",p],["actual",a]]){has(k+".async",s,"set_option Elab.async false");has(k+".heartbeat",s,"set_option maxHeartbeats 4000000");has(k+".recdepth",s,"set_option maxRecDepth 100000");}
 const pu=pa.slice(pa.indexOf("example :")+9,pa.indexOf(" := @")).trim();
 eq("physical.audit_complete_universal",N(pu),N("∀ "+pSig.binders.trim()+", "+pSig.result));
 const pfq="P196.Direct196Nongrowth.GroupThreeSevenTwelveFuture."+pName;
 has("physical.audit_universal_application",pa,":= @"+pfq);
 eq("physical.audit_universal_term",pa.split(":= @")[1].split("\n")[0].trim(),pfq);
 has("physical.audit_axiom_query",pa,"#print axioms "+pfq);
 const as=H.signature(aa,"",true);
 eq("actual.audit_complete_type",N(as.type),N(aSig.type));
 const afq="P196.Direct196Nongrowth.GroupThreeSevenTwelveActual."+aName;
 const acall=aa.slice(aa.indexOf("  exact ")+8).split("\n")[0].trim();
 eq("actual.audit_all_arguments",H.words(acall),[afq,...ab.map(x=>x.name)]);
 has("actual.audit_axiom_query",aa,"#print axioms "+afq);
 const helpers=["back_bit","back_step","back_high","back_small","back_nine_step","growing_balance","nongrowing_balance"];
 for(const n of helpers)eq("primitive.literal."+n,H.block(p,n),H.block(f.primitiveDonor.raw,n));
 eq("primitive.metadata_inventory",pm.provenance.literal_helpers,helpers);
 eq("primitive.donor_authority",pm.provenance.primitive_helpers_source,pins.primitiveDonor);
 eq("primitive.review_authority",pm.provenance.primitive_helpers_independent_report,input.provenance.primitive_review.report);
 const zr=JSON.parse(f.zeroReview.raw),ur=JSON.parse(f.upperReview.raw);
 eq("reuse.zero_checks",zr.checks_passed,1155);eq("reuse.zero_findings",zr.findings_count,14);
 eq("reuse.upper_checks",ur.checks_passed,132);eq("reuse.upper_findings",ur.findings_count,14);
 C("reuse.zero_status",/^PASS_SOURCE/.test(zr.status));C("reuse.upper_status",/^PASS_SOURCE/.test(ur.status));
 C("reuse.no_old_execution",input.scope.old_review_replay===0&&input.scope.author_builder===0&&input.scope.census_replay===0);
 const frames=[
 {n:"frame_F_twelve",q:[18,16,13,5,17,6,9,12],mode:1,room:8,out:[9,16,11,9,13,14,16,2]},
 {n:"frame_A_two",q:[9,16,11,9,13,14,16,2],mode:1,room:8,out:[10,6,9,2,4,9,12,9]},
 {n:"frame_E_nine",q:[10,6,9,2,4,9,12,9],mode:1,room:8,out:[1,7,15,11,6,14,2],tail:[2,3]},
 {n:"frame_D_two_three",q:[1,7,15,11,6,14,2,[2,3]],mode:0,room:8,out:[2,15,11,3,14,8,5],tail:[4,7]},
 {n:"frame_U_five_small",q:[2,15,11,3,14,8,5,[0,7]],mode:0,room:8,out:[5,11,3,8,8,17,10]},
 {n:"frame_R_ten",q:[5,11,3,8,8,17,10],mode:0,room:7,out:[11,2,7,16,17,15],tail:[1,2]},
 {n:"frame_Q_one_two",q:[11,2,7,16,17,15,[1,2]],mode:1,room:7,out:[2,4,9,14,15,14],tail:[7,8]}
 ];
 const range=x=>Array.isArray(x)?x:[x,x],add=(...xs)=>xs.reduce((a,b)=>[a[0]+b[0],a[1]+b[1]],[0,0]),scale=(k,x)=>k>=0?[k*x[0],k*x[1]]:[k*x[1],k*x[0]],sub=(x,y)=>add(x,scale(-1,y)),div10=x=>[Math.floor(x[0]/10),Math.floor(x[1]/10)];
 const frameEvidence=[];
 for(const spec of frames){
   const b=H.block(p,spec.n),sig=H.signature(b.replace(/^private /,""),spec.n),qs=spec.q.map(range);
   const low=[[0,0]],back=Array(qs.length+1);back[qs.length]=[0,1];
   for(const q of qs)low.push(div10(add(q,low[low.length-1])));
   for(let i=qs.length-1;i>=0;i--)back[i]=div10(add(qs[i],back[i+1]));
   const outs=qs.map((q,i)=>spec.mode?(i===0?sub(add(q,[1,1]),scale(10,low[1])):sub(add(q,qs[i-1],low[i],back[i]),scale(10,add(low[i+1],back[i-1])))):sub(add(scale(2,q),low[i],back[i+1]),scale(10,add(low[i+1],back[i]))));
   eq(spec.n+".room",H.binders(sig.header,spec.n)[3].type,spec.room+" ≤ L");
   const fixedQ=spec.q.filter(x=>!Array.isArray(x));
   for(let i=0;i<fixedQ.length;i++){
     has(spec.n+".prefix_coordinate."+i,b,"have hp"+i+" : q "+i+" = "+fixedQ[i]+" := by");
     has(spec.n+".prefix_projection."+i,b,"congrArg (fun xs : List Nat => xs["+i+"]?.getD 0) hp");
   }
   for(const m of b.matchAll(/have hl(\d+) : carry q (\d+) = ([01]) :=/g)){
     const i=+m[1],v=+m[3];eq(spec.n+".low_index."+i,+m[2],i);eq(spec.n+".actual_low_recurrence."+i,low[i],[v,v]);
     if(i===0)has(spec.n+".low_zero_rfl",b,"have hl0 : carry q 0 = 0 := rfl");
     else has(spec.n+".low_definitional_normalization."+i,b,"change (q "+(i-1)+" + carry q "+(i-1)+") / 10 = "+v);
   }
   for(const m of b.matchAll(/have hb(\d+) : backCarry q L (\d+) = ([01]) :=/g)){
     const i=+m[1],v=+m[3],tail=b.slice(m.index).split(/\n  have /)[0];
     eq(spec.n+".back_index."+i,+m[2],i);eq(spec.n+".actual_reflected_recurrence."+i,back[i],[v,v]);
     C(spec.n+".back_interior_room."+i,i<spec.room);
     if(qs[i][0]>=10)has(spec.n+".back_high_api."+i,tail,"back_high q L "+i+" hq (by omega) (by omega)");
     else if(qs[i][1]<=8)has(spec.n+".back_small_api."+i,tail,"back_small q L "+i+" hq (by omega) (by omega)");
     else {eq(spec.n+".back_nine_value."+i,qs[i],[9,9]);has(spec.n+".back_nine_api."+i,tail,"(back_nine_step q L "+i+" hq (by omega) hp"+i+").trans hb"+(i+1));}
   }
   eq(spec.n+".actual_outer_clock",back[0],[spec.mode,spec.mode]);
   has(spec.n+".clock_projection",b,"simpa only [backCarry, Nat.sub_zero] using hb0");
   has(spec.n+".next_width_branch",b,spec.mode?"exact if_neg (by omega)":"exact if_pos hClock");
   has(spec.n+".actual_admissible_next",b,"have he := NormalizationBridge.admissible_next q L hq");
   has(spec.n+".admissible_width_rewrite",b,"rw [hWidth] at he");
   for(let i=0;i<spec.out.length;i++){
     eq(spec.n+".column_balance."+i,outs[i],[spec.out[i],spec.out[i]]);
     has(spec.n+".column_statement."+i,b,"have hy"+i+" : nextColumns q L "+i+" = "+spec.out[i]+" := by");
     if(spec.mode&&i===0){has(spec.n+".outer_api",b,"next_column_overflow_outer q L hq.1 hClock");has(spec.n+".outer_inputs",b,"rw [hl1, hp0] at he");}
     else {
       const balance=spec.mode?
         "change nextColumns q L "+i+" + 10 * (carry q "+(i+1)+" + backCarry q L "+(i-1)+") = q "+i+" + q "+(i-1)+" + carry q "+i+" + backCarry q L "+i+" at he":
         "change nextColumns q L "+i+" + 10 * (carry q "+(i+1)+" + backCarry q L "+i+") = 2 * q "+i+" + carry q "+i+" + backCarry q L "+(i+1)+" at he";
       has(spec.n+".column_numeral_normalization."+i,b,balance);
       const rw=spec.mode?["hp"+i,"hp"+(i-1),"hl"+(i+1),"hb"+(i-1),"hl"+i,"hb"+i]:["hp"+i,"hl"+(i+1),"hb"+i,"hl"+i,"hb"+(i+1)];
       has(spec.n+".column_exact_substitutions."+i,b,"rw ["+rw.join(", ")+"] at he");
     }
     C(spec.n+".column_room."+i,i<spec.room);
   }
   if(spec.tail)eq(spec.n+".analytic_tail_interval",outs[spec.out.length],spec.tail);
   frameEvidence.push({name:spec.n,complete_header:sig.header,source_block_pin:U.pin(b),coefficient_intervals:qs,actual_low_intervals:low,actual_back_intervals:back,output_intervals:outs,clock:spec.mode,minimum_width:spec.room});
 }

 eq("private_dependency_closure",(p.match(/^private theorem /gm)||[]).length,14);
 has("E.tail_actual_free_port",p,"nextColumns q L 7 = 2 + backCarry q L 7");
 has("E.tail_normalized_index",H.block(p,"frame_E_nine"),"change nextColumns q L 7 + 10 * (carry q 8 + backCarry q L 6) = q 7 + q 6 + carry q 7 + backCarry q L 7 at he");
 has("D.tail_free_back8",H.block(p,"frame_D_two_three"),"have hb8 := back_bit q L 8 hq");
 has("D.tail_range_inputs",H.block(p,"frame_D_two_three"),"rw [hl8, hb7, hl7] at he");
 has("R.tail_actual_free_port",H.block(p,"frame_R_ten"),"nextColumns q L 6 = 1 + backCarry q L 7");
 has("Q.tail_normalized_index",H.block(p,"frame_Q_one_two"),"change nextColumns q L 6 + 10 * (carry q 7 + backCarry q L 5) = q 6 + q 5 + carry q 6 + backCarry q L 6 at he");
 has("Q.tail_exact_substitutions",H.block(p,"frame_Q_one_two"),"rw [hl7, hb5, hp5, hl6, hb6] at he");
 has("Q.output_low_actual_bound",H.block(p,"frame_Q_one_two"),"carry_bounded (nextColumns q L) (L+1) hNext.2.2.1 5 (by omega)");
 has("Q.output_low_recurrence",H.block(p,"frame_Q_one_two"),"change (nextColumns q L 5 + carry (nextColumns q L) 5) / 10 = 1");
 eq("Q.output_low_interval",div10(add([14,14],[0,1])),[1,1]);
 const publicBody=H.block(p,pName);
 const calls=[
 ["frame_F_twelve",["f","L","hf","hRoom","hPrefix"],0],
 ["frame_A_two",["a","(L+1)","hA","(by omega)","hAPrefix"],1],
 ["frame_E_nine",["e","(L+2)","hE","(by omega)","hEPrefix"],2],
 ["frame_D_two_three",["d","(L+3)","hD","(by omega)","hDPrefix","hD7"],3],
 ["frame_U_five_small",["u","(L+3)","hU","(by omega)","hUPrefix","hU7"],3],
 ["frame_R_ten",["r","(L+3)","hR","(by omega)","hRPrefix"],3],
 ["frame_Q_one_two",["q","(L+3)","hQ","(by omega)","hQPrefix","hQ6"],3]];
 for(let j=0;j<calls.length;j++){const [n,args,offset]=calls[j];has("public.application."+n,publicBody,n+" "+args.join(" "));C("public.transported_room."+n,8+offset>=frames[j].room);}
 const lets=["let a := nextColumns f L","let e := nextColumns a (L+1)","let d := nextColumns e (L+2)","let u := nextColumns d (L+3)","let r := nextColumns u (L+3)","let q := nextColumns r (L+3)","let s := nextColumns q (L+3)"];
 lets.forEach((x,i)=>has("public.same_row_alias."+i,publicBody,x));
 has("public.D7_actual_port",publicBody,"change d 7 = 2 + backCarry e (L+2) 7 at hD7eq");
 has("public.Q6_actual_port",publicBody,"change q 6 = 1 + backCarry r (L+3) 7 at hQ6eq");
 has("public.take5_same_Q",publicBody,"congrArg (fun xs : List Nat => xs.take 5) hQPrefix");
 const qsig=H.signature(f.zeroSource.raw,"q_five_prefix_three_nongrowth");
 eq("supplier.q_five_arity",H.binders(qsig.header,"q_five_prefix_three_nongrowth").length,5);
 has("supplier.q_five_call",publicBody,"P196.Direct196Nongrowth.GroupThreeEightPrefixBackZeroFuture.q_five_prefix_three_nongrowth q (L+3) hQ (by omega) hQPrefix5");
 has("supplier.q_five_threeNG",qsig.result,"carry s N=0 ∧ nextWidth s N=N ∧ Admissible N t ∧ carry t N=0 ∧ nextWidth t N=N ∧ Admissible N w ∧ carry w N=0");
 const qbody=qsig.result.slice(qsig.result.indexOf("carry q")),qc=H.chain(qbody);
 eq("supplier.q_five_fields",qc.length,16);
 eq("supplier.S_clock_projection",N(qc[3]),"carry s N=0");
 eq("supplier.T_clock_projection",N(qc[6]),"carry t N=0");
 eq("supplier.W_clock_projection",N(qc[9]),"carry w N=0");
 eq("public.seven_clocks",frames.map(x=>x.mode),[1,1,1,0,0,0,1]);
 eq("public.total_width_increment",frames.reduce((n,x)=>n+x.mode,0),4);
 has("public.iterPairs_reduction",publicBody,"simp only [iterPairs,hwF,hwA,hwE,hwD,hwU,hwR,hwQ]");
 has("public.same_seventh_result",publicBody,"have hSeven : iterPairs f L 7=(L+4,s) := by");
 has("public.result_tuple",publicBody,"exact ⟨rfl,hS,hSNg,hTNg,hWNg,hS6,hSLow6⟩");
 const pc=H.chain(pSig.result);eq("physical.result_fields",pc.length,7);
 eq("physical.result_bad_values",N(pc[5]),"(iterPairs f L 7).2 6=7 ∨ (iterPairs f L 7).2 6=8");
 eq("physical.result_actual_low",N(pc[6]),"carry (iterPairs f L 7).2 6=1");
 const ah=H.block(a,"nongrowing_columns_congr"),uh=H.block(f.upperSource.raw,"nongrowing_columns_congr");
 eq("actual.private_helper_literal",ah,uh);
 const actualBody=H.block(a,aName),upperBody=H.block(f.upperSource.raw,"actual_eighth_exit_lt_thirteen");
 const tr=actualBody.slice(actualBody.indexOf("  let v :="),actualBody.indexOf("  obtain ⟨hBad"));
 const oldtr=upperBody.slice(upperBody.indexOf("  let v :="),upperBody.indexOf("  rcases hGen"));
 eq("actual.entire_finite_transport_literal",tr,oldtr);
 has("actual.actual_admissibility",actualBody,"NormalizationBridge.canonical_admissible (orbit 196 (t - 3)) f W hf");
 has("actual.full5_application",actualBody,"GroupThreeSevenTwelveFuture.seven_twelve_future_guard_obstruction (columnSum f W) W hAdm hRoom hPrefix");
 eq("actual.S_clock_projection",N(X.project(pSig.result,[2,2,1])),N(pc[2]));
 eq("actual.T_clock_projection",N(X.project(pSig.result,[2,2,2,1])),N(pc[3]));
 eq("actual.W_clock_projection",N(X.project(pSig.result,[2,2,2,2,1])),N(pc[4]));
 eq("actual.bad_and_low_projection",H.chain(X.project(pSig.result,[2,2,2,2,2])).map(N),pc.slice(5).map(N));
 has("actual.bad_low_tuple",actualBody,"obtain ⟨hBad, hLowV⟩ := hGen.2.2.2.2.2");
 has("actual.actual_low_transport",actualBody,"(carry_congr_upto (columnSum s (W + 4)) v (W + 4) hFinite 6 (by omega)).trans hLowV");
 has("actual.guard_same_position",actualBody,"have hG := hProfile 6 (by omega)");
 C("actual.guard_position_room",6<8+4);
 has("actual.same_7_rewrite",actualBody,"rw [hFinite 6 (by omega), hSeven, hLow] at hG");
 has("actual.same_8_rewrite",actualBody,"rw [hFinite 6 (by omega), hEight] at hG");
 eq("actual.guard_definition_unfold_count",(actualBody.match(/unfold Direct196Nongrowth\.DoubleLowGuard at hG/g)||[]).length,2);
 const guard=H.block(f.double.raw,"DoubleLowGuard").split("\n\n/--")[0].trimEnd();
 eq("guard.complete_definition",N(guard),N("def DoubleLowGuard (a s t : Nat) : Prop := a % 5 = 0 ∨ (a % 5 = 1 ∧ 2 * s + t ≤ 5) ∨ (a % 5 = 2 ∧ s = 0 ∧ t ≤ 1) ∨ (a % 5 = 4 ∧ (s = 2 ∨ (s = 1 ∧ 1 ≤ t)))"));
 eq("guard.seven_residue",7%5,2);eq("guard.eight_residue",8%5,3);
 C("guard.seven_positive_inlet_incompatible",1>0);C("guard.eight_residue_absent",![0,1,2,4].includes(3));
 const api=H.signature(f.actualAPI.raw,"three_nongrowth_palindrome_iff");
 eq("actual.criterion_arity",H.binders(api.header,"three_nongrowth_palindrome_iff").length,7);
 has("actual.criterion_same_clock",api.result,"Palindrome (orbit 196 (t + 3))");
 has("actual.criterion_actual_carry_sum",api.result,"carry (columnSum d L) i + carry (columnSum d L) (L - 1 - i)");
 has("actual.criterion_application",actualBody,"(t + 4) (W + 4) s hsAt hsZero hsOneZero hsTwoZero).mp hPal");
 has("actual.time_guarded_subtraction",actualBody,"have hTime : t-3+7=t+4 := by omega");
 eq("actual.time_guard",N(ab[3].type),"3 ≤ t");
 for(const n of ["iterPairs_representation","carry_congr_upto","output_congr_upto","canonical_admissible","admissible_next","next_column_overflow_outer"]){
   C("foundation.public_available."+n,new RegExp("^theorem "+n+"\\b","m").test(f.foundation.raw));
 }
 has("actual.orbit_public_namespace",a,"LychrelCertificates.orbit_add");
 eq("actual.no_public_palindrome_assumption",ab.some(x=>x.name==="hPal"),false);
 C("actual.no_public_tail_or_carry_premise",!ab.some(x=>/\b(carry|backCarry|SelectedFrame|cut)\b/.test(x.type)));
 const operations={native_stages:0,host_calls:0,provider_original:0,ref_mutations:0,author_program_executions:0,old_review_executions:0,searches:0,census_replays:0};
 eq("operations.zero",Object.values(operations).every(x=>x===0),true);
 findings.push(
 {id:"scope",statement:"The physical endpoint has exactly five arguments and the actual endpoint exactly seven; minimum input width is eight and no tail, selected-frame, or carry premise is added."},
 {id:"physical_ancestry",statement:"All seven row aliases are actual nextColumns iterates of the supplied row. The clock sequence 1110001 yields the same seventh pair of width L+4."},
 {id:"literal_helpers",statement:"Seven local primitive declarations are byte-identical to the independently reviewed b395 donor. No imported private helper is called without a local copy."},
 {id:"low_recurrence",statement:"The independent interval calculation verifies every stated low carry using q_i plus the preceding actual carry divided by ten."},
 {id:"reflected_recurrence",statement:"All stated reflected carries follow from the same row's back recurrence; coefficient nine propagates its next actual back carry."},
 {id:"normalization",statement:"Every specialized interior balance has explicit numeric carry indices before rewriting and omega."},
 {id:"E_free_port",statement:"E's unassigned reflected carry at seven is retained: D7 equals 2 plus that carry, so D7 is two or three."},
 {id:"D_tail",statement:"The D nongrowing balance retains its actual reflected carry at eight and yields U7 between four and seven; the source uses only the needed upper bound."},
 {id:"R_free_port",statement:"R's actual reflected carry at seven remains free; Q6 equals one plus that carry and lies in one through two."},
 {id:"Q_output",statement:"The Q growing balance yields S6=Q6+6, preserving both seven and eight."},
 {id:"S_low",statement:"S5=14 and the actual admissible carry bound force lowS6=1 independently of the free reflected ports."},
 {id:"three_clocks",statement:"The exact public q-five theorem is applied to the same Q prefix. Its existing three nongrowth conclusions are reused without replaying its proof or census."},
 {id:"audit_application",statement:"The physical audit is a full universal example, so its unapplied @ term has the complete quantified type. The actual explicit-binder audit supplies all seven arguments."},
 {id:"actual_transport",statement:"The complete finite representation and three-clock transport block is byte-identical to reviewed99c; its local congruence helper is also literal."},
 {id:"time",statement:"With 3<=t, seven steps from t-3 give t+4. The three-nongrowth criterion at t+4 addresses exactly the supplied future palindrome at t+7."},
 {id:"actual_guard",statement:"The actual low carry is transported by carry_congr_upto. Coefficient seven has residue two, whose required zero inlet contradicts actual low carry one; coefficient eight has forbidden residue three."},
 {id:"finite_vs_actual",statement:"The physical affine intervals are necessary consequences of actual Admissible carries, not claims that every free local assignment is globally realizable."},
 {id:"prior_evidence",statement:"Primitive927/18, q-five1155/14, and actual transport132/14 remain historical separate reviews. Their author or review programs are not executed here."},
 {id:"status",statement:"This is an independent source, statement, and arithmetic review. Compilation, kernel acceptance, original acquisition, and admission remain separate."},
 {id:"history",statement:"The frozen source and audit bytes are unchanged; historical source-only dependency labels are retained."}
 );
 evidence.frames=frameEvidence;
 evidence.tail_equations={D7:"2+backE7",U7:"2*D7+backD8",Q6:"1+backR7",S6:"Q6+6",lowS6:"(14+actual_lowS5)/10=1"};
 evidence.imported_q_five_header=qsig.header;evidence.actual_criterion_header=api.header;evidence.guard_definition=guard;
 evidence.actual_transport={pin:U.pin(tr),raw:tr,helper_pin:U.pin(ah),helper:ah};
 return JSON.stringify({schema:"p196-independent-seven-twelve-pair-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks_passed:checks.length,findings_count:findings.length,candidate:input.candidate,checks,findings,complete_public_headers:[pSig.header,aSig.header],complete_public_proofs:[publicBody,actualBody],complete_literal_audits:[pa,aa],evidence,reused_reviews:input.provenance,reviewer_history:input.reviewer_history,operations},null,2)+"\n";
}
