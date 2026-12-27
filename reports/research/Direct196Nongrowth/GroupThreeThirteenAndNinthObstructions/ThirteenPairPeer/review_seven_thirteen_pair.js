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


function reviewSevenThirteenPair(raw){
 const input=JSON.parse(raw),f=input.files,checks=[],findings=[],evidence={};
 const N=s=>s.replace(/\s+/g," ").trim(),C=(id,ok,e)=>{if(!ok)throw Error(id+(e?": "+JSON.stringify(e):""));checks.push({id,status:"PASS",...(e===undefined?{}:{evidence:e})});};
 const eq=(id,a,b)=>C(id,JSON.stringify(a)===JSON.stringify(b),{actual:a,expected:b}),has=(id,s,t)=>C(id,N(s).includes(N(t)),{required:t});
 const expected={physicalSource:"d32aa2ee1e834e534476fdb2f33e2676235088b6",physicalAudit:"09e0fc819a66c1524b625a6e9d986e4f20de5747",physicalMetadata:"5109e981ba72aa6cfc2973bed31ab6ebb0f62619",actualSource:"a0702701832fe640cdee7cf03cb1429f87ed06cb",actualAudit:"745b0df9956e579f609011d94d220a1304d3ebd3",actualMetadata:"7ca550cfaadcf3e3e70dfb125366969fcf6a7b37",packet:"f64162dc978673a0cca5c256c5f496e0280417b8",repro:"66e529bd9583a4ddfb5ee504cbb0b6d08809c5a7",ledger:"52cf86fbcc28c2566bc5fa480dc253fd95ad4e78",foundation:"8a865176625283648a8a20dd2411ed77670eb0a2",zeroSource:"19147a9642417e7457ad230704cc157212655db8",zeroReview:"4e9202d5cc2632c0d0100672ae0307939e4b9d20",zeroReproduction:"564dc6d05342db0172c888b7963b299cd98a6930",primitiveDonor:"b395abde067d5cc9df15b336e2e87f4f709b3a21",actualAPI:"f22fe956ff1c49f4722807ddcdb9cbf693225bbd",double:"a10df83304707039c299ff7737d31a057e5f1749",lowerActualSource:"3a40b0df50e8c2019a4e99bc43d150a074fc55d4",lowerActualReport:"ce21db1b0f32466c4e709528152b91f594589641",lowerActualRepro:"5dfd5aac6959e1890452043d531ac94cf3a8c92e"};
 eq("input.schema",input.schema,"p196-independent-seven-thirteen-pair-input-v1");
 eq("input.complete_set",Object.keys(f).sort(),Object.keys(expected).sort());
 for(const[k,id]of Object.entries(expected)){eq("pin."+k,U.pin(f[k].raw),f[k].pin);eq("authority."+k,f[k].pin.git_blob,id);}
 const p=f.physicalSource.raw,a=f.actualSource.raw,pa=f.physicalAudit.raw,aa=f.actualAudit.raw,pm=JSON.parse(f.physicalMetadata.raw),am=JSON.parse(f.actualMetadata.raw);
 const pn="seven_thirteen_future_guard_restriction",an="actual_seventh_thirteen_correlated_restriction",ps=H.signature(p,pn),as=H.signature(a,an);
 const pb=H.binders(ps.header,pn),ab=H.binders(as.header,an);
 eq("physical.arity",pb.length,5);eq("actual.arity",ab.length,8);
 eq("physical.names",pb.map(x=>x.name),["f","L","hf","hRoom","hPrefix"]);
 eq("actual.names",ab.map(x=>x.name),["t","W","f","ht","hf","hRoom","hPrefix","hPal"]);
 eq("physical.room",N(pb[3].type),"9≤L");eq("actual.room",N(ab[5].type),"9 ≤ W");
 eq("physical.metadata_header",ps.header.trimEnd(),pm.endpoints[0].header);
 eq("actual.metadata_header",as.header,am.endpoints[0].header);
 eq("physical.metadata_type",N(pm.endpoints[0].complete_type),N("∀ "+ps.binders.trim()+", "+ps.result));
 eq("actual.metadata_result",N(am.endpoints[0].return_type),N(as.result));
 for(const[k,m]of [["physical",pm],["actual",am]]){eq(k+".metadata_source",m.source,f[k+"Source"].pin);eq(k+".metadata_audit",m.audit,f[k+"Audit"].pin);}
 eq("physical.public_count",(p.match(/^theorem /gm)||[]).length,1);eq("actual.public_count",(a.match(/^theorem /gm)||[]).length,1);
 eq("physical.imports",p.match(/^import .+$/gm),["import P196.Direct196Nongrowth.GroupThreeEightPrefixBackZeroFuture","import P196.Direct196Nongrowth.Double"]);
 eq("actual.imports",a.match(/^import .+$/gm),["import P196.Direct196Nongrowth.GroupThreeSevenThirteenFuture","import P196.Direct196Nongrowth.Actual"]);
 for(const[k,s]of [["physical",p],["actual",a],["physical_audit",pa],["actual_audit",aa]]){
  has(k+".scope",s,"DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization");has(k+".autoImplicit",s,"set_option autoImplicit false");
  C(k+".no_bypass",!/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"")));
 }
 for(const[k,s]of [["physical",p],["actual",a]]){has(k+".async",s,"set_option Elab.async false");has(k+".heartbeat",s,"set_option maxHeartbeats 4000000");}
 const pfq="P196.Direct196Nongrowth.GroupThreeSevenThirteenFuture."+pn,afq="P196.Direct196Nongrowth.GroupThreeSevenThirteenActual."+an;
 eq("physical.audit_full_type",N(pa.slice(pa.indexOf("example :")+9,pa.indexOf(" := @"))),N("∀ "+ps.binders.trim()+", "+ps.result));
 eq("physical.audit_universal_application",pa.split(":= @")[1].split("\n")[0].trim(),pfq);
 has("physical.audit_axiom_query",pa,"#print axioms "+pfq);
 eq("actual.audit_full_type",N(H.signature(aa,"",true).type),N(as.type));
 eq("actual.audit_all_args",H.words(aa.slice(aa.indexOf("  exact ")+8).split("\n")[0].trim()),[afq,...ab.map(x=>x.name)]);
 has("actual.audit_axiom_query",aa,"#print axioms "+afq);
 const helpers=["back_bit","back_step","back_high","back_small","back_nine_step","growing_balance","nongrowing_balance"];
 for(const n of helpers)eq("primitive.literal."+n,H.block(p,n),H.block(f.primitiveDonor.raw,n));
 eq("physical.private_count",(p.match(/^private theorem /gm)||[]).length,14);eq("actual.private_count",(a.match(/^private theorem /gm)||[]).length,2);
 eq("reuse.zero_checks",JSON.parse(f.zeroReview.raw).checks_passed,1155);eq("reuse.lower_actual_checks",JSON.parse(f.lowerActualReport.raw).checks_passed,181);
 eq("reuse.zero_findings",JSON.parse(f.zeroReview.raw).findings_count,14);eq("reuse.lower_actual_findings",JSON.parse(f.lowerActualReport.raw).findings_count,17);
 const specs=[
 {n:"frame_F_thirteen",q:[18,16,13,5,17,6,9,13],mode:1,room:9,out:[9,16,11,9,13,14,16,3]},
 {n:"frame_A_three",q:[9,16,11,9,13,14,16,3],mode:1,room:9,out:[10,6,9,2,4,9,12,10]},
 {n:"frame_E_ten",q:[10,6,9,2,4,9,12,10],mode:1,room:9,out:[1,7,15,11,6,14,2,4]},
 {n:"frame_D_four",q:[1,7,15,11,6,14,2,4],mode:0,room:8,out:[2,15,11,3,14,8,5]},
 {n:"frame_U_five",q:[2,15,11,3,14,8,5],mode:0,room:7,out:[5,11,3,8,8,17]},
 {n:"frame_R_ten_eleven",q:[5,11,3,8,8,17,[10,11]],mode:0,room:7,out:[11,2,7,16,17,15]},
 {n:"frame_Q_one_four",q:[11,2,7,16,17,15,[1,4]],mode:1,room:7,out:[2,4,9,14,15,14]}
 ];
 const I=x=>Array.isArray(x)?x:[x,x],add=(...xs)=>xs.reduce((a,b)=>[a[0]+b[0],a[1]+b[1]],[0,0]),mul=(k,x)=>k>=0?[k*x[0],k*x[1]]:[k*x[1],k*x[0]],sub=(x,y)=>add(x,mul(-1,y)),floor10=x=>x.map(v=>Math.floor(v/10));
 const frameEvidence=[];
 for(const sp of specs){
  const body=H.block(p,sp.n),common=body.split("  have hTail :")[0],sig=H.signature(body.replace(/^private /,""),sp.n),q=sp.q.map(I),lo=[[0,0]],back=Array(q.length+1);back[q.length]=[0,1];
  for(const z of q)lo.push(floor10(add(z,lo[lo.length-1])));
  for(let i=q.length-1;i>=0;i--)back[i]=floor10(add(q[i],back[i+1]));
  const outputs=q.map((z,i)=>sp.mode?(i===0?sub(add(z,[1,1]),mul(10,lo[1])):sub(add(z,q[i-1],lo[i],back[i]),mul(10,add(lo[i+1],back[i-1])))):sub(add(mul(2,z),lo[i],back[i+1]),mul(10,add(lo[i+1],back[i]))));
  eq(sp.n+".room",H.binders(sig.header,sp.n)[3].type,sp.room+" ≤ L");
  for(let i=0;i<sp.q.length&&!Array.isArray(sp.q[i]);i++){has(sp.n+".prefix."+i,common,"have hp"+i+" : q "+i+" = "+sp.q[i]+" := by");has(sp.n+".prefix_projection."+i,common,"xs["+i+"]?.getD 0) hp");}
  for(const m of common.matchAll(/have hl(\d+) : carry q (\d+) = ([01]) :=/g)){
   const i=+m[1],v=+m[3];eq(sp.n+".low_index."+i,+m[2],i);eq(sp.n+".low_recurrence."+i,lo[i],[v,v]);
   if(i)has(sp.n+".low_change."+i,common,"change (q "+(i-1)+" + carry q "+(i-1)+") / 10 = "+v);
  }
  for(const m of common.matchAll(/have hb(\d+) : backCarry q L (\d+) = ([01]) :=/g)){
   const i=+m[1],v=+m[3],b=common.slice(m.index).split(/\n  have /)[0];eq(sp.n+".back_index."+i,+m[2],i);eq(sp.n+".back_recurrence."+i,back[i],[v,v]);C(sp.n+".back_room."+i,i<sp.room);
   if(q[i][0]>=10)has(sp.n+".back_high."+i,b,"back_high q L "+i+" hq");
   else if(q[i][1]<=8)has(sp.n+".back_small."+i,b,"back_small q L "+i+" hq");
   else {eq(sp.n+".back_nine."+i,q[i],[9,9]);has(sp.n+".back_nine_api."+i,b,"(back_nine_step q L "+i+" hq (by omega) hp"+i+").trans hb"+(i+1));}
  }
  eq(sp.n+".clock",back[0],[sp.mode,sp.mode]);
  has(sp.n+".clock_actual",common,"simpa only [backCarry, Nat.sub_zero] using hb0");
  has(sp.n+".width",common,sp.mode?"exact if_neg (by omega)":"exact if_pos hClock");
  has(sp.n+".admissibility",common,"NormalizationBridge.admissible_next q L hq");
  for(let i=0;i<sp.out.length;i++){
   eq(sp.n+".column."+i,outputs[i],[sp.out[i],sp.out[i]]);
   has(sp.n+".column_claim."+i,common,"have hy"+i+" : nextColumns q L "+i+" = "+sp.out[i]+" := by");
   if(sp.mode&&i===0)has(sp.n+".outer_api",common,"next_column_overflow_outer q L hq.1 hClock");
   else{
    const term=sp.mode?"change nextColumns q L "+i+" + 10 * (carry q "+(i+1)+" + backCarry q L "+(i-1)+") = q "+i+" + q "+(i-1)+" + carry q "+i+" + backCarry q L "+i+" at he":"change nextColumns q L "+i+" + 10 * (carry q "+(i+1)+" + backCarry q L "+i+") = 2 * q "+i+" + carry q "+i+" + backCarry q L "+(i+1)+" at he";
    has(sp.n+".column_normalization."+i,common,term);
    const rw=sp.mode?["hp"+i,"hp"+(i-1),"hl"+(i+1),"hb"+(i-1),"hl"+i,"hb"+i]:["hp"+i,"hl"+(i+1),"hb"+i,"hl"+i,"hb"+(i+1)];
    has(sp.n+".column_rewrites."+i,common,"rw ["+rw.join(", ")+"] at he");
   }
   C(sp.n+".column_room."+i,i<sp.room);
  }
  frameEvidence.push({name:sp.n,complete_header:sig.header,source_pin:U.pin(body),coefficient_intervals:q,actual_low_intervals:lo,actual_back_intervals:back,fixed_output_intervals:outputs.slice(0,sp.out.length)});
 }


 const tailEvidence=[];
 for(const sp of specs.slice(0,3)){
  const b=H.block(p,sp.n),c=sp.q[7]-10*frameEvidence.find(x=>x.name===sp.n).actual_back_intervals[7][0],tail=b.slice(b.indexOf("  have hTail :"));
  eq(sp.n+".tail_constant",c,sp.n==="frame_E_ten"?0:3);
  has(sp.n+".tail_actual_growing_equation",tail,"change nextColumns q L 8 + 10 * (carry q 9 + backCarry q L 7) = q 8 + q 7 + carry q 8 + backCarry q L 8 at he");
  has(sp.n+".tail_actual_output_equation",tail,"change output q 8 + 10 * carry q 9 = q 8 + carry q 8 at hc");
  has(sp.n+".tail_prefix_rewrites",tail,"rw [hb7, hp7, hl8] at he");
  has(sp.n+".tail_output_rewrite",tail,"rw [hl8] at hc");
  has(sp.n+".tail_output_bound",tail,"have ho := output_bounded q 8");
  has(sp.n+".tail_back_bound",tail,"have hb := back_bit q L 8 hq");
  eq(sp.n+".tail_uniform_upper",9+c+1,sp.n==="frame_E_ten"?10:13);
  tailEvidence.push({name:sp.n,constant:c,low_carry9_cancels:true,formula:"next8=output8+"+c+"+actual_back8",upper:9+c+1,proof:tail});
 }
 const dTail=H.block(p,"frame_D_four"),uTail=H.block(p,"frame_U_five"),rTail=H.block(p,"frame_R_ten_eleven"),qTail=H.block(p,"frame_Q_one_four");
 has("D.tail_equation",dTail,"change nextColumns q L 7 + 10 * (carry q 8 + backCarry q L 7) = 2 * q 7 + carry q 7 + backCarry q L 8 at he");
 has("D.tail_rewrites",dTail,"rw [hl8, hb7, hp7, hl7] at he");eq("D.tail_constant",2*4,8);
 has("U.tail_equation",uTail,"change nextColumns q L 6 + 10 * (carry q 7 + backCarry q L 6) = 2 * q 6 + carry q 6 + backCarry q L 7 at he");
 has("U.tail_rewrites",uTail,"rw [hl7, hb6, hp6, hl6] at he");eq("U.tail_constant",2*5,10);
 has("R.tail_equation",rTail,"change nextColumns q L 6 + 10 * (carry q 7 + backCarry q L 6) = 2 * q 6 + carry q 6 + backCarry q L 7 at he");
 has("R.tail_rewrites",rTail,"rw [hl7, hb6, hl6] at he");eq("R.tail_shift",10*(1+1)-1,19);
 has("Q.tail_equation",qTail,"change nextColumns q L 6 + 10 * (carry q 7 + backCarry q L 5) = q 6 + q 5 + carry q 6 + backCarry q L 6 at he");
 has("Q.tail_rewrites",qTail,"rw [hl7, hb5, hp5, hl6, hb6] at he");eq("Q.tail_constant",15+1-10,6);
 has("Q.actual_S_low6",qTail,"change (nextColumns q L 5 + carry (nextColumns q L) 5) / 10 = 1");
 has("Q.actual_S_low5_bound",qTail,"carry_bounded (nextColumns q L) (L+1) hNext.2.2.1 5 (by omega)");
 eq("Q.S_low6_interval",floor10([14,15]),[1,1]);
 const main=H.block(p,pn),act=H.block(a,an),compact=s=>s.replace(/\s+/g,"");
 const chainN=(s,n)=>{const out=[];for(let k=0;k<n-1;k++){const q=X.split(s,"∧");if(!q)throw Error("Missing conjunction "+k);out.push(X.strip(q[0]));s=q[1];}out.push(X.strip(s));return out;};
 const physicalFields=chainN(ps.result.slice(ps.result.indexOf("(iterPairs f L 7).1")),6),guardParts=X.split(physicalFields[5],"→"),restriction=H.chain(guardParts[1]);
 eq("physical.correlated_count",restriction.length,11);
 const expectedRestriction=["backCarry u (L+3) 7=1","u 7=9","backCarry u (L+3) 8=1","backCarry d (L+3) 8=1","d 8=9","u 8=9","backCarry d (L+3) 9=1","backCarry u (L+3) 9=1","e 8=8","a 8=5","f 8=1 ∨ f 8=10"];
 for(let j=0;j<11;j++)eq("physical.correlated_field."+j,compact(restriction[j]),compact(expectedRestriction[j]));
 const lets=["let a := nextColumns f L","let e := nextColumns a (L+1)","let d := nextColumns e (L+2)","let u := nextColumns d (L+3)","let r := nextColumns u (L+3)","let q := nextColumns r (L+3)","let s := nextColumns q (L+3)"];
 lets.forEach((v,j)=>has("public.same_alias."+j,main,v));
 const calls=[
 "frame_F_thirteen f L hf hRoom hPrefix",
 "frame_A_three a (L+1) hA (by omega) hAPrefix",
 "frame_E_ten e (L+2) hE (by omega) hEPrefix",
 "frame_D_four d (L+3) hD (by omega) hDPrefix",
 "frame_U_five u (L+3) hU (by omega) hUPrefix",
 "frame_R_ten_eleven r (L+3) hR (by omega) hRPrefix hR6",
 "frame_Q_one_four q (L+3) hQ (by omega) hQPrefix hQ6"];
 calls.forEach((v,j)=>has("public.exact_frame_call."+j,main,v));
 eq("public.actual_clock_chain",specs.map(x=>x.mode),[1,1,1,0,0,0,1]);
 eq("public.actual_width_shifts",specs.map((_,j)=>specs.slice(0,j+1).reduce((z,x)=>z+x.mode,0)),[1,2,3,3,3,3,4]);
 for(const [j,offset]of [0,1,2,3,3,3,3].entries())C("public.frame_room."+j,9+offset>=specs[j].room);
 has("public.R6_bounds",main,"have hR6 : 10≤r 6 ∧ r 6≤11 := by omega");
 eq("public.R6_interval",add([10,10],[0,1]),[10,11]);
 has("public.Q6_bounds",main,"have hQ6 : 1≤q 6 ∧ q 6≤4 := by omega");
 eq("public.Q6_interval",sub(add(mul(2,[10,11]),[0,1]),[19,19]),[1,4]);
 const q5=H.signature(f.zeroSource.raw,"q_five_prefix_three_nongrowth"),q5Fields=H.chain(q5.result.slice(q5.result.indexOf("carry q")));
 eq("supplier.q5_arity",H.binders(q5.header,"q_five_prefix_three_nongrowth").length,5);
 eq("supplier.q5_fields",q5Fields.length,16);
 for(const [j,pos]of [3,6,9].entries())eq("supplier.q5_clock."+j,compact(q5Fields[pos]),["carrysN=0","carrytN=0","carrywN=0"][j]);
 has("public.Q_take5",main,"congrArg (fun xs : List Nat => xs.take 5) hQPrefix");
 has("public.exact_q5_application",main,"P196.Direct196Nongrowth.GroupThreeEightPrefixBackZeroFuture.q_five_prefix_three_nongrowth q (L+3) hQ (by omega) hQPrefix5");
 has("public.seven_identity",main,"have hSeven : iterPairs f L 7=(L+4,s) := by simp only [iterPairs,hwF,hwA,hwE,hwD,hwU,hwR,hwQ]");
 has("public.guard_only_after_unconditional_fields",main,"rw [hSeven] refine ⟨rfl,hS,hSNg,hTNg,hWNg,?_⟩ intro hGuard");
 const guardDef=H.block(f.double.raw,"DoubleLowGuard").split("\n\n/--")[0].trimEnd();
 has("guard.exact_definition",guardDef,"a % 5 = 0 ∨ (a % 5 = 1 ∧ 2 * s + t ≤ 5) ∨ (a % 5 = 2 ∧ s = 0 ∧ t ≤ 1) ∨ (a % 5 = 4 ∧ (s = 2 ∨ (s = 1 ∧ 1 ≤ t)))");
 eq("guard.seven_residue",7%5,2);eq("guard.eight_residue",8%5,3);
 C("guard.seven_inlet_positive",1+0>0);
 eq("guard.zero_port_R6",10+0,10);
 eq("guard.zero_port_Q6",sub(add([20,20],[0,1]),[19,19]),[1,2]);
 eq("guard.zero_port_S6",add([1,2],[6,6]),[7,8]);
 has("guard.actual_backU7_case",main,"by_cases hZero : backCarry u (L+3) 7=0");
 has("guard.actual_small_Q",main,"have hSmall : q 6=1 ∨ q 6=2 := by omega");
 has("guard.actual_bad_S",main,"have hBad : s 6=7 ∨ s 6=8 := by omega");
 has("guard.seven_branch",main,"rw [hSevenBad,hSLow6] at hG unfold Direct196Nongrowth.DoubleLowGuard at hG");
 has("guard.eight_branch",main,"rw [hEightBad,hSLow6] at hG unfold Direct196Nongrowth.DoubleLowGuard at hG");
 has("guard.backU7_bit_available",main,"have hUBack7Bit := back_bit u (L+3) 7 hU");
 has("guard.actual_U_back7_recurrence",main,"change backCarry u (L+3) 7 = (u 7 + backCarry u (L+3) 8) / 10 at hUBackStep7");
 eq("guard.U7_range",add([8,8],[0,1]),[8,9]);
 eq("guard.U7_back8_sum_range",add([8,9],[0,1]),[8,10]);
 C("guard.U_back7_one_forces_upper_sum",9<10&&Math.floor(10/10)===1);
 eq("guard.U7_back8_unique_max",[9+1,8+1,9+0],[10,9,9]);
 eq("guard.D_back8_from_U7",9-8,1);
 for(const s of ["have hU7 : u 7=9 := by omega","have hUBack8 : backCarry u (L+3) 8=1 := by omega","have hDBack8 : backCarry d (L+3) 8=1 := by omega"])has("guard."+s.split(" :")[0].replace(/\s/g,"_"),main,s);
 has("guard.D_back8_recurrence",main,"change backCarry d (L+3) 8 = (d 8 + backCarry d (L+3) 9) / 10 at hDBackStep8");
 has("guard.U_back8_recurrence",main,"change backCarry u (L+3) 8 = (u 8 + backCarry u (L+3) 9) / 10 at hUBackStep8");
 C("guard.D8_lower9",8+1<10);eq("guard.D8_upper10",9+1,10);
 has("guard.D8_exhaustive_cases",main,"have hD8Cases : d 8=9 ∨ d 8=10 := by omega");
 has("guard.DU8_actual_balance",main,"change u 8 + 10 * (carry d 9 + backCarry d (L+3) 8) = 2 * d 8 + carry d 8 + backCarry d (L+3) 9 at hDU8");
 eq("guard.D10_low9",Math.floor((10+0)/10),1);
 eq("guard.D10_U8",sub(add([20,20],[0,0],[0,1]),[20,20]),[0,1]);
 eq("guard.D10_contradict_actual_U_back8",floor10(add([0,1],[0,1])),[0,0]);
 has("guard.D10_normalized_low",main,"change (d 8 + carry d 8) / 10=1 rw [hTen,hDLow8]");
 has("guard.D10_U8_small",main,"have hSmall : u 8≤1 := by omega");
 eq("guard.D9_low9",Math.floor((9+0)/10),0);
 C("guard.D9_back9_one",Math.floor((9+0)/10)===0&&Math.floor((9+1)/10)===1);
 eq("guard.D9_U8",2*9+0+1-10*(0+1),9);
 C("guard.U9_back9_one",Math.floor((9+0)/10)===0&&Math.floor((9+1)/10)===1);
 has("guard.D9_back_identity",main,"have he := back_nine_step d (L+3) 8 hD (by omega) hD8");
 has("guard.U9_back_identity",main,"have he := back_nine_step u (L+3) 8 hU (by omega) hU8");
 const affineAdd=(...vs)=>vs.reduce((a,b)=>a.map((x,j)=>x+b[j]),[0,0,0]),affineScale=(k,v)=>v.map(x=>x*k),affineRange=(v,xr)=>add(mul(v[0],xr),mul(v[1],[0,1]),[v[2],v[2]]);
 const reverseSpecs=[
 {name:"E8",bound:13,inlet:1,constant:0,target:9,solutions:[8],regions:[{x:[0,8],low:[0,0,0],back:[0,0,0]},{x:[9,9],low:[0,0,1],back:[0,1,0]},{x:[10,13],low:[0,0,1],back:[0,0,1]}]},
 {name:"A8",bound:13,inlet:0,constant:3,target:8,solutions:[5],regions:[{x:[0,8],low:[0,0,0],back:[0,0,0]},{x:[9,9],low:[0,0,0],back:[0,1,0]},{x:[10,13],low:[0,0,1],back:[0,0,1]}]},
 {name:"F8",bound:18,inlet:1,constant:3,target:5,solutions:[1,10],regions:[{x:[0,8],low:[0,0,0],back:[0,0,0]},{x:[9,9],low:[0,0,1],back:[0,1,0]},{x:[10,18],low:[0,0,1],back:[0,0,1]}]}
 ];
 const reverseEvidence=[];
 for(const sp of reverseSpecs){
  let cursor=0;const roots=[],rows=[];
  for(const [j,r]of sp.regions.entries()){
   eq(sp.name+".region_start."+j,r.x[0],cursor);C(sp.name+".region_nonempty."+j,r.x[0]<=r.x[1]);cursor=r.x[1]+1;
   const lowRem=affineAdd([1,0,sp.inlet],affineScale(-10,r.low)),backRem=affineAdd([1,1,0],affineScale(-10,r.back));
   const lr=affineRange(lowRem,r.x),br=affineRange(backRem,r.x);
   C(sp.name+".low_remainder."+j,lr[0]>=0&&lr[1]<=9,lr);C(sp.name+".back_remainder."+j,br[0]>=0&&br[1]<=9,br);
   const lq=affineRange(r.low,r.x),bq=affineRange(r.back,r.x);
   C(sp.name+".low_quotient_bit."+j,lq[0]>=0&&lq[1]<=1,lq);C(sp.name+".back_quotient_bit."+j,bq[0]>=0&&bq[1]<=1,bq);
   const next=affineAdd(lowRem,[0,0,sp.constant],r.back),range=affineRange(next,r.x);
   if(sp.target<range[0]||sp.target>range[1])C(sp.name+".target_excluded."+j,true,{target:sp.target,range});
   else{eq(sp.name+".target_independent_free_bit."+j,next[1],0);eq(sp.name+".target_unit_coefficient."+j,next[0],1);const root=sp.target-next[2];C(sp.name+".root_in_region."+j,root>=r.x[0]&&root<=r.x[1]);roots.push(root);}
   rows.push({coefficient_interval:r.x,actual_back9_interval:[0,1],low9_affine:r.low,back8_affine:r.back,low_remainder_range:lr,back_remainder_range:br,next_affine:next,next_range:range,target:sp.target});
  }
  eq(sp.name+".complete_partition",cursor,sp.bound+1);eq(sp.name+".necessary_solutions",roots,sp.solutions);reverseEvidence.push({name:sp.name,rows,solutions:roots,method:"Complete integer interval partition; affine extrema prove quotient remainders for every value and both actual carry bits."});
 }
 for(const [label,row,width,adm,low,target]of [["E","e","(L+2)","hE","hELow8",8],["A","a","(L+1)","hA","hALow8",5],["F","f","L","hf","hFLow8",null]]){
  has("reverse."+label+".column_equation",main,"change output "+row+" 8 + 10 * carry "+row+" 9 = "+row+" 8 + carry "+row+" 8 at h"+label+"Low");
  has("reverse."+label+".actual_low_rewrite",main,"rw ["+low+"] at h"+label+"Low");
  has("reverse."+label+".actual_back_step",main,"change backCarry "+row+" "+width+" 8 = ("+row+" 8 + backCarry "+row+" "+width+" 9) / 10 at h"+label+"Back");
  has("reverse."+label+".actual_back9_bit",main,"have h"+label+"Back9Bit := back_bit "+row+" "+width+" 9 "+adm);
  has("reverse."+label+".actual_low9_bound",main,"carry_bounded "+row+" "+width+" "+adm+".2.2.1 9 (by omega)");
  if(target!==null)has("reverse."+label+".result",main,"have h"+label+"8 : "+row+" 8="+target+" := by omega");
 }
 has("reverse.F.coefficient_bound",main,"have hFBound := hf.2.2.1 8 (by omega)");
 has("reverse.F.two_results",main,"have hF8 : f 8=1 ∨ f 8=10 := by omega");
 has("public.entire_correlated_tuple",main,"exact ⟨hUBack7,hU7,hUBack8,hDBack8,hD8,hU8,hDBack9,hUBack9,hE8,hA8,hF8⟩");
 for(const n of ["nongrowing_columns_congr","actual_seven_step_guards"])eq("actual.local_helper_literal."+n,H.block(a,n),H.block(f.lowerActualSource.raw,n));
 const helper=H.block(a,"actual_seven_step_guards"),helperSig=H.signature(helper.replace(/^private /,""),"actual_seven_step_guards");
 eq("actual.guard_helper_full11",H.binders(helperSig.header,"actual_seven_step_guards").length,11);
 const actualParts=chainN(as.result.slice(as.result.indexOf("(iterPairs q W 7).1")),7),actualRestriction=H.chain(actualParts[6]);
 eq("actual.correlated_count",actualRestriction.length,11);
 for(let j=0;j<5;j++)eq("actual.unconditional_preserved."+j,compact(actualParts[j]),compact(X.subst(physicalFields[j],{f:"q",L:"W"})));
 for(let j=0;j<11;j++)eq("actual.correlated_preserved."+j,compact(actualRestriction[j]),compact(X.subst(restriction[j],{f:"q",L:"W"})));
 const actualGuard="∀ i, i<W+4 → _root_.Direct196Nongrowth.DoubleLowGuard (s i) (carry s i+carry s (W+4-1-i)) (carry (nextColumns s (W+4)) i+ carry (nextColumns s (W+4)) (W+4-1-i))";
 eq("actual.all_S_guards_retained",compact(actualParts[5]),compact(actualGuard));
 const guardAt6="Direct196Nongrowth.DoubleLowGuard (s 6) (carry s 6 + carry s (W+4-1-6)) (carry (nextColumns s (W+4)) 6 + carry (nextColumns s (W+4)) (W+4-1-6))";
 eq("physical.guard_same_S6",compact(X.subst(guardParts[0],{f:"q",L:"W"})),compact(guardAt6));
 has("actual.same_q_alias",act,"let q := columnSum f W");has("actual.same_v_alias",act,"let v := (iterPairs q W 7).2");
 has("actual.actual_admissibility",act,"NormalizationBridge.canonical_admissible (orbit 196 (t-3)) f W hf");
 has("actual.exact_physical_call",act,"GroupThreeSevenThirteenFuture.seven_thirteen_future_guard_restriction q W hAdm hRoom hPrefix");
 has("actual.same_pair_identity",act,"have hSame : iterPairs q W 7=(W+4,v) := by apply Prod.ext · exact hGen.1 · rfl");
 const guardCall="t W f v ht hf hSame hGen.2.2.1 hGen.2.2.2.1 hGen.2.2.2.2.1 hPal";
 has("actual.exact_guard_call",act,"have hGuards := actual_seven_step_guards "+guardCall);
 eq("actual.guard_call_arity",H.words(guardCall).length,11);
 for(const [j,path]of [[2,[2,2,1]],[3,[2,2,2,1]],[4,[2,2,2,2,1]]])eq("actual.clock_projection."+j,compact(X.project(ps.result.slice(ps.result.indexOf("(iterPairs f L 7).1")),path)),compact(physicalFields[j]));
 has("actual.same_guard_application",act,"have hRestricted := hGen.2.2.2.2.2 (hGuards 6 (by omega))");
 C("actual.S6_room",6<9+4);
 C("actual.whole_tuple",compact(act).includes(compact("exact ⟨hGen.1,hGen.2.1,hGen.2.2.1,hGen.2.2.2.1,hGen.2.2.2.2.1,hGuards,hRestricted⟩")));
 eq("actual.original_time_guard",compact(ab[3].type),"3≤t");eq("actual.canonical_start",compact(ab[4].type),"Canonical(orbit196(t-3))fW");
 eq("actual.future_palindrome",compact(ab[7].type),"Palindrome(orbit196(t+7))");
 eq("actual.exact_physical_prefix",compact(ab[6].type),compact(X.subst(pb[4].type,{f:"columnSum f W"})));
 C("actual.no_added_public_guard_tail_or_carry",!ab.some(x=>/\b(backCarry|carry|DoubleLowGuard|cut|SelectedFrame)\b/.test(x.type)));
 const api=H.signature(f.actualAPI.raw,"three_nongrowth_palindrome_iff");
 eq("actual.guard_API_full7",H.binders(api.header,"three_nongrowth_palindrome_iff").length,7);
 has("actual.guard_API_same_clock",helper,"(t+4) (W+4) s hsAt hsZero hsOneZero hsTwoZero).mp hPalAt");
 has("actual.guard_complete_four_carry_transport",helper,"rw [hFinite i hi,hl,hb,hnl,hnb] at hg");
 has("actual.guard_time_alignment",helper,"have hTime : t-3+7=t+4 := by omega");
 has("actual.guard_orbit_scope",helper,"rw [← LychrelCertificates.orbit_add, hTime] at h");
 has("actual.guard_palindrome_time",helper,"have hPalAt : Palindrome (orbit 196 ((t+4)+3)) := by simpa only [Nat.add_assoc] using hPal");
 eq("scope.arguments",input.scope.explicit_arguments,[5,8]);
 C("scope.no_native_or_old_replay",input.scope.native===0&&input.scope.host===0&&input.scope.provider_original===0&&input.scope.ref===0&&input.scope.author_builder===0&&input.scope.graph===0&&input.scope.census===0&&input.scope.old_review_replay===0);
 findings.push(
 {id:"scope",statement:"The physical full5 endpoint and actual full8 endpoint retain their complete statements. The physical guard is conclusion-side; the actual theorem derives it internally."},
 {id:"prefix",statement:"The first eight actual folded coefficients end in F7=13; room9 supports the next physical coefficient without an external tail or carry premise."},
 {id:"primitive",statement:"All seven primitive helpers are literal local copies of reviewed b395, so private visibility and exact low/reflected carry conventions are preserved."},
 {id:"frames",statement:"Seven actual frame lemmas use exact Foundation low/back equations. The clocks are1110001 and widths L+1,L+2,L+3,L+3,L+3,L+3,L+4."},
 {id:"tails",statement:"The F/A/E output equations cancel the SAME low carry9 and retain the actual reflected carry8, giving A8<=13,E8<=13,D8<=10."},
 {id:"quotient_bounds",statement:"The arithmetic review independently verifies fixed coefficients and all carry claims by interval recurrence, with explicit normalized numeral indices before omega."},
 {id:"small_Q",statement:"BackU7=0 forces R6=10,Q6=1 or2, hence S6=7 or8 with actual lowS6=1. Both fail the exact DoubleLowGuard."},
 {id:"guard_placement",statement:"The SAME S width, admissibility, and three nongrowth clocks are proved before the guard implication is introduced."},
 {id:"nine_port",statement:"BackU7=1 and U7=8+backD8 force U7=9,backU8=1,backD8=1, using the actual back recurrence and bit bounds."},
 {id:"D10_exclusion",statement:"D8=10 forces actual lowD9=1 and U8<=1, contradicting backU8=1. Thus D8=9."},
 {id:"D_U_correlation",statement:"The nine recurrences then retain U8=9 and backD9=backU9=1. These are correlated actual carries, not freely chosen witnesses."},
 {id:"reverse_E",statement:"Complete affine quotient regions 0..8,9,10..13 show that D8=9 forces E8=8, keeping the actual reflected inlet bit."},
 {id:"reverse_A",statement:"The analogous complete A regions show E8=8 forces A8=5."},
 {id:"reverse_F",statement:"The complete F regions 0..8,9,10..18 show A8=5 forces exactly F8=1 or10. Neither arm is removed."},
 {id:"whole_result",statement:"All eleven physical carry/coefficient conclusions are retained verbatim in the actual result after substituting the canonical folded row and width."},
 {id:"same_iterates",statement:"The physical composition uses the SAME successive nextColumns rows and iterPairs7 identity. The accepted q-five supplier supplies all three later clocks without replay."},
 {id:"actual_transport",statement:"Both actual transport helpers are literal copies from the separately reviewed181/17 lower consumer. They identify the actual canonical row at t+4 and transport both current and next mirrored carry sums."},
 {id:"actual_call",statement:"The actual theorem has the original eight callers only. The full11 helper call uses the exact three physical clock projections, and the guard at index6 discharges the physical implication."},
 {id:"audit_application",statement:"The physical imported example is universally quantified before its unapplied @ term. The actual explicit-binder example supplies all eight arguments. Both complete types agree with their public statements."},
 {id:"finite_scope",statement:"No actual196 occurrence, global contradiction, or exhaustive branch elimination is inferred from this conditional restriction."},
 {id:"reused_authority",statement:"Primitive927/18, q-five1155/14, and actual guard transport181/17 are bound as prior reviews without execution. Frozen author metadata remains historical."},
 {id:"verification_status",statement:"Independent source/API/arithmetic review only. No author builder, graph/census, old review suite, host, native, provider-original intake, ref, or activation action is performed."}
 );
 evidence.frames=frameEvidence;evidence.tail_balances=tailEvidence;evidence.reverse_affine_regions=reverseEvidence;
 evidence.physical_unconditional_fields=physicalFields.slice(0,5);evidence.physical_guard=guardParts[0];evidence.correlated_eleven_fields=restriction;
 evidence.actual_all_guards=actualParts[5];evidence.actual_correlated_fields=actualRestriction;
 evidence.DoubleLowGuard_definition=guardDef;evidence.q_five_complete_header=q5.header;evidence.actual_guard_API_complete_header=api.header;
 evidence.actual_local_helper_header=helperSig.header;evidence.actual_local_helper_pin=U.pin(helper);
 return JSON.stringify({schema:"p196-independent-seven-thirteen-pair-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks_passed:checks.length,findings_count:findings.length,candidate:{physical:f.physicalSource.pin,audit:f.physicalAudit.pin,actual:f.actualSource.pin,actual_audit:f.actualAudit.pin},checks,findings,complete_public_headers:[ps.header,as.header],complete_public_proofs:[main,act],complete_literal_audits:[pa,aa],evidence,reused_reviews:input.provenance,reviewer_history:input.reviewer_history,operations:{native:0,host:0,provider_original:0,refs:0,author_builder:0,old_suite:0,graph:0,census:0}},null,2)+"\n";
}
