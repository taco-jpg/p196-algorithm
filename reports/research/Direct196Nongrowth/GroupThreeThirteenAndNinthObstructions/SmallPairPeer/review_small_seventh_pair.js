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

function reviewSmallSeventhPair(raw){
 const input=JSON.parse(raw),f=input.files,checks=[],findings=[],evidence={};
 const N=s=>s.replace(/\s+/g," ").trim();
 const C=(id,ok,e)=>{if(!ok)throw Error(id+(e?": "+JSON.stringify(e):""));checks.push({id,status:"PASS",...(e===undefined?{}:{evidence:e})});};
 const eq=(id,a,b)=>C(id,JSON.stringify(a)===JSON.stringify(b),{actual:a,expected:b});
 const has=(id,s,t)=>C(id,N(s).includes(N(t)),{required:t});
 const expected={physicalSource:"099de5c5ecb7ea85be1b12e61ead3105570acf8d",physicalAudit:"a8197845870b964626bd943d049d58017ec0b402",physicalMetadata:"ba2a9c9be1fd417c9546e3d4294a1cf4fa2c81dc",actualSource:"d37626dcffe671ad7f7594eacc41c39a97675a4e",actualAudit:"36438821dd78f27ae7b668bd68555389445b3cbf",actualMetadata:"c25790250060d91d587793e5e4b708944461ceb0",packet:"564750059a506579ef2c80656ff91cdabd1293b5",repro:"236ad240412895a946f9aa497745f9a5eb41dba4",ledger:"fc2d0e61d224ae9f728eb43c34fe1ddbe8ffc9df",foundation:"8a865176625283648a8a20dd2411ed77670eb0a2",zeroSource:"19147a9642417e7457ad230704cc157212655db8",zeroReview:"4e9202d5cc2632c0d0100672ae0307939e4b9d20",zeroReproduction:"564dc6d05342db0172c888b7963b299cd98a6930",coreSource:"1d7995353dca7186b06baf635f3b88928675a917",coreReview:"1b4219146d65c38409aaac602363236d2939b06c",coreReproduction:"77f153087ff520bd3ca00441b226810cf5a490cf",primitiveDonor:"b395abde067d5cc9df15b336e2e87f4f709b3a21",actualAPI:"f22fe956ff1c49f4722807ddcdb9cbf693225bbd",double:"a10df83304707039c299ff7737d31a057e5f1749"};
 eq("input.schema",input.schema,"p196-independent-small-seventh-pair-input-v1");eq("input.complete_set",Object.keys(f).sort(),Object.keys(expected).sort());
 for(const[k,id]of Object.entries(expected)){eq("pin."+k,U.pin(f[k].raw),f[k].pin);eq("authority."+k,f[k].pin.git_blob,id);}
 const p=f.physicalSource.raw,a=f.actualSource.raw,pa=f.physicalAudit.raw,aa=f.actualAudit.raw,pm=JSON.parse(f.physicalMetadata.raw),am=JSON.parse(f.actualMetadata.raw),packet=JSON.parse(f.packet.raw);
 const names=["seven_prefix_small_exit_future","seven_prefix_back_zero_future_split"],an="actual_seventh_exit_one_or_at_least_nine";
 const sigs=names.map(n=>H.signature(p,n)),as=H.signature(a,an);
 const arities=[7,6],nameLists=[["f","L","hf","hL","hp","hSmall","hNotOne"],["f","L","hf","hL","hp","hBack6"]];
 eq("physical.public_count",(p.match(/^theorem /gm)||[]).length,2);eq("actual.public_count",(a.match(/^theorem /gm)||[]).length,1);
 const audits=pa.split(/\n(?=example :)/).filter(x=>x.startsWith("example :"));
 eq("physical.audit_count",audits.length,2);
 for(let j=0;j<2;j++){
  const sig=sigs[j],b=H.binders(sig.header,names[j]),m=pm.endpoints[j],au=audits[j],fq="P196.Direct196Nongrowth.GroupThreeSevenSmallExitFuture."+names[j];
  eq("physical."+j+".arity",b.length,arities[j]);eq("physical."+j+".names",b.map(x=>x.name),nameLists[j]);
  eq("physical."+j+".metadata_header",sig.header.trimEnd(),m.header);
  eq("physical."+j+".metadata_type",N("∀ "+sig.binders.trim()+", "+sig.result),N(m.complete_type));
  eq("physical."+j+".metadata_arity",m.arguments,arities[j]);
  eq("physical."+j+".audit_full_type",N(au.slice(9,au.indexOf(" := @"))),N("∀ "+sig.binders.trim()+", "+sig.result));
  eq("physical."+j+".universal_audit_application",au.split(":= @")[1].split("\n")[0].trim(),fq);
  has("physical."+j+".axiom_print",au,"#print axioms "+fq);
 }
 const ab=H.binders(as.header,an),aaSig=H.signature(aa,"",true);
 eq("actual.arity",ab.length,8);eq("actual.names",ab.map(x=>x.name),["t","W","f","ht","hf","hRoom","hPrefix","hPal"]);
 eq("actual.metadata_header",as.header,am.endpoints[0].header);eq("actual.audit_full_type",N(as.type),N(aaSig.type));
 const call=aa.slice(aa.indexOf("  exact ")+8).split("\n")[0].trim(),afq="P196.Direct196Nongrowth.GroupThreeSevenSmallActualBounds."+an;
 eq("actual.audit_all_args",H.words(call),[afq,...ab.map(x=>x.name)]);
 has("actual.axiom_print",aa,"#print axioms "+afq);
 eq("physical.metadata_source",pm.source,f.physicalSource.pin);eq("physical.metadata_audit",pm.audit,f.physicalAudit.pin);
 eq("actual.metadata_source",am.source,f.actualSource.pin);eq("actual.metadata_audit",am.audit,f.actualAudit.pin);
 eq("packet.source",packet.source,f.physicalSource.pin);eq("packet.audit",packet.audit,f.physicalAudit.pin);
 eq("physical.imports",p.match(/^import .+$/gm),["import P196.Direct196Nongrowth.GroupThreeEightPrefixBackZeroFuture"]);
 eq("actual.imports",a.match(/^import .+$/gm),["import P196.Direct196Nongrowth.GroupThreeSevenSmallExitFuture","import P196.Direct196Nongrowth.Actual"]);
 for(const[k,s]of [["physical",p],["actual",a],["physical_audit",pa],["actual_audit",aa]]){
  has(k+".scope",s,"DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization");
  has(k+".autoImplicit",s,"set_option autoImplicit false");
  C(k+".no_bypass",!/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"")));
 }
 for(const[k,s]of [["physical",p],["actual",a]]){has(k+".async",s,"set_option Elab.async false");has(k+".heartbeat",s,"set_option maxHeartbeats 4000000");}
 const helpers=["back_bit","back_step","back_high","back_small","back_nine_step","growing_balance","nongrowing_balance"];
 for(const n of helpers)eq("primitive.literal."+n,H.block(p,n),H.block(f.primitiveDonor.raw,n));
 eq("physical.private_count",(p.match(/^private theorem /gm)||[]).length,13);
 eq("actual.private_count",(a.match(/^private theorem /gm)||[]).length,2);
 eq("metadata.helper_inventory",pm.helper_provenance.literal_helpers,helpers);
 eq("reuse.zero_checks",JSON.parse(f.zeroReview.raw).checks_passed,1155);eq("reuse.core_checks",JSON.parse(f.coreReview.raw).checks_passed,174);
 eq("reuse.zero_findings",JSON.parse(f.zeroReview.raw).findings_count,14);eq("reuse.core_findings",JSON.parse(f.coreReview.raw).findings_count,14);
 eq("frozen_pending_status_preserved",pm.public_supplier.status,"author512+14; independent/native pending");
 const specs=[
 {n:"frame_F_small",q:[18,16,13,5,17,6,9,[0,8]],mode:1,room:8,out:[9,16,11,9,13,14,15]},
 {n:"frame_A_seventh_gap",q:[9,16,11,9,13,14,15,[9,17]],mode:1,room:8,out:[10,6,9,2,4,9,11]},
 {n:"frame_E_seventh_gap",q:[10,6,9,2,4,9,11,[5,14]],mode:1,room:8,out:[1,7,15,11,6,14,1]},
 {n:"frame_D_seventh_split",q:[1,7,15,11,6,14,1,[1,10]],mode:0,room:8,out:[2,15,11,3,14,8]},
 {n:"frame_U_small_sixth",q:[2,15,11,3,14,8,[3,4]],mode:0,room:8,out:[5,11,3,8,8,17]},
 {n:"frame_R_small_sixth",q:[5,11,3,8,8,17,[0,8]],mode:0,room:7,out:[11,2,7,16,17,14]}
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

 const A=(c=0,x=0,b=0)=>[c,x,b],plus=(...xs)=>xs.reduce((a,b)=>a.map((v,i)=>v+b[i]),A()),times=(k,x)=>x.map(v=>k*v),minus=(a,b)=>plus(a,times(-1,b));
 const arange=(a,xr,br=[0,1])=>add([a[0],a[0]],mul(a[1],xr),mul(a[2],br));
 const merge=rs=>{const out=[];for(const r of rs.slice().sort((a,b)=>a[0]-b[0])){if(out.length&&r[0]<=out[out.length-1][1]+1)out[out.length-1][1]=Math.max(out[out.length-1][1],r[1]);else out.push(r.slice());}return out;};
 const x=A(0,1),beta=A(0,0,1),regions=[
  {stage:"F",range:[0,0],low7:0,prev:9,back6:0,low8:A(),back7:A(),out:A(9,1)},
  {stage:"F",range:[2,8],low7:0,prev:9,back6:0,low8:A(),back7:A(),out:A(9,1)},
  {stage:"A",range:[9,9],low7:1,prev:15,back6:1,low8:A(1),back7:beta,out:A(-4,1,1)},
  {stage:"A",range:[11,17],low7:1,prev:15,back6:1,low8:A(1),back7:A(1),out:A(-3,1)},
  {stage:"E",range:[5,6],low7:1,prev:11,back6:1,low8:A(),back7:A(),out:A(2,1)},
  {stage:"E",range:[8,8],low7:1,prev:11,back6:1,low8:A(),back7:A(),out:A(2,1)},
  {stage:"E",range:[9,9],low7:1,prev:11,back6:1,low8:A(1),back7:beta,out:A(-8,1,1)},
  {stage:"E",range:[10,14],low7:1,prev:11,back6:1,low8:A(1),back7:A(1),out:A(-7,1)}
 ];
 const domains={F:[[0,0],[2,8]],A:[[9,9],[11,17]],E:[[5,6],[8,14]]};
 const targets={F:[[9,9],[11,17]],A:[[5,6],[8,14]],E:[[1,8],[10,10]]};
 const regionEvidence=[];
 for(const st of ["F","A","E"]){
  const rs=regions.filter(r=>r.stage===st);eq("tail."+st+".complete_partition",merge(rs.map(r=>r.range)),domains[st]);
  for(let j=0;j<rs.length;j++){
   const r=rs[j],lr=arange(minus(plus(x,A(r.low7)),times(10,r.low8)),r.range),br=arange(minus(plus(x,beta),times(10,r.back7)),r.range);
   C("tail."+st+"."+j+".low_division_exact",lr[0]>=0&&lr[1]<=9,{remainder:lr});
   C("tail."+st+"."+j+".back_division_exact",br[0]>=0&&br[1]<=9,{remainder:br});
   const derived=minus(plus(x,A(r.prev+r.low7),r.back7),times(10,plus(r.low8,A(r.back6))));
   eq("tail."+st+"."+j+".affine_balance",derived,r.out);
   const interval=arange(derived,r.range);C("tail."+st+"."+j+".natural_output",interval[0]>=0);
   regionEvidence.push({...r,output_interval:interval,low_division_remainder:lr,back_division_remainder:br});
  }
  eq("tail."+st+".result_with_gap",merge(rs.map(r=>arange(r.out,r.range))),targets[st]);
 }
 const dregions=[{range:[1,8],low8:A(),back7:A(),six:3,seven:plus(times(2,x),beta)},{range:[10,10],low8:A(1),back7:A(1),six:4,seven:beta}];
 eq("tail.D.complete_partition",merge(dregions.map(r=>r.range)),[[1,8],[10,10]]);
 for(let j=0;j<dregions.length;j++){
  const r=dregions[j],lr=arange(minus(x,times(10,r.low8)),r.range),br=arange(minus(plus(x,beta),times(10,r.back7)),r.range);
  C("tail.D."+j+".low_division",lr[0]>=0&&lr[1]<=9);C("tail.D."+j+".back_division",br[0]>=0&&br[1]<=9);
  eq("tail.D."+j+".six_balance",arange(plus(A(3),r.back7),r.range),[r.six,r.six]);
  const seven=minus(plus(times(2,x),beta),times(10,plus(r.low8,r.back7)));
  if(j===0)eq("tail.D.0.seven_balance",seven,r.seven);
  else eq("tail.D.1.seven_range",arange(seven,r.range),[0,1]);
  regionEvidence.push({stage:"D",...r,seven_interval:arange(seven,r.range)});
 }
 eq("tail.U.three_branch",arange(plus(A(6),beta),[0,0]),[6,7]);
 eq("tail.U.four_small_next_back_zero",floor10(add([0,1],[0,1])),[0,0]);
 eq("tail.U.four_branch",8+0,8);
 eq("tail.R.Q5",2*17+0+0-10*(1+1),14);
 const namesTail={F:"frame_F_small",A:"frame_A_seventh_gap",E:"frame_E_seventh_gap",D:"frame_D_seventh_split",U:"frame_U_small_sixth"};
 for(const st of ["F","A","E"]){
  const body=H.block(p,namesTail[st]);
  has("tail."+st+".normalized_seventh_balance",body,"change nextColumns q L 7 + 10 * (carry q 8 + backCarry q L 6) = q 7 + q 6 + carry q 7 + backCarry q L 7 at he");
 }
 for(const st of ["A","E"]){
  const body=H.block(p,namesTail[st]);has("tail."+st+".actual_back_recurrence",body,"change backCarry q L 7 = (q 7 + backCarry q L 8) / 10 at hBack");has("tail."+st+".actual_back8_bound",body,"have hBit := back_bit q L 8 hq");
 }
 has("tail.E.symbolic_low8",H.block(p,namesTail.E),"change (q 7 + carry q 7) / 10 = (q 7 + 1) / 10");
 has("tail.D.correlated_case_split",H.block(p,namesTail.D),"by_cases hSmall : q 7 ≤ 8");
 has("tail.D.only_high_is_ten",H.block(p,namesTail.D),"have hp7 : q 7 = 10 := by omega");
 has("tail.D.second_branch_joint_return",H.block(p,namesTail.D),"exact Or.inr ⟨hSix, hSeven⟩");
 has("tail.U.keeps_joint_input",H.block(p,namesTail.U),"rcases h6 with hThree | ⟨hFour, hSmall7⟩");
 has("tail.U.actual_back7_small",H.block(p,namesTail.U),"have hb7 : backCarry q L 7 = 0 := back_small q L 7 hq (by omega) (by omega)");
 const main=H.block(p,names[0]),split=H.block(p,names[1]);
 const calls=[
 ["frame_F_small","f L hf hL hp hSmall hNotOne"],
 ["frame_A_seventh_gap","a (L+1) hA (by omega) hAPrefix hATail"],
 ["frame_E_seventh_gap","e (L+2) hE (by omega) hEPrefix hETail"],
 ["frame_D_seventh_split","d (L+3) hD (by omega) hDPrefix hDTail"],
 ["frame_U_small_sixth","u (L+3) hU (by omega) hUPrefix hUTail"],
 ["frame_R_small_sixth","r (L+3) hR (by omega) hRPrefix hR6"]];
 calls.forEach(([n,args])=>has("public.same_frame_call."+n,main,n+" "+args));
 const lets=["let a := nextColumns f L","let e := nextColumns a (L+1)","let d := nextColumns e (L+2)","let u := nextColumns d (L+3)","let r := nextColumns u (L+3)","let q := nextColumns r (L+3)","let s := nextColumns q (L+3)"];
 lets.forEach((v,j)=>has("public.same_alias."+j,main,v));
 const q14=H.signature(f.zeroSource.raw,"q_fourteen_prefix_three_nongrowth"),qfields=H.chain(q14.result.slice(q14.result.indexOf("carry q")));
 eq("supplier.q14_full5",H.binders(q14.header,"q_fourteen_prefix_three_nongrowth").length,5);
 eq("supplier.q14_fields",qfields.length,17);
 eq("supplier.q14_Szero",N(qfields[3]),"carry s N=0");eq("supplier.q14_Tzero",N(qfields[6]),"carry t N=0");eq("supplier.q14_Wzero",N(qfields[9]),"carry w N=0");eq("supplier.q14_S5",N(qfields[16]),"s 5=13");
 has("public.q14_exact_call",main,"P196.Direct196Nongrowth.GroupThreeEightPrefixBackZeroFuture.q_fourteen_prefix_three_nongrowth q (L+3) hQ (by omega) hQPrefix");
 has("public.six_identity",main,"have hSix : iterPairs f L 6=(L+3,q) := by simp only [iterPairs,hwF,hwA,hwE,hwD,hwU,hwR]");
 has("public.seven_identity",main,"have hSeven : iterPairs f L 7=(L+4,s) := by simp only [iterPairs,hwF,hwA,hwE,hwD,hwU,hwR,hwQ]");
 has("public.complete_tuple",main,"exact ⟨rfl,hQ,hQPrefix,rfl,hS,hSNg,hTNg,hWNg,hS5⟩");
 const fields=H.chain(sigs[0].result);eq("physical.complete_result_fields",fields.length,9);
 eq("split.retained_one",N(X.split(sigs[1].result,"∨")[0]),"f 7=1");
 eq("split.retained_whole_result",N(X.strip(X.split(sigs[1].result,"∨")[1])),N(sigs[0].result));
 has("split.actual_nine_back",split,"(back_nine_step f L 6 hf (by omega) hSix).symm.trans hBack6");
 has("split.actual_back7_recurrence",split,"change backCarry f L 7=(f 7+backCarry f L 8)/10 at hStep");
 has("split.upper9",split,"have hUpper : f 7≤9 := by omega");
 has("split.one_boundary",split,"by_cases hOne : f 7=1");
 has("split.nine_boundary",split,"by_cases hNine : f 7=9");
 has("split.nine_old_supplier",split,"P196.Direct196Nongrowth.GroupThreeEightPrefixBackZeroFuture.eight_prefix_back_zero_future f L hf hL hEight hBack6");
 const zero=H.signature(f.zeroSource.raw,"eight_prefix_back_zero_future");
 eq("split.old_supplier_full6",H.binders(zero.header,"eight_prefix_back_zero_future").length,6);
 eq("split.old_supplier_complete_result",N(zero.result),N(sigs[0].result));
 has("split.small_new_supplier",split,"seven_prefix_small_exit_future f L hf hL hp (by omega) hOne");
 const actualBody=H.block(a,an),helper=H.block(a,"seven_prefix_small_forbidden"),helperSig=H.signature(helper.replace(/^private /,""),"seven_prefix_small_forbidden");
 eq("actual.local_congruence_literal",H.block(a,"nongrowing_columns_congr"),H.block(f.coreSource.raw,"nongrowing_columns_congr"));
 eq("actual.wrapper_seven_arguments",H.binders(helperSig.header,"seven_prefix_small_forbidden").length,7);
 has("actual.wrapper_physical_call",helper,"GroupThreeSevenSmallExitFuture.seven_prefix_small_exit_future f L hf hRoom hPrefix hSmall hNotOne");
 has("actual.wrapper_complete_unpack",helper,"obtain ⟨_hQWidth, _hAdmQ, _hQPrefix, hSWidth, _hAdmS, hSZero, hTZero, hWZero, hS5⟩");
 eq("actual.wrapper_Swidth",N(fields[3]),"(iterPairs f L 7).1=L+4");
 eq("actual.wrapper_S5",N(fields[8]),"(iterPairs f L 7).2 5=13");
 has("actual.wrapper_same_bad_witness",helper,"refine ⟨hSWidth, hSZero, hTZero, hWZero, 5, by omega, ?_⟩");
 has("actual.wrapper_bad_disjunction",helper,"exact Or.inr (Or.inr (Or.inl hS5))");
 C("actual.wrapper_witness_room",5<8+4);
 const oldBody=H.block(f.coreSource.raw,"actual_nine_column_f_impossible");
 const newTail=actualBody.slice(actualBody.indexOf("    let v :=")).split("\n").map(l=>l.startsWith("  ")?l.slice(2):l).join("\n");
 const oldTail=oldBody.slice(oldBody.indexOf("  let v :="));
 eq("actual.entire_transport_tail_literal_after_indentation",newTail,oldTail);
 has("actual.public_one_case",actualBody,"by_cases hOne : columnSum f W 7 = 1");
 has("actual.one_result",actualBody,"exact Or.inl hOne");
 has("actual.nonone_classical_contradiction",actualBody,"apply Or.inr apply Classical.byContradiction intro hNot");
 has("actual.derived_smallness",actualBody,"have hSmall : columnSum f W 7 ≤ 8 := by omega");
 has("actual.same_canonical_admissibility",actualBody,"NormalizationBridge.canonical_admissible (orbit 196 (t - 3)) f W hf");
 has("actual.exact_wrapper_call",actualBody,"seven_prefix_small_forbidden (columnSum f W) W hAdm hRoom hPrefix hSmall hOne");
 eq("actual.public_room",N(ab[5].type),"8 ≤ W");eq("actual.public_time",N(ab[3].type),"3 ≤ t");
 eq("actual.public_result",N(as.result),"columnSum f W 7 = 1 ∨ 9 ≤ columnSum f W 7");
 C("actual.no_extra_public_carry_or_smallness",!ab.some(x=>/\b(carry|backCarry|hSmall|hNotOne|SelectedFrame|cut)\b/.test(x.name+" "+x.type)));
 const forbidden=H.signature(f.actualAPI.raw,"three_nongrowth_forbidden_impossible");
 eq("actual.public_forbidden_arity",H.binders(forbidden.header,"three_nongrowth_forbidden_impossible").length,8);
 has("actual.forbidden_result",forbidden.result,"¬ Palindrome (orbit 196 (t + 3))");
 has("actual.same_future_application",actualBody,"(t + 4) (W + 4) s hsAt hsZero hsOneZero hsTwoZero hBad");
 eq("actual.forbidden_residue",13%5,3);
 eq("new_scope",input.scope.explicit_arguments,[7,6,8]);
 C("no_reexecutions",input.scope.native===0&&input.scope.host===0&&input.scope.provider_original===0&&input.scope.ref===0&&input.scope.author_builder===0&&input.scope.graph===0&&input.scope.census===0&&input.scope.old_review_replay===0);
 findings.push(
 {id:"full_scope",statement:"Two physical endpoints have seven and six arguments; the actual endpoint has eight. All complete statements and applied imported audits are bound."},
 {id:"exception",statement:"The boundary F7=1 remains explicit in both the physical split and actual result. No whole small-exit contradiction is claimed."},
 {id:"F_tail",statement:"Actual low/back recurrence yields A7=F7+9; F7 in 0..8 except1 gives A7 in9..17 except10."},
 {id:"A_tail",statement:"A7=9 retains the actual back8 bit, giving E7=5 or6; A7 in11..17 gives E7=A7-3. The gap E7!=7 follows."},
 {id:"E_tail",statement:"The independent affine quotient partitions 5..6,8,9,10..14 prove D7 in1..10 except9. Both actual low8 and reflected back8 are retained."},
 {id:"D_correlation",statement:"D7<=8 yields U6=3. The remaining D7=10 yields U6=4 together with U7<=1; that correlation is not discarded."},
 {id:"U_correlation",statement:"The U6=3 branch permits its free reflected carry. The U6=4 branch uses its actual U7 bound to force reflected carry7=0, yielding R6<=8."},
 {id:"R_prefix",statement:"R6<=8 forces its actual reflected carry6=0 and Q5=14; no current coefficient is substituted for a carry."},
 {id:"primitive_reuse",statement:"Seven primitive helpers are exact local copies of reviewed b395. Existing q-fourteen and eight-prefix public suppliers are reused without their proof or census execution."},
 {id:"normalized_indices",statement:"All specialized column equations use explicit numeric carry indices before omega; private visibility is satisfied by local copies."},
 {id:"same_iterates",statement:"The full result retains the SAME iterPairs6 Q row and iterPairs7 S row, with widths L+3 and L+4 and the three actual later nongrowth clocks."},
 {id:"Q_supplier",statement:"The q-fourteen public endpoint is applied to the whole six-entry Q prefix and supplies S5=13 with all three clocks."},
 {id:"back_split",statement:"Actual backF6=0 propagates through F6=9 to backF7=0, giving F7<=9. The one boundary, the old nine supplier, and the new small supplier are exhaustive."},
 {id:"actual_wrapper",statement:"The local wrapper extracts the nine physical fields and chooses physical index5, where the SAME S coefficient is13; it adds no public caller premise."},
 {id:"actual_transport",statement:"After the uniform two-space indentation adjustment, the complete representation/clock/forbidden-value tail is literal from independently reviewed core9."},
 {id:"actual_time",statement:"The guarded t-3 starting row reaches t+4 after seven steps. Three nongrowth steps then address exactly Palindrome at t+7."},
 {id:"actual_result",statement:"The actual proof preserves F7=1 and derives F7>=9 in the other branch by contradiction; smallness and non-one are internal."},
 {id:"audits",statement:"Both physical examples quantify all binders before the unapplied @ term. The actual explicit-binder example supplies all eight arguments."},
 {id:"interval_method",statement:"The new arithmetic review uses exact affine interval remainders and complete interval partitions. It does not replay an author census or search for finite models."},
 {id:"authority",statement:"Frozen author pending labels remain historical. Existing primitive927/18, zero1155/14, and core174/14 reviews are bound separately without replay."},
 {id:"status",statement:"This review is source/API/arithmetic only. Native elaboration, kernel checking, original evidence, and admission remain separate."}
 );
 evidence.frames=frameEvidence;evidence.affine_regions=regionEvidence;evidence.physical_fields=fields;
 evidence.q_fourteen_header=q14.header;evidence.old_zero_header=zero.header;evidence.actual_forbidden_header=forbidden.header;
 evidence.actual_transport={old_pin:U.pin(oldTail),current_dedented_pin:U.pin(newTail),raw:newTail};
 return JSON.stringify({schema:"p196-independent-small-seventh-pair-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks_passed:checks.length,findings_count:findings.length,candidate:{physical:f.physicalSource.pin,audit:f.physicalAudit.pin,actual:f.actualSource.pin,actual_audit:f.actualAudit.pin},checks,findings,complete_public_headers:[...sigs.map(x=>x.header),as.header],complete_public_proofs:[main,split,actualBody],complete_literal_audits:[pa,aa],complete_local_actual_wrapper:helper,evidence,reused_reviews:input.provenance,reviewer_history:input.reviewer_history,operations:{native:0,host:0,provider_original:0,refs:0,author_builder:0,old_suite:0,graph:0,census:0}},null,2)+"\n";
}
