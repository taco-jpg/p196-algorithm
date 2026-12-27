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

function reviewHighSeventhPhysicalActual(raw){
 const input=JSON.parse(raw),f=input.files,checks=[],findings=[],Q=s=>s.replace(/\s+/g,"");
 const ev=x=>typeof x==="string"&&x.length>1800?{whole_text:U.pin(x)}:x;
 const C=(id,ok,e)=>{if(!ok)throw Error(id+": "+JSON.stringify(e));checks.push({id,status:"PASS",...(e===undefined?{}:{evidence:e})});};
 const eq=(id,a,b)=>C(id,JSON.stringify(a)===JSON.stringify(b),{actual:ev(a),expected:ev(b)});
 const has=(id,s,t)=>C(id,Q(s).includes(Q(t)),{required:t});
 const pins={
 source:"07c59ff6220d9058d2db893cb68cb7ead55f3480",audit:"feb17f2ccd701a263ea75a65b84b7824ff794f64",metadata:"4aaaf1d0789b2d024a46c5dccd116c78e11ef8b6",
 oldSource:"6c465259b54eef165c1e17aa55795eb908f78da3",oldMetadata:"c219894fb7a4de8a7401523aa1e9047a4d354b4d",repair:"9e777659f6ba376af74f9304ad1d064db8ad3096",ledger:"e82c24e9ab3c509a5202e84418dfa83e90f9913c",
 actualSource:"7ca455ec4cd3a70ee946a503ebd6fab2f1c2a8c9",actualAudit:"494629292abf4e5456191de616b802a7f3f93b84",actualMetadata:"cf204566f6d4843e6ed66afa0340aac954792f61",
 previousSource:"d32aa2ee1e834e534476fdb2f33e2676235088b6",previousRepro:"ccfcbcc584d8efaf4f4e71bdf98644d7c76591d7",q5Source:"19147a9642417e7457ad230704cc157212655db8",q5Repro:"564dc6d05342db0172c888b7963b299cd98a6930",
 transportSource:"3a40b0df50e8c2019a4e99bc43d150a074fc55d4",transportRepro:"5dfd5aac6959e1890452043d531ac94cf3a8c92e",
 foundation:"8a865176625283648a8a20dd2411ed77670eb0a2",actual:"f22fe956ff1c49f4722807ddcdb9cbf693225bbd",double:"a10df83304707039c299ff7737d31a057e5f1749"
 };
 eq("input.schema",input.schema,"p196-independent-high-seventh-physical-actual-input-v1");
 eq("input.complete_file_set",Object.keys(f).sort(),Object.keys(pins).sort());
 for(const[k,id]of Object.entries(pins)){eq("pin."+k,U.pin(f[k].raw),f[k].pin);eq("authority."+k,f[k].pin.git_blob,id);}
 const s=f.source.raw,a=f.actualSource.raw,old=f.oldSource.raw,m=JSON.parse(f.metadata.raw),am=JSON.parse(f.actualMetadata.raw),om=JSON.parse(f.oldMetadata.raw),repair=JSON.parse(f.repair.raw),ledger=JSON.parse(f.ledger.raw);
 const pn="high_seventh_six_fifteen_future_obstruction",an="actual_high_seventh_following_six_fifteen_excluded";
 const pm="P196.Direct196Nongrowth.GroupThreeSevenHighFollowing",apm="P196.Direct196Nongrowth.GroupThreeSevenHighActual";
 const ps=H.signature(s,pn),as=H.signature(a,an),pb=H.binders(ps.header,pn),ab=H.binders(as.header,an),pbody=H.block(s,pn).slice(ps.header.length),abody=H.block(a,an).slice(as.header.length);
 eq("repair.old_unique",old.split(repair.before).length-1,1);eq("repair.new_unique",s.split(repair.after).length-1,1);
 eq("repair.forward",old.replace(repair.before,repair.after),s);eq("repair.inverse",s.replace(repair.after,repair.before),old);
 eq("repair.exact_net_bytes",f.source.pin.bytes-f.oldSource.pin.bytes,55);
 eq("repair.public_header_literal",ps.header,H.signature(old,pn).header);
 eq("repair.public_proof_literal",H.block(s,pn),H.block(old,pn));
 eq("repair.exact_requested_type",repair.after,"    have hb8 : backCarry q L 8 = (q 8 + backCarry q L 9) / 10 :=\n      back_step q L 8 hq (by omega)\n");
 const expectedMeta={...om,source:f.source.pin};eq("repair.metadata_only_source_pin",m,expectedMeta);
 eq("metadata.physical_source",m.source,f.source.pin);eq("metadata.physical_audit",m.audit,f.audit.pin);
 eq("metadata.actual_source",am.source,f.actualSource.pin);eq("metadata.actual_audit",am.audit,f.actualAudit.pin);
 eq("physical.arity",pb.length,7);eq("physical.arguments",pb.map(x=>x.name),["f","L","hf","hRoom","hPrefix","hHigh","hNext"]);
 eq("actual.arity",ab.length,8);eq("actual.arguments",ab.map(x=>x.name),["t","W","f","ht","hf","hRoom","hPrefix","hHigh"]);
 eq("physical.domain.high",Q(pb[5].type),"14≤f7∧f7≤17");eq("physical.domain.next",Q(pb[6].type),"f8=6∨f8=15");
 eq("physical.domain.room",Q(pb[3].type),"9≤L");
 eq("actual.domain.time",Q(ab[3].type),"3≤t");
 eq("actual.domain.canonical",Q(ab[4].type),"Canonical(orbit196(t-3))fW");eq("actual.domain.room",Q(ab[5].type),"9≤W");
 eq("actual.domain.high",Q(ab[7].type),"14≤columnSumfW7∧columnSumfW7≤17");
 eq("physical.prefix7",Q(pb[4].type),Q("[f 0,f 1,f 2,f 3,f 4,f 5,f 6]=[18,16,13,5,17,6,9]"));
 eq("actual.prefix7",Q(ab[6].type),Q("[columnSum f W 0,columnSum f W 1,columnSum f W 2,columnSum f W 3,columnSum f W 4,columnSum f W 5,columnSum f W 6]=[18,16,13,5,17,6,9]"));
 eq("actual.exact_result",Q(as.result),Q("Palindrome (orbit 196 (t+7)) → columnSum f W 8 ≠6 ∧ columnSum f W 8 ≠15"));
 eq("physical.imports",s.match(/^import .+$/gm),["import P196.Direct196Nongrowth.GroupThreeEightPrefixBackZeroFuture","import P196.Direct196Nongrowth.Double"]);
 eq("actual.imports",a.match(/^import .+$/gm),["import "+pm,"import P196.Direct196Nongrowth.Actual"]);
 for(const[key,src,name,meta,au,mod]of[
 ["physical",s,pn,m,f.audit.raw,pm],["actual",a,an,am,f.actualAudit.raw,apm]]){
  eq(key+".one_public",[...src.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]),[name]);
  has(key+".source_status",src,"SOURCE_ONLY_UNCOMPILED");
  for(const opt of["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"])has(key+".option."+opt,src,"set_option "+opt);
  const clean=src.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
  C(key+".no_bypass",!/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(clean));
  const sig=H.signature(src,name),bs=H.binders(sig.header,name),aud=H.signature(au,"",true),ep=meta.endpoints[0];
  eq(key+".metadata_name",ep.name,name);eq(key+".metadata_arity",ep.arity,bs.length);eq(key+".metadata_names",ep.arguments,bs.map(x=>x.name));
  eq(key+".metadata_header",Q(ep.header),Q(sig.header));eq(key+".metadata_result",Q(ep.return_type),Q(sig.result));
  eq(key+".audit_complete_type",Q(aud.type),Q(sig.type));
  const term=au.slice(au.indexOf(":=",aud.header.length)).split("\n#print")[0].trim();
  eq(key+".audit_all_arguments_applied",Q(term),Q(":= by exact "+mod+"."+name+" "+bs.map(x=>x.name).join(" ")));
  has(key+".audit_axioms",au,"#print axioms "+mod+"."+name);
 }
 has("physical.scope",s,"open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization Direct196Nongrowth");
 has("actual.scope",a,"open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization");
 const primitiveNames=["back_bit","back_step","back_high","back_small","back_nine_step","growing_balance","nongrowing_balance"];
 const copied={};
 for(const n of primitiveNames){const current=H.block(s,n),prior=H.block(f.previousSource.raw,n);eq("copied.primitive."+n,current,prior);copied[n]={body:U.pin(current),authority:f.previousSource.pin};}
 for(const[n,bit]of[["frame_U_five",0],["frame_R_ten_eleven",1],["frame_Q_one_four",0]]){
  const prior=H.block(f.previousSource.raw,n),current=H.block(s,n),sig=H.signature(prior.replace(/^private /,""),n);
  C("reused."+n+".header_assignment_present",prior.includes(" := by"));
  eq("reused."+n+".single_final_tuple",(prior.match(/⟩$/g)||[]).length,1);
  const exposed=prior.replace(" := by"," ∧ carry q 7 = "+bit+" := by").replace(/⟩$/,", hl7⟩");
  eq("reused."+n+".two_span_exact",current,exposed);
  has("reused."+n+".already_proved_low",prior,"have hl7 : carry q 7 = "+bit+" := by");
  copied[n]={whole_before:U.pin(prior),whole_after:U.pin(current),only_return_extension:"carry q 7 = "+bit,proof_replayed:false};
 }
 const priorReview=JSON.parse(f.previousRepro.raw),transportReview=JSON.parse(f.transportRepro.raw),qReview=JSON.parse(f.q5Repro.raw);
 eq("reuse.previous.checks",priorReview.checks,1132);eq("reuse.previous.findings",priorReview.findings,22);
 eq("reuse.transport.checks",transportReview.checks,181);eq("reuse.transport.findings",transportReview.findings,17);
 eq("reuse.q5.checks",qReview.scope.checks,1155);eq("reuse.q5.findings",qReview.scope.findings,14);
 for(const n of["nongrowing_columns_congr","actual_seven_step_guards"])eq("actual.literal_helper."+n,H.block(a,n),H.block(f.transportSource.raw,n));
 eq("actual.private_count",(a.match(/^private theorem /gm)||[]).length,2);
 // Four independently derived fixed-prefix frames. Only the new affine columns are recomputed.
 const frames=[
 {name:"frame_F_high",prefix:[18,16,13,5,17,6,9],next:[9,16,11,9,13,14,16],low:[0,1,1,1,0,1,0,0],back:[1,1,1,0,1,0,1,1],clock:1,q7:[14,17]},
 {name:"frame_A_high",prefix:[9,16,11,9,13,14,16],next:[10,6,9,2,4,9,12],low:[0,0,1,1,1,1,1,1],back:[1,1,1,1,1,1,1,0],clock:1,q7:[4,7]},
 {name:"frame_E_high",prefix:[10,6,9,2,4,9,12],next:[1,7,15,11,6,14,2],low:[0,1,0,0,0,0,0,1],back:[1,0,0,0,0,1,1,1],clock:1,q7:[11,14]},
 {name:"frame_D_high",prefix:[1,7,15,11,6,14,2],next:[2,15,11,3,14,8,5],low:[0,0,0,1,1,0,1,0],back:[0,0,1,1,0,1,0,0],clock:0,q7:[5,8]}
 ];
 const frameEvidence=[];
 for(const fr of frames){
  const block=H.block(s,fr.name),sig=H.signature(block.replace(/^private /,""),fr.name),low=[0],back=Array(8);
  for(let i=0;i<7;i++){low.push(Math.floor((fr.prefix[i]+low[i])/10));eq(fr.name+".low."+i,low[i+1],fr.low[i+1]);has(fr.name+".literal_low_type."+i,block,"change (q "+i+" + carry q "+i+") / 10 = "+low[i+1]);}
  const bmin=Math.floor(fr.q7[0]/10),bmax=Math.floor((fr.q7[1]+1)/10);eq(fr.name+".back7_uniform",bmin,bmax);back[7]=bmin;
  for(let i=6;i>=0;i--){back[i]=Math.floor((fr.prefix[i]+back[i+1])/10);eq(fr.name+".back."+i,back[i],fr.back[i]);}
  eq(fr.name+".whole_low",low,fr.low);eq(fr.name+".whole_back",back,fr.back);eq(fr.name+".clock",back[0],fr.clock);
  const out=fr.prefix.map((q,i)=>fr.clock?(i===0?q+1-10*low[1]:q+fr.prefix[i-1]+low[i]+back[i]-10*(low[i+1]+back[i-1])):2*q+low[i]+back[i+1]-10*(low[i+1]+back[i]));
  eq(fr.name+".complete_prefix_output",out,fr.next);
  for(let i=0;i<7;i++){
   has(fr.name+".source_prefix_projection."+i,block,"have hp"+i+" : q "+i+" = "+fr.prefix[i]);
   has(fr.name+".source_output."+i,block,"have hy"+i+" : nextColumns q L "+i+" = "+out[i]);
   C(fr.name+".output_admissible_range."+i,out[i]>=0&&out[i]<=18);
   if(fr.clock&&i===0)has(fr.name+".outer_equation",block,"next_column_overflow_outer q L hq.1 hClock");
   else{
    const expected=fr.clock?"change nextColumns q L "+i+" + 10 * (carry q "+(i+1)+" + backCarry q L "+(i-1)+") = q "+i+" + q "+(i-1)+" + carry q "+i+" + backCarry q L "+i+" at he":
     "change nextColumns q L "+i+" + 10 * (carry q "+(i+1)+" + backCarry q L "+i+") = 2 * q "+i+" + carry q "+i+" + backCarry q L "+(i+1)+" at he";
    has(fr.name+".literal_equation."+i,block,expected);
   }
  }
  has(fr.name+".clock_at_actual_width",block,"simpa only [backCarry, Nat.sub_zero] using hb0");
  has(fr.name+".next_admissibility",block,"have he := NormalizationBridge.admissible_next q L hq rw [hWidth] at he exact he");
  const author=ledger.frames.find(x=>x.name===fr.name);
  eq(fr.name+".ledger_prefix",author.prefix,fr.prefix);eq(fr.name+".ledger_outputs",author.out,out);eq(fr.name+".ledger_low",author.low,low);eq(fr.name+".ledger_back_prefix",author.back,back.slice(0,author.back.length));
  frameEvidence.push({name:fr.name,complete_private_header:sig.header,prefix:fr.prefix,low,back,next:out,clock:fr.clock,width_requirement:9});
 }
 const fframe=H.block(s,"frame_F_high"),aframe=H.block(s,"frame_A_high"),eframe=H.block(s,"frame_E_high"),dframe=H.block(s,"frame_D_high");
 has("tail.F.same_A7",fframe,"nextColumns q L 7 + 10 = q 7");
 has("tail.F.same_A8",fframe,"nextColumns q L 8 + 3 = q 7");
 has("tail.F.input_exhaustion",fframe,"rcases h8 with hSix | hFifteen");
 has("tail.A.E7",aframe,"nextColumns q L 7 = q 7 + 7");
 has("tail.A.E8",aframe,"nextColumns q L 8 + 2 = 2 * q 7");
 has("tail.E.D7",eframe,"nextColumns q L 7 + 6 = q 7");
 has("tail.E.all_four",eframe,"have hCases : q 7 = 11 ∨ q 7 = 12 ∨ q 7 = 13 ∨ q 7 = 14 := by omega");
 has("tail.E.explicit_back8",eframe,repair.after);
 has("tail.D.U7",dframe,"nextColumns q L 7 = 2 * q 7 + backCarry q L 8");
 const firstTail=[];
 for(const x of[14,15,16,17]){
  for(const z of[6,15]){
   const fl8=1,fl9=Math.floor((z+1)/10),fb8=Math.floor(z/10);
   const a7=x+9+0+1-10*(1+1),a8=z+x+fl8+fb8-10*(fl9+1);
   eq("tail.F."+x+"."+z+".A7",a7,x-10);eq("tail.F."+x+"."+z+".A8",a8,x-3);
  }
  const a7=x-10,a8=x-3,e7=a7+16+1-10*(0+1),e8=a8+a7+0+1-10*(1+0);
  eq("tail.A."+x+".E7",e7,x-3);eq("tail.A."+x+".E8",e8,2*x-22);
  const db7=e7+12+1+1-10*(1+1),elo9=Math.floor((e8+1)/10),eb8min=Math.floor(e8/10),eb8max=Math.floor((e8+1)/10);
  eq("tail.E."+x+".back8_independent_of_free_bit",eb8min,eb8max);
  const d8=e8+e7+1+eb8min-10*(elo9+1);
  eq("tail.E."+x+".Dpair",[db7,d8],[[5,8],[6,11],[7,5],[8,8]][x-14]);
  firstTail.push({F7:x,F8:[6,15],A:[a7,a8],E:[e7,e8],D:[db7,d8]});
 }
 // Affine forms use four independent actual reflected bits, never a sampled carry census.
 const A=c=>[c,0,0,0,0],bit=i=>Array.from({length:5},(_,j)=>j===i?1:0),add=(x,y)=>x.map((v,i)=>v+y[i]),sub=(x,y)=>x.map((v,i)=>v-y[i]),scale=(k,x)=>x.map(v=>k*v);
 const range=x=>[x[0]+x.slice(1).filter(v=>v<0).reduce((a,b)=>a+b,0),x[0]+x.slice(1).filter(v=>v>0).reduce((a,b)=>a+b,0)];
 const div=(x,id)=>{
  const[lo,hi]=range(x);C(id+".nonnegative",lo>=0,{form:x,range:[lo,hi]});
  const l=Math.floor(lo/10),h=Math.floor(hi/10);
  if(l===h)return A(l);
  const nz=x.slice(1).map((v,i)=>[v,i+1]).filter(z=>z[0]!==0);
  eq(id+".single_bit_threshold",nz.length,1);
  const[v,i]=nz[0],v0=Math.floor(x[0]/10),v1=Math.floor((x[0]+v)/10),r=A(v0);r[i]=v1-v0;
  return r;
 };
 const tailProofs=[];
 for(const row of firstTail){
  const tag="affine.F"+row.F7,[d7,d8]=row.D,Dlow9=div(A(d8),tag+".Dlow9"),Dback8=div(add(A(d8),bit(1)),tag+".Dback8");
  const U7=add(A(2*d7),Dback8),U8=sub(add(A(2*d8),bit(1)),scale(10,add(Dlow9,Dback8)));
  const Uback8=div(add(U8,bit(2)),tag+".Uback8"),Ulow9=div(add(U8,A(1)),tag+".Ulow9");
  const R7=sub(add(scale(2,U7),Uback8),A(20)),R8=sub(add(add(scale(2,U8),A(1)),bit(2)),scale(10,add(Ulow9,Uback8)));
  const Rback8=div(add(R8,bit(3)),tag+".Rback8"),Rback7=div(add(R7,Rback8),tag+".Rback7"),Rlow8=div(add(R7,A(1)),tag+".Rlow8");
  const Q6=add(A(3),Rback7),Q7=sub(add(add(scale(2,R7),A(1)),Rback8),scale(10,add(Rlow8,Rback7)));
  const Qback7=div(add(Q7,bit(4)),tag+".Qback7"),Qlow8=div(Q7,tag+".Qlow8"),S7=sub(add(add(Q7,Q6),Qback7),scale(10,Qlow8));
  const Slow7=div(add(Q6,A(7)),tag+".Slow7");
  const expected=[
   {U7:10,U8:[16,1,0,0,0],R7:1,R8:[13,2,1,0,0],Q6:3,Q7:4,S7:A(7)},
   {U7:13,U8:[2,1,0,0,0],R7:6,R8:[5,2,1,0,0],Q6:3,Q7:13,S7:A(7)},
   {U7:14,U8:[10,1,0,0,0],R7:9,R8:[1,2,1,0,0],Q6:3,Q7:9,S7:[12,0,0,0,1]},
   {U7:16,U8:[16,1,0,0,0],R7:13,R8:[13,2,1,0,0],Q6:4,Q7:8,S7:A(12)}
  ][row.F7-14];
  for(const[k,v]of Object.entries({U7,U8,R7,R8,Q6,Q7,S7}))eq(tag+"."+k,v,Array.isArray(expected[k])?expected[k]:A(expected[k]));
  eq(tag+".S_low7",Slow7,A(1));
  const sr=range(S7);C(tag+".S7_forbidden_range",(sr[0]===7&&sr[1]===7)||(sr[0]>=12&&sr[1]<=13),sr);
  tailProofs.push({F7:row.F7,free_bits:["backD9","backU9","backR9","backQ8"],D:row.D,forms:{U7,U8,Uback8,Ulow9,R7,R8,Rback8,Rback7,Rlow8,Q6,Q7,Qback7,Qlow8,S7,Slow7},S7_range:sr});
 }
 const callEvidence=[
 ["frame_F_high f L hf hRoom hPrefix hHigh hNext",7],
 ["frame_A_high a (L+1) hA (by omega) hAPrefix (by omega) (by omega)",7],
 ["frame_E_high e (L+2) hE (by omega) hEPrefix (by omega) (by omega)",7],
 ["frame_D_high d (L+3) hD (by omega) hDPrefix hD7Range",6],
 ["frame_U_five u (L+3) hU (by omega) hUPrefix",5],
 ["frame_R_ten_eleven r (L+3) hR (by omega) hRPrefix (by omega)",6],
 ["frame_Q_one_four q (L+3) hQ (by omega) hQPrefix (by omega)",6]
 ];
 for(const[t,n]of callEvidence){has("public.call."+t.split(" ")[0],pbody,t);eq("public.call_arity."+t.split(" ")[0],H.words(t).length-1,n);}
 for(const t of[
 "let a := nextColumns f L","let e := nextColumns a (L+1)","let d := nextColumns e (L+2)","let u := nextColumns d (L+3)","let r := nextColumns u (L+3)","let q := nextColumns r (L+3)","let s := nextColumns q (L+3)",
 "change backCarry d (L+3) 8 = (d 8 + backCarry d (L+3) 9) / 10 at hDBack8",
 "change backCarry u (L+3) 8 = (u 8 + backCarry u (L+3) 9) / 10 at hUBack8",
 "change backCarry r (L+3) 8 = (r 8 + backCarry r (L+3) 9) / 10 at hRBack8",
 "change backCarry r (L+3) 7 = (r 7 + backCarry r (L+3) 8) / 10 at hRBack7",
 "change backCarry q (L+3) 7 = (q 7 + backCarry q (L+3) 8) / 10 at hQBack7",
 "have he := congrArg (fun xs : List Nat => xs.take 5) hQPrefix",
 "GroupThreeEightPrefixBackZeroFuture.q_five_prefix_three_nongrowth q (L+3) hQ (by omega) hQPrefix5",
 "simp only [iterPairs,hwF,hwA,hwE,hwD,hwU,hwR,hwQ]",
 "exact ⟨rfl,hS,hSNg,hTNg,hWNg,hBad,hSLow7⟩"
 ])has("public.structure."+checks.length,pbody,t);
 const qsig=H.signature(f.q5Source.raw,"q_five_prefix_three_nongrowth");
 eq("q5.public_arity",H.binders(qsig.header,"q_five_prefix_three_nongrowth").length,5);
 has("q5.required_prefix",qsig.header,"[q 0,q 1,q 2,q 3,q 4] = [11,2,7,16,17]");
 for(const t of["carry s N = 0","carry t N = 0","carry w N = 0"])has("q5.contract."+t,qsig.result,t);
 has("q5.width",qsig.result,"let N := L+1");
 const pureResult=ps.result.slice(ps.result.indexOf("\n")+1),fields=H.chain(pureResult);
 eq("physical.result_field_count",fields.length,7);
 eq("physical.result_actual_bad",Q(fields[5]),Q("s 7=7∨s 7=12∨s 7=13"));
 eq("physical.result_low",Q(fields[6]),Q("carry s 7=1"));
 for(const [id,t]of[
 ["admissibility","NormalizationBridge.canonical_admissible (orbit 196 (t - 3)) f W hf"],
 ["supplier","GroupThreeSevenHighFollowing.high_seventh_six_fifteen_future_obstruction (columnSum f W) W hAdm hRoom hPrefix hHigh hNext"],
 ["same","have hSame : iterPairs (columnSum f W) W 7 = (W+4,v) := by apply Prod.ext · exact hPhysical.1 · rfl"],
 ["guards","actual_seven_step_guards t W f v ht hf hSame hPhysical.2.2.1 hPhysical.2.2.2.1 hPhysical.2.2.2.2.1 hPal"],
 ["guard7","have hGuard := hGuards 7 (by omega)"],
 ["bad_projection","have hBad := hPhysical.2.2.2.2.2.1"],
 ["low_projection","have hLow := hPhysical.2.2.2.2.2.2"],
 ["all_three","rcases hBad with hSeven | hTwelve | hThirteen"],
 ["result","exact ⟨fun h => hExclude (Or.inl h), fun h => hExclude (Or.inr h)⟩"]
 ])has("actual."+id,abody,t);
 for(const [path,want]of[
 [[2,2,1],"carry s (L+4)=0"],
 [[2,2,2,1],"carry (nextColumns s (L+4)) (L+4)=0"],
 [[2,2,2,2,1],"carry (nextColumns (nextColumns s (L+4)) (L+4)) (L+4)=0"],
 [[2,2,2,2,2,1],"s 7=7∨s 7=12∨s 7=13"],
 [[2,2,2,2,2,2],"carry s 7=1"]
 ])eq("actual.exact_projection."+path.join("."),Q(X.project(pureResult,path)),Q(want));
 const gh=H.signature(H.block(a,"actual_seven_step_guards").replace(/^private /,""),"actual_seven_step_guards");
 eq("actual.guard_helper_arity",H.binders(gh.header,"actual_seven_step_guards").length,11);
 has("actual.guard_helper_all_indices",gh.result,"∀ i, i<W+4");
 C("actual.guard7_interior",7<9+4);
 const guardDefinition=H.block(f.double.raw,"DoubleLowGuard").split("\n\n/--")[0].trimEnd();
 has("guard.mod2_requires_zero",guardDefinition,"a % 5 = 2 ∧ s = 0 ∧ t ≤ 1");
 has("guard.accepts_only_residues",guardDefinition,"a % 5 = 4");
 for(const value of[7,12,13]){
  const residue=value%5;eq("guard.residue."+value,residue,value===13?3:2);
  C("guard.exclusion."+value,residue===3||(residue===2&&1>0),{value,residue,actual_low:1,reflected_lower_bound:0,inlet_lower_bound:1});
 }
 const guardTransport=H.block(a,"actual_seven_step_guards");
 has("actual.helper_time",guardTransport,"have hTime : t-3+7=t+4 := by omega");
 has("actual.helper_orbit_scope",guardTransport,"rw [← LychrelCertificates.orbit_add, hTime] at h");
 has("actual.helper_terminal_time",guardTransport,"Palindrome (orbit 196 ((t+4)+3))");
 has("actual.helper_iff_public",guardTransport,"_root_.Direct196Nongrowth.Actual.three_nongrowth_palindrome_iff");
 has("actual.imported_guard_decl",f.actual.raw,"theorem three_nongrowth_palindrome_iff");
 findings.push(
 {id:"scope",text:"Two SOURCE_ONLY modules expose full7 physical and full8 actual endpoints; neither asserts native execution or global branch exclusion."},
 {id:"repair",text:"The sole successor edit gives back_step at index8 an explicit 8-to-9 result type. Whole source inverse, metadata source-pin-only delta, public declaration, public proof and audit remain exact; no native failure was inferred."},
 {id:"primitives",text:"Seven local Foundation balance/carry primitives are literal copies of the previously reviewed F13 source; their old proof suite is not replayed."},
 {id:"new_frames",text:"The four new F/A/E/D fixed-prefix frames were checked against the low and reflected recurrence equations, all seven output coefficients, clocks, width and admissibility calls."},
 {id:"two_input_values",text:"Both F8=6 and F8=15 produce the same A7=F7−10 and A8=F7−3. Neither alternative is discarded."},
 {id:"four_D_ports",text:"F7=14,15,16,17 gives exactly the four D7/D8 pairs (5,8),(6,11),(7,5),(8,8); these are proof cases of the explicit high interval."},
 {id:"reused_frames",text:"U/R/Q bodies differ from their reviewed versions only by exposing an already proved low carry in the result and returning hl7. Exact two-span inverses are checked."},
 {id:"affine_tail",text:"An independent affine interval calculation preserves four free actual reflected bits. It verifies all four D-port continuations without enumerating a whole carry census or rerunning the author's scalar table."},
 {id:"forbidden_values",text:"The first two D ports force S7=7, the third gives S7=12+backQ8, and the fourth gives S7=12. In every case actual lowS7=1."},
 {id:"literal_indices",text:"All new low/back and column specializations before omega use literal indices; the one identified untyped back_step site is repaired."},
 {id:"same_iterations",text:"The width chain is L,L+1,L+2,L+3,L+3,L+3,L+3,L+4 with clocks1110001. The returned s is exactly iterPairs7 of the supplied f."},
 {id:"three_nongrowth",text:"The exact reviewed public Q5 supplier supplies all three terminal nongrowth clocks from the same Q prefix and width. No future-clock caller is added."},
 {id:"actual_domain",text:"Full8 keeps canonical F at t−3, t≥3, width≥9, the exact first7 and high interval. The palindrome remains a conclusion-side implication; there is no F8, tail, carry or guard caller."},
 {id:"actual_helpers",text:"Both private actual finite-transport helpers are whole-byte literal copies of the reviewed lower consumer; the helper is locally present, so no private-name import is assumed."},
 {id:"actual_guard",text:"The physical tuple projections select exactly the three terminal zero carries. The helper transports the SAME seventh iterate to actual time t+4 and derives DoubleLowGuard at index7 from the actual palindrome at t+7."},
 {id:"guard_contradiction",text:"Values7/12 have residue2 and positive actual inlet carry, contradicting its required zero sum. Value13 has residue3, which no DoubleLowGuard arm allows."},
 {id:"physical_audit",text:"The full7 imported audit repeats the complete type and explicitly applies all seven arguments."},
 {id:"actual_audit",text:"The full8 imported audit repeats the complete actual type and explicitly applies all eight arguments."},
 {id:"dependencies",text:"Prior1132/22,1155/14 and181/17 reviews are bound as reuse authorities; none is rerun or promoted to native acceptance."},
 {id:"status",text:"No host, native, original intake, activation, ref change, author builder, graph or discovery search was used. Native179 retains execution ownership."}
 );
 return JSON.stringify({schema:"p196-independent-high-seventh-physical-actual-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks_passed:checks.length,findings_count:findings.length,
 candidate:{source:f.source.pin,audit:f.audit.pin,actual_source:f.actualSource.pin,actual_audit:f.actualAudit.pin},
 checks,findings,complete_endpoints:[
 {name:pn,arity:7,complete_public_header:ps.header,complete_public_return:ps.result,complete_public_proof:pbody,complete_literal_audit:f.audit.raw},
 {name:an,arity:8,complete_public_header:as.header,complete_public_return:as.result,complete_public_proof:abody,complete_literal_audit:f.actualAudit.raw}],
 repair,primitive_and_reused_frames:copied,new_prefix_frames:frameEvidence,initial_tail_cases:firstTail,
 affine_tail_certificate:{variables:"forms [constant,backD9,backU9,backR9,backQ8], each variable is an independent actual bit",rows:tailProofs,enumerated_full_states:0},
 actual_guard_definition:guardDefinition,reused:{F13:f.previousRepro.pin,Q5:f.q5Repro.pin,transport:f.transportRepro.pin,old_suites_executed:false},
 reviewer_history:input.reviewer_history,operations:input.operations},null,2)+"\n";
}
