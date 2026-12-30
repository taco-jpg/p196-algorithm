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


function reviewSmall30PortsExposure(I){
  const checks=[],findings=[],applications=[];
  function ck(id,ok,evidence){if(!ok)throw Error("CHECK FAILED "+id+(evidence===undefined?"":" "+JSON.stringify(evidence)));checks.push({id,status:"PASS",...(evidence===undefined?{}:{evidence})});}
  function eq(id,a,b){ck(id,JSON.stringify(a)===JSON.stringify(b),typeof a==="string"&&a.length>300?{actual:U.pin(a),expected:U.pin(b)}:{actual:a,expected:b});}
  function norm(s){return X.strip(s).replace(/\s+/g,"");}
  function same(id,a,b){eq(id,norm(a),norm(b));}
  function sig(src,name){return H.signature(H.block(src,name).replace(/^private /,""),name);}
  function body(src,name){const b=H.block(src,name).replace(/^private /,"");return b.slice(sig(src,name).header.length);}
  function pinCheck(id,raw,p){for(const k of ["git_blob","bytes","sha256"])eq(id+"."+k,U.pin(raw)[k],p[k]);}
  for(const [key,file]of Object.entries(I.files))pinCheck("input."+key,file.raw,file.pin);
  const S=I.files.source.raw,A=I.files.audit.raw,O=I.files.oldSource.raw,OA=I.files.oldAudit.raw;
  const oldName="high_seventeen_one_five_two_small",coreName=oldName+"_core",newName=oldName+"_ports";
  const module="P196.Direct196Nongrowth.HighSeventeenOneFiveTwoSmall";
  const oldSig=sig(O,oldName),coreSig=sig(S,coreName),pubSig=sig(S,oldName),portsSig=sig(S,newName);
  eq("selected.source.git",U.pin(S).git_blob,"d26c9b718e88313e44b407abf085648b88000d15");
  eq("selected.audit.git",U.pin(A).git_blob,"c49a303dc139b2ff6a21f9d72e82a8d90316f7bc");
  eq("parent.source.git",U.pin(O).git_blob,"e2158a7a4947f9474d76ebac4d878c4e8d57c610");
  eq("parent.audit.git",U.pin(OA).git_blob,"d2b7b98e173f32102e14e0303af2c9a165975a3a");
  const PR=JSON.parse(I.files.parentReport.raw),PM=JSON.parse(I.files.parentReproduction.raw);
  eq("parent.report.git",U.pin(I.files.parentReport.raw).git_blob,I.reused.report);
  eq("parent.repro.git",U.pin(I.files.parentReproduction.raw).git_blob,I.reused.reproduction);
  eq("parent.report.checks",PR.check_count,792);eq("parent.report.findings",PR.finding_count,20);
  eq("parent.report.source",PR.source.git_blob,U.pin(O).git_blob);
  eq("parent.report.audit",PR.audit.git_blob,U.pin(OA).git_blob);
  eq("parent.repro.source",PM.source.git_blob,U.pin(O).git_blob);
  eq("parent.repro.status",PM.status,"PASS_SOURCE_ONLY_UNCOMPILED");
  const names="m k j c b f N i hm hk hj hc hb hi hRoom hMG hKNG hJNG hCNG hBNG hMK hKJ hJC hCB hBF hMPrev hLow hBack hF hNextF".split(" ");
  const ob=H.binders(oldSig.header,oldName);
  eq("parent.arity",ob.length,30);eq("parent.names",ob.map(x=>x.name),names);
  for(const [name,h]of [[coreName,coreSig],[oldName,pubSig],[newName,portsSig]]){
    const bs=H.binders(h.header,name);
    eq(name+".arity",bs.length,30);eq(name+".names",bs.map(x=>x.name),names);
    eq(name+".whole_domain_literal",h.binders,oldSig.binders);
    bs.forEach((b,j)=>eq(name+".binder."+names[j],b.type,ob[j].type));
  }
  eq("old_public.header_literal",pubSig.header,oldSig.header);
  const expectedPorts=[
    "carry k (i+2)=0","carry j (i+2)=0","carry c (i+2)=1","carry b (i+2)=1",
    "backCarry k (N+1) (i+2)=1","backCarry j (N+1) (i+2)=0",
    "backCarry c (N+1) (i+2)=0","backCarry b (N+1) (i+2)=0"
  ];
  const ps=H.chain(portsSig.result);
  eq("ports.count",ps.length,8);ps.forEach((p,j)=>same("ports.field."+j,p,expectedPorts[j]));
  same("core.original_result",X.project(coreSig.result,[1]),oldSig.result);
  same("core.ports_result",X.project(coreSig.result,[2]),portsSig.result);
  const obody=body(O,oldName),cbody=body(S,coreName);
  const oldTerminal="  exact ⟨hMPreviousZero.1,hMPreviousZero.2,hMLowLast,hMNine.1,hMNine.2.2,\n    hLast.1,hJZero,hCOne,hBBounds.1,hBBounds.2,hFBounds.1,hFBounds.2⟩";
  const newTerminal="  exact ⟨⟨hMPreviousZero.1,hMPreviousZero.2,hMLowLast,hMNine.1,hMNine.2.2,\n    hLast.1,hJZero,hCOne,hBBounds.1,hBBounds.2,hFBounds.1,hFBounds.2⟩,hNextPorts.2.2.2.2⟩";
  ck("parent.terminal.exact",obody.endsWith(oldTerminal));
  ck("core.terminal.exact",cbody.endsWith(newTerminal));
  eq("core.proof_body_exact_inverse",cbody.slice(0,-newTerminal.length)+oldTerminal,obody);
  eq("core.no_new_arithmetic",(cbody.match(/\bomega\b/g)||[]).length,(obody.match(/\bomega\b/g)||[]).length);
  const local=/have hNextPorts : ([\s\S]*?) := by omega/.exec(cbody);
  ck("local_ports.present",!!local);
  const oldLocal=/have hNextPorts : ([\s\S]*?) := by omega/.exec(obody);
  eq("local_ports.whole_statement_literal",local[0],oldLocal[0]);
  const localParts=H.chain(local[1]);
  eq("local_ports.fields",localParts.length,12);
  same("local_ports.tail_four_projection",X.project(local[1],[2,2,2,2]),portsSig.result);
  for(let j=0;j<8;j++)same("local_ports.field_correspondence."+j,localParts[j+4],expectedPorts[j]);
  const oldPrefix=O.slice(0,O.indexOf("theorem "+oldName+"\n"));
  const newPrefix=S.slice(0,S.indexOf("private theorem "+coreName+"\n"));
  const note="Ports exposure: same existing proof moved to one private core, retaining the original full30 public statement and exposing its already proved eight carry values through a second same30 public endpoint. No added hypothesis or arithmetic argument.\n";
  eq("preamble.inverse",newPrefix.replace(note,""),oldPrefix);
  ck("core.private_local_declaration",S.includes("private theorem "+coreName+"\n"));
  const oldHelpers=[...O.matchAll(/^private theorem (\w+)/gm)].map(m=>m[1]);
  eq("helpers.names",oldHelpers,["back_bit","growing_balance","nongrowing_balance","column_constraints","narrow_matched_ten","narrow_nine_map"]);
  for(const name of oldHelpers)eq("helper.literal."+name,H.block(S,name),H.block(O,name));
  eq("private.inventory",[...S.matchAll(/^private theorem (\w+)/gm)].map(m=>m[1]),oldHelpers.concat(coreName));
  eq("public.inventory",[...S.matchAll(/^theorem (\w+)/gm)].map(m=>m[1]),[oldName,newName]);
  const oldSuffix=O.slice(O.indexOf(H.block(O,oldName))+H.block(O,oldName).length);
  const newSuffix=S.slice(S.indexOf(H.block(S,newName))+H.block(S,newName).length);
  eq("suffix.inverse",newSuffix.replace("#print axioms "+newName+"\n",""),oldSuffix);
  const inverse=newPrefix.replace(note,"")+oldSig.header+cbody.slice(0,-newTerminal.length)+oldTerminal+oldSuffix;
  eq("whole_source_inverse",inverse,O);
  function directCall(label,text,callee,args,projection){
    const target="exact ("+callee+" "+args.join(" ")+")."+projection;
    eq(label+".whole_body",text.trim(),":= by\n  "+target);
    eq(label+".arguments",args.length,30);
    const bs=H.binders(coreSig.header,coreName);
    bs.forEach((b,j)=>{eq(label+".argument."+j,args[j],b.name);eq(label+".type."+j,ob[j].type,b.type);});
    applications.push({label,callee,arity:30,arguments:args,projection,return_type:X.project(coreSig.result,[projection])});
  }
  directCall("old_wrapper",body(S,oldName),coreName,names,1);
  directCall("ports_wrapper",body(S,newName),coreName,names,2);
  ck("audit.original_literal_prefix",A.startsWith(OA));
  const starts=[...A.matchAll(/^example\b/gm)].map(m=>m.index);
  eq("audit.count",starts.length,2);
  for(let i=0;i<2;i++){
    const text=A.slice(starts[i],i+1<starts.length?starts[i+1]:A.length).split("\n#print axioms ")[0].trim();
    const h=H.signature(text,"",true),name=i?newName:oldName,psig=i?portsSig:pubSig,bs=H.binders(h.header,"example");
    eq("audit."+i+".arity",bs.length,30);
    eq("audit."+i+".names",bs.map(x=>x.name),names);
    bs.forEach((b,j)=>eq("audit."+i+".binder."+j,b.type,ob[j].type));
    same("audit."+i+".whole_type",h.type,psig.type);
    const proof=text.slice(h.header.length);
    eq("audit."+i+".complete_application",proof,":= by\n  exact "+module+"."+name+" "+names.join(" "));
    ck("audit."+i+".axioms",A.includes("#print axioms "+module+"."+name));
    applications.push({label:"audit."+i,callee:module+"."+name,arity:30,arguments:names,return_type:h.result});
  }
  for(const raw of [S,A])ck("no_escape_hatch."+U.pin(raw).git_blob,!/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(raw.replace(/\/-[\s\S]*?-\//g,"").replace(/^#print axioms.*$/gm,"")));
  const BI=JSON.parse(I.files.buildInput.raw),AD=JSON.parse(I.files.authorDelta.raw),AP=JSON.parse(I.files.authorPacket.raw);
  eq("build.domain_count",BI.endpoints.length,2);
  BI.endpoints.forEach((e,j)=>{eq("build.endpoint."+j+".name",e.name,[oldName,newName][j]);eq("build.endpoint."+j+".arity",e.arity,30);eq("build.endpoint."+j+".declaration",H.block(e.declaration,[oldName,newName][j]),H.block(S,[oldName,newName][j])); if(j===0){eq("build.endpoint.0.core",H.block(e.declaration,coreName),H.block(S,coreName));}});
  eq("author_delta.original",AD.original.git_blob,U.pin(O).git_blob);
  eq("author_delta.selected",AD.selected.git_blob,U.pin(S).git_blob);
  eq("author_delta.audit",AD.audit.git_blob,U.pin(A).git_blob);
  eq("author_packet.source",AP.source.git_blob,U.pin(S).git_blob);
  eq("author_packet.audit",AP.audit.git_blob,U.pin(A).git_blob);
  eq("author_pending_label_retained",AD.independent,"PENDING_387");
  eq("author_packet_pending_label_retained",AP.independent,"PENDING_387");
  findings.push(
    {id:"scope",text:"Only the exact API/exposure delta is reviewed; the 792-check source proof is bound and reused without executing it."},
    {id:"whole_inverse",text:"Removing the private-core result packaging, the two projection wrappers, one comment sentence and one print line recovers the prior whole source exactly."},
    {id:"caller_domain",text:"The private core and both public declarations retain all 30 original named arguments, including strict i+3<N and the same finite growing/non-growing maps."},
    {id:"old_result",text:"The original public full30 type is byte-identical; its proof now selects the first conjunct of the local private core."},
    {id:"new_result",text:"The new public full30 returns low bits K/J/C/B=0/0/1/1 and reflected bits K/J/C/B=1/0/0/0 at i+2, on the same functions and width N+1."},
    {id:"local_projection",text:"The existing 12-field hNextPorts already contains these eight fields; exactly four .2 projections discard only the preceding coefficient fields."},
    {id:"proof_reuse",text:"The complete core proof before its terminal constructor is byte-identical to the reviewed old proof; no new arithmetic obligation is introduced."},
    {id:"visibility",text:"Both projection wrappers invoke a private theorem in the same module; no imported private declaration is used."},
    {id:"audit",text:"The old imported audit is a literal prefix, and both imported examples provide all 30 explicit arguments in order."},
    {id:"provenance",text:"Historical author pending-peer labels remain unchanged; this independent receipt is separate."},
    {id:"limits",text:"No actual24 attachment, Foundation object binding, compilation, replay or native admission is asserted."}
  );
  return{schema:"p196.independent.small30-ports-exposure.report.v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",
    source:U.pin(S),audit:U.pin(A),old_source:U.pin(O),old_audit:U.pin(OA),
    check_count:checks.length,finding_count:findings.length,checks,findings,
    full_endpoints:[{name:oldName,arity:30,type:pubSig.type},{name:newName,arity:30,type:portsSig.type}],
    private_core:{name:coreName,arity:30,type:coreSig.type,whole_inverse:U.pin(inverse)},
    complete_applications:applications,local_ports:{whole_type:local[1],projection:[2,2,2,2],result:portsSig.result},
    reused_review:I.reused,source_corrections:0,reviewer_corrections:1,
    execution_restrictions:I.restrictions};
}
