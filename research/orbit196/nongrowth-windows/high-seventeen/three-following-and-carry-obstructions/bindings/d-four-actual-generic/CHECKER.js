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


function bindSevenFollowingSupplier(I){
 const checks=[],F=I.files;let error=null;
 function ck(n,a,b){const ok=JSON.stringify(a)===JSON.stringify(b);checks.push({label:n,ok,actual:a,expected:b});if(!ok)throw Error(n);}
 try{
  for(const[n,f]of Object.entries(F)){const p=U.pin(f.raw);for(const k of["bytes","sha256","git_blob"])ck(n+" "+k,p[k],f.pin[k]);ck(n+" whole read",f.custody.whole_read,true);}
  const p=JSON.parse(F.actualPacket.raw),a=JSON.parse(F.actualReport.raw),m=JSON.parse(F.actualReproduction.raw);
  const s=JSON.parse(F.supplierPeer.raw),r=JSON.parse(F.supplierReport.raw),rp=JSON.parse(F.supplierReportParts.raw);
  ck("closed actual source",a.source.git_blob,"34f787e8055bf844deb68ace30dd5c84cd6b7b22");
  ck("closed actual audit",a.audit.git_blob,"e71c2f227b9db3dc53c72b4de3687eefcb96ea46");
  ck("actual537 checks",a.checks,537);ck("actual16 findings",a.findings,16);
  ck("actual immutable pending decision",a.decision,"PASS_SOURCE_ONLY_DEPENDENCY_PEER_PENDING");
  ck("actual saved pending status",a.reused.supplierPeerStatus,"PENDING");
  ck("actual report locator",p.report.git_blob,F.actualReport.pin.git_blob);
  ck("actual reproduction locator",p.complete_reproduction.git_blob,F.actualReproduction.pin.git_blob);
  ck("actual generic pending source",p.peer_pending_generic.source,F.supplierSource.pin.git_blob);
  ck("actual generic pending audit",p.peer_pending_generic.audit,F.supplierAudit.pin.git_blob);
  ck("actual source still same",p.source,a.source);ck("actual audit still same",p.audit,a.audit);
  ck("supplier exact source",s.source.git_blob,"33372c2088ee96d35706ea520df727ff905ec8f4");
  ck("supplier exact audit",s.audit.git_blob,"10cc28de5fa53fff5ef38fd9eb5d1d5535863dad");
  ck("supplier source same bytes",s.source,F.supplierSource.pin);
  ck("supplier audit same bytes",s.audit,F.supplierAudit.pin);
  ck("supplier peer status",s.decision,"PASS_SOURCE_REVIEW_ONLY_UNCOMPILED");
  ck("supplier447 checks",s.checks,447);ck("supplier18 findings",s.findings,18);
  ck("supplier report record locator",s.report.git_blob,F.supplierReport.pin.git_blob);
  ck("supplier report source",r.source,s.source);ck("supplier report audit",r.audit,s.audit);
  ck("supplier report decision",r.decision,s.decision);ck("supplier report checks",r.checks,447);ck("supplier report findings",r.findings,18);
  ck("supplier check records447",r.check_records.length,447);ck("supplier all recorded checks pass",r.check_records.every(x=>x.pass===true),true);
  ck("supplier public arities",r.public_arities,[25,20]);ck("supplier all45 imported args",r.imported_arguments,45);
  const supplied=a.calls.filter(c=>c.category==="new generic interface (peer pending)");
  ck("closed actual full25/20 calls",supplied.map(c=>[c.endpoint,c.arity]),[
   ["two_seventeen_not_eight_next_ports",25],["three_growing_seven_sixteen_eleven_large_profiles",20]]);
  ck("actual full45 same supplier arguments",supplied.reduce((n,c)=>n+c.arguments.length,0),45);
  for(const name of["supplierSource","supplierAudit"]){
   const f=m.files.find(x=>x.path.includes("/"+name+".lean"));
   ck("actual reproduction exact "+name,f.git_blob,F[name].pin.git_blob);
  }
  ck("supplier report parts locator",s.complete_report_manifest.git_blob,F.supplierReportParts.pin.git_blob);
  ck("complete report pin",rp.whole.git_blob,I.complete_supplier_report_custody.git_blob);
  ck("complete report computed-only",rp.whole.custody,"COMPUTED_ONLY_RECONSTRUCT_FROM_GENUINE_PARTS");
  ck("complete report not claimed created",I.complete_supplier_report_custody.whole_blob_created,false);
  ck("five complete report parts",rp.parts.length,5);
  ck("complete report part custody",I.complete_supplier_report_custody.parts_wholly_read,true);
  ck("supplier source correction",s.source_corrections,0);ck("supplier audit correction",s.audit_corrections,0);
  ck("supplier two reports exact",s.two_complete_reports_identical,true);
  ck("supplier native",s.activity.native,0);ck("supplier actual24 excluded",s.outside_scope.includes("Actual24"),true);
  ck("actual native",a.activity.native,0);
  ck("binding old mathematics not replayed",I.scope.old_math_replay,0);
  ck("binding native",I.scope.native,0);
 }catch(e){error={message:e.message,stack:e.stack};}
 return{
  schema:"p196-34f-supplier447-binding-report-v1",
  decision:error?"FAIL_BINDING":"PASS_SEPARATE_SOURCE_ONLY_QUALIFICATION",checks:checks.length,findings:6,
  check_records:checks,error,
  actual_source:"34f787e8055bf844deb68ace30dd5c84cd6b7b22",actual_audit:"e71c2f227b9db3dc53c72b4de3687eefcb96ea46",
  closed_actual_report:F.actualReport.pin,closed_actual_reproduction:F.actualReproduction.pin,
  supplier_source:F.supplierSource.pin,supplier_audit:F.supplierAudit.pin,
  supplier_peer:F.supplierPeer.pin,supplier_report:F.supplierReport.pin,supplier_complete_report_parts:F.supplierReportParts.pin,
  substantive_findings:[
   "The later447/18 independent supplier review binds exactly the unchanged33372/10cc source/audit used by the closed34f537/16 application review.",
   "Both full25/full20 public interfaces and all45 application operands retain their exact original sources. This binding does not repeat their mathematical or actual transport checks.",
   "The actual537 report's historical pending label remains immutable. This separate qualification records the later completed supplier peer.",
   "The supplier's own review excludes actual24; the actual application is covered only by its distinct537/16 receipt.",
   "The complete supplier report was reconstructed and verified from all five genuine parts. Its computed whole blob pin is not claimed to have been separately created.",
   "The combined qualification remains source-only. No Lean/native success, accepted object, source change, activation or older-suite execution is asserted."
  ],
  activity:{new_binding_only:true,source_edits:0,audit_edits:0,old_mathematical_checkers:0,native:0,host:0}
 };
}
