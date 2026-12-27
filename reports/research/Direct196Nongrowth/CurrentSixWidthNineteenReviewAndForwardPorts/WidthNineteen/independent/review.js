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

function parseExists(expr){
 expr=X.strip(expr);if(!expr.startsWith("∃"))return null;
 let p=1,stack=[],comma=-1;const match={")":"(","]":"[","}":"{"};
 for(;p<expr.length;p++){const c=expr[p];if(c===","&&!stack.length){comma=p;break;}if("([{".includes(c))stack.push(c);else if(")]}".includes(c)&&stack.pop()!==match[c])throw Error("Existential delimiter");}
 if(comma<0)throw Error("Existential comma");const pre=expr.slice(1,comma).trim(),groups=[];p=0;
 while(p<pre.length){while(/\s/.test(pre[p]||""))p++;if(p>=pre.length)break;if(pre[p]!=="(")throw Error("Expected typed existential "+pre);
 const start=++p;let d=1;while(p<pre.length&&d){if(pre[p]==="(")d++;if(pre[p]===")")d--;p++;}if(d)throw Error("Existential group");
 const inside=pre.slice(start,p-1),colon=inside.indexOf(":");if(colon<0)throw Error("Existential type");for(const name of inside.slice(0,colon).trim().split(/\s+/))groups.push({name,type:inside.slice(colon+1).trim()});}
 return {groups,body:expr.slice(comma+1).trim()};
}
function tupleBindings(expr,names){
 const result={},trace=[];expr=X.strip(expr);
 for(let j=0;j<names.length;j++){
   const name=names[j];
   if(j===names.length-1){result[name]=X.strip(expr);trace.push({name,kind:"remaining",type:result[name]});break;}
   const e=parseExists(expr);
   if(e){const old=e.groups[0];result[name]=old.type;trace.push({name,kind:"witness",original:old.name,type:old.type});
     let body=X.subst(e.body,{[old.name]:name}),rest=e.groups.slice(1).map(g=>({name:g.name,type:X.subst(g.type,{[old.name]:name})}));
     expr=rest.length?"∃ "+rest.map(g=>"("+g.name+" : "+g.type+")").join(" ")+", "+body:body;
   }else{const p=X.split(expr,"∧");result[name]=X.strip(p[0]);trace.push({name,kind:"proof",type:result[name]});expr=p[1];}
 }
 return {bindings:result,trace};
}
function appliedGuards(expr,wanted){
 const got=[];for(let n=0;n<wanted.length;n++){const [g,r]=X.split(expr,"→");got.push(X.strip(g));expr=r;}
 return {guards:got,result:X.strip(expr)};
}
function normalize(s){return s.replace(/\s+/g,"");}
function obtainPatterns(body){
 return [...body.matchAll(/obtain\s+⟨([^⟨⟩]*)⟩\s*:=\s*([\s\S]*?)(?=\n(?:  |    )(?:have |obtain |rcases |exact |· )|\n$|$)/g)].map(m=>({names:m[1].split(",").map(x=>x.trim()),rhs:m[2].trim()}));
}


return function reviewCurrentSixWidthNineteen(i){
 const checks=[],findings=[],pin=U.pin,eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),norm=normalize;
 function ck(id,ok,detail){if(!ok)throw Error(id+": "+JSON.stringify(detail));checks.push({id,pass:true,detail});}
 const expected={
 source:"20cfce068ac817a749c9ef2b29e7812a68f34f6c",audit:"95d90e0b0ab17aded4f94bbdfe3dc452cfea9039",
 parent_source:"5887d048c097e0ed0722e60e4943d8d8c9328be0",parent_audit:"0f004407bd921002fb9125a7d84243c8ad055927",parent_review:"12a24d641af32ab7ec6ee8411af27ef3e15b4344",
 backward_source:"e186b62c3c8053de81622169a8866f2c04f2aa98",backward_audit:"b22d469fee4f20b8ddda7056aab953d79b4bb3ca",backward_review:"3fb3525aa8d3c91972212126bcebcfd4d8041986",
 forward_source:"d7389247807ed2a4b95aba9c003f125482eac2be",forward_original_source:"b61f655884bc13885ca3f0f8c3562cfe4aa9eb51",forward_audit:"080b644eca12ce694772e24b8b10ce40ff045ffc",
 growing_source:"e101eef738e61daeaac92cfc4fcda997485d5c17",growing_audit:"8c97571fdcc53e438a0c724fb807df9c2808d016",
 growing_bridge_review:"658d3b754ef477c92527d540b716685d6fa4c2cb",growing_certificate_review:"425c69a8b0f4f343aeacc4d89082b701c4c55439",
 thirdonly_source:"028258894e0d49bf831e2ce817dc939b350f2cc7",thirdonly_review:"3a65d68ac3f8d68e0acf40ef6cb99f9a622bc9f7",
 foundation:"8a865176625283648a8a20dd2411ed77670eb0a2",prefix_obstruction:"bddb63494cb05566e4013ecc37bb0ad00c35c7d6"};
 for(const[k,h]of Object.entries(expected))ck("input."+k,typeof i[k]==="string"&&pin(i[k]).git_blob===h,pin(i[k]));
 const source=i.source,audit=i.audit,decls=U.declarations(source),name="actual196_current_six_width_nineteen",direct=name+"_direct";
 const sig=X.signature(source,name),dir=X.signature(source,direct),old=X.signature(i.parent_source,"actual196_current_six_width_eighteen"),oldDirect=X.signature(i.parent_source,"actual196_current_six_width_eighteen_direct");
 const back=X.signature(i.backward_source,"actual196_older_third_width_fourteen_center"),forward=X.signature(i.forward_source,"actual196_older_third_width_fourteen_forward"),grow=X.signature(i.growing_source,"actual196_older_third_growing_center_obstruction");
 const third=X.signature(i.thirdonly_source,"actual196_current_six_third_only"),thirdDir=X.signature(i.thirdonly_source,"actual196_current_six_third_only_direct");
 const parentPeer=JSON.parse(i.parent_review),backPeer=JSON.parse(i.backward_review),growBridge=JSON.parse(i.growing_bridge_review),growCert=JSON.parse(i.growing_certificate_review),thirdPeer=JSON.parse(i.thirdonly_review),reused={};
 for(const[key,r,s,a,p,f]of [["width18",parentPeer,"parent_source","parent_audit",496,20],["backward_center",backPeer,"backward_source","backward_audit",188,21]]){
   ck("authority."+key+".verdict",r.status==="PASS_INDEPENDENT_SOURCE_API_MATHEMATICS_NATIVE_PENDING"&&r.passed===p&&r.findings_count===f,{status:r.status,passed:r.passed,findings:r.findings_count});
   ck("authority."+key+".source",eq(r.source,pin(i[s]))&&eq(r.audit,pin(i[a])),{source:r.source,audit:r.audit});
   reused[key]={report:pin(i[key==="width18"?"parent_review":"backward_review"]),passed:p,findings:f,reexecuted:false};
 }
 ck("authority.thirdOnly",thirdPeer.passed===168&&thirdPeer.findings_count===26&&eq(thirdPeer.sources.actual,pin(i.thirdonly_source)),{report:pin(i.thirdonly_review),actual:thirdPeer.sources.actual});
 reused.third_only={report:pin(i.thirdonly_review),passed:168,findings:26,reexecuted:false};
 ck("authority.growingBridge",growBridge.checks_passed===96&&growBridge.findings_count===13&&eq(growBridge.source_pins.actual_source,pin(i.growing_source))&&eq(growBridge.source_pins.actual_audit,pin(i.growing_audit)),growBridge.source_pins.actual_source);
 ck("authority.growingCertificate",growCert.passed===656&&growCert.findings_count===18&&eq(growCert.source_pins.actual_source,pin(i.growing_source))&&eq(growCert.source_pins.actual_audit,pin(i.growing_audit)),growCert.source_pins.actual_source);
 reused.growing_bridge={report:pin(i.growing_bridge_review),passed:96,findings:13,reexecuted:false};
 reused.growing_certificate={report:pin(i.growing_certificate_review),passed:656,findings:18,reexecuted:false};
 ck("dependency.forwardScopeOnly",i.forward_source.replace("LychrelCertificates.orbit_add","Lychrel196.orbit_add")===i.forward_original_source&&forward.header===X.signature(i.forward_original_source,"actual196_older_third_width_fourteen_forward").header,{current:pin(i.forward_source),original:pin(i.forward_original_source),type_unchanged:true});
 const forwardPeer=typeof i.forward_review==="string"?JSON.parse(i.forward_review):null;
 if(forwardPeer){
   ck("authority.forwardExactSource",JSON.stringify(forwardPeer).includes(expected.forward_source)&&JSON.stringify(forwardPeer).includes(expected.forward_audit)&&JSON.stringify(forwardPeer).includes('"PASS'),{report:pin(i.forward_review),status:forwardPeer.status});
   reused.forward={report:pin(i.forward_review),status:forwardPeer.status,passed:forwardPeer.passed,findings:forwardPeer.findings_count,reexecuted:false};
 }else{
   ck("authority.forwardPendingExplicit",i.forward_review_status==="PENDING_SEPARATE_SUPPORT_SOURCE_REVIEW",i.forward_review_status);
   reused.forward={status:i.forward_review_status,source:pin(i.forward_source),audit:pin(i.forward_audit),approval_claim:false,reexecuted:false};
 }
 ck("source.onlyEndpoints",eq(Object.keys(decls),[name,direct]),Object.keys(decls));
 ck("source.exactImports",eq(source.match(/^import .*$/gm),["import P196.Direct196Nongrowth.ActualElevenCurrentSixWidthEighteen","import P196.Direct196Nongrowth.ActualElevenOlderThirdWidthFourteenCenter","import P196.Direct196Nongrowth.ActualElevenOlderThirdWidthFourteenForward","import P196.Direct196Nongrowth.ActualElevenOlderThirdGrowingCenterObstruction"]),source.match(/^import .*$/gm));
 ck("source.options",source.includes("set_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000"),"Existing strict source options");
 ck("source.noNewAxiomOrAdmission",!/^axiom\b|^\s*(sorry|admit|native_decide)\b/m.test(source),"No source admission or native decision tactic");
 ck("source.lexicalScopes",source.includes("open DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196 OverflowCarryNormalization CarryHistory")&&audit.includes("open DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196 OverflowCarryNormalization CarryHistory"),"Explicit lexical scope");
 const args=U.args(sig.header,name),dargs=U.args(dir.header,direct);
 ck("full24.arguments",args.length===24&&eq(args,["t","c","b","f","a","e","d","C","B","U","V","W","L","r","hc","hb","hf","ha","he","hd","hL","hr0","hr1","hcurrent"]),args);
 ck("full6.arguments",dargs.length===6&&eq(dargs,["t","d","L","hd","hL","hCurrent"]),dargs);
 ck("full24.sameDomain",sig.binders===old.binders,pin(sig.binders));
 for(const[k,v]of [["backward",back],["forward",forward],["growing",grow],["third",third]])ck("supplier.sameDomain."+k,norm(v.binders)===norm(sig.binders),{pin:pin(v.binders),whitespace_normalized:true});
 ck("full24.wholeParent",X.strip(X.split(sig.result,"∧")[0])===X.strip(old.result),{retained_result:pin(old.result),projection:".1"});
 ck("full24.onlyNewGuard",norm(X.split(sig.result,"∧")[1])===norm("(r = 6 → columnSum d L 5 = 14 → 19 ≤ L)"),X.split(sig.result,"∧")[1]);
 ck("full6.sameDomain",norm(dir.binders)===norm(oldDirect.binders)&&norm(dir.binders)===norm(thirdDir.binders),dir.binders);
 ck("full6.sameWitness",norm(X.project(dir.result,[2]))===norm(X.project(oldDirect.result,[2]))&&norm(X.project(dir.result,[2]))===norm(X.project(thirdDir.result,[2])),X.project(dir.result,[2]));
 ck("full6.bound",X.project(dir.result,[1])==="19 ≤ L",X.project(dir.result,[1]));

 const exampleStarts=[...audit.matchAll(/^example\b/gm)].map(m=>m.index),oldStarts=[...i.parent_audit.matchAll(/^example\b/gm)].map(m=>m.index);
 ck("audit.twoExamples",exampleStarts.length===2&&oldStarts.length===2,{current:exampleStarts.length,parent:oldStarts.length});
 const ax=exampleStarts.map(p=>X.signature(audit.slice(p),"",true)),pax=oldStarts.map(p=>X.signature(i.parent_audit.slice(p),"",true));
 ck("audit.full24Domain",ax[0].binders===sig.binders&&ax[0].binders===pax[0].binders,pin(ax[0].binders));
 ck("audit.expandedParentExact",X.strip(X.split(ax[0].result,"∧")[0])===X.strip(pax[0].result),pin(pax[0].result));
 ck("audit.onlyNewGuard",norm(X.split(ax[0].result,"∧")[1])===norm(X.split(sig.result,"∧")[1]),X.split(ax[0].result,"∧")[1]);
 ck("audit.directLiteralType",norm(ax[1].type)===norm(dir.type),{literal:ax[1].header,source:dir.header});
 ck("audit.directSameWitness",norm(X.project(ax[1].result,[2]))===norm(X.project(pax[1].result,[2])),X.project(ax[1].result,[2]));
 const mod="P196.Direct196Nongrowth.ActualElevenCurrentSixWidthNineteen";
 for(const[n,ss]of [[name,args],[direct,dargs]]){
   ck("audit.checkPrint."+n,audit.includes("#check @"+mod+"."+n)&&audit.includes("#print "+mod+"."+n)&&audit.includes("#print axioms "+mod+"."+n),n);
   ck("audit.exactApplication."+n,audit.includes(":=\n  "+mod+"."+n+" "+ss.join(" ")),ss);
   ck("source.axiomRequest."+n,source.includes("#print axioms "+n),n);
 }
 const b=decls[name].body,common=args.join(" ");
 for(const[ns,n]of [["ActualElevenCurrentSixWidthEighteen","actual196_current_six_width_eighteen"],["ActualElevenCurrentSixThirdOnly","actual196_current_six_third_only"],["ActualElevenOlderThirdWidthFourteenCenter","actual196_older_third_width_fourteen_center"],["ActualElevenOlderThirdGrowingCenterObstruction","actual196_older_third_growing_center_obstruction"],["ActualElevenOlderThirdWidthFourteenForward","actual196_older_third_width_fourteen_forward"]])
 ck("call."+n,norm(b).includes(norm(ns+"."+n+" "+common)),{module:ns,arguments:args});
 ck("proof.retainsValue",b.includes("refine ⟨hCurrent, ?_⟩")&&b.includes("have hAtLeast18 : 18 ≤ L := hCurrent.2 hr6 hD5"),"Whole original value plus conditional bound");
 ck("proof.adjacentWidth",b.includes("by_cases hAtLeast19 : 19 ≤ L")&&b.includes("· exact hAtLeast19")&&b.includes("have hL18 : L = 18 := by omega")&&b.includes("apply False.elim"),"Over Nat,18≤L and not19≤L imply L=18");
 ck("proof.thirdGuard",norm(appliedGuards(third.result,[1,2]).guards.join("→"))===norm("r = 6 → columnSum d L 5 = 14")&&norm(X.project(appliedGuards(third.result,[1,2]).result,[1]))===norm("wordPrefix (columnSum c C) 5 = [4,14,2,16,8]")&&b.includes("hr6 hD5).1"),"Existing guards supply SAME caller's third prefix");
 const pats=obtainPatterns(b);ck("tuple.patternCount",pats.length===8,pats.map(p=>({names:p.names,rhs:p.rhs})));
 const guards=["r = 6","columnSum d L 5 = 14","wordPrefix (columnSum c C) 5 = [4,14,2,16,8]"],tuples={};
 for(const[k,s,pn,local]of [["backward",back,0,"hBackwardLocal"],["growing",grow,1,"hGrowingLocal"],["forward",forward,5,"hForwardLocal"]]){
   const ga=appliedGuards(X.project(s.result,[2]),guards);
   ck("supplier.guard."+k,eq(ga.guards.map(norm),guards.map(norm)),ga.guards);
   const tt=tupleBindings(ga.result,pats[pn].names);tuples[k]=tt;
   ck("tuple."+k+".shape",tt.trace.length===24&&tt.trace[9].kind==="proof"&&tt.trace[9].name===({backward:"hM",growing:"hMG",forward:"hMF"})[k]&&tt.trace[23].name===local,tt.trace.map(z=>({name:z.name,kind:z.kind})));
 }
 const bt=tuples.backward.bindings,gt=tuples.growing.bindings,ft=tuples.forward.bindings;
 ck("tuple.hM.canonical",norm(X.project(bt.hM,[1]))===norm("Canonical (orbit 196 (t-8)) m N")&&b.includes("have hm : Canonical (orbit 196 (t-8)) m N := hM.1"),X.project(bt.hM,[1]));
 ck("tuple.hM.width13",X.project(bt.hM,[2,2,2,1])==="13 ≤ N"&&b.includes("have hN13 : 13 ≤ N := hM.2.2.2.1"),X.project(bt.hM,[2,2,2,1]));
 const choices=X.split(X.project(bt.hSRecord,[2,2]),"∨");
 ck("tuple.exhaustiveM1",norm(X.project(choices[0],[1]))===norm("columnSum m N 1 = 2")&&norm(X.project(choices[1],[1]))===norm("columnSum m N 1 = 11"),choices);
 ck("proof.exactChoiceProjections",b.includes("rcases hSRecord.2.2 with hG | hNG")&&b.includes("exact Or.inl hG.1")&&b.includes("exact Or.inr hNG.1")&&b.includes("rcases hChoices with hM2 | hM11"),"Both retained S clock branches");
 const api=X.signature(i.prefix_obstruction,"canonical_columns_agree"),apiArgs=U.args(api.header,"canonical_columns_agree");
 ck("api.canonicalAgreement",eq(apiArgs,["n","d","e","L","W","hd","he"])&&norm(api.result)===norm("L = W ∧ ∀ i, i < L → columnSum d L i = columnSum e W i"),api.header);
 for(const[post,mm,ww,rec,pn]of [["G","mG","NG",gt.hMG,2],["F","mF","NF",ft.hMF,6]]){
   ck("alignment.canonical."+post,norm(X.project(rec,[1]))===norm("Canonical (orbit 196 (t-8)) "+mm+" "+ww),X.project(rec,[1]));
   ck("alignment.sameTimeCall."+post,norm(pats[pn].rhs)===norm("DecimalPrefixObstruction.canonical_columns_agree (orbit 196 (t-8)) m "+mm+" N "+ww+" hm hM"+post+".1"),pats[pn]);
 }
 ck("alignment.G.column1",b.includes("(hMColumnsG 1 (by omega)).symm.trans hM2"),"M1=M_G1 and M1=2 imply M_G1=2;1<N follows from N≥13");
 ck("alignment.F.column1",b.includes("(hMColumnsF 1 (by omega)).symm.trans hM11"),"M1=M_F1 and M1=11 imply M_F1=11;1<N follows from N≥13");
 ck("alignment.F.column6",b.includes("have hM6 : columnSum m N 6 = columnSum mF NF 6 :=\n      hMColumnsF 6 (by omega)"),"Exact SAME canonical column equality at6;6<N follows from N≥13");
 const growApplied=appliedGuards(gt.hGrowingLocal,[1]);ck("growing.branchGuard",norm(growApplied.guards[0])===norm("columnSum mG NG 1 = 2"),growApplied.guards);
 tuples.growing_tail=tupleBindings(growApplied.result,pats[3].names);const gtt=tuples.growing_tail.bindings;
 ck("growing.q17Grouped",gtt._h17RecordG.startsWith("Canonical (orbit 196 (t-17)) q17G Q17G ∧")&&gtt._h17RecordG.includes("twentyTriples"),pin(gtt._h17RecordG));
 ck("growing.q18Same",norm(gtt._h18G)===norm("Canonical (orbit 196 (t-18)) q18G Q18G")&&norm(gtt._hQ1817G)===norm("Q18G = Q17G")&&norm(gtt._h18ZeroG)===norm("carry (columnSum q18G Q18G) Q18G = 0"),{canonical:gtt._h18G,width:gtt._hQ1817G,clock:gtt._h18ZeroG});
 ck("growing.finalContradiction",gtt.hNot18G==="L ≠ 18"&&b.includes(":= hGrowingLocal hM2G")&&b.includes("exact hNot18G hL18"),gtt.hNot18G);
 const ba=appliedGuards(bt.hBackwardLocal,[1]),fa=appliedGuards(ft.hForwardLocal,[1]);
 ck("nongrowing.backwardGuard",norm(ba.guards[0])===norm("columnSum m N 1 = 11"),ba.guards);
 ck("nongrowing.forwardGuard",norm(fa.guards[0])===norm("columnSum mF NF 1 = 11"),fa.guards);
 tuples.backward_tail=tupleBindings(ba.result,pats[4].names);tuples.forward_tail=tupleBindings(fa.result,pats[7].names);
 const btt=tuples.backward_tail.bindings,ftt=tuples.forward_tail.bindings;
 ck("nongrowing.backwardCenter",norm(btt.hCenterBackward)===norm("L = 18 → columnSum m N 6 ≠ 3 ∧ columnSum m N 6 ≠ 12"),btt.hCenterBackward);
 ck("nongrowing.forwardCenter",norm(ftt.hCenterForward)===norm("L = 18 → columnSum mF NF 6 = 3 ∨ columnSum mF NF 6 = 12"),ftt.hCenterForward);
 ck("nongrowing.excludedBoth",b.includes("hCenterBackward hL18")&&b.includes("rcases hCenterForward hL18 with h3 | h12")&&b.includes("exact hExcluded.1 (hM6.trans h3)")&&b.includes("exact hExcluded.2 (hM6.trans h12)"),"Both alternatives contradict the aligned SAME-M exclusions");

 const db=decls[direct].body,can=X.signature(i.foundation,"canonical_exists"),pos=X.signature(i.foundation,"orbit_positive");
 ck("api.canonicalExists",norm(can.type)===norm("(n : Nat) (hn : 0 < n) : ∃ d L, Canonical n d L"),can.header);
 ck("api.orbitPositive",norm(pos.type)===norm("(n : Nat) (hn : 0 < n) (k : Nat) : 0 < Lychrel196.orbit n k"),pos.header);
 for(const[v,w,n]of [["c","C",5],["b","B",4],["f","U",3],["a","V",2],["e","W",1]])ck("direct.canonical."+v,db.includes("obtain ⟨"+v+", "+w+", h"+v+"⟩ :=")&&db.includes("canonical_exists (orbit 196 (t-"+n+")) (orbit_positive 196 (by decide) _)"),{witness:v,width:w,time:"t-"+n});
 const digits=[1,7,15,11,6,14];
 for(let n=0;n<6;n++)ck("direct.digit."+n,db.includes("have h"+n+" := congrArg (fun w : Word => w["+n+"]!) hCurrent")&&db.includes("change columnSum d L "+n+" = "+digits[n]+" at h"+n),{index:n,value:digits[n]});
 ck("direct.firstFive",db.includes("rw [h0,h1,h2,h3,h4]")&&norm(db).includes(norm(name+" t c b f a e d C B U V W L 6 hc hb hf ha he hd hL (by decide) (by decide) hFive")),"Derived five-prefix and existing r bounds for r=6");
 ck("direct.boundProof",db.includes("have hBound : 19 ≤ L := hAll.2 rfl h5"),"Derived D5=14, no extra hypothesis");
 ck("direct.oldWitnessValue",norm(db).includes(norm("ActualElevenCurrentSixThirdOnly.actual196_current_six_third_only_direct t d L hd hL hCurrent"))&&db.includes("exact ⟨hBound, hOld.2⟩"),"Returned canonical c/C is the existing hOld.2 value");
 for(const[k,t]of Object.entries(tuples)){const witnesses=t.trace.filter(x=>x.kind==="witness").map(x=>x.name);ck("tuple.uniqueWitnesses."+k,new Set(witnesses).size===witnesses.length,{witnesses});}
 findings.push(
 {id:"scope",text:"Independent focused source/API/mathematics review of the new width19 composition only; no old certificate or scalar proof was re-executed."},
 {id:"parent",text:"The full24 domain and entire width18 source result remain byte-identical inside the new outer conjunction; the full expanded audit retains the complete previous expanded result."},
 {id:"guard",text:"The only new full24 conclusion is r=6 and D5=14 imply19≤L. No new public premise or unconditional branch exclusion is introduced."},
 {id:"interval",text:"The prior18 lower bound reduces the new obligation to L=18 over Nat. Larger widths return immediately."},
 {id:"choice",text:"The SAME retained S record supplies the exhaustive M1=2 versus M1=11 clock split, without a new graph or census."},
 {id:"projection",text:"The exact hM.2.2.2.1 projection is13≤N. It gives both1<N and6<N for canonical column transport."},
 {id:"canonical",text:"Both supplier M witnesses are canonical representations of orbit196(t−8). canonical_columns_agree aligns their actual columns; no arbitrary tail or carry equality is assumed."},
 {id:"growing",text:"The grouped q17 record and subsequent q18 fields match the42-name pattern. Its last field is L≠18, supplying the growing contradiction."},
 {id:"nongrowing",text:"The backward supplier excludes SAME M6 values3 and12; the forward supplier admits exactly those two values. Explicit M6 equality transports both alternatives in the correct direction."},
 {id:"guardsPreserved",text:"The M1 and L guards remain conclusion-side. Both inherited F5 alternatives and parent free carry fields are preserved by whole-parent retention."},
 {id:"directDomain",text:"The direct endpoint retains all six callers. Five canonical predecessors and current-prefix digits are internally derived from positive orbit values."},
 {id:"directWitness",text:"The direct result keeps the existing third-only endpoint's hOld.2 canonical c/C witness, relation L=C+3, and H-third prefix."},
 {id:"audit",text:"Both literal audit examples have complete24/6 types, exact applications, and check/print/axiom requests. No truncated header or added audit premise was found."},
 {id:"lexical",text:"Source and audit explicitly open DecimalZeroGap and OverflowCarryNormalization. The forward dependency selects the exact scope-only d738 successor without a current-source/type/audit edit."},
 {id:"authorities",text:forwardPeer?"Width18, backward, forward, growing-bridge, growing-certificate, and third-only independent authorities are pinned and reused separately.":"Width18, backward, growing-bridge, growing-certificate, and third-only independent authorities are reused. The exact corrected forward source/audit are bound; its separate independent supplier verdict remains pending and is not claimed."},
 {id:"qualification",text:"Both new public endpoints remain source-only until actual compile, same-object replay, and full-type/axiom audit evidence is admitted. Fixed15 remains unchanged."});
 return {
 schema:"p196-current-six-width19-independent-source-review-v1",status:"PASS_INDEPENDENT_SOURCE_API_MATHEMATICS_NATIVE_PENDING",
 reviewer:"verification_route",source:pin(source),audit:pin(audit),passed:checks.length,failed:0,findings_count:findings.length,
 scope:{full:2,public_arguments:[24,6],prior_certificates_reexecuted:false,new_graph:false,new_scalar_census:false},
 full_endpoint_table:[
  {module:mod,endpoint:name,arguments:args,complete_public_header:sig.header,complete_literal_audit:ax[0].header,audit_proof:mod+"."+name+" "+args.join(" ")},
  {module:mod,endpoint:direct,arguments:dargs,complete_public_header:dir.header,complete_literal_audit:ax[1].header,audit_proof:mod+"."+direct+" "+dargs.join(" ")}],
 reused_authorities:reused,accepted_api_headers:{canonical_columns_agree:api.header,canonical_exists:can.header,orbit_positive:pos.header},
 tuple_binding_records:tuples,checks,findings,reviewer_history:i.reviewer_history||[],
 qualification:{source_changed:false,audit_changed:false,host:0,native:0,original_provider:0,controller:0,refs:0,admission:0,fixed15_full18_unchanged:true,forward_dependency_review_pending:!forwardPeer,P196:"UNDECIDED"}
 };
}
