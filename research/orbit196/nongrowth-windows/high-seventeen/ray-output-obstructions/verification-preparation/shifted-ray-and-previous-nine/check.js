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


function checkPackage(I) {
 const records=[],findings=[];
 const check=(label,pass,detail=null)=>{records.push({label,pass:!!pass,detail});if(!pass)throw Error(label);};
 const canon=v=>Array.isArray(v)?v.map(canon):(v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,canon(v[k])])):v);
 const same=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
 const norm=s=>s.replace(/\s+/g," ").trim();
 const F=I.files, B=I.built, R=B.handoff, A=B.archive, E=B.endpoints;
 for(const [id,f] of Object.entries(F)) {
  check("whole input identity: "+id,same(U.pin(f.raw),f.pin),f.pin);
  check("whole input custody: "+id,f.custody==="WHOLE_CONTENT_READBACK_VERIFIED");
 }
 const pins = {
 shiftSource:"6d3467d7b1635cf561618a6da422fc5ce9c48b58",shiftAudit:"51225f10387f914bfed1d26903e8d8fbfd421fef",
 strongSource:"a75a1351381186626dc2e147648edfba9d6a1e42",strongAudit:"975573cf0026d6791600ee74fab2ba3ae9d2acd0",
 oneSource:"7ce0cc22c4c22a68ca9e462cde4c9334f17f86d7",oneAudit:"7346bb51c4ee2c52d5ae713967c5705009cd859e",
 foundationSource:"8a865176625283648a8a20dd2411ed77670eb0a2",zeroRaySource:"ad3d3555417ceeebee040853d685087109029643",
 oneRaySource:"1e52b86fcf4ed3fa3b2e5081fe8d3433174dd903",zeroRayAdmission:"66fafd7242b6e1eae74c5fab05f1c870c7fdbf0d",
 oneRayAdmission:"013d2e9b0ca67af8319e961f829375a7b59cd75c",copyAuthority:"13e2d761d4eebec5942198e0fe67983e635ff06e",
 runtimeDescriptor:"972c878632bfa1c254125b0b30098a9bd23f99af",template:"ae70958822f5a71fbdf9ca5a2e1f01fc33642b33",
 shiftPeerReproduction:"d79bc675eaf11364e716b92be6076d5138ba0027",strongPeerReproduction:"39547e8c01e5ecf446878ece86ef321b93ad7269",
 onePeer:"4d4f6fb7cc7c832c1a3ac6781e4d512e7e441cc8"};
 for(const [id,sha] of Object.entries(pins))check("fixed selected identity: "+id,F[id].pin.git_blob===sha);
 check("inactive status",R.status==="INACTIVE_SOURCE_ONLY_NO_NEW_EXECUTION_AUTHORITY");
 check("owner/preparer",R.proposed_owner===365&&R.preparer===387&&R.requested_by===370);
 check("module/public/argument/stage counts",R.modules.length===3&&R.scope.new_modules===3&&R.scope.public_endpoints===4&&R.scope.explicit_arguments===50&&R.scope.maximum_fresh_stages===9);
 check("full argument order",same(R.scope.full_arguments,[13,14,14,9]));
 check("all execution bindings null",Object.values(R.native_bindings).every(x=>x===null),Object.keys(R.native_bindings));
 check("no activation/session/ledger change",R.delivery.current_execution_selected===false&&R.delivery.new_session_created===false&&R.delivery.preparer_session==="LOST_NOT_REJOINED"&&R.accounting.new_execution_authority===false&&R.accounting.new_execution_identity===false);
 check("no preparation native or math replay",R.accounting.preparer_native===0&&R.accounting.accepted_dependency_native===0&&R.accounting.old_mathematical_suites_replayed===0&&R.accounting.author_builders_replayed===0);
 check("owner reconciliation retained",R.existing_queue.status==="UNBOUND_REQUIRES_EXISTING_OWNER365_REGISTRY_RECONCILIATION"&&R.existing_queue.collision_policy.includes("no retry or cost reset"));
 check("duplicate check has current reply or explicit Root relay",I.duplicate_check.status==="CHECKED_ROOT_RELAY_NO_EXISTING_EXACT_PACKET"&&I.duplicate_check.owner_reply!==null);
 check("exact duplicate-check binding",same(R.existing_queue.preparation_duplicate_check,I.duplicate_check));
 check("source checkpoint not borrowed",R.source_owner_commit===null||R.source_owner_commit===I.source_owner_commit);
 check("no global occurrence claim",R.whole_P196==="UNDECIDED"&&R.actual196_occurrence===false);
 const contextNames=["P196.Foundations.LychrelDigitSums","P196.Direct196Nongrowth.GrowingMatchedNineZeroRay","P196.Direct196Nongrowth.GrowingMatchedNineFiniteRay"];
 check("minimal accepted context",same(R.context.map(x=>x.module),contextNames));
 const acceptedObjects=["63f80c5d3211e3835241337b7622593246519fb3","f7e4da58c893ba31d7ceb5b86b77ecccbb73b329","c8b6795efb31e5be4b10d73fafafc27c185ab55f"];
 R.context.forEach((c,i)=>{
  check("accepted object exact "+c.module,c.accepted_object.git_blob===acceptedObjects[i]);
  check("accepted source exact "+c.module,same(c.source,F[c.source_reference_file].pin));
  check("copy bindings unbound "+c.module,c.current_carrier===null&&c.current_copy_receipt===null&&c.current_object_path===null);
  check("accepted copy-only policy "+c.module,/copy only/i.test(c.policy)&&/do not compile|no accepted-source compile/.test(c.policy));
 });
 const T=JSON.parse(F.template.raw),ZA=JSON.parse(F.zeroRayAdmission.raw),OA=JSON.parse(F.oneRayAdmission.raw);
 check("Foundation copy authority literal",same(R.context[0].admitted_parent,T.context[0].admitted_parent)&&same(R.context[0].copy_authority,F.copyAuthority.pin));
 check("runtime identity literal",same(R.runtime_identity,T.runtime_identity));
 check("zero ray exact admission/object",ZA.accepted_modules[contextNames[1]].source.computed_git_blob===F.zeroRaySource.pin.git_blob&&ZA.accepted_modules[contextNames[1]].object.computed_git_blob===acceptedObjects[1]);
 check("zero ray scope not whole177",R.context[1].scope_qualification.includes("remains failed at stage10"));
 check("one-back exact admission/object",OA.accepted_modules.includes(contextNames[2])&&OA.new_object_records[contextNames[2]].computed_git_blob===acceptedObjects[2]);
 check("one-back original native qualification preserved",same(R.context[2].original_acceptance_qualification,OA.qualification));
 const expectedImports=[
 ["P196.Foundations.LychrelDigitSums","P196.Direct196Nongrowth.GrowingMatchedNineZeroRay"],
 ["P196.Direct196Nongrowth.GrowingMatchedNineFiniteRay"],
 ["P196.Foundations.LychrelDigitSums"]];
 const publicNames=[
 ["growing_next_zero_nine_ray_impossible"],
 ["previous_nine_zero_low_one_back_excludes_nine","previous_nine_zero_low_one_back_impossible"],
 ["growing_matched_one_eleven_frame"]];
 let args=0,pubs=0,sourceQueries=0,auditQueries=0;
 const interfaceRows=[];
 R.modules.forEach((m,i)=>{
  const s=F[m.source_file].raw,a=F[m.audit_file].raw;
  check("module source literal "+m.module,s===m.source.raw&&same(U.pin(s),F[m.source_file].pin));
  check("module audit literal "+m.module,a===m.audit.raw&&same(U.pin(a),F[m.audit_file].pin));
  check("module imports exact "+m.module,same(m.imports,expectedImports[i])&&same([...s.matchAll(/^import (.+)$/gm)].map(x=>x[1]),expectedImports[i]));
  check("direct imports within accepted closure "+m.module,m.imports.every(x=>contextNames.includes(x)));
  check("public names exact "+m.module,same([...s.matchAll(/^theorem ([A-Za-z0-9_]+)/gm)].map(x=>x[1]),publicNames[i]));
  check("audit imports own module only "+m.module,same([...a.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[m.module]));
  check("no source edits "+m.module,m.preservation.source_edits===0&&m.preservation.audit_edits===0&&m.preservation.byte_identical_to_reviewed===true);
  check("paths relative and selected "+m.module,m.source_path==="work/"+m.module.replaceAll(".","/")+".lean"&&m.audit_path==="audits/"+m.module.split(".").pop()+"/ImportedAudit.lean"&&!m.source_path.includes(".."));
  check("no proof holes or native shortcut "+m.module,!/\bsorry\b|\badmit\b|\bnative_decide\b|^axiom /m.test(s+"\n"+a));
  for(const p of m.full_publics){
   const sig=H.signature(s,p.name),bs=H.binders(sig.header,p.name);
   const as=H.signature(a,p.audit_declaration,p.audit_declaration==="example"),ab=H.binders(as.header,p.audit_declaration);
   check("public full header "+p.name,sig.header===p.header&&sig.type===p.statement&&sig.result===p.result);
   check("all public arguments "+p.name,bs.length===p.argument_count&&same(bs,p.arguments));
   check("audit full argument types "+p.name,same(bs,ab));
   check("audit result "+p.name,norm(sig.result)===norm(as.result));
   check("audit complete application "+p.name,norm(p.literal_audit).endsWith("exact "+p.full_call));
   check("literal audit block "+p.name,a.includes(p.literal_audit.trimEnd()));
   check("audit public query "+p.name,a.includes("#print axioms "+p.fully_qualified_name));
   check("fully qualified call "+p.name,p.full_call===m.module+"."+p.name+" "+bs.map(x=>x.name).join(" "));
   interfaceRows.push({module:m.module,name:p.name,arity:bs.length,arguments:bs.map(x=>x.name),header:p.header,audit:p.literal_audit});
   args+=bs.length;pubs++;
  }
  const sq=(s.match(/^#print axioms /gm)||[]).length,aq=(a.match(/^#print axioms /gm)||[]).length;
  check("exact query counts "+m.module,sq===m.axiom_queries.source&&aq===m.axiom_queries.audit);
  sourceQueries+=sq;auditQueries+=aq;
  const stages=R.scope.proposed_stages.slice(3*i,3*i+3);
  check("exact three proposed stages "+m.module,same(stages.map(x=>x.kind),["FRESH_SOURCE_COMPILE","SAME_NEW_OBJECT_KERNEL_REPLAY","COMPLETE_IMPORTED_TYPE_AND_AXIOM_AUDIT"])&&stages.every(x=>x.module===m.module&&x.execution===null));
  check("same newly compiled object "+m.module,stages[1].input_object_from_stage===stages[0].ordinal&&stages[2].source_object_from_stage===stages[0].ordinal&&stages[0].result_object===null&&stages[1].object===null);
  check("audit stage all arguments "+m.module,same(stages[2].full_arguments,m.full_publics.map(p=>p.argument_count)));
 });
 check("all four interfaces / fifty arguments",pubs===4&&args===50);
 check("complete audit queries, exact source queries",sourceQueries===2&&auditQueries===4&&R.scope.source_side_axiom_queries===2&&R.scope.complete_imported_axiom_queries===4);
 check("no hidden proof stages",R.scope.proposed_stages.length===9&&R.scope.proposed_stages.every((x,i)=>x.ordinal===i+1));
 check("six fresh source/audit archive files",A.files.length===6&&new Set(A.files.map(x=>x.path)).size===6);
 for(const f of A.files){
  check("archive whole identity "+f.path,same(U.pin(f.raw),f.pin));
  const m=R.modules.find(m=>m.source_path===f.path||m.audit_path===f.path);
  check("archive selected file "+f.path,!!m&&f.raw===(f.path===m.source_path?m.source.raw:m.audit.raw));
 }
 check("three copy-only context source references",A.accepted_context_source_references.length===3&&A.accepted_context_source_references.every(x=>x.role==="COPY_ONLY_ACCEPTED_CONTEXT_NOT_A_FRESH_STAGE")&&A.binary_objects_embedded===false);
 for(const c of A.accepted_context_source_references)check("context reference identity "+c.module,same(U.pin(c.raw),c.pin));
 check("archive activity",A.native===0);
 check("endpoint metadata complete",E.module_count===3&&E.public_count===4&&E.full_argument_total===50&&same(E.full_arities,[13,14,14,9]));
 E.modules.forEach((m,i)=>check("endpoint metadata literal "+m.module,same(m.full_publics,R.modules[i].full_publics)&&same(m.axiom_queries,R.modules[i].axiom_queries)));
 const sr=JSON.parse(F.shiftPeerReproduction.raw),sp=JSON.parse(F.strongPeerReproduction.raw),fp=JSON.parse(F.strongFirstPeer.raw),op=JSON.parse(F.onePeer.raw);
 check("shift closed peer selected13 only",sr.checks===430&&sr.findings===20&&same(R.independent[0].selected_arities,[13])&&same(R.independent[0].original_review_arities,[13,30]));
 check("strong closed peer plus original175",sp.checks===258&&sp.findings===16&&fp.checks===175&&fp.findings===14&&same(R.independent[1].selected_arities,[14,14]));
 check("one eleven closed peer",op.checks===207&&op.findings===14&&same(R.independent[2].selected_arities,[9]));
 R.independent.forEach(x=>check("peer not replayed "+x.module,x.peer_replayed_here===false&&x.source_edits_here===0&&x.audit_edits_here===0));
 R.author.forEach(x=>check("author not replayed "+x.module,x.author_replayed_here===false));
 check("preserved reduction and failure histories",R.preserved_source_history.length===3&&R.preserved_source_history[0].scope_reduction.git_blob===F.shiftReduction.pin.git_blob&&R.preserved_source_history[1].peer_history.git_blob===F.strongPeerHistory.pin.git_blob);
 check("template is format-only",R.previous_copy_only_route.handoff.git_blob===F.template.pin.git_blob&&R.previous_copy_only_route.scope.includes("not copied or retargeted"));
 check("context authorities literal",R.authority_files.foundation_copy.raw===F.copyAuthority.raw&&R.authority_files.runtime_descriptor.raw===F.runtimeDescriptor.raw);
 findings.push(
  "One inactive proposal contains exactly three fresh modules, four full public declarations and50 explicit arguments.",
  "All six selected source/audit texts are byte-identical to the closed author/peer targets.",
  "All public types and every fully applied audit argument are present; all four public axiom queries occur in imported audits.",
  "The stronger28 source has zero source-side axiom queries, explicitly recorded; its imported audit covers both14 publics.",
  "The import closure contains exactly the accepted Foundation, zero-ray14 and one-back-ray14.",
  "Accepted context objects are identities and copy authorities only; no object bytes were fetched or replayed here.",
  "The full177 failure and the narrower accepted zero-ray prefix are preserved separately.",
  "The one-back ray's historical source/object/carrier qualifications remain unchanged.",
  "All nine stages are proposed; every actual task, claim, run, path, object, cost and activation binding remains null.",
  "Existing owner365 registry reconciliation and every old failure/debit remain required and unchanged.",
  "The lost387 session remains lost; Root370 relays the completed inactive package.",
  "Consumer30, Support240, giant actual24 adapters and subsumed45 are excluded.",
  "Only packaging, file identity, dependency selection and full caller completeness were checked; no old mathematics was rerun.",
  "No native, host, provider-original, controller, ref, credential or activation action occurred."
 );
 return {schema:"p196-minimal-ray-callers-inactive-packaging-review-v1",decision:"PASS_INACTIVE_HANDOFF_PACKAGING_ONLY",checks:records.length,findings:findings.length,records,findings_text:findings,interfaces:interfaceRows,scope:{modules:3,publics:4,args:50,proposed_stages:9,native:0,mathematical_review:false,old_suite_replays:0},inputs:Object.fromEntries(Object.entries(F).map(([k,v])=>[k,v.pin])),built_pins:{archive:U.pin(JSON.stringify(A,null,2)+"\n"),endpoints:U.pin(JSON.stringify(E,null,2)+"\n"),handoff:U.pin(JSON.stringify(R,null,2)+"\n")}};
}
