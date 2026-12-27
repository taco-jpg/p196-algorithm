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


return function buildClosure(input){
 const checks=[];function check(id,ok,details){checks.push({id,pass:!!ok,...(details===undefined?{}:{details})});if(!ok)throw Error("Closure inventory: "+id);}
 function bind(id,raw,expected){const p=U.pin(raw);check(id,["bytes","sha256","git_blob"].every(k=>p[k]===expected[k]),{actual:p,expected});return p;}
 const root=JSON.parse(input.root_packet.raw);
 bind("genuine fixed root packet",input.root_packet.raw,{bytes:498662,sha256:"546cf0d4ac1121c65448fdd29422a327bd416ba4a7e3a2310517a3bf8ff66dc5",git_blob:"9b1a758b1e8a12ccee3340cb31d6d587bb8ab03e"});
 const rootFiles=Object.fromEntries(root.files.map(x=>[x.path,x]));
 check("root exact14 source-packet members",root.files.length===14);
 for(const f of root.files)bind("root member "+f.path,f.content,f);
 check("fixed full24/6 target",root.module===input.root_target&&root.full_endpoint_count===2&&JSON.stringify(root.public_argument_counts)==="[24,6]");
 const old=JSON.parse(input.old31.availability_report_raw);
 bind("genuine old31 availability report",input.old31.availability_report_raw,{bytes:104079,sha256:"adaa37d79ffc665a40403830a8fa83b8af8260f9fccebe0e6329b7af9b0dbcb4",git_blob:"7a0319e02e5ab9a2445b46755fe39540dcb6cbc6"});
 check("old31 existing DATA review retained",old.status==="PASS_DATA_ONLY_REUSE_ROUTE"&&old.check_count===292);
 check("old31 exact carrier",old.carrier.commit==="98c6166493cf90d3bf9b4cc801612fe01043f5fd");
 const tree=JSON.parse(input.old31.original_actual_tree_response),byPath=Object.fromEntries(tree.tree.filter(x=>x.type==="blob").map(x=>[x.path,x]));
 check("original actual-files tree whole",tree.truncated===false&&tree.sha==="5098aa2bfa8b08aff54afffc5fd512c9f69949c3");
 const manifest=JSON.parse(input.old31.original_manifest.text),result=JSON.parse(input.old31.original_result.text),runtime=JSON.parse(input.old31.original_runtime.text);
 for(const [name,record]of [["manifest",input.old31.original_manifest],["result",input.old31.original_result],["runtime",input.old31.original_runtime]])check("genuine original "+name,U.pin(record.text).git_blob===record.git_blob,{pin:U.pin(record.text)});
 check("old source records exactly31",input.old31.sources.length===31&&old.closure.table.length===31);
 const sourceMap=Object.fromEntries(input.old31.sources.map(s=>[s.path.replace(/\.lean$/,"").replaceAll("/","."),s]));
 const oldMap={},oldCopies=[];
 for(const row of old.closure.table){
  const s=sourceMap[row.module];check("old source exists "+row.module,!!s);
  bind("old source exact "+row.module,s.text,row.source);
  const imports=[...s.text.matchAll(/^import ([\w.]+)$/gm)].map(m=>m[1]);
  check("old literal imports "+row.module,JSON.stringify(imports)===JSON.stringify(row.imports));
  oldMap[row.module]=row;
  for(const kind of ["source","object","trace"]){const f=row[kind];if(!f)continue;
   const relative=f.path.slice((old.carrier.prefix+"/actual-files/").length),treeItem=byPath[relative];
   check("old original tree member "+row.module+"/"+kind,!!treeItem&&treeItem.sha===f.git_blob&&treeItem.size===f.bytes&&treeItem.mode==="100644");
   const prior=manifest.files[f.path.slice((old.carrier.prefix+"/").length)];
   check("old publication member "+row.module+"/"+kind,!!prior&&prior.bytes===f.bytes&&prior.sha256===f.sha256);
   oldCopies.push({module:row.module,kind,...f,staging_path:relative,original_path:f.path});
  }
 }
 const acceptance=JSON.parse(input.old31.accepted_root_record_raw),binding=JSON.parse(input.old31.accepted_full24_binding_raw),older=oldMap["P196.Direct196Nongrowth.ActualElevenOlderIncomingForks"];
 check("accepted original OlderForks target pin",acceptance.carrier===old.carrier.commit&&acceptance.source_sha256===older.source.sha256&&acceptance.object_sha256===older.object.sha256);
 check("accepted OlderForks full24 exact binding",binding.argument_count===24&&binding.accepted_audit_argument_count===24&&binding.source.git_blob===older.source.git_blob);
 check("old31 copy counts67 including five genuine traces",oldCopies.length===67&&oldCopies.filter(x=>x.kind==="trace").length===5);
 check("old31 copy bytes exact",oldCopies.reduce((n,r)=>n+r.bytes,0)===40900228);
 const reviewMap={};
 function reviewPairs(v,path,out){if(!v||typeof v!=="object")return;
  const s=v.current_source||v.source,a=v.audit;if(s?.git_blob&&a?.git_blob)out.push({source:s.git_blob,audit:a.git_blob,path});
  if(v.pins?.source?.git_blob&&v.pins?.audit?.git_blob)out.push({source:v.pins.source.git_blob,audit:v.pins.audit.git_blob,path:path+".pins"});
  for(const[k,x]of Object.entries(v))if(["full_endpoint_table","full_endpoint","generic","actual"].includes(k)){
   if(Array.isArray(x))x.forEach((y,n)=>reviewPairs(y,path+"."+k+"["+n+"]",out));else reviewPairs(x,path+"."+k,out);
  }
 }
 for(const[sha,raw]of Object.entries(input.review_reports)){
  const pin=U.pin(raw),r=JSON.parse(raw),pairs=[];check("existing genuine source review "+sha,pin.git_blob===sha);
  reviewPairs(r,"$",pairs);const status=r.status||r.verdict;
  check("existing source review PASS "+sha,typeof status==="string"&&status.startsWith("PASS")&&(r.failed===undefined||r.failed===0));
  reviewMap[sha]={...pin,status,checks:r.independent_checks||r.passed||(typeof r.checks==="number"?r.checks:null),findings:r.findings_count||(Array.isArray(r.findings)?r.findings.length:null),bound_source_audit_pairs:pairs,scope:"REUSED_EXISTING_SOURCE_REVIEW_NOT_REEXECUTED"};
 }
 const newMap={},newRecords=[];
 check("new exact15 module selections",input.new_modules.length===15);
 for(const row of input.new_modules){
  check("unique new module "+row.module,!newMap[row.module]&&!oldMap[row.module]);newMap[row.module]=row;
  bind("new current source "+row.module,row.source_raw,row.source);bind("new current audit "+row.module,row.audit_raw,row.audit);
  const literalImports=[...row.source_raw.matchAll(/^import ([\w.]+)$/gm)].map(m=>m[1]);
  check("new exact literal imports "+row.module,JSON.stringify(literalImports)===JSON.stringify(row.imports));
  check("new source namespace "+row.module,row.source_raw.includes("namespace "+row.module+"\n"));
  const pub=Object.values(U.declarations(row.source_raw)).filter(x=>x.kind==="theorem"&&!x.private);
  check("new complete public endpoint count "+row.module,pub.length===row.full_endpoint_count);
  const auditStarts=[...row.audit_raw.matchAll(/^example\b/gm)].map(x=>x.index);
  check("new complete audit example count "+row.module,auditStarts.length===pub.length);
  const endpoints=pub.map((d,j)=>{
   const args=U.args(d.header,d.name),e=row.endpoints[j],a=signature(row.audit_raw.slice(auditStarts[j],auditStarts[j+1]||row.audit_raw.length),"",true);
   check("new endpoint explicit arity "+row.module+"."+d.name,d.name===e.name&&JSON.stringify(args)===JSON.stringify(e.argument_names)&&args.length===row.public_argument_counts[j]);
   check("new audit explicit arity "+row.module+"."+d.name,U.args(a.header,"example").length===args.length);
   check("new full endpoint axiom request "+row.module+"."+d.name,row.audit_raw.includes("#print axioms "+row.module+"."+d.name));
   return{name:d.name,fully_qualified_name:row.module+"."+d.name,argument_count:args.length,argument_names:args};
  });
  check("new audit sole matching import "+row.module,JSON.stringify([...row.audit_raw.matchAll(/^import ([\w.]+)$/gm)].map(m=>m[1]))===JSON.stringify([row.module]));
  const reviews=row.reviews.map(sha=>{check("new source review held "+row.module+"/"+sha,!!reviewMap[sha]);return reviewMap[sha];});
  const currentReviews=reviews.filter(r=>r.bound_source_audit_pairs.some(p=>p.source===row.source.git_blob&&p.audit===row.audit.git_blob));
  check("new exact current source/audit review binding "+row.module,currentReviews.length>0);
  newRecords.push({module:row.module,short_name:row.module.split(".").at(-1),status:"UNCOMPILED_SOURCE_ONLY_NATIVE_PENDING",source:row.source,audit:row.audit,imports:literalImports,full_endpoint_count:pub.length,public_argument_counts:argsList(endpoints),endpoints,provenance:row.provenance,reviews:reviews.map(r=>({git_blob:r.git_blob,bytes:r.bytes,sha256:r.sha256,status:r.status,checks:r.checks,findings:r.findings,current_source_audit_bound:currentReviews.includes(r)})),historical_version_notes:row.history,staging_source_path:row.module.replaceAll(".","/")+".lean",planned_native_stages:["compile","official_same_object_replay","full_literal_type_and_axiom_audit"],planned_native_processes:3});
 }
 function argsList(es){return es.map(e=>e.argument_count);}
 const rootRow=newMap[input.root_target];
 check("target exact source/audit pins",rootRow.source.git_blob===root.source.git_blob&&rootRow.audit.git_blob===root.audit.git_blob);
 check("target exact original direct imports",JSON.stringify(rootRow.imports)===JSON.stringify(["P196.Direct196Nongrowth.ActualElevenOlderMiddleEight","P196.Direct196Nongrowth.ActualElevenFirstMinimumWidth","P196.Direct196Nongrowth.ActualElevenOlderThirdGrowingSixth"]));
 const wanted=[
 ["P196.Direct196Nongrowth.FirstOlderForkSixthColumn","758f45b5deac3e62c26d135f90f8a38494fea25f","c7dbbb159db6dc3981f9d14e0412328bde15bcc9"],
 ["P196.Direct196Nongrowth.ActualElevenFirstOlderSixthColumn","af01220ebd6191ddb5b6dddf10f3124e6119ef4b","f1c71845150b424649c14933491679c8bcf7b7ac"],
 ["P196.Direct196Nongrowth.ActualElevenFirstMinimumWidth","e4411b64e015609e949258a03596e66510b70e2c","35089818ae64bb75cb0eb4ad845d10c72bdf0faf"],
 ["P196.Direct196Nongrowth.ActualElevenOlderThirdGrowingSixth","5f5bc7468821cf7c5b89569ed8e6ca5285811832","88b2b1ee4af487533ae996bded0681ecbad966c5"],
 ["P196.Direct196Nongrowth.OlderBranchSixthEighteen","1cc7d4759a49c18c400ad5b9deb98e1bc72a5990","ec071cf8f53167a96ff441360b94c6be3bebfeb2"]
 ];
 for(const[n,s,a]of wanted)check("explicit current revision "+n,newMap[n].source.git_blob===s&&newMap[n].audit.git_blob===a);
 const visiting=new Set(),visited=new Set(),allOrder=[],external=new Set();
 function visit(n){if(n==="Std"){external.add(n);return;}if(visited.has(n))return;check("no cycle at "+n,!visiting.has(n));const r=newMap[n]||oldMap[n];check("every literal import resolved "+n,!!r);visiting.add(n);for(const dep of r.imports)visit(dep);visiting.delete(n);visited.add(n);allOrder.push(n);}
 visit(input.root_target);
 check("minimal reachable closure exact46",allOrder.length===46&&visited.size===46);
 check("every new module actually imported",Object.keys(newMap).every(n=>visited.has(n)));
 check("all accepted old31 required transitively",Object.keys(oldMap).every(n=>visited.has(n)));
 const order=allOrder.filter(n=>newMap[n]),oldOrder=allOrder.filter(n=>oldMap[n]);
 check("minimal pending source counts15/full18/native45",order.length===15&&newRecords.reduce((n,r)=>n+r.full_endpoint_count,0)===18&&order.length*3===45);
 const rank=Object.fromEntries(allOrder.map((n,i)=>[n,i]));
 for(const n of allOrder)for(const dep of (newMap[n]||oldMap[n]).imports)if(dep!=="Std")check("topological dependency "+n+" <- "+dep,rank[dep]<rank[n]);
 const sourceRecords=Object.fromEntries(newRecords.map(r=>[r.module,r]));
 const scheduled=order.map((n,i)=>({...sourceRecords[n],topological_index:i,depends_on_new:sourceRecords[n].imports.filter(x=>newMap[x]),depends_on_accepted:sourceRecords[n].imports.filter(x=>oldMap[x])}));
 check("old providers never scheduled",scheduled.every(r=>!oldMap[r.module]));
 const foundation=oldMap["P196.Foundations.LychrelDigitSums"];
 check("exact accepted Foundation provider",foundation.source.git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2"&&foundation.object.git_blob==="63f80c5d3211e3835241337b7622593246519fb3");
 check("old runtime receipt aligns with original closure",runtime.manifest_sha256===old.runtime.manifest_sha256&&runtime.export_receipt_sha256===old.runtime.export_receipt_sha256);
 check("new excluded rank2 packet absent from provenance",!scheduled.some(r=>r.provenance.packet==="8a789165320a334f30dea8221b1b34daefc03541"));
 check("new work excluded by exact reachable graph",scheduled.length===15&&input.excluded_new_work.length===2);
 const copied=oldOrder.map(n=>{const r=oldMap[n];return{module:n,imports:r.imports,source:r.source,object:r.object,trace:r.trace,original_carrier:old.carrier.commit,copy_only:true,native_processes:0};});
 const oldArtifactPins=oldCopies.map(r=>({module:r.module,kind:r.kind,staging_path:r.staging_path,original_path:r.original_path,bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob}));
 const closureManifest = {schema:"p196-current-six-minimal-native-dependency-closure-v1",status:"COMPLETE_REPRODUCIBLE_NONEXECUTABLE_DEPENDENCY_MANIFEST",target:{module:input.root_target,packet:{bytes:498662,sha256:"546cf0d4ac1121c65448fdd29422a327bd416ba4a7e3a2310517a3bf8ff66dc5",git_blob:"9b1a758b1e8a12ccee3340cb31d6d587bb8ab03e"},source:rootRow.source,audit:rootRow.audit,full_endpoint_count:2,public_argument_counts:[24,6],independent_review:"df5dc931469ed4650d6f1b788b42f32d92a626f4"},
 counts:{pending_new_modules:15,new_full_endpoints:18,max_new_native_processes:45,accepted_old_modules:31,old_native_processes:0,semantic_project_closure:46,old_selected_source_files:31,old_selected_object_files:31,old_selected_trace_files:5,old_selected_files:67,old_selected_bytes:40900228,external_standard_imports:[...external].sort()},
 new_topological_order:scheduled,accepted_copy_only_order:copied,accepted_selected_artifacts:oldArtifactPins,
 old_context:{reuse_packet:input.old31.packet,availability_report:U.pin(input.old31.availability_report_raw),carrier:old.carrier,root_acceptance_record:U.pin(input.old31.accepted_root_record_raw),full24_binding:U.pin(input.old31.accepted_full24_binding_raw),original_publication_manifest:U.pin(input.old31.original_manifest.text),original_result:U.pin(input.old31.original_result.text),original_actual_files_tree:tree.sha,actual_source_imports_recomputed:31,actual_binary_bodies_read:0,qualification:old.qualification},
 runtime_and_foundation:{runtime:old.runtime,exact_foundation_source:foundation.source,exact_foundation_object:foundation.object,exact_foundation_trace:foundation.trace,standard_library_imports:[...external].sort(),owner_requirements:["Use these exact accepted provider objects and the bound compatible runtime; no same-name substitution.","Verify actual restored source/object/trace bytes against the retained pins before use.","Copy only existing trace files; no absent trace or Foundation.ilean is asserted by this inventory."]},
 current_version_requirements:wanted.map(([module,source,audit])=>({module,source,audit})),
 current_review_overlay:{combined:"df5dc931469ed4650d6f1b788b42f32d92a626f4",third_growing:"df91270bbaf7086558df873501d096a77e84f47d",historical_packet_peer_pending_labels_preserved:true,source_or_packet_mutations:0},
 excluded_new_work:input.excluded_new_work,source_review_references:Object.values(reviewMap).map(({bound_source_audit_pairs,...r})=>r),
 admission_plan_qualification:{accepted_snapshot:input.accepted_snapshot,scope:"Maximum outstanding set relative to this fixed258/old31 snapshot. Existing guarded35 controller remains unchanged.",concurrent_native_ownership:"Root/native179 retains scheduling and original custody. Remove a scheduled module only after a distinct genuine original admission binds these exact current bytes; accepted suppliers are copied with native0.",controller_created:false,provider_originals_acquired:0,native_launched:0,source_suites_rerun:0,refs_changed:0},
 data_validation:{checks:checks.length,passed:checks.length,failed:0,full_source_and_audit_hashes_verified:true,source_math_reruns:0},scope:input.scope};
 return {manifest:closureManifest,validation_report:{schema:"p196-current-six-closure-data-validation-v1",status:"PASS_DATA_ONLY",checks:checks.length,passed:checks.length,failed:0,check_rows:checks,source_suites_rerun:0,native_processes:0,original_provider_acquisitions:0,refs_changed:0}};
}
