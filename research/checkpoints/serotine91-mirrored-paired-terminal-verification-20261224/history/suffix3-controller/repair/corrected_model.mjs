function utf8(s){
 const out=[];
 for(let i=0;i<s.length;i++){
  let c=s.charCodeAt(i);
  if(c>=0xd800&&c<=0xdbff){const d=s.charCodeAt(i+1);if(d>=0xdc00&&d<=0xdfff){c=0x10000+((c-0xd800)<<10)+d-0xdc00;i++;}else c=0xfffd;}
  else if(c>=0xdc00&&c<=0xdfff)c=0xfffd;
  if(c<0x80)out.push(c);else if(c<0x800)out.push(0xc0|(c>>6),0x80|(c&63));
  else if(c<0x10000)out.push(0xe0|(c>>12),0x80|((c>>6)&63),0x80|(c&63));
  else out.push(0xf0|(c>>18),0x80|((c>>12)&63),0x80|((c>>6)&63),0x80|(c&63));
 }
 return new Uint8Array(out);
}
function padded(bytes){
 const n=bytes.length,size=Math.ceil((n+9)/64)*64,out=new Uint8Array(size);
 out.set(bytes);out[n]=128;
 const hi=Math.floor(n/536870912),lo=(n*8)>>>0;
 for(let j=0;j<4;j++){out[size-8+j]=(hi>>>(24-8*j))&255;out[size-4+j]=(lo>>>(24-8*j))&255;}
 return out;
}
function hexWords(a){return a.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function sha256(bytes){
 const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
 const H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],b=padded(bytes),w=new Uint32Array(64);
 const ro=(x,n)=>(x>>>n)|(x<<(32-n));
 for(let off=0;off<b.length;off+=64){
  for(let i=0;i<16;i++)w[i]=(b[off+4*i]<<24)|(b[off+4*i+1]<<16)|(b[off+4*i+2]<<8)|b[off+4*i+3];
  for(let i=16;i<64;i++){const a=w[i-15],c=w[i-2];w[i]=(w[i-16]+(ro(a,7)^ro(a,18)^(a>>>3))+w[i-7]+(ro(c,17)^ro(c,19)^(c>>>10)))>>>0;}
  let[a,c,d,e,f,g,h,j]=H;
  for(let i=0;i<64;i++){
   const t1=(j+(ro(f,6)^ro(f,11)^ro(f,25))+((f&g)^(~f&h))+K[i]+w[i])>>>0;
   const t2=((ro(a,2)^ro(a,13)^ro(a,22))+((a&c)^(a&d)^(c&d)))>>>0;
   j=h;h=g;g=f;f=(e+t1)>>>0;e=d;d=c;c=a;a=(t1+t2)>>>0;
  }
  const v=[a,c,d,e,f,g,h,j];for(let i=0;i<8;i++)H[i]=(H[i]+v[i])>>>0;
 }
 return hexWords(H);
}
function sha1(bytes){
 const H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0],b=padded(bytes),w=new Uint32Array(80);
 const rot=(x,n)=>(x<<n)|(x>>>(32-n));
 for(let off=0;off<b.length;off+=64){
  for(let i=0;i<16;i++)w[i]=(b[off+4*i]<<24)|(b[off+4*i+1]<<16)|(b[off+4*i+2]<<8)|b[off+4*i+3];
  for(let i=16;i<80;i++)w[i]=rot(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);
  let[a,c,d,e,f]=H;
  for(let i=0;i<80;i++){let x,k;if(i<20){x=(c&d)|(~c&e);k=0x5a827999;}else if(i<40){x=c^d^e;k=0x6ed9eba1;}else if(i<60){x=(c&d)|(c&e)|(d&e);k=0x8f1bbcdc;}else{x=c^d^e;k=0xca62c1d6;}
   const t=(rot(a,5)+x+f+k+w[i])>>>0;f=e;e=d;d=rot(c,30);c=a;a=t;}
  const v=[a,c,d,e,f];for(let i=0;i<5;i++)H[i]=(H[i]+v[i])>>>0;
 }return hexWords(H);
}
function gitBlob(b){const h=utf8("blob "+b.length+"\0"),all=new Uint8Array(h.length+b.length);all.set(h);all.set(b,h.length);return sha1(all);}
function pinText(s){const b=utf8(s);return{bytes:b.length,sha256:sha256(b),git_blob:gitBlob(b)};}

function computeGitTrees(filePins){
 const root={files:new Map(),dirs:new Map()};
 for(const [path,pin] of Object.entries(filePins)){
   const parts=path.split("/");
   if(!path||parts.some(p=>!p||p==="."||p===".."||p.includes("\0"))||!/^[a-f0-9]{40}$/.test(pin.git_blob))throw Error("Invalid payload leaf "+path);
   let node=root;
   for(const part of parts.slice(0,-1)){if(node.files.has(part))throw Error("File/directory conflict");if(!node.dirs.has(part))node.dirs.set(part,{files:new Map(),dirs:new Map()});node=node.dirs.get(part);}
   const last=parts.at(-1);if(node.files.has(last)||node.dirs.has(last))throw Error("Duplicate or conflicting payload path");node.files.set(last,pin);
 }
 const trees={};
 function visit(node,path){
   const entries=[];
   for(const [name,pin] of node.files)entries.push({name,mode:"100644",type:"blob",sha:pin.git_blob,size:pin.bytes});
   for(const [name,child] of node.dirs)entries.push({name,mode:"40000",type:"tree",sha:visit(child,path?path+"/"+name:name).sha});
   entries.sort((a,b)=>{const aa=utf8(a.name+(a.type==="tree"?"/":"")),bb=utf8(b.name+(b.type==="tree"?"/":""));for(let i=0;i<Math.min(aa.length,bb.length);i++)if(aa[i]!==bb[i])return aa[i]-bb[i];return aa.length-bb.length;});
   const chunks=entries.map(e=>{const head=utf8(e.mode+" "+e.name+"\0"),out=new Uint8Array(head.length+20);out.set(head);for(let i=0;i<20;i++)out[head.length+i]=parseInt(e.sha.slice(2*i,2*i+2),16);return out;});
   const size=chunks.reduce((s,b)=>s+b.length,0),body=new Uint8Array(size);let off=0;for(const b of chunks){body.set(b,off);off+=b.length;}
   const header=utf8("tree "+body.length+"\0"),all=new Uint8Array(header.length+body.length);all.set(header);all.set(body,header.length);
   const record={sha:sha1(all),bytes:body.length,entries};trees[path]=record;return record;
 }
 return{root:visit(root,"").sha,trees};
}
function buildPhysicalFourData(H,I) {
 const P=H.pinText,J=x=>JSON.stringify(x,null,2)+"\n",f={},put=(p,s)=>{if(p in f)throw Error("Duplicate file "+p);f[p]=s;},clone=x=>JSON.parse(JSON.stringify(x));
 const inventory=JSON.parse(I.inventory_raw),baseControl=JSON.parse(I.baseline_control_raw),foundation=JSON.parse(I.foundation_origin_raw),F="P196.Foundations.LychrelDigitSums",Q="P196.Direct196Nongrowth.QNineCarryLocalControl",N="P196.Direct196Nongrowth.ElevenFiveFourMirroredInletCore";
 const branch="research/serotine91-mirrored-physical-four-verify-20261224",directory="research/checkpoints/serotine91-mirrored-physical-four-verification-20261224",workflowPath=".github/workflows/serotine91-mirrored-physical-four.yml",namespace="r91-mirrored-physical-four";
 const scope={new_module_count:4,new_endpoint_count:8,new_native_processes:12,old_module_count:3,old_native_processes:0,project_import_closure_count:7};
 const rows=[],origins={},authorityItems=[];
 for(const key of ["p_column","eight_one","e0","guarded"]){
  const packet=JSON.parse(I[key+"_packet_raw"]),review=JSON.parse(I[key+"_review_raw"]),meta=JSON.parse(packet.files["ENDPOINTS.json"].content),module=meta.module,short=module.split(".").pop();
  const source=packet.files[short+".lean.txt"].content,audit=packet.files["ImportedAudit.lean.txt"].content,packetPin=P(I[key+"_packet_raw"]),reviewPin=P(I[key+"_review_raw"]);
  const origin={kind:"EXACT_SOURCE_PACKET_WITH_FULL_INDEPENDENT_REVIEW",packet_blob:packetPin.git_blob,packet_bytes:packetPin.bytes,packet_sha256:packetPin.sha256,source_blob:P(source).git_blob,audit_blob:P(audit).git_blob,review_blob:reviewPin.git_blob,review_bytes:reviewPin.bytes,review_sha256:reviewPin.sha256,review_blobs:[reviewPin.git_blob],source_owner_commit:null};
  origins[module]=origin;
  const row={module,source_sha256:P(source).sha256,source_bytes:P(source).bytes,original_source_commit:null,source_origin:origin,imports:meta.imports,endpoints:meta.endpoints,type_examples:meta.type_examples,audit_path:"audits/"+short+".lean.txt",audit_header:meta.audit_header,audit_layout:meta.audit_layout,audit_query_order:"examples_then_queries",audit_bytes:P(audit).bytes,audit_sha256:P(audit).sha256};
  rows.push(row);
  const metadata={module,imports:row.imports,endpoints:row.endpoints,audit_header:row.audit_header,type_examples:row.type_examples,audit_layout:row.audit_layout,audit_query_order:row.audit_query_order,source:P(source),audit:P(audit),source_packet:packetPin};
  const prefix="targets/"+short+"/",metadataRaw=J(metadata),reviewFile=prefix+"independent_source_review.json";
  const findingKey=["findings","mathematical_findings"].find(k=>Array.isArray(review[k]));if(!findingKey)throw Error("Missing genuine findings");
  const checkField=review.checks[0].pass!==undefined?"pass":"passed";
  const rs={file:reviewFile,pin:reviewPin,status_pointer:["status"],expected_status:review.status,identity_fields:Object.fromEntries(["reviewer","source_author","module"].filter(k=>k in review).map(k=>[k,review[k]])),checks_pointer:["checks"],findings_pointer:[findingKey],declared_check_count:review.checks.length,declared_finding_count:review[findingKey].length,checks_format:{kind:"result_field",field:checkField,value:true},source_pin_pointers:[["source","sha256"]],audit_pin_pointers:[["audit","sha256"]]};
  authorityItems.push({module,canonical_row:row,packet_file:prefix+"SOURCE_PACKET.json",source_file:"sources/"+short+".lean.txt",audit_file:row.audit_path,metadata_file:prefix+"ENDPOINTS.json",packet:packetPin,source:P(source),audit:P(audit),metadata:P(metadataRaw),source_packet_body_pointers:[["files",short+".lean.txt","content"]],audit_packet_body_pointers:[["files","ImportedAudit.lean.txt","content"]],reviews:[rs]});
  put("sources/"+short+".lean.txt",source);put(row.audit_path,audit);put(prefix+"SOURCE_PACKET.json",I[key+"_packet_raw"]);put(prefix+"ENDPOINTS.json",metadataRaw);put(prefix+"ORIGINAL_ENDPOINTS.json",packet.files["ENDPOINTS.json"].content);put(reviewFile,I[key+"_review_raw"]);
 }
 const sourceSpec={schema:"p196-r91-physical-four-source-authorities-v1",status:"EXACT_CURRENT_SOURCES_AND_FULL_AUDITS_WITH_INDEPENDENT_REVIEWS",module_order:rows.map(x=>x.module),endpoint_counts:[2,2,2,2],modules:authorityItems};
 const sourceSpecRaw=J(sourceSpec);put("SOURCE_AUTHORITIES.json",sourceSpecRaw);
 for(const[path,x]of Object.entries(I.original_text))put(path,x.raw);
 put("accepted-evidence/qnine/ROOT_ACCEPTANCE_EXTRACT.json",I.qnine_approval_raw);
 put("accepted-evidence/qnine/ORIGINAL_INTAKE_LEDGER.json",I.qnine_ledger_raw);
 put("accepted-evidence/inlet/ROOT_ACCEPTANCE.json",I.inlet_approval_raw);
 put("accepted-evidence/FOUNDATION_ORIGIN.json",I.foundation_origin_raw);
 const qLedger=JSON.parse(I.qnine_ledger_raw),qRoot=JSON.parse(I.qnine_approval_raw).record,inletRoot=JSON.parse(I.inlet_approval_raw).entry;
 const qImport=qLedger.accepted_import,oldOrder=[F,Q,N];
 const dependencies={[F]:foundation.accepted_identity,[Q]:{status:"ACCEPTED_NATIVE_COMPILE_REPLAY_TYPE_AXIOM_AUDIT",source_sha256:qRoot.source_sha256,object_sha256:qRoot.object_sha256},[N]:{status:"ACCEPTED_NATIVE_COMPILE_REPLAY_TYPE_AXIOM_AUDIT",source_sha256:inletRoot.source_sha256,object_sha256:inletRoot.object_sha256}};
 const qMat={".lean":{...qImport.source,git_blob:"9d126be665f37931b9463328eb24956c09ce4a87"},".olean":{...qImport.object,git_blob:qLedger.original_object_git_blob}};
 const inletCarrier="52364b279ba8eef70240cef5fd325932b71b4fa3",inletPrefix=inletRoot.report+"/original/r91-mirrored-inlet-run/work/";
 const iMat=Object.fromEntries([[".lean","source"],[".olean","object"]].map(([suffix,key])=>[suffix,{commit:inletCarrier,path:inletPrefix+N.replaceAll(".","/")+suffix,encoding:"raw",...inletRoot.accepted_import[key]}]));
 const materials={[F]:{module:F,identity:dependencies[F],material:foundation.material},[Q]:{module:Q,identity:dependencies[Q],material:qMat},[N]:{module:N,identity:dependencies[N],material:iMat}};
 const evidence=Object.fromEntries(Object.entries(f).filter(([p])=>p.startsWith("accepted-evidence/")).map(([p,s])=>[p,P(s)]));
 const oq="accepted-evidence/qnine/",oi="accepted-evidence/inlet/r91-mirrored-inlet-",read=p=>JSON.parse(f[p]);
 function group(id,module,controlFile,rootFile,resultFile,sourceFile,auditFile,evidenceBase,runControlFile,rootApprovalFile,controlSchema,rootStatus,namespace,driver,run,candidate){
  const control=read(controlFile),root=read(rootFile),result=read(resultFile),folder=namespace+"/modules/00-"+module.split(".").pop();
  return {id,module,original_candidate:candidate,original_run:run,original_old_count:1,original_dependencies:control.dependencies,original_control_schema:controlSchema,original_root_status:rootStatus,original_native_processes:3,original_accepted_count:1,original_module_order:[module],original_endpoint_counts:[control.modules[0].endpoints.length],original_namespace:namespace,original_work:result.records[0].cwd,original_module_folder:folder,control_file:controlFile,run_control_file:runControlFile,root_result_file:rootFile,result_file:resultFile,module_control_file:evidenceBase+"control.json",reuse_file:evidenceBase+"dependency-reuse.json",source_file:sourceFile,audit_file:auditFile,root_approval_file:rootApprovalFile,source:P(f[sourceFile]),audit:P(f[auditFile]),object:{bytes:result.object_bytes,sha256:result.object_sha256,git_blob:materials[module].material[".olean"].git_blob},driver_filename:driver,driver_sha256:control.files[driver].sha256,stages:["compile","replay","audit"].map(stage=>({stage,receipt_file:evidenceBase+stage+".json",log_file:evidenceBase+stage+".log"})),runtime_receipt_file:id==="qnine"?oq+"runtime-receipt.json":oi+"runtime-receipt.json",original_source_sha256:result.source_sha256,original_audit_sha256:result.audit_sha256};
 }
 const qGroup=group("qnine",Q,oq+"prepared-control.json",oq+"result.json",oq+"modules/00-QNineCarryLocalControl/result.json",oq+"actual-files/P196/Direct196Nongrowth/QNineCarryLocalControl.lean",oq+"modules/00-QNineCarryLocalControl/ImportedAudit.lean",oq+"modules/00-QNineCarryLocalControl/evidence/",null,oq+"ROOT_ACCEPTANCE_EXTRACT.json","p196-r91-qnine-carry-local-control-control-v1","ONE_MODULE_THREE_ENDPOINTS_PASS","r91-qnine-carry-local-control-run","qnine_carry_local_control_gate.py",51862315523,"bb88cb90a9f7405fa2fa99cf65efe3a38d9ecf7a");
 qGroup.original_ledger_file=oq+"ORIGINAL_INTAKE_LEDGER.json";qGroup.publication_manifest_file=oq+"publication-manifest.json";qGroup.original_carrier=qRoot.carrier;qGroup.trace_status="NO_TRACE_IN_ORIGINAL_CONTROL_OR_APPROVED_IDENTITY";
 const iGroup=group("inlet",N,oi+"prepare/packet/control.json",oi+"run/result.json",oi+"run/modules/00-ElevenFiveFourMirroredInletCore/result.json",oi+"run/work/P196/Direct196Nongrowth/ElevenFiveFourMirroredInletCore.lean",oi+"run/modules/00-ElevenFiveFourMirroredInletCore/ImportedAudit.lean",oi+"run/modules/00-ElevenFiveFourMirroredInletCore/evidence/",oi+"run/control.json","accepted-evidence/inlet/ROOT_ACCEPTANCE.json","p196-r91-five-four-mirrored-inlet-core-control-v1","ONE_MODULE_TWO_ENDPOINTS_PASS","r91-mirrored-inlet-run","mirrored_inlet_core_gate.py",51895828876,"78ec6ae1df63807fca5860406eaccdb2e60c8632");
 iGroup.original_carrier=inletCarrier;iGroup.trace_status="EXPLICIT_ABSENT_IN_76fcc037";iGroup.complete_custody={bytes:2850539,sha256:"2e824691d9ddab77bbd0bec59cf35900e5080226e20b28d6b155992e6b9a4543",git_blob:"76fcc0377875fda937144b1a2abea12960de920b"};iGroup.foundation_copy_file=oi+"prepare/packet/provenance/FOUNDATION_COPY_RECEIPT.json";
 const oldSpec={schema:"p196-r91-physical-four-accepted-copy-binding-v1",status:"READY_WITH_3_EXACT_ROOT_ACCEPTED_ORIGINAL_IMPORTS",semantic_count:3,semantic_order:oldOrder,dependencies,materials,foundation_origin_file:"accepted-evidence/FOUNDATION_ORIGIN.json",groups:[qGroup,iGroup],evidence,validation_only_source_modules:[],old_native_processes:0,toolchain:baseControl.toolchain,checker_commit:baseControl.checker_commit,runtime:baseControl.runtime};
 const oldSpecRaw=J(oldSpec);put("ACCEPTED_CONTEXTS.json",oldSpecRaw);
 const spec={schema:"p196-r91-physical-four-input-v1",status:"READY_WITH_4_REVIEWED_SOURCES_AND_3_EXACT_ACCEPTED_IMPORTS",expected_branch:branch,modules:rows,dependencies,accepted_imports:{spec_file:"ACCEPTED_CONTEXTS.json",spec:P(oldSpecRaw)},source_authorities:{spec_file:"SOURCE_AUTHORITIES.json",spec:P(sourceSpecRaw)},source_origins:origins,toolchain:baseControl.toolchain,checker_commit:baseControl.checker_commit,runtime:baseControl.runtime,scope};
 put("input.json",J(spec));put("PHYSICAL_SOURCE_INVENTORY.json",I.inventory_raw);
 return {files:f,rows,sourceSpec,oldSpec,input:spec,scope,branch,directory,workflowPath,namespace,oldOrder,foundation,oldSources:{[F]:I.foundation_source_raw,[Q]:f[qGroup.source_file],[N]:f[iGroup.source_file]}};
}
function buildPhysicalFourCode(H,I,D,oldAdapter,oldDerivation){
  const files={},derivations={};
  function derive(sourceName,targetName,change){
    let s=I.baseline_files[sourceName];if(typeof s!=="string")s=s.raw;
    const original=s,steps=[];
    function replace(before,after,count=1,label="literal replacement"){
      const n=s.split(before).length-1;
      if(n!==count)throw Error(sourceName+": "+label+" expected "+count+" occurrences, got "+n);
      if(!before||before===after)throw Error("Empty/no-op recipe");
      s=s.split(before).join(after);steps.push({label,before,after,count});
    }
    function constant(name,value){
      const match=s.match(new RegExp("^"+name+" ?= ?[^\\n]+","m"));
      if(!match)throw Error("Missing constant "+name);
      replace(match[0],name+" = "+JSON.stringify(value),1,"fixed "+name);
    }
    change(replace,constant,()=>s);
    let inverse=s;
    for(const step of [...steps].reverse()){
      const n=inverse.split(step.after).length-1;
      if(n!==step.count)throw Error(targetName+": ambiguous inverse "+step.label+" "+n);
      inverse=inverse.split(step.after).join(step.before);
    }
    if(inverse!==original)throw Error(targetName+": inverse differs");
    files[targetName]=s;
    derivations[targetName]={baseline_file:sourceName,baseline:H.pinText(original),current:H.pinText(s),steps,whole_inverse_exact:true};
  }
  const modules=D.rows.map(r=>r.module),counts=[2,2,2,2];
  const bindings={accepted_imports:H.pinText(D.files["ACCEPTED_CONTEXTS.json"]),source_authorities:H.pinText(D.files["SOURCE_AUTHORITIES.json"])};
  const authorities=Object.fromEntries(D.rows.map(r=>[r.module,{packet_blob:r.source_origin.packet_blob,review_blob:r.source_origin.review_blob,review_blobs:r.source_origin.review_blobs}]));
  derive("source_authority_binding.py","source_authority_binding.py",(r,c,get)=>{
    r("fifteen frozen source packets","four frozen source packets");
    r("The fifteen current expanded audit layouts are fixed","The four current expanded audit layouts are fixed");
    r("p196-r91-fifteen-source-authorities-v1",D.sourceSpec.schema);
    r('len(rows) == len(spec["modules"]) == 15','len(rows) == len(spec["modules"]) == 4');
    r('spec["endpoint_counts"] == [1, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]','spec["endpoint_counts"] == [2, 2, 2, 2]');
    r("Exact fifteen/full19 source inventory required","Exact four/full8 source inventory required");
    r('len(endpoints) == len(set(endpoints)) == 19 and len(distinct_reviews) == 18','len(endpoints) == len(set(endpoints)) == 8 and len(distinct_reviews) == 4');
    r("Exact nineteen distinct full endpoints and eighteen review records required","Exact eight distinct full endpoints and four review records required");
    const gap=get().slice(get().indexOf('    gap = spec["historical_review_gap"]'),get().indexOf('    require(engine.NATIVE_PROCESSES == 0, "Source validation executed native")'));
    const anchor = '    require(engine.NATIVE_PROCESSES == 0, "Source validation executed native")';
    r(gap+anchor,anchor,1,"remove unrelated Native15 historical Q4 review-gap condition with exact adjacent anchor");
    r("p196-r91-fifteen-current-source-review-bindings-v1","p196-r91-four-current-source-review-bindings-v1");
    r("ALL_15_CURRENT_SOURCES_19_FULL_AUDITS_AND_18_REVIEW_RECORDS_VALIDATED_NO_NATIVE","ALL_4_CURRENT_SOURCES_8_FULL_AUDITS_AND_4_REVIEW_RECORDS_VALIDATED_NO_NATIVE");
    r('"module_count": 15, "full_endpoint_count": 19','"module_count": 4, "full_endpoint_count": 8');
    r('"independent_review_record_count": 18','"independent_review_record_count": 4');
  });
  derive("prepare_whole_parent_fifteen.py","prepare_physical_four.py",(r,c)=>{
    r("prepare fifteen reviewed modules","prepare four reviewed modules");
    c("DIRECTORY",D.directory);c("BRANCH",D.branch);c("MODULES",modules);c("COUNTS",counts);c("OLD_MODULES",D.oldOrder);
    r("p196-q5-whole-parent-fifteen-payload-v1","p196-physical-four-payload-v1");
    r("p196-r91-q5-whole-parent-fifteen-input-v1",D.input.schema);
    r("READY_WITH_15_REVIEWED_SOURCES_AND_43_EXACT_ACCEPTED_IMPORTS",D.input.status);
    r("Exact fifteen-source scope differs","Exact four-source scope differs");
    r("{'new_module_count':15,'new_endpoint_count':19,'new_native_processes':45,\n                'old_module_count':43,'old_native_processes':0,'project_import_closure_count':58}",
      "{'new_module_count':4,'new_endpoint_count':8,'new_native_processes':12,\n                'old_module_count':3,'old_native_processes':0,'project_import_closure_count':7}");
    r("Exact fifteen/full19/45/old43/closure58 scope required","Exact four/full8/12/old3/closure7 scope required");
    r("len(spec['dependencies'])==43","len(spec['dependencies'])==3");
    r("r91_fifteen_","r91_physical_four_",4);
    r("len(closure)==58","len(closure)==7");
    r("Exact reachable fifteen-new/forty-three-old closure differs","Exact reachable four-new/three-old closure differs");
    r("whole_parent_fifteen_gate.py","physical_four_gate.py");
    r("p196-r91-q5-whole-parent-fifteen-control-v1","p196-r91-physical-four-control-v1");
    r("EXACT_FIFTEEN_TARGETS_NINETEEN_ENDPOINTS_PREPARED_NO_NATIVE","EXACT_FOUR_TARGETS_EIGHT_ENDPOINTS_PREPARED_NO_NATIVE");
    r("copied_old_module_count=43,copied_old_file_count=91","copied_old_module_count=3,copied_old_file_count=7");
  });
  derive("whole_parent_fifteen_gate.py","physical_four_gate.py",(r,c)=>{
    r("Verify fifteen new whole-parent modules with nineteen full endpoints and forty-three exact accepted imports.",
      "Verify four new physical modules with eight full endpoints and three exact accepted imports.");
    c("MODULES",modules);c("COUNTS",counts);c("AUDIT_QUERY_ORDERS",D.rows.map(x=>x.audit_query_order));
    c("BRANCH",D.branch);c("OLD_MODULES",D.oldOrder);c("SOURCE_AUTHORITIES",authorities);c("BINDING_PINS",bindings);
    c("GROUPS",D.rows.map(r=>"physical_four_"+r.module.split(".").pop()+"_full2"));
    c("SCOPES",D.rows.map(r=>"One new independently reviewed "+r.module.split(".").pop()+" full2 target; accepted imports are copied and earlier new targets are reused only after their own three stages."));
    r("whole_parent_fifteen_gate.py","physical_four_gate.py");
    r("Exactly the fifteen frozen whole-parent modules required","Exactly the four frozen physical modules required");
    r('["batched"] * 15','["batched"] * 4');
    r("p196-r91-q5-whole-parent-fifteen-control-v1","p196-r91-physical-four-control-v1");
    r('len(control["dependencies"]) == 43','len(control["dependencies"]) == 3');
    r("Exactly forty-three accepted imports may be copied","Exactly three accepted imports may be copied");
    r("The exact fifteen source authorities are required","The exact four source authorities are required");
    r("r91_fifteen_","r91_physical_four_",2);
    r("len(endpoints) == len(set(endpoints)) == 19","len(endpoints) == len(set(endpoints)) == 8");
    r("Exactly nineteen distinct full endpoints required","Exactly eight distinct full endpoints required");
    r("len(closure) == 58","len(closure) == 7");
    r("Exact fifteen-new/forty-three-old reachable closure differs","Exact four-new/three-old reachable closure differs");
    r('h.NATIVE_PROCESSES == 45, "Exactly forty-five new native proof stages required"',
      'h.NATIVE_PROCESSES == 12, "Exactly twelve new native proof stages required"');
    r("FIFTEEN_MODULES_NINETEEN_ENDPOINTS_PASS","FOUR_MODULES_EIGHT_ENDPOINTS_PASS",2);
    r('"native_processes": 45','"native_processes": 12');
    r("Fifteen new reviewed whole-parent modules, nineteen complete endpoint audits and forty-five new stages. Forty-three exact accepted imports are copied with zero old native. Seven original contexts and seven validation-only historical modules remain explicit.",
      "Four new reviewed physical modules, eight complete endpoint audits and twelve new stages. Exact accepted Foundation, QNine and Inlet imports are copied with zero old native. Both original one-module contexts and full audits remain explicit.");
  });
  for(const name of ["successor_gate.py","consumer_runtime_hydrate.py","lean_source.py","save_job_outcomes.py"]){
    const raw=typeof I.baseline_files[name]==="string"?I.baseline_files[name]:I.baseline_files[name].raw;
    files[name]=raw;derivations[name]={baseline_file:name,baseline:H.pinText(raw),current:H.pinText(raw),steps:[],whole_inverse_exact:true};
  }
  files["accepted_context_binding.py"]=oldAdapter;
  const baselineOld=typeof I.baseline_files["accepted_context_binding.py"]==="string"?I.baseline_files["accepted_context_binding.py"]:I.baseline_files["accepted_context_binding.py"].raw;
  const first=baselineOld.indexOf('    require(spec["schema"]'),last=baselineOld.indexOf("def make_copy_receipt");
  let oldTail=baselineOld.slice(last),newTail=oldAdapter.slice(oldAdapter.indexOf("def make_copy_receipt"));
  const oldBlock=baselineOld.slice(first,last),newBlock=oldAdapter.slice(first,oldAdapter.indexOf("def make_copy_receipt"));
  const copyBefore=oldTail.slice(oldTail.indexOf("    require(len(copied)"),oldTail.indexOf("    return {"));
  const copyAfter=newTail.slice(newTail.indexOf("    require(len(copied)"),newTail.indexOf("    return {"));
  const oldSteps=[
    {label:"scope-specific original context validator: two exact accepted one-module contexts",before:oldBlock,after:newBlock,count:1},
    {label:"three-source/three-object/one-trace count",before:copyBefore,after:copyAfter,count:1},
    ...oldDerivation.copy_changes.slice(1).map(([before,after])=>({label:"current copy receipt schema/status",before,after,count:1}))
  ];
  let test=baselineOld;
  for(const step of oldSteps){if(test.split(step.before).length!==2)throw Error("old adapter forward");test=test.replace(step.before,step.after);}
  if(test!==oldAdapter)throw Error("old adapter reconstruction");
  for(const step of [...oldSteps].reverse()){if(test.split(step.after).length!==2)throw Error("old adapter inverse");test=test.replace(step.after,step.before);}
  if(test!==baselineOld)throw Error("old adapter inverse differs");
  derivations["accepted_context_binding.py"]={baseline_file:"accepted_context_binding.py",baseline:H.pinText(baselineOld),current:H.pinText(oldAdapter),steps:oldSteps,whole_inverse_exact:true};
  const oldExport=typeof I.baseline_files["export_console_evidence.py"]==="string"?I.baseline_files["export_console_evidence.py"]:I.baseline_files["export_console_evidence.py"].raw;
  const baseAllow=[...oldExport.slice(oldExport.indexOf("ALLOWLIST ="),oldExport.indexOf("\n\n\ndef sha256")).matchAll(/\("([^"]+)", (\d+)\)/g)].map(x=>[x[1],+x[2]]);
  const oldModules=JSON.parse((typeof I.baseline_files["input.json"]==="string"?I.baseline_files["input.json"]:I.baseline_files["input.json"].raw)).modules;
  const oldNs="r91-q5-whole-parent-fifteen",ns=D.namespace;
  let allow=baseAllow.slice(0,12).map(([p,n])=>[p.replace(oldNs,ns),n]);
  const template=baseAllow.slice(12,25);
  D.rows.forEach((row,i)=>{
    const oldName=oldModules[0].module,oldShort=oldName.split(".").pop(),short=row.module.split(".").pop();
    allow.push(...template.map(([p,n])=>[p.replace(oldNs,ns).replaceAll(oldName.replaceAll(".","/"),row.module.replaceAll(".","/")).replaceAll("00-"+oldShort,String(i).padStart(2,"0")+"-"+short).replaceAll(oldShort,short),n]));
  });
  const middle=baseAllow.slice(12+13*oldModules.length,baseAllow.length-2*oldModules.length);
  allow.push(...middle.map(([p,n])=>[p.replace(oldNs,ns),n]));
  for(const row of D.rows){
    const stem=ns+"-run/work/"+row.module.replaceAll(".","/");
    allow.push([stem+".olean",16777216],[stem+".trace",1048576]);
  }
  if(new Set(allow.map(x=>x[0])).size!==allow.length||allow.length!==77)throw Error("export membership "+allow.length);
  derive("export_console_evidence.py","export_console_evidence.py",(r,c,get)=>{
    r("literal fifteen-new-module evidence allowlist","literal four-new-module evidence allowlist");
    r("P196_R91_Q5_WHOLE_PARENT_FIFTEEN_BYTES_V1","P196_R91_MIRRORED_PHYSICAL_FOUR_BYTES_V1");
    const before=get().slice(get().indexOf("ALLOWLIST = ("),get().indexOf("\n\n\ndef sha256"));
    const after="ALLOWLIST = (\n"+allow.map(([p,n])=>"    ("+JSON.stringify(p)+", "+n+"),").join("\n")+"\n)";
    r(before,after,1,"exact four-module allowlist with unchanged per-file budgets");
  });
  derive("workflow.template.yml","workflow.template.yml",(r)=>{
    r("Serotine91 Whole Parent Fifteen Full19","Serotine91 Mirrored Physical Four Full8");
    const before="serotine91-q5-whole-parent-fifteen",after="serotine91-mirrored-physical-four";
    const raw=typeof I.baseline_files["workflow.template.yml"]==="string"?I.baseline_files["workflow.template.yml"]:I.baseline_files["workflow.template.yml"].raw;
    r(before,after,raw.split(before).length-1,"dedicated branch/directory/workflow/artifact group");
    r(oldNs,ns,raw.split(oldNs).length-1,"dedicated runner output paths");
    r("prepare_whole_parent_fifteen.py","prepare_physical_four.py");
    r("whole_parent_fifteen_gate.py","physical_four_gate.py",2);
    r("Validate seven original contexts and copy43 accepted imports then prepare15 full19 targets",
      "Validate two original contexts and copy3 accepted imports then prepare4 full8 targets");
    r("Compile15 new targets replay each same object and audit all19 complete endpoints",
      "Compile4 new targets replay each same object and audit all8 complete endpoints");
  });
  return {files,derivations,allowlist:allow,export_prefix:"P196_R91_MIRRORED_PHYSICAL_FOUR_BYTES_V1",bindings};
}
function validatePhysicalFourData(H,I,D){
  const checks=[];
  const canonical=v=>v===null||typeof v!=="object"?JSON.stringify(v):Array.isArray(v)?"["+v.map(canonical).join(",")+"]":"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+canonical(v[k])).join(",")+"}";
  const eq=(a,b)=>canonical(a)===canonical(b);
  function check(name,ok){if(!ok)throw Error("Physical4 data check: "+name);checks.push({name,passed:true});}
  const shape=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob});
  const pin=x=>H.pinText(x),json=p=>JSON.parse(D.files[p]);
  function at(x,p){for(const k of p){check("JSON pointer component "+k,x!==null&&typeof x==="object"&&Object.hasOwn(x,k));x=x[k];}return x;}
  function strip(src){
    let out="",i=0,depth=0;
    while(i<src.length){
      let best=src.length,tok=null;
      for(const t of depth?["/-","-/"]:["/-","--",'"']){const j=src.indexOf(t,i);if(j>=0&&j<best){best=j;tok=t;}}
      const gap=src.slice(i,best);out+=depth?gap.replace(/[^\n]/g,""):gap;
      if(tok===null)break;i=best+tok.length;
      if(tok==="/-")depth++;
      else if(depth)depth--;
      else if(tok==='"'){const m=src.slice(best).match(/^"(?:\\.|[^"\\])*"/s);out+='""';i=m?best+m[0].length:src.length;}
      else{const j=src.indexOf("\n",i);i=j<0?src.length:j;}
    }return out;
  }
  const imports=src=>[...strip(src).matchAll(/^[ \t]*(?:public[ \t]+)?import[ \t]+([^\n]+)/gm)].flatMap(m=>m[1].trim().split(/\s+/));
  function sourcePolicy(src,expected,label){
    const clean=strip(src);
    const banned=/(?<![\w.'])(sorry|admit|native_decide)(?![\w'])|^\s*(?:@\[[^\]]*\]\s*)*(?:private\s+|protected\s+)?axiom\s/m;
    const meta=/set_option\s+debug\.|(?<![\w.'])(run_cmd|run_elab|run_meta|addDecl|addAndCompile|implemented_by|unsafe|modifyEnv|setEnv|initialize|builtin_initialize|elab_rules|elab|#eval)(?![\w'])|@\[\s*extern/m;
    check(label+" literal imports",eq(imports(src),expected));
    check(label+" canonical forbidden declaration tokens",!banned.test(clean)&&!meta.test(clean));
    return clean;
  }
  function audit(row){
    const names=row.audit_print_names||row.endpoints;
    if(row.audit_layout==="interleaved")return row.audit_header+row.type_examples.map((e,i)=>e+"\n#print axioms "+names[i]+"\n").join("\n");
    return row.audit_header+row.type_examples.join("\n")+"\n"+names.map(n=>"#print axioms "+n+"\n").join("");
  }
  function parseAxioms(text,names,label){
    const rx=/'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)/gs;
    const found=[...text.matchAll(rx)],parsed={};
    for(const m of found)parsed[m[1]]=(m[2]||"").split(",").map(v=>v.trim()).filter(Boolean);
    check(label+" axiom endpoints exact",found.length===names.length&&Object.keys(parsed).length===names.length&&eq(Object.keys(parsed).sort(),[...names].sort()));
    check(label+" standard logical axioms",Object.values(parsed).every(a=>a.every(v=>["propext","Classical.choice","Quot.sound"].includes(v))));
    check(label+" axiom log contains no extra output",text.replace(rx,"").trim()==="");return parsed;
  }
  const ss=D.sourceSpec;
  check("source schema/status",ss.schema==="p196-r91-physical-four-source-authorities-v1"&&ss.status==="EXACT_CURRENT_SOURCES_AND_FULL_AUDITS_WITH_INDEPENDENT_REVIEWS");
  check("four exact module rows/full8",D.rows.length===4&&ss.modules.length===4&&eq(ss.module_order,D.rows.map(r=>r.module))&&eq(ss.endpoint_counts,[2,2,2,2]));
  check("source-authority supplied raw",eq(json("SOURCE_AUTHORITIES.json"),ss));
  const sourceBindings=[],endpoints=[],reviews=new Set();
  for(let i=0;i<4;i++){
    const item=ss.modules[i],row=D.rows[i],name=row.module;
    check(name+" current canonical row",item.module===name&&eq(item.canonical_row,row)&&eq(row.source_origin,D.input.source_origins[name])&&row.original_source_commit===null);
    for(const k of ["packet","source","audit","metadata"])check(name+" exact "+k+" bytes",eq(pin(D.files[item[k+"_file"]]),item[k]));
    const packet=json(item.packet_file),metadata=json(item.metadata_file),source=D.files[item.source_file],a=D.files[item.audit_file];
    check(name+" nonempty supplied body pointers",item.source_packet_body_pointers.length>0&&item.audit_packet_body_pointers.length>0);
    for(const p of item.source_packet_body_pointers)check(name+" source packet body",at(packet,p)===source);
    for(const p of item.audit_packet_body_pointers)check(name+" audit packet body",at(packet,p)===a);
    for(const k of ["module","imports","endpoints","audit_header","type_examples","audit_layout","audit_query_order"])check(name+" metadata "+k,eq(metadata[k],row[k]));
    check(name+" metadata exact pins",eq(metadata.source,item.source)&&eq(metadata.audit,item.audit)&&eq(metadata.source_packet,item.packet));
    check(name+" full2 row source/audit pins",row.source_bytes===pin(source).bytes&&row.source_sha256===pin(source).sha256&&row.audit_bytes===pin(a).bytes&&row.audit_sha256===pin(a).sha256&&row.endpoints.length===2&&row.type_examples.length===2);
    check(name+" exact expanded audit",row.audit_layout==="batched"&&row.audit_query_order==="examples_then_queries"&&audit(row)===a);
    sourcePolicy(source,row.imports,name+" source");const clean=sourcePolicy(a,[name],name+" audit");
    check(name+" two literal examples",clean.split("\n").filter(l=>l==="example"||l.startsWith("example ")||l.startsWith("example:")).length===2);
    let sourceBound=false,auditBound=false;const reviewBlobs=[];
    for(const rv of item.reviews){
      const raw=D.files[rv.file],review=JSON.parse(raw);
      check(name+" independent review raw pin",eq(pin(raw),rv.pin));
      check(name+" independent review verdict",at(review,rv.status_pointer)===rv.expected_status);
      for(const [k,v] of Object.entries(rv.identity_fields))check(name+" independent identity "+k,eq(review[k],v));
      const list=at(review,rv.checks_pointer),findings=at(review,rv.findings_pointer);
      check(name+" review cardinalities",Array.isArray(list)&&list.length===rv.declared_check_count&&Array.isArray(findings)&&findings.length===rv.declared_finding_count);
      const form=rv.checks_format;
      check(name+" passing review checks",form.kind==="passing_check_name_strings"?list.every(v=>typeof v==="string"&&v.length>0):form.kind==="result_field"&&list.every(v=>v[form.field]===form.value));
      for(const p of rv.source_pin_pointers){check(name+" reviewed source pin",at(review,p)===item.source.sha256);sourceBound=true;}
      for(const p of rv.audit_pin_pointers){check(name+" reviewed audit pin",at(review,p)===item.audit.sha256);auditBound=true;}
      reviewBlobs.push(rv.pin.git_blob);reviews.add(rv.pin.git_blob);
    }
    check(name+" current review covers source and audit",sourceBound&&auditBound);
    const origin=row.source_origin,active=item.reviews.filter(x=>x.source_pin_pointers.length).slice(-1)[0];
    check(name+" exact source authority projection",origin.packet_blob===item.packet.git_blob&&origin.packet_bytes===item.packet.bytes&&origin.packet_sha256===item.packet.sha256&&origin.source_blob===item.source.git_blob&&origin.audit_blob===item.audit.git_blob&&eq(origin.review_blobs,reviewBlobs)&&origin.review_blob===active.pin.git_blob&&origin.review_bytes===active.pin.bytes&&origin.review_sha256===active.pin.sha256);
    sourceBindings.push({module:name,source:item.source,audit:item.audit,packet:item.packet,review_blobs:reviewBlobs,full_endpoint_count:2});
    endpoints.push(...row.endpoints);
  }
  check("eight distinct endpoints/four distinct reviews",endpoints.length===8&&new Set(endpoints).size===8&&reviews.size===4);
  const sourceReceipt={schema:"p196-r91-four-current-source-review-bindings-v1",status:"ALL_4_CURRENT_SOURCES_8_FULL_AUDITS_AND_4_REVIEW_RECORDS_VALIDATED_NO_NATIVE",module_count:4,full_endpoint_count:8,independent_review_record_count:4,modules:sourceBindings,native_processes:0,dependency_compilations:0,dependency_replays:0,provider_proof_archives_downloaded:0};
  const spec=D.oldSpec,foundation=D.oldOrder[0],qnine=D.oldOrder[1],inlet=D.oldOrder[2];
  check("exact accepted schema/status",spec.schema==="p196-r91-physical-four-accepted-copy-binding-v1"&&spec.status==="READY_WITH_3_EXACT_ROOT_ACCEPTED_ORIGINAL_IMPORTS");
  check("exact old3 membership/no extra context",spec.semantic_count===3&&eq(spec.semantic_order,D.oldOrder)&&eq(Object.keys(spec.dependencies).sort(),[...D.oldOrder].sort())&&eq(Object.keys(spec.materials).sort(),[...D.oldOrder].sort())&&spec.old_native_processes===0&&spec.validation_only_source_modules.length===0);
  for(const [path,desc] of Object.entries(spec.evidence))check("exact saved original text "+path,eq(pin(D.files[path]),shape(desc)));
  const origin=json(spec.foundation_origin_file);
  check("exact Foundation origin",origin.schema==="p196-exact-accepted-foundation-git-origin-v1"&&origin.carrier==="17b2cf7b36f12dc5536cda75ca7510ac842755c3"&&eq(origin.accepted_identity,spec.dependencies[foundation])&&eq(origin.material,spec.materials[foundation].material));
  check("Foundation exact source body",eq(pin(D.oldSources[foundation]),shape(origin.material[".lean"])));
  check("two original one-module groups",eq(spec.groups.map(g=>g.id),["qnine","inlet"]));
  const groupResults=[],limits={memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200};
  const compiler="/workspace/scratch/ffba608bf883/native_runtime/runtime/toolchain/bin/lean";
  const checker="/workspace/scratch/ffba608bf883/native_runtime/runtime/checker/.lake/build/bin/lean4checker";
  for(const group of spec.groups){
    const label=group.id,name=group.module,control=json(group.control_file),root=json(group.root_result_file),result=json(group.result_file),runtime=json(group.runtime_receipt_file),approval=json(group.root_approval_file),row=control.modules[0],count=label==="qnine"?3:2;
    check(label+" original module/control identity",name===(label==="qnine"?qnine:inlet)&&control.schema===group.original_control_schema&&control.modules.length===1&&eq(control.modules.map(r=>r.module),[name])&&eq(group.original_module_order,[name]));
    check(label+" original full scope/imports",eq(group.original_endpoint_counts,[count])&&row.endpoints.length===count&&row.type_examples.length===count&&eq(row.imports,[foundation]));
    check(label+" original Foundation map/zero old native",eq(control.dependencies,group.original_dependencies)&&eq(control.dependencies,{[foundation]:spec.dependencies[foundation]})&&group.original_old_count===1&&control.dependency_compilations===0&&control.dependency_replays===0);
    check(label+" exact toolchain/runtime",control.toolchain===spec.toolchain&&control.checker_commit===spec.checker_commit&&eq(control.runtime,spec.runtime));
    if(group.run_control_file!==null)check(label+" prepared/run JSON equivalence",eq(json(group.run_control_file),control));
    for(const [suffix,mat] of Object.entries(origin.material))check(label+" original Foundation "+suffix,eq(control.files["work/"+foundation.replaceAll(".","/")+suffix],{bytes:mat.bytes,sha256:mat.sha256}));
    check(label+" exact runtime receipt scope",runtime.status==="EXACT_ACCEPTED_RUNTIME_HYDRATED_NO_NATIVE_LAUNCH"&&runtime.artifact_id===17786433755&&runtime.records_verified===5145&&runtime.regular_files_verified===4672&&runtime.native_processes_launched===0&&runtime.runtime_builds===0&&runtime.p196_compilations===0&&runtime.p196_replays===0&&runtime.proof_acceptance_credit===0);
    check(label+" runtime manifest/receipt hashes",runtime.manifest_sha256===spec.runtime.manifest_sha256&&runtime.export_receipt_sha256===spec.runtime.export_receipt_sha256);
    const outcomes=runtime.source_workflow_outcomes;
    check(label+" preserve original runtime catalogue failure",runtime.source_workflow_catalogue_failure_preserved===true&&outcomes.outcomes.CATALOG_OUTCOME==="failure"&&outcomes.outcomes.TOOLCHAIN_OUTCOME==="success"&&outcomes.outcomes.CHECKER_OUTCOME==="success"&&outcomes.p196_compilations===0&&outcomes.p196_replays===0);
    check(label+" original root PASS/identity/scope",root.status===group.original_root_status&&root.source_commit===group.original_candidate&&String(root.workflow_run)===String(group.original_run)&&root.native_processes===3&&root.dependency_compilations===0&&root.dependency_replays===0&&root.accepted_modules.length===1&&eq(root.endpoints,row.endpoints));
    const rootItem={...root.accepted_modules[0]};delete rootItem.result_path;delete rootItem.result_sha256;
    check(label+" entire module result bound by root",eq(rootItem,result)&&root.accepted_modules[0].result_sha256===pin(D.files[group.result_file]).sha256&&root.accepted_modules[0].result_path==="modules/00-"+name.split(".").pop()+"/result.json");
    check(label+" original strict result",result.status==="STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_TYPE_AXIOM_AUDIT_PASS"&&result.module===name&&result.source_commit===group.original_candidate&&String(result.workflow_run)===String(group.original_run)&&result.original_source_commit===row.original_source_commit&&result.native_processes===3&&result.dependency_compilations===0&&result.dependency_replays===0);
    check(label+" source/object/audit/types match",result.source_sha256===row.source_sha256&&result.source_sha256===group.source.sha256&&result.audit_sha256===row.audit_sha256&&result.audit_sha256===group.audit.sha256&&result.object_sha256===group.object.sha256&&result.object_bytes===group.object.bytes&&eq(result.endpoints,row.endpoints)&&eq(result.explicit_type_examples,row.type_examples)&&result.full_type_examples===count);
    check(label+" exact source/audit body and renderer",eq(pin(D.files[group.source_file]),group.source)&&eq(pin(D.files[group.audit_file]),group.audit)&&D.files[group.source_file]===D.oldSources[name]&&D.files[group.audit_file]===audit(row)&&pin(D.files[group.source_file]).bytes===row.source_bytes&&pin(D.files[group.audit_file]).bytes===row.audit_bytes);
    check(label+" original per-module row exact",eq(json(group.module_control_file),row));
    check(label+" original control and driver hashes",result.control_sha256===pin(D.files[group.control_file]).sha256&&result.driver_sha256===group.driver_sha256&&result.driver_sha256===control.files[group.driver_filename].sha256);
    check(label+" original dependency context/no accepted prefix",eq(json(group.reuse_file),{original_dependencies:control.dependencies,accepted_prior_targets:[],dependency_compilations:0,dependency_replays:0}));
    check(label+" three original stages",eq(result.records.map(r=>r.stage),["compile","replay","audit"]));
    check(label+" only standard original axioms",eq(Object.keys(result.axioms).sort(),[...row.endpoints].sort())&&Object.values(result.axioms).every(a=>a.every(v=>["propext","Classical.choice","Quot.sound"].includes(v))));
    for(let i=0;i<3;i++){
      const stage=["compile","replay","audit"][i],item=group.stages[i],record=json(item.receipt_file),sourcePath=group.original_work+"/"+name.replaceAll(".","/")+".lean",objPath=sourcePath.slice(0,-5)+".olean",auditPath="/home/runner/work/_temp/"+group.original_module_folder+"/ImportedAudit.lean";
      const cmd=stage==="compile"?[compiler,"-DwarningAsError=true","-j1","-o",objPath,sourcePath]:stage==="replay"?[checker,"-v",name]:[compiler,"-DwarningAsError=true","-j1",auditPath];
      check(label+" "+stage+" strict successful original",record.status==="PASS"&&record.exit_code===0&&record.source_sha256===row.source_sha256&&record.object_sha256===group.object.sha256&&record.object_bytes===group.object.bytes&&record.audit_source_sha256===row.audit_sha256);
      check(label+" "+stage+" exact caps/timing",eq(record.limits,limits)&&record.LEAN_NUM_THREADS==="1"&&typeof record.seconds==="number"&&Number.isFinite(record.seconds)&&record.seconds>=0&&typeof record.cwd==="string"&&record.cwd===record.LEAN_PATH&&record.cwd.startsWith("/home/runner/work/_temp/"));
      check(label+" "+stage+" exact command/context/log/reuse",item.stage===stage&&eq(record,result.records[i])&&eq(record.command,cmd)&&record.cwd===group.original_work&&record.log_sha256===pin(D.files[item.log_file]).sha256&&record.dependency_reuse_sha256===pin(D.files[group.reuse_file]).sha256);
      if(stage!=="compile")check(label+" "+stage+" same object",record.input_object_sha256===group.object.sha256);
      if(stage==="audit")check(label+" actual audit output matches acceptance",eq(parseAxioms(D.files[item.log_file],row.endpoints,label),result.axioms));
    }
    let entry;
    if(label==="qnine"){
      entry=approval.record;const ledger=json(group.original_ledger_file),publication=json(group.publication_manifest_file);
      check("QNine exact existing approval extract",approval.status==="EXACT_EXISTING_ACCEPTANCE_EXTRACT_NO_REVERIFICATION"&&entry.status==="ACCEPTED_INDEPENDENT_FULL16_ROOT13_BINDINGS_PASS"&&Object.keys(entry.root_checks).length===13&&Object.values(entry.root_checks).every(v=>v===true)&&entry.ledger.sha256===pin(D.files[group.original_ledger_file]).sha256);
      check("QNine full16 intake authority",ledger.status==="PASS_FULL16_ORIGINAL_SOURCE_OBJECT_RECEIPTS_FULL_TYPES"&&ledger.original_candidate===group.original_candidate&&ledger.original_object_git_blob===group.object.git_blob&&ledger.reviewer_native_executions===0);
      check("QNine full3 original publisher",publication.status==="ONE_MODULE_THREE_ENDPOINTS_PASS"&&publication.gate_status==="ONE_MODULE_THREE_ENDPOINTS_PASS"&&eq(publication.validation_errors,[])&&publication.accepted_modules.length===1&&publication.accepted_modules[0].module===name&&eq(publication.accepted_endpoints,row.endpoints));
      check("QNine trace not invented",group.trace_status==="NO_TRACE_IN_ORIGINAL_CONTROL_OR_APPROVED_IDENTITY"&&!Object.hasOwn(spec.dependencies[name],"trace_sha256"));
    }else{
      entry=approval.entry;const binding=approval.root_binding;
      check("Inlet exact original Root78 approval",approval.owned_groups_before===153&&approval.owned_groups_after===154&&entry.status==="ACCEPTED_ORIGINAL_COMPILE_SAME_OBJECT_REPLAY_FULL_TYPE_AXIOM_AUDIT"&&binding.checks_passed===78&&binding.checks.length===78&&binding.checks.every(v=>typeof v==="string"&&v.length>0)&&entry.accepted_import.result.sha256===pin(D.files[group.result_file]).sha256);
      check("Inlet exact custody/explicit trace absence",entry.complete_custody_blob===group.complete_custody.git_blob&&group.complete_custody.git_blob==="76fcc0377875fda937144b1a2abea12960de920b"&&group.trace_status==="EXPLICIT_ABSENT_IN_76fcc037"&&!Object.hasOwn(spec.materials[name].material,".trace"));
      const copy=json(group.foundation_copy_file);check("Inlet original copy had no old native",copy.dependency_compilations===0&&copy.dependency_replays===0);
    }
    check(label+" exact existing approval fields",entry.source_sha256===row.source_sha256&&entry.audit_sha256===row.audit_sha256&&entry.object_sha256===group.object.sha256&&entry.object_bytes===group.object.bytes&&eq(entry.records,result.records)&&eq(entry.axioms,result.axioms)&&eq(entry.endpoints,row.endpoints)&&eq(entry.full_types,row.type_examples)&&String(entry.run)===String(group.original_run));
    check(label+" exact old source/object descriptors",eq(shape(spec.materials[name].material[".lean"]),group.source)&&eq(shape(spec.materials[name].material[".olean"]),group.object));
    groupResults.push({id:label,module:name,original_module_count:1,original_endpoint_count:count,original_dependency_count:1,original_accepted_count:1,original_native_processes:3,current_old_native_processes:0});
  }
  const copied=[];
  for(const name of D.oldOrder){
    const item=spec.materials[name];
    check(name+" approved source body",item.module===name&&eq(item.identity,spec.dependencies[name])&&eq(pin(D.oldSources[name]),shape(item.material[".lean"])));
    for(const [suffix,k] of [[".lean","source_sha256"],[".olean","object_sha256"],[".trace","trace_sha256"]]){
      const mat=item.material[suffix];
      if(mat===undefined){check(name+" only absent trace allowed",suffix===".trace"&&!Object.hasOwn(item.identity,k));continue;}
      check(name+suffix+" exact bounded Git identity",/^[a-f0-9]{40}$/.test(mat.git_blob)&&/^[a-f0-9]{64}$/.test(mat.sha256)&&Number.isInteger(mat.bytes)&&mat.bytes>0&&mat.bytes<=32*1024*1024&&mat.sha256===item.identity[k]);
      copied.push({module:name,suffix,...shape(mat)});
    }
  }
  check("exact7 copy descriptors",copied.length===7);
  const contextReceipt={schema:"p196-r91-exact-3-accepted-original-contexts-v1",status:"EXACT_ROOT_ACCEPTED_ORIGINAL_CONTEXTS_VALIDATED_NO_NATIVE",semantic_old_modules:D.oldOrder,semantic_old_count:3,original_context_groups:groupResults,validation_only_source_modules:[],dependency_compilations:0,dependency_replays:0,provider_proof_archives_downloaded:0,native_processes:0};
  const copyReceipt={schema:"p196-r91-3-accepted-import-copy-receipt-v1",status:"EXACT_3_ROOT_ACCEPTED_GIT_IMPORTS_COPIED_NO_NATIVE",contexts:contextReceipt,files:copied,dependency_compilations:0,dependency_replays:0,provider_proof_archives_downloaded:0,native_processes:0};
  const allSources={...D.oldSources},available=new Set(D.oldOrder);
  for(const row of D.rows){check(row.module+" topological project imports",row.imports.filter(m=>m.startsWith("P196.")).every(m=>available.has(m)));allSources[row.module]=D.files["sources/"+row.module.split(".").pop()+".lean.txt"];available.add(row.module);}
  const todo=D.rows.map(r=>r.module),closure=new Set();
  while(todo.length){const name=todo.pop();if(closure.has(name))continue;check("closure source exists "+name,typeof allSources[name]==="string");closure.add(name);todo.push(...imports(allSources[name]).filter(m=>m.startsWith("P196.")));}
  check("exact reachable new4 old3 closure7",closure.size===7&&eq([...closure].sort(),Object.keys(allSources).sort()));
  return {checks,source_receipt:sourceReceipt,context_receipt:contextReceipt,copy_receipt_projection:copyReceipt,copied_descriptors:copied,closure:[...closure].sort(),actual_old_binary_fetches_by_author:0,python_executions:0,native_executions:0,provider_original_acquisitions:0,method:"Pure JavaScript exact-text/data reproduction; copied byte verification occurs in the reviewed hosted preparer, not in this author projection."};
}
function assemblePhysicalFour(H,I,D,C,V){
  const P=H.pinText,J=x=>JSON.stringify(x,null,2)+"\n";
  const files={...D.files,...C.files},checks=V.checks.slice();
  const canonical=v=>v===null||typeof v!=="object"?JSON.stringify(v):Array.isArray(v)?"["+v.map(canonical).join(",")+"]":"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+canonical(v[k])).join(",")+"}";
  const eq=(a,b)=>canonical(a)===canonical(b);
  function ck(name,ok){if(!ok)throw Error("Physical4 assembly: "+name);checks.push({name,passed:true});}
  const base=path=>typeof I.baseline_files[path]==="string"?I.baseline_files[path]:I.baseline_files[path].raw;
  const originalManifest=JSON.parse(I.baseline_manifest_raw);
  for(const [name,record] of Object.entries(I.baseline_files)){
    const raw=base(name),pin=P(raw);
    ck("actual Native15 baseline manifest leaf "+name,eq({bytes:pin.bytes,sha256:pin.sha256},{bytes:originalManifest.files[name].bytes,sha256:originalManifest.files[name].sha256})&&(!originalManifest.files[name].git_blob||pin.git_blob===originalManifest.files[name].git_blob));
    files["history/native15/"+name]=raw;
  }
  for(const [name,raw] of Object.entries({"payload_manifest.json":I.baseline_manifest_raw,"PREPARED_CONTROL.json":I.baseline_control_raw,"WORKFLOW.yml":I.baseline_workflow_raw,"INDEPENDENT_CONTROLLER_REVIEW.json":I.baseline_review_raw,"TRANSFER_MANIFEST.json":I.baseline_transfer_manifest_raw}))files["history/native15/"+name]=raw;
  const review=JSON.parse(I.baseline_review_raw);
  ck("actual Native15 independent2692+22 review",review.check_count===2692&&review.finding_count===22&&review.checks.length===2692);
  for(const [target,recipe] of Object.entries(C.derivations)){
    let raw=base(recipe.baseline_file);
    ck(target+" exact baseline pin",eq(P(raw),recipe.baseline));
    for(let i=0;i<recipe.steps.length;i++){
      const step=recipe.steps[i];
      ck(target+" forward occurrence "+i,raw.split(step.before).length-1===step.count);
      raw=raw.split(step.before).join(step.after);
    }
    ck(target+" whole forward reconstruction",raw===C.files[target]&&eq(P(raw),recipe.current));
    for(let i=recipe.steps.length-1;i>=0;i--){
      const step=recipe.steps[i];ck(target+" inverse occurrence "+i,raw.split(step.after).length-1===step.count);
      raw=raw.split(step.after).join(step.before);
    }
    ck(target+" whole inverse reconstruction",raw===base(recipe.baseline_file));
  }
  function functions(text){
    const starts=[...text.matchAll(/^def ([A-Za-z_]\w*)\(/gm)],out={};
    for(let i=0;i<starts.length;i++){
      const begin=starts[i].index;let end=i+1<starts.length?starts[i+1].index:text.length;
      const guard=text.indexOf('\nif __name__',begin);if(guard>=0&&guard<end)end=guard+1;
      out[starts[i][1]]=text.slice(begin,end);
    }return out;
  }
  const unchanged=[];
  for(const [current,recipe] of Object.entries(C.derivations).filter(([p])=>p.endsWith(".py"))){
    const before=functions(base(recipe.baseline_file)),after=functions(C.files[current]);
    for(const [name,raw] of Object.entries(before))if(after[name]===raw){unchanged.push({file:current,function:name,...P(raw)});ck(current+" preserved function "+name,P(raw).sha256===P(after[name]).sha256);}
  }
  for(const name of ["successor_gate.py","consumer_runtime_hydrate.py","lean_source.py","save_job_outcomes.py"])ck(name+" entire inherited file",files[name]===base(name));
  const driver=files["physical_four_gate.py"],oldDriver=base("whole_parent_fifteen_gate.py");
  const nativeBlock=s=>s.slice(s.indexOf('            records.append(h.run_stage("compile"'),s.indexOf('            axioms = h.parse_axioms'));
  ck("actual three-stage native call block unchanged",nativeBlock(driver)===nativeBlock(oldDriver)&&nativeBlock(driver).length>0);
  const stageFn=functions(files["successor_gate.py"]).run_stage.trimEnd()+"\n";
  ck("whole2118 stage helper exact",P(stageFn).bytes===2118&&stageFn===functions(base("successor_gate.py")).run_stage.trimEnd()+"\n" && P(stageFn).sha256.startsWith("a2473362"));
  ck("source-policy whole2359",P(files["lean_source.py"]).bytes===2359);
  const exportFunctions=functions(files["export_console_evidence.py"]),oldExportFunctions=functions(base("export_console_evidence.py"));
  ck("all exporter functions unchanged",eq(Object.keys(exportFunctions),Object.keys(oldExportFunctions))&&Object.keys(exportFunctions).every(n=>exportFunctions[n]===oldExportFunctions[n]));
  ck("export exact77/no duplicate literal paths",C.allowlist.length===77&&new Set(C.allowlist.map(x=>x[0])).size===77);
  const expectedObjects=D.rows.flatMap(r=>[".olean",".trace"].map(ext=>D.namespace+"-run/work/"+r.module.replaceAll(".","/")+ext)).sort();
  ck("export only4 new objects plus their possible traces",eq(C.allowlist.filter(([p])=>/\.(olean|trace)$/.test(p)).map(x=>x[0]).sort(),expectedObjects));
  ck("export no copied old body",D.oldOrder.every(n=>C.allowlist.every(([p])=>!p.includes(n.replaceAll(".","/")))));
  ck("export preserves fixed caps",files["export_console_evidence.py"].includes("CHUNK_BYTES = 32768\nMAX_TOTAL_RAW_BYTES = 24 * 1024 * 1024\nMAX_CONSOLE_BYTES = 36 * 1024 * 1024\nFOOTER_RESERVE_BYTES = 262144"));
  ck("input/source context authority hashes",eq(D.input.accepted_imports.spec,P(files["ACCEPTED_CONTEXTS.json"]))&&eq(D.input.source_authorities.spec,P(files["SOURCE_AUTHORITIES.json"])));
  ck("current input scope",eq(D.input.scope,{new_module_count:4,new_endpoint_count:8,new_native_processes:12,old_module_count:3,old_native_processes:0,project_import_closure_count:7}));
  ck("prepared framework preserves original runtime",eq(D.input.runtime,JSON.parse(I.baseline_control_raw).runtime)&&D.input.toolchain===JSON.parse(I.baseline_control_raw).toolchain&&D.input.checker_commit===JSON.parse(I.baseline_control_raw).checker_commit);
  const required=new Set(["SOURCE_AUTHORITIES.json"]);
  for(const item of D.sourceSpec.modules){for(const k of ["packet_file","source_file","audit_file","metadata_file"])required.add(item[k]);for(const r of item.reviews)required.add(r.file);}
  const staged={},stageText=(p,raw)=>{ck("unique prepared file "+p,!Object.hasOwn(staged,p));staged[p]={bytes:P(raw).bytes,sha256:P(raw).sha256};};
  for(const p of ["physical_four_gate.py","successor_gate.py","consumer_runtime_hydrate.py","lean_source.py","accepted_context_binding.py","source_authority_binding.py"])stageText(p,files[p]);
  for(const name of D.oldOrder){
    for(const [suffix,mat] of Object.entries(D.oldSpec.materials[name].material)){
      const path="work/"+name.replaceAll(".","/")+suffix;
      ck("unique original material projection "+path,!Object.hasOwn(staged,path));staged[path]={bytes:mat.bytes,sha256:mat.sha256};
    }
  }
  for(const row of D.rows){const short=row.module.split(".").pop();stageText("work/"+row.module.replaceAll(".","/")+".lean",files["sources/"+short+".lean.txt"]);stageText(row.audit_path,files[row.audit_path]);}
  for(const p of [...required].sort())if(!p.startsWith("sources/")&&!p.startsWith("audits/"))stageText("provenance/"+p,files[p]);
  for(const p of Object.keys(D.oldSpec.evidence).sort())stageText("provenance/"+p,files[p]);
  for(const p of ["input.json","ACCEPTED_CONTEXTS.json"])stageText("provenance/"+p,files[p]);
  const receipts={"ACCEPTED_CONTEXT_VALIDATION.json":V.context_receipt,"ACCEPTED_IMPORT_COPY_RECEIPT.json":V.copy_receipt_projection,"SOURCE_VALIDATION.json":V.source_receipt};
  for(const [name,value] of Object.entries(receipts))stageText("provenance/"+name,J(value));
  function comparePaths(a,b){const aa=a.split("/"),bb=b.split("/");for(let i=0;i<Math.min(aa.length,bb.length);i++){if(aa[i]!==bb[i])return aa[i]<bb[i]?-1:1;}return aa.length-bb.length;}
  const orderedFiles=Object.fromEntries(Object.keys(staged).sort(comparePaths).map(k=>[k,staged[k]]));
  const control={schema:"p196-r91-physical-four-control-v1",status:D.input.status,modules:D.rows,dependencies:D.input.dependencies,accepted_imports:D.input.accepted_imports,source_authorities:D.input.source_authorities,toolchain:D.input.toolchain,checker_commit:D.input.checker_commit,runtime:D.input.runtime,source_origins:D.input.source_origins,dependency_compilations:0,dependency_replays:0,files:orderedFiles};
  const controlRaw=J(control),controlPin=P(controlRaw);
  ck("prepared file membership and sorted order",Object.keys(orderedFiles).length===stagedCount());
  function stagedCount(){return 6+7+8+[...required].filter(p=>!p.startsWith("sources/")&&!p.startsWith("audits/")).length+Object.keys(D.oldSpec.evidence).length+2+3;}
  ck("control old3/new4/full8/closure7",control.modules.length===4&&control.modules.reduce((n,r)=>n+r.endpoints.length,0)===8&&Object.keys(control.dependencies).length===3&&V.closure.length===7);
  ck("no new object is staged",D.rows.every(r=>!Object.hasOwn(orderedFiles,"work/"+r.module.replaceAll(".","/")+".olean")));
  ck("only7 old material files are staged",Object.keys(orderedFiles).filter(p=>p.startsWith("work/")&&D.oldOrder.some(n=>p.startsWith("work/"+n.replaceAll(".","/")+"."))).length===7);
  ck("standalone driver exact staged pin",orderedFiles["physical_four_gate.py"].sha256===P(driver).sha256);
  files["PREPARED_CONTROL.json"]=controlRaw;
  files["PREPARATION_PROJECTION.json"]=J({schema:"p196-r91-physical-four-js-data-preparation-projection-v1",status:"EXACT_TEXT_AND_DESCRIPTOR_PROJECTION_NOT_PYTHON_EXECUTION",prepared_control:controlPin,prepared_file_count:Object.keys(staged).length,scope:D.scope,source_review_receipt:V.source_receipt,accepted_context_receipt:V.context_receipt,copy_receipt_projection:V.copy_receipt_projection,copy_byte_validation_deferred_to_hosted_preparer:true,author_binary_fetches:0,author_python_executions:0,author_native_executions:0,provider_original_acquisitions:0});
  for(const name of D.oldOrder)files["accepted-source-reference/"+name.replaceAll(".","/")+".lean.txt"]=D.oldSources[name];
  const delta={schema:"p196-r91-physical-four-exact-controller-derivation-v1",baseline_candidate:"5f4d64d5b56c921a2e21beba0ed86e087d231f70",baseline_payload_directory:"research/checkpoints/serotine91-q5-whole-parent-fifteen-verification-20261224",baseline_manifest:P(I.baseline_manifest_raw),baseline_control:P(I.baseline_control_raw),baseline_independent_review:P(I.baseline_review_raw),baseline_proof_outcome:"Separate original Native15 run failed; this design reuses only reviewed controls, not any new Native15 acceptance.",preserved_baseline_raw_file_count:Object.keys(I.baseline_files).length,scope:D.scope,recipes:C.derivations,unchanged_function_spans:unchanged,native_call_block:P(nativeBlock(driver)),run_stage:P(stageFn),all548_baseline_bodies_claimed:false,old_adapter_change:"Two separately authenticated original one-module contexts replace the unrelated Native15 original-context inventory. Hash, audit, stage, runtime and copy-byte guards remain explicit.",candidate:null,ref_mutations:0,native_executions:0};
  files["CONTROLLER_DELTA.json"]=J(delta);
  files["README.md"]="# Physical4 inactive verification controller\n\nExact order: MirroredNext, MirroredEightOneIncoming, MirroredFourNineInlet, MirroredSevenFiveReturn. Four new modules, eight full endpoints, twelve new stages. Accepted Foundation, QNineCarryLocalControl and MirroredInletCore are copied, with zero old native stages and a seven-module project closure.\n\nAll source and audit bytes are preserved from independently reviewed packets. Two original one-module receipt contexts remain explicit. Inlet prepared and run controls have equal JSON values but intentionally distinct UTF-8 versus ASCII-escaped encodings. QNine has no trace in its approved identity; Inlet trace is explicitly absent. Only the recorded Foundation trace is copied.\n\nThe new scope-specific accepted-context adapter requires independent controller review. Author validation uses pure JavaScript text/data checks, exact forward/inverse recipes and a deterministic prepared-control projection; no Python, AST, Lean, checker, hosted process or provider-original acquisition was run. Actual old Git bytes are hashed by the hosted preparer before native execution. Root alone binds the inactive candidate, activates its dedicated branch and collects original evidence.\n\nThe inherited native engine, source policy, runtime hydrator, full three-stage commands, standard axiom parser, one-thread 8 GiB / 1200-second limits and 210-minute job budget remain unchanged. Failure records and completed prefixes are retained; the bounded console exporter emits only four new objects, while the complete uploaded archive remains authoritative for omitted members.\n\nIndependent review and Root metadata must be stored outside this strict payload directory. The separately fixed Native15 scope and its original intake are untouched.\n";
  const tmpl=files["workflow.template.yml"];
  ck("workflow read-only permissions/explicit bash",tmpl.includes("permissions:\n  contents: read\n  actions: read\n")&&tmpl.includes("defaults:\n  run:\n    shell: bash\n")&&!/contents: write/.test(tmpl));
  ck("workflow exact branch/path",tmpl.includes("branches: ["+D.branch+"]")&&tmpl.includes("'"+D.directory+"/**'")&&tmpl.includes("'"+D.workflowPath+"'"));
  ck("workflow fixed timeout/runtime/setup",tmpl.includes("timeout-minutes: 210")&&tmpl.includes("actions/artifacts/17786433755/zip")&&tmpl.includes('sudo mkdir -p /workspace/scratch/ffba608bf883\n          sudo chown "$USER" /workspace/scratch/ffba608bf883')&&!tmpl.includes("chown -R"));
  ck("workflow always preserves/export outcomes",tmpl.split("if: always()").length-1===3&&tmpl.includes("save_job_outcomes.py")&&tmpl.includes("export_console_evidence.py")&&tmpl.includes("actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02"));
  ck("workflow exactly3 control-hash placeholders/1 manifest placeholder",tmpl.split("__PREPARED_CONTROL_SHA256__").length-1===3&&tmpl.split("__PAYLOAD_MANIFEST_SHA256__").length-1===1);
  const authorReport={schema:"p196-r91-physical-four-author-data-checks-v1",status:"PASS_DATA_ONLY_READY_FOR_INDEPENDENT_CONTROLLER_REVIEW",controller_author:"/root/verification_route",independent_controller_review_complete:false,check_count:checks.length,checks,scope:D.scope,prepared_control:controlPin,prepared_file_count:Object.keys(staged).length,source_packets:D.rows.map(r=>r.source_origin.packet_blob),source_review_blobs:D.rows.map(r=>r.source_origin.review_blob),context_original_runs:D.oldSpec.groups.map(g=>({id:g.id,run:g.original_run,candidate:g.original_candidate})),reversible_recipe_count:Object.values(C.derivations).reduce((n,d)=>n+d.steps.length,0),unchanged_function_count:unchanged.length,whole_native_helper_unchanged:true,actual_native_call_block:P(nativeBlock(driver)),whole_run_stage:P(stageFn),Python_or_AST_executions:0,native_executions:0,provider_original_acquisitions:0,ref_mutations:0,actual_copied_binary_readbacks_claimed:false,author_harness_history:[{issue:"The first inverse-recipe harness treated a deleted block as an empty replacement, which is ambiguous for a generic inverse.",resolution:"The recipe includes the unchanged adjacent native-zero guard as a nonempty unique anchor. No executable source correction or native failure was involved."},{issue:"The author span harness included two separator newlines after run_stage and used an incorrect reference digest.",resolution:"Use the exact original baseline function with one terminal LF; verify whole helper bytes separately. No controller byte or cap changed."}],limitations:["Data-only author validation is not an independent controller review or a Python/Lean execution.","Old object and Foundation trace descriptors are projected from genuine prior approvals; the hosted preparer must fetch and hash all7 exact members before execution.","Current source packets and independent source reviews establish source authority, not native acceptance.","Root alone performs candidate binding, branch activation and original collection."]};
  files["AUTHOR_STATIC_CHECKS.json"]=J(authorReport);
  const filePins=Object.fromEntries(Object.keys(files).sort().map(p=>[p,P(files[p])]));
  const manifest={schema:"p196-physical-four-payload-v1",branch:D.branch,scope:D.scope,prepared_control:controlPin,source_authority:P(files["SOURCE_AUTHORITIES.json"]),accepted_context_authority:P(files["ACCEPTED_CONTEXTS.json"]),files:filePins};
  files["payload_manifest.json"]=J(manifest);
  const manifestPin=P(files["payload_manifest.json"]);
  const workflow=tmpl.replace("__PAYLOAD_MANIFEST_SHA256__",manifestPin.sha256).replaceAll("__PREPARED_CONTROL_SHA256__",controlPin.sha256);
  const allPins=Object.fromEntries(Object.keys(files).sort().map(p=>[p,P(files[p])])),tree=H.computeGitTrees(allPins);
  const proposal={schema:"p196-r91-physical-four-inactive-controller-proposal-v1",status:"READY_FOR_INDEPENDENT_CONTROLLER_REVIEW_NO_CANDIDATE",controller_author:"/root/verification_route",candidate:null,root_tree:null,branch:D.branch,workflow_path:D.workflowPath,controller_directory:D.directory,suggested_primary_parent:"9ede711ab49022776f3e741e1684490542206ee6",custody_commits:["0dac45699453510d3bed502a8ce350ac410f83da","52364b279ba8eef70240cef5fd325932b71b4fa3"],scope:D.scope,module_order:D.rows.map(r=>r.module),endpoint_counts:[2,2,2,2],old_module_order:D.oldOrder,source_inventory:P(I.inventory_raw),payload_file_count:Object.keys(files).length,payload_files:files,payload_pins:allPins,payload_tree:tree,prepared_control:controlPin,prepared_control_file:"PREPARED_CONTROL.json",manifest:manifestPin,workflow:{content:workflow,...P(workflow)},author_report:{path:"AUTHOR_STATIC_CHECKS.json",...P(files["AUTHOR_STATIC_CHECKS.json"])},delta:{path:"CONTROLLER_DELTA.json",...P(files["CONTROLLER_DELTA.json"])},new_workflow_revision_installed:false,activation_owner:"/root",original_collection_owner:"/root",native_executions:0,provider_original_acquisitions:0,ref_mutations:0,independent_review_metadata_outside_payload:true};
  return proposal;
}
function reproducePhysicalFour(input){
 const H={utf8,sha256,sha1,gitBlob,pinText,computeGitTrees};
 const D=buildPhysicalFourData(H,input);
 const C=buildPhysicalFourCode(H,input,D,input.old_adapter_source,input.old_adapter_derivation);
 const V=validatePhysicalFourData(H,input,D);
 return assemblePhysicalFour(H,input,D,C,V);
}
