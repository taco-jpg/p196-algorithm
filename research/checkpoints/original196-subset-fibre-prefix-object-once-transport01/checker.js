
function checkFoundationTransportAPI(api,H) {
  const out=[],C=(x,n)=>{out.push({name:n,passed:!!x});if(!x)throw Error(n);};
  const same=(a,b)=>a&&b&&["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
  const texts=Object.fromEntries(api.whole_texts.map(x=>{const id={...H.fileIdentity(x.text),git_blob:H.gitBlobSha(x.text)};C(same(id,x.identity),"full_text:"+x.role);return[x.role,x.text];}));
  const old=texts.baseline_controller,oldM=JSON.parse(texts.baseline_manifest),oldW=texts.baseline_workflow,ad=JSON.parse(texts.adoption),meta=JSON.parse(texts.metadata);
  C(meta.run.data.id===ad.run_id&&meta.run.data.head_sha===ad.head&&meta.run.data.status==="completed"&&meta.run.data.conclusion==="success","original_terminal_run");
  for(const packet of api.targets){
    const key=packet.key,r=JSON.parse(texts[key+"_receipt"]),m=JSON.parse(texts[key+"_manifest"]),a=JSON.parse(texts[key+"_activation"]),delta=JSON.parse(texts[key+"_delta"]),code=texts[key+"_controller"],workflow=texts[key+"_workflow"];
    const accepted=ad.results.find(x=>x.module===packet.module),carrier=r.compile_carrier;
    C(accepted&&accepted.status==="PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS"&&r.status===accepted.status&&r.verification_status===r.status&&r.invocations===1,key+":accepted");
    for(const k of ["source","object"])C(same(r[k],accepted[k])&&same(r[k],packet[k]),key+":"+k);
    C(same(accepted.receipt,packet.original_receipt)&&same(m.original_receipt,packet.original_receipt),key+":receipt");
    C(same(m.root_adoption,packet.original_adoption),key+":adoption");
    const art=meta.artifacts.data.artifacts.find(x=>x.id===carrier.artifact_id);
    C(art&&art.name===carrier.artifact_name&&art.size_in_bytes===carrier.outer_archive.bytes&&art.digest==="sha256:"+carrier.outer_archive.sha256&&art.workflow_run.id===ad.run_id&&art.workflow_run.head_sha===ad.head,key+":artifact");
    C(delta.spans.length===1,key+":one_constant_span");const s=delta.spans[0];
    C(old.slice(s.offset,s.offset+s.old.length)===s.old&&old.slice(0,s.offset)+s.new+old.slice(s.offset+s.old.length)===code,key+":forward_delta");
    C(code.slice(0,s.offset)+s.old+code.slice(s.offset+s.new.length)===old,key+":inverse_delta");
    C(code.slice(code.indexOf("MEMBER_NAMES = "))===old.slice(old.indexOf("MEMBER_NAMES = ")),key+":all_functions_literal");
    C(code.slice(0,code.indexOf("PREFIX = "))===old.slice(0,old.indexOf("PREFIX = ")),key+":imports_literal");
    const constants=Object.fromEntries(code.slice(code.indexOf("PREFIX = "),code.indexOf("MEMBER_NAMES = ")).trim().split("\n").map(l=>{const i=l.indexOf(" = ");return[l.slice(0,i),JSON.parse(l.slice(i+3))];}));
    const expected={PREFIX:packet.prefix,WORKFLOW:packet.workflow_path,ORIGINAL_RUN:ad.run_id,ORIGINAL_HEAD:ad.head,ARTIFACT_ID:carrier.artifact_id,ARTIFACT_NAME:carrier.artifact_name,OUTER:carrier.outer_archive,PACKAGE:carrier.package,OBJECT:r.object,SOURCE:r.source,ORIGINAL_RECEIPT:packet.original_receipt,ROOT_ADOPTION:packet.original_adoption,PACKAGE_MEMBER:carrier.package_member,OBJECT_MEMBER:"object/"+packet.module.replaceAll(".","/")+".olean",SOURCE_MEMBER:"source/"+packet.module.replaceAll(".","/")+".lean"};
    for(const[k,v]of Object.entries(expected))C(JSON.stringify(constants[k])===JSON.stringify(v),key+":constant:"+k);
    let w=oldW;for(const s of delta.workflow_exact_substitutions)w=w.replaceAll(s.old,s.new);C(w===workflow,key+":workflow_exact");
    C(JSON.stringify(m.limits)===JSON.stringify(oldM.limits),key+":all_limits_literal");
    C(same(m.controller,packet.controller)&&same(m.workflow,packet.workflow),key+":manifest_code");
    C(m.status==="PREPARED_FOR_DISTINCT_ROOT_REVIEW"&&m.distinct_root_review===null&&m.no_proof_execution===true,key+":inactive_manifest");
    C(m.original_run===ad.run_id&&m.original_head===ad.head&&m.artifact_id===carrier.artifact_id&&m.artifact_name===carrier.artifact_name,key+":manifest_origin");
    C(JSON.stringify(m.outer_archive)===JSON.stringify(carrier.outer_archive)&&same(m.package,carrier.package)&&m.package_member===carrier.package_member,key+":manifest_archives");
    C(same(m.object,r.object)&&same(m.source,r.source)&&m.object_member===constants.OBJECT_MEMBER,key+":manifest_object");
    C(JSON.stringify(m.allowed_members)===JSON.stringify(["compile.stderr.txt","compile.stdout.txt","compile_receipt.json",constants.OBJECT_MEMBER,constants.SOURCE_MEMBER].sort()),key+":member_allowlist");
    C(a.schema==="P196_EXACT_ORIGINAL_OBJECT_TRANSPORT_ACTIVATE_V1"&&a.repository==="taco-jpg/p196-algorithm"&&a.branch==="main"&&a.max_attempts===1&&a.read_original_artifact_once===true&&same(a.object,r.object),key+":activation_template");
    C(r.accepted_provider_compiles===0&&r.accepted_provider_replays===0,key+":no_original_rebuild");
    C(r.object.bytes<=m.limits.chunk_bytes*m.limits.maximum_chunks,key+":payload_cap");
  }
  return{schema:"ROOT361_ACCEPTED_FOUNDATION_TRANSPORT_STATIC_CHECKS_V1",checks:out,comparisons:out.length,failures:0};
}
