function verifyExactTransportPair(c,H){
 const checks=[],negatives=[];const norm=x=>Array.isArray(x)?x.map(norm):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,norm(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(norm(a))===JSON.stringify(norm(b));
 function ok(topic,test,detail){checks.push({topic,pass:!!test,detail});if(!test)throw Error(topic+": "+detail);}
 function fnParts(s){const m=[...s.matchAll(/^(?:class|def) ([A-Za-z_]\w*)[(:]/gm)];return Object.fromEntries(m.map((x,i)=>[x[1],s.slice(x.index,i+1<m.length?m[i+1].index:s.indexOf('\nif __name__ == "__main__":',x.index))]));}
 function patch(s,rows,rev){for(const r of rev?[...rows].reverse():rows){const a=rev?r.after:r.before,b=rev?r.before:r.after;ok("delta_unique",s.split(a).length===2,r.label+(rev?" inverse":" forward"));s=s.replace(a,b);}return s;}
 const oldFns=fnParts(c.baseline.text),expectedNames=Object.keys(oldFns);
 for(const [name,t] of Object.entries(c.targets)){
  const s=t.scope,r=t.receipt,m=t.manifest,code=t.controller;
  ok("baseline_identity",eq(H(c.baseline.text),c.baseline.identity),name);
  ok("forward",patch(c.baseline.text,t.spans,false)===code,name);
  ok("inverse",patch(code,t.spans,true)===c.baseline.text,name);
  const fns=fnParts(code);ok("declarations",eq(Object.keys(fns),expectedNames),name);
  for(const k of expectedNames)ok("function_partition",name==="base"&&["verify_activation","recover"].includes(k)?fns[k]!==oldFns[k]:fns[k]===oldFns[k],name+" "+k);
  ok("source_native",r.status==="PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS"&&r.verification_status===r.status&&r.invocations===1,name);
  ok("source_tuple",eq(r.source,s.source)&&eq(r.object,s.object)&&eq(r.compile_carrier.package,s.package)&&eq(r.compile_carrier.outer_archive,s.outer_archive),name);
  ok("source_hash",eq(H(r.exact_source_utf8),s.source),name);
  ok("preservation",r.compile_preserved_before_checker===true&&r.provider_source_objects_unchanged===true&&eq(r.object_versions[0].identity,s.object),name);
  ok("no_rebuild",r.accepted_provider_compiles===0&&r.accepted_provider_replays===0,name);
  for(const key of ["compile","official_checker","imported_axiom_audit"]){const v=r.stages[key];ok("three_gates",v.exit_code===0&&v.wall_timeout===false&&v.process_created===true,name+" "+key);}
  ok("audits",r.inline_axiom_audit.passed===true&&r.imported_axiom_audit.passed===true&&r.expected_public_theorem_audits=== (name==="base"?1:4)&&r.expected_imported_axiom_reports===r.expected_public_theorem_audits&&r.imported_axiom_audit.reports.length===r.expected_public_theorem_audits,name);
  const adopted=c.adoption.adopted.find(x=>x.module===r.module);
  ok("adoption",!!adopted&&eq(adopted.source,r.source)&&eq(adopted.object,r.object)&&adopted.target===s.target,name);
  const art=c.artifacts.find(x=>x.id===s.artifact_id);
  ok("artifact",!!art&&art.name===s.artifact_name&&art.expired===false&&art.size_in_bytes===s.outer_archive.bytes&&art.digest==="sha256:"+s.outer_archive.sha256&&art.workflow_run.id===s.original_run&&art.workflow_run.head_sha===s.original_head,name);
  ok("manifest_hashes",eq(m.controller,H(code))&&eq(m.workflow,H(t.workflow)),name);
  for(const k of ["original_run","original_head","artifact_id","artifact_name","outer_archive","package","package_member","object","object_member","source","original_receipt","root_adoption","limits"])ok("manifest_scope",eq(m[k],s[k]),name+" "+k);
  ok("prepared_only",m.status==="PREPARED_FOR_DISTINCT_ROOT_REVIEW"&&m.distinct_root_review===null&&m.no_proof_execution===true,name);
  const fields=[...code.matchAll(/require\(set\(m\) == \{([\s\S]*?)\},\n            "manifest_field_set"\)/g)];
  ok("manifest_field_count",fields.length===1,name);
  const names=[...fields[0][1].matchAll(/"([^"]+)"/g)].map(x=>x[1]).sort();
  ok("manifest_fields",eq(Object.keys(m).sort(),names),name);
  for(const k of ["http_requests","signed_redirects","http_seconds","wall_seconds","cpu_seconds","address_space_bytes","metadata_bytes","members","chunk_bytes"])ok("unchanged_limits",s.limits[k]===c.baseline_manifest.limits[k],name+" "+k);
  ok("routes_literal",fns.request_once===oldFns.request_once&&fns.signed_url===oldFns.signed_url,name);
  ok("no_new_process",!/\b(?:subprocess|exec|eval|os\.system|Popen)\s*\(/.test(code)&&!/^import (?:subprocess|socket)/m.test(code),name);
  ok("workflow_activation_only",t.workflow.includes(s.prefix+"/ACTIVATE.json")&&t.workflow.includes("cancel-in-progress: false")&&!t.workflow.includes("workflow_dispatch")&&!t.workflow.includes("schedule:"),name);
  ok("workflow_read_only",t.workflow.includes("contents: read")&&t.workflow.includes("actions: read")&&t.workflow.includes("persist-credentials: false")&&!t.workflow.includes(": write"),name);
  if(name==="base"){
   ok("large_raw_fixed",s.object.bytes===10125696&&s.object.bytes>8388608,name);
   ok("bounded_compression",m.output_transport.kind==="BOUNDED_ZLIB_GIT"&&m.output_transport.maximum_decoded_bytes===s.object.bytes+1&&m.output_transport.maximum_payload_bytes===4194304&&s.limits.maximum_chunks*s.limits.chunk_bytes===4194304,name);
   ok("git_response_bound",Math.ceil(m.output_transport.maximum_payload_bytes/3)*4+65536<8388608,name);
   ok("roundtrip",code.includes('len(decoded) == OBJECT["bytes"] and verify_decoder.eof')&&code.includes('verify_decoder.unused_data == b"" and verify_decoder.unconsumed_tail == b""')&&code.includes('exact(decoded, OBJECT, "compressed_roundtrip_object_identity")')&&code.includes('decoded == raw'),name);
   ok("payload_fixed_after_compute",code.indexOf('exact(raw, OBJECT, "raw_object_identity")')<code.indexOf('payload = zlib.compress')&&code.indexOf('compressed_roundtrip_bytes')<code.indexOf('"kind": "payload_chunk"'),name);
  }else ok("raw_pattern_literal",fns.recover===oldFns.recover&&s.limits.maximum_chunks===64,name);
 }
 function compressedAccept(x){return x.payload>0&&x.payload<=4194304&&x.decoded===10125696&&x.eof===true&&x.unused===0&&x.unconsumed===0&&x.flush===0&&x.equal===true&&x.raw_hash===true;}
 const good={payload:2360000,decoded:10125696,eof:true,unused:0,unconsumed:0,flush:0,equal:true,raw_hash:true};
 ok("compressed_fixture",compressedAccept(good),"valid semantic boundary");
 for(const [k,v] of [["payload",0],["payload",4194305],["decoded",10125695],["decoded",10125697],["eof",false],["unused",1],["unconsumed",1],["flush",1],["equal",false],["raw_hash",false]]){
  const row={...good,[k]:v};const rejected=!compressedAccept(row);negatives.push({topic:"compressed_guard",mutation:{field:k,value:v},rejected});ok("negative",rejected,k);
 }
 function artifactAccept(a,s){return a.id===s.artifact_id&&a.name===s.artifact_name&&a.expired===false&&a.size_in_bytes===s.outer_archive.bytes&&a.digest==="sha256:"+s.outer_archive.sha256&&a.workflow_run.id===s.original_run&&a.workflow_run.head_sha===s.original_head&&a.archive_download_url==="https://api.github.com/repos/taco-jpg/p196-algorithm/actions/artifacts/"+s.artifact_id+"/zip";}
 for(const [name,t] of Object.entries(c.targets)){
 const a=c.artifacts.find(x=>x.id===t.scope.artifact_id);ok("artifact_fixture",artifactAccept(a,t.scope),name);
 for(const [k,v] of [["id",0],["name",a.name+"-other"],["expired",true],["size_in_bytes",a.size_in_bytes+1],["digest","sha256:"+"0".repeat(64)],["archive_download_url","https://example.invalid/archive"]]){
  const rejected=!artifactAccept({...a,[k]:v},t.scope);negatives.push({topic:"artifact_identity",name,field:k,rejected});ok("negative",rejected,name+" "+k);
 }
 for(const k of ["id","head_sha"]){const b=JSON.parse(JSON.stringify(a));b.workflow_run[k]=k==="id"?0:"0".repeat(40);const rejected=!artifactAccept(b,t.scope);negatives.push({topic:"original_run",name,field:k,rejected});ok("negative",rejected,name+" "+k);}
 }
 return{schema:"EXACT_BASE_AND_PHYSICAL_TRANSPORT_AUTHOR_CHECKS_V1",status:"PASS",comparison_count:checks.length,negative_count:negatives.length,failures:0,checks,negative_fixtures:negatives,qualification:"Pure-JavaScript text/data/guard checks only. No Python, archive, compression or binary execution. Root distinct review and actual transport remain pending."};
}
