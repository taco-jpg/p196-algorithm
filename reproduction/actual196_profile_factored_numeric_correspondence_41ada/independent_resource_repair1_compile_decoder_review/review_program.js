function reviewFactoredResourceDecoder(input,H){
 const {source,parent,producer,parentProducer,contract,parentContract,derivation,request,manifest,commit,activation,opsReview,planRaw,opsManifestRaw}=input;
 const checks=[];function ck(name,ok){checks.push({name,pass:!!ok});if(!ok)throw Error(name);}
 const bytes=s=>unescape(encodeURIComponent(s)).length;
 ck("decoder pin",H(source)===request.decoder.sha256&&bytes(source)===11460);
 ck("parent decoder pin",H(parent)===derivation.parent_decoder.sha256&&bytes(parent)===11378);
 ck("derivative operations exactly five",derivation.operations.length===5&&derivation.literal_substitutions===6);
 let current=parent,total=0;
 for(const [i,op]of derivation.operations.entries()){
  ck("nonempty bounded substitution "+i,typeof op.from==="string"&&op.from.length>0&&op.to.length>0&&op.count<=2);
  ck("step before identity "+i,H(current)===op.before.sha256&&bytes(current)===op.before.bytes);
  const parts=current.split(op.from);ck("step exact occurrence count "+i,parts.length-1===op.count);
  const positions=[];let offset=0;for(let j=0;j<parts.length-1;j++){offset+=parts[j].length;positions.push(offset);offset+=op.from.length;}
  ck("step offsets "+i,JSON.stringify(positions)===JSON.stringify(op.positions));
  current=parts.join(op.to);total+=op.count;
  ck("step after identity "+i,H(current)===op.after.sha256&&bytes(current)===op.after.bytes);
 }
 ck("complete forward identity",current===source&&total===6);
 for(const op of [...derivation.operations].reverse()){ck("inverse count "+op.label,current.split(op.to).length-1===op.count);current=current.split(op.to).join(op.from);}
 ck("complete inverse identity",current===parent);
 ck("five unchanged helpers",derivation.unchanged_helpers.length===5);
 for(const h of derivation.unchanged_helpers){
  const token="function "+h.name+"(";const a=source.indexOf(token),b=parent.indexOf(token);ck("helper unique "+h.name,a>=0&&b>=0&&source.indexOf(token,a+1)<0);
  const sa=source.lastIndexOf("\n",a)+1,sb=parent.lastIndexOf("\n",b)+1; const body=source.slice(sa,sa+h.bytes),old=parent.slice(sb,sb+h.bytes);
  ck("helper exact "+h.name,body===old&&bytes(body)===h.bytes&&H(body)===h.sha256);
 }
 current=parentProducer;
 for(const [i,op]of derivation.producer_literal_derivation.entries()){ck("producer bounded replacement "+i,op.from.length>0&&op.to.length>0&&current.split(op.from).length-1===op.count);current=current.split(op.from).join(op.to);}
 ck("producer entire derivative",current===producer);
 ck("producer pin",H(producer)===contract.producer_sha256&&bytes(producer)===6713);
 const roots={ROOT:"/workspace/scratch/41adaf5a294f",D:"/workspace/scratch/41adaf5a294f/profile_factored_numeric_correspondence/resource_repair1_compile"};
 roots.STATE=roots.D+"/hosted_first_compile";roots.STAGING="/tmp/p196_profile_factored_numeric_correspondence_resource_repair1_compile_staging/ProfileFactoredNumericCorrespondence/attempt_0001";roots.ATTEMPT=roots.D+"/compile_history/ProfileFactoredNumericCorrespondence/attempt_0001";roots.PACKAGE="/home/runner/work/p196-algorithm/p196-algorithm/reproduction/actual196_profile_factored_numeric_correspondence_41ada/hosted_resource_repair1_compile";
 const sec=source.slice(source.indexOf("  const selections=["),source.indexOf("  const absentStatuses="));
 const ds=[...sec.matchAll(/\['([^']+)',([A-Z]+)\+'([^']+)'\]/g)].map(m=>({role:m[1],path:roots[m[2]]+m[3]}));
 const ps=[...producer.matchAll(/\('([^']+)', (package|STATE|D|STAGING|ATTEMPT) \/ '([^']+)', (workspace|ROOT|STAGING)\),/g)].map(m=>({role:m[1],path:(m[2]==="package"?roots.PACKAGE:roots[m[2]])+"/"+m[3]}));
 ck("23 ordered fixed decoder roles",ds.length===23&&ps.length===23&&contract.fixed_roles.length===23);
 for(let i=0;i<23;i++){ck("decoder/contract role "+i,ds[i].role===contract.fixed_roles[i].role&&ds[i].path===contract.fixed_roles[i].path);ck("producer/decoder role "+i,ps[i].role===ds[i].role&&ps[i].path===ds[i].path);}
 ck("unchanged role order",JSON.stringify(contract.fixed_roles.map(x=>x.role))===JSON.stringify(parentContract.fixed_roles.map(x=>x.role)));
 for(const [k,v]of Object.entries({maximum_file_bytes:2097152,maximum_total_bytes:8388608,chunk_bytes:3072})){ck("constant bound "+k,contract[k]===v&&parentContract[k]===v&&request[k]===v);}
 ck("new distinct entry point",contract.decoder_function==="decodeFactoredNumericCorrespondenceResourceRepair1OwnedDiagnostics"&&source.includes("function "+contract.decoder_function+"(log)"));
 ck("new exact protocol",source.includes("v.schema==='"+contract.producer_protocol+"'")&&producer.includes("'schema': '"+contract.producer_protocol+"'"));
 ck("expected prepared source",contract.hosted_source_commit==="e69c5d4d6f49613f742de67916c0007e998579d5"&&opsReview.reviewed_commit===contract.hosted_source_commit);
 ck("exact plan",H(planRaw)===contract.plan_sha256&&H(planRaw)===opsReview.plan_sha256);
 ck("exact operations manifest",H(opsManifestRaw)===contract.source_manifest_sha256&&H(opsManifestRaw)===opsReview.source_manifest_sha256);
 ck("accepted operations review",opsReview.status==="PASS_PROFILE_FACTORED_NUMERIC_CORRESPONDENCE_RESOURCE_REPAIR_FIRST_COMPILE_PACKET"&&opsReview.all_checks_pass===true);
 ck("source commit tree",commit.sha==="46640ce001204386479f11fec3018552b27bcf3d"&&commit.commit.tree.sha==="40e0baed0e756874b4d0e298135cd053a063b7a0"&&commit.parents.length===1&&commit.parents[0].sha===contract.hosted_source_commit);
 ck("activation exact source tree",activation.sha===contract.expected_activation_source_commit&&activation.commit.tree.sha===contract.expected_activation_tree&&activation.parents.length===1&&activation.parents[0].sha===contract.hosted_source_commit);
 ck("manifest 19 files",commit.files.length===19&&manifest.files.length===18&&manifest.total_packet_files===19);
 for(const row of manifest.files){const f=commit.files.find(x=>x.filename===manifest.prefix+"/"+row.path);ck("exact committed path "+row.path,!!f&&f.sha===row.git_blob);}
 for(const [key,value]of Object.entries(contract)){if(key.startsWith("actual_")&&key!=="actual_binding_and_independent_review_required_before_decode")ck("unbound actual field "+key,value===null);}
 for(const key of ["decoder_invocations","original_log_reads","artifact_downloads","archive_scans","proof_calls"])ck("no execution counter "+key,contract[key]===0&&request[key]===0);
 ck("old intake remains closed",contract.parent_decoder_consumed===true&&contract.parent_original_intake_closed===true);
 return {status:"PASS_SOURCE_METADATA_ONLY_NO_DECODER_EVALUATION",checks_passed:checks.length,checks,decoder_invocations:0,original_log_reads:0,artifact_downloads:0,archive_scans:0,proof_calls:0};
}
