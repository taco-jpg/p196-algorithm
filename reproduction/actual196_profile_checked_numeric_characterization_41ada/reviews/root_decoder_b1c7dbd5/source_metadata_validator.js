function validateStage1DecoderSource(x,H){
const out=[];function ok(label,value){out.push({label,pass:!!value});if(!value)throw Error(label);}
const raw=x.source,parent=x.parent,req=x.request,contract=x.contract,manifest=x.manifest,der=x.derivation,peer=x.parentPeer;
ok("decoder raw hash",H(raw)===req.decoder_sha256);ok("decoder raw length",unescape(encodeURIComponent(raw)).length===req.decoder_bytes);
ok("parent decoder hash",H(parent)===der.parent_sha256&&H(parent)===peer.decoder_sha256);
ok("parent source acceptance",peer.status==="PASS_PROFILE_FACTORED_NUMERIC_CORRESPONDENCE_RESOURCE_REPAIR2_OWNED_COMPILE_STDOUT_DECODER_SOURCE"&&peer.execution_authorized===false);
const allowed=[
["decodeFactoredNumericCorrespondenceResourceRepair2OwnedDiagnostics","decodeCheckedNumericCharacterizationFirstCompileOwnedDiagnostics",1],
["profile_factored_numeric_correspondence/resource_repair2_compile","profile_checked_numeric_characterization/first_compile",1],
["/tmp/p196_profile_factored_numeric_correspondence_resource_repair2_compile_staging","/tmp/p196_profile_checked_numeric_characterization_first_compile_staging",1],
["ProfileFactoredNumericCorrespondence","ProfileCheckedNumericCharacterization",2],
["reproduction/actual196_profile_factored_numeric_correspondence_41ada/hosted_resource_repair2_compile","reproduction/actual196_profile_checked_numeric_characterization_41ada/hosted_first_compile",1],
["p196-profile-factored-numeric-correspondence-resource-repair2-owned-original-stage-stdout","p196-profile-checked-numeric-characterization-owned-original-stage-stdout",2],
["2097152","4194304",2],["8388608","16777216",2]];
ok("eight explicit transformations",der.operations.length===8);
let work=parent,replacements=0;const positions=(s,p)=>{const a=[];let at=0;while((at=s.indexOf(p,at))!==-1){a.push(at);at+=p.length;}return a;};
for(let i=0;i<allowed.length;i++){const d=der.operations[i],a=allowed[i];ok("permitted operation "+i,d.from===a[0]&&d.to===a[1]&&d.count===a[2]);ok("input digest "+i,H(work)===d.input_sha256);ok("input positions "+i,JSON.stringify(positions(work,d.from))===JSON.stringify(d.positions_in_input)&&d.positions_in_input.length===d.count);work=work.split(d.from).join(d.to);ok("output digest "+i,H(work)===d.output_sha256);ok("output positions "+i,JSON.stringify(positions(work,d.to))===JSON.stringify(d.positions_in_output));replacements+=d.count;}
ok("complete output exact",work===raw&&replacements===12);
for(let i=der.operations.length-1;i>=0;i--){const d=der.operations[i];ok("unique inverse count "+i,positions(work,d.to).length===d.count);work=work.split(d.to).join(d.from);}
ok("complete inverse exact",work===parent);
const names=["sha256Bytes","encode","decode","sameObject","header"];
for(const name of names){const marker=(name==="sha256Bytes"?"":"  ")+"function "+name+"(";let b=raw.indexOf(marker),p=parent.indexOf(marker);const next=name==="sha256Bytes"?"\nfunction ":name==="encode"?"\n  function decode":name==="decode"?"\n  const ROOT":name==="sameObject"?"\n  function header":"\n  const files";const v=raw.slice(b,raw.indexOf(next,b)).trimEnd(),q=parent.slice(p,parent.indexOf(next,p)).trimEnd();const pin=peer.unchanged_helper_pins.find(z=>z.name===name);ok("unchanged helper "+name,b>=0&&p>=0&&v===q&&H(v)===pin.sha256&&v.length===pin.bytes);}
const ROOT="/workspace/scratch/41adaf5a294f",D=ROOT+"/profile_checked_numeric_characterization/first_compile",STATE=D+"/hosted_first_compile",STAGING="/tmp/p196_profile_checked_numeric_characterization_first_compile_staging/ProfileCheckedNumericCharacterization/attempt_0001",ATTEMPT=D+"/compile_history/ProfileCheckedNumericCharacterization/attempt_0001",PACKAGE="/home/runner/work/p196-algorithm/p196-algorithm/"+contract.hosted_prefix;
const base={ROOT,D,STATE,STAGING,ATTEMPT,PACKAGE,package:PACKAGE};
const roles=[...raw.matchAll(/\['([^']+)',([A-Z]+)\+'([^']+)'\]/g)].map(m=>({role:m[1],path:base[m[2]]+m[3]}));
const produced=[...x.producer.matchAll(/\('([^']+)', (package|STATE|D|STAGING|ATTEMPT) \/ '([^']+)', (workspace|ROOT|STAGING)\)/g)].map(m=>({role:m[1],path:base[m[2]]+"/"+m[3]}));
ok("23 role bodies",roles.length===23&&produced.length===23&&contract.fixed_roles.length===23);
for(let i=0;i<23;i++){const r=roles[i],p=produced[i],c=contract.fixed_roles[i],s=x.producerContract.fixed_roles[i];ok("producer decoder contract role "+i,r.role===p.role&&r.path===p.path&&r.role===c.role&&r.path===c.path&&r.role===s.role&&r.path===s.path.replace("{GITHUB_WORKSPACE}","/home/runner/work/p196-algorithm/p196-algorithm"));}
for(const [k,v]of Object.entries({maximum_file_bytes:4194304,maximum_total_bytes:16777216,chunk_bytes:3072})){ok("contract limits "+k,req[k]===v&&contract[k]===v&&manifest[k]===v&&x.producerContract[k]===v);}
ok("producer digest",H(x.producer)===req.producer_sha256&&req.producer_sha256===contract.producer_sha256&&req.producer_sha256===x.producerContract.producer_sha256);
ok("protocol exact",raw.includes("v.schema==='"+req.producer_protocol+"'")&&x.producer.includes("'schema': '"+req.producer_protocol+"'"));
ok("decoder name",raw.includes("function "+req.decoder_function+"(log)")&&contract.decoder_function===req.decoder_function);
for(const [k,v]of Object.entries(contract)){if(k.startsWith("actual_")&&k!=="actual_binding_and_independent_review_required_before_decode")ok("unbound "+k,v===null);}
for(const k of ["hosted_source_commit","expected_activation_source_commit","expected_activation_tree","current_decoder_source_review_sha256","plan_git_blob","plan_sha256","source_manifest_git_blob","source_manifest_sha256"])ok("future null "+k,contract[k]===null);
for(const k of ["decoder_invocations","fixture_calls","original_log_reads","archive_scans","proof_calls","subject_calls"])ok("source-only zero "+k,req[k]===0);
ok("source-only request",req.source_only===true&&req.execution_authorized===false&&req.original_intake_owner==="Root");
const byPath=new Map(x.treeRows.map(r=>[r.path,r]));ok("15 identity rows",byPath.size===15);
for(const row of x.readback.identities){const a=byPath.get(row.path);ok("tree identity "+row.path,!!a&&a.sha===row.git_blob&&a.size===row.bytes);if(row.path!=="source_manifest.json"){const m=manifest.files.find(q=>q.path===row.path);ok("manifest identity "+row.path,!!m&&m.sha256===row.sha256&&m.bytes===row.bytes);}}
ok("manifest raw hash",H(x.manifestRaw)===x.readback.identities.find(r=>r.path==="source_manifest.json").sha256);
return {status:"PASS_SOURCE_METADATA_ONLY",checks:out.length,all_pass:true,results:out,subject_calls:0,decoder_invocations:0,fixture_calls:0};
}
