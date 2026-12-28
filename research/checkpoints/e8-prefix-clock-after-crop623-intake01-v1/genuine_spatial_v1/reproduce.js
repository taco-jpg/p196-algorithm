// Exact saved-text review reproduction. No proof, original artifact, binary, or LOCAL source access.
export async function reproducePrefixIntakeReview(readOrdinary, H, G) {
  const fixed = {
  "inputs": {
    "git_blob": "420f072b8dde9a7f4fbd16c241a44f89f114c5c5",
    "sha256": "60d81f39505a6f9c1355721862632d002a872303d4cb7cd96b2461b67422a2ef",
    "bytes": 27461
  },
  "fresh": {
    "git_blob": "77f5bf36cedd6113e8925a2385cc24387d575587",
    "sha256": "a6efea13e26dcbea04f6b1596cf9ad9b4a04879a492276f1f843c96e766d7dda",
    "bytes": 2227408
  },
  "closure": {
    "git_blob": "852abb6353839cd50b3caad09fd2dc81176b7462",
    "sha256": "983d26212b444177435bf89cb149e9431501ac78b5115cded5ceada39ed6f773",
    "bytes": 189197
  },
  "checks": {
    "git_blob": "1d10f0bf90147cfd4e410a03474c7521cb4317dd",
    "sha256": "9af925bcdaaf488f2817367074f45bf941bc4c1d10b2069a5dca64977b132000",
    "bytes": 1615046
  },
  "forbidden": [
    "6bf7dd9b32ef3ec2a2296856a0e46740c8c1a2c3",
    "6823353c10ce87a3c2989ab18b99803c44f7b8c8",
    "a4c7f87b890baca01f0d59d6e4a89917bd8c2fe3",
    "22d5ea785ea5dc191c75ead57b39dedcf691c40f",
    "43b452b3d4c93ee31a148dd68195284544518f78",
    "8c5b2c800f0e0897a667ee3a35f6e60dbbce2f93",
    "2a2411e7193a5b5537ebd0a004796feace2bdb0b"
  ]
};
  const eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
  const cache=new Map();
  async function get(pin){
    if(fixed.forbidden.includes(pin.git_blob)) throw Error("Forbidden opaque, LOCAL or uncreated object");
    if(cache.has(pin.git_blob)) return cache.get(pin.git_blob);
    const got=await readOrdinary(pin.git_blob), text=typeof got==="string"?got:got.text;
    if(typeof text!=="string"||!eq(G.textPin(text),pin))throw Error("Complete ordinary input identity mismatch: "+pin.git_blob);
    let value;try{value=JSON.parse(text);}catch{}
    const v={pin,text,value};cache.set(pin.git_blob,v);return v;
  }
  const input=(await get(fixed.inputs)).value,F={};
  for(const [role,record]of Object.entries(input.ordinary_files))F[role]={role,...record,...await get(record.pin)};
  const meta=(await get(fixed.fresh)).value,closure=(await get(fixed.closure)).value;
  const extra={closure};for(const [key,pin]of Object.entries(input.custody_inputs))extra[key]=await get(pin);
  const outer=await get(input.outer_parts);
  const derivations=function verifyPrefixDerivations(F,H,G){
 const checks=[]; const eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
 function check(id,ok,detail){checks.push({id,status:ok?"PASS":"FAIL",detail});}
 function pinEq(a,b){return a.git_blob===b.git_blob&&a.sha256===b.sha256&&a.bytes===b.bytes;}
 const value=r=>F[r].value??JSON.parse(F[r].text),cache=new Map();
 const pin=s=>{if(!cache.has(s))cache.set(s,G.textPin(s));return cache.get(s);};
 const pincheck=(id,text,p)=>{const computed=pin(text);check(id,pinEq(computed,p),{expected:p,computed});};
 const count=(s,t)=>{let out=[],i=0;while(t&&((i=s.indexOf(t,i))!==-1)){out.push(i);i+=t.length;}return out;};
 const parseDefs=s=>{
  const m=[...s.matchAll(/^def ([A-Za-z_]\w*)\(/gm)];
  return m.map((x,i)=>{let end=i+1<m.length?m[i+1].index:s.length;
   const guard=s.indexOf("\nif __name__",x.index);
   if(guard>=0&&guard<end)end=guard+1;
   return{name:x[1],start:x.index,end,text:s.slice(x.index,end).trimEnd()};
  });
 };
 const roles={assembler:["BASELINE_ASSEMBLER","CURRENT_RESULT_ASSEMBLER"],wrapper:["BASELINE_WRAPPER","CURRENT_WRAPPER"],workflow:["BASELINE_WORKFLOW","CURRENT_WORKFLOW"],outer:["BASELINE_OUTER","CURRENT_OUTER_PLAN"],result_plan:["BASELINE_RESULT_PLAN","CURRENT_RESULT_PLAN"]};
 const inverse=value("INVERSE"), api=value("API"), packet=value("SOURCE_PACKET");
 for(const [role,f]of Object.entries(F))pincheck("body."+role,f.text,f.pin);
 check("derivation.role-set",eq(inverse.derivations.map(d=>d.role).sort(),Object.keys(roles).sort()),Object.keys(roles));
 for(const d of inverse.derivations){
  const [br,cr]=roles[d.role]; const b=F[br].text,c=F[cr].text;
  pincheck("inverse."+d.role+".baseline",b,d.baseline);pincheck("inverse."+d.role+".current",c,d.current);
  if(d.kind==="JSON_ROOTS"){
   let v=JSON.parse(b);
   const actual=JSON.parse(c), keys=[...new Set([...Object.keys(v),...Object.keys(actual)])].filter(k=>!eq(v[k],actual[k])).sort();
   check("inverse."+d.role+".exact-changed-roots",eq(keys,d.groups.map(g=>g.key).sort()),{keys});
   for(const [i,g]of d.groups.entries()){
    check("inverse."+d.role+"."+i+".before",eq(v[g.key],g.old),{key:g.key});
    v[g.key]=g.new;
   }
   check("inverse."+d.role+".forward",eq(v,actual),{groups:d.groups.length});
   for(const g of [...d.groups].reverse()){check("inverse."+d.role+"."+g.key+".reverse-new",eq(v[g.key],g.new),{});v[g.key]=g.old;}
   check("inverse."+d.role+".reverse",eq(v,JSON.parse(b)),{});
  }else{
   let s=b;
   for(const [i,g]of d.groups.entries()){
    const prefix="inverse."+d.role+"."+i;
    pincheck(prefix+".before",s,g.before);
    const offsets=count(s,g.old);
    check(prefix+".old-occurrences",offsets.length===g.count&&eq(offsets,g.old_offsets),{count:offsets.length,offsets});
    const next=s.split(g.old).join(g.new);
    const mapped=offsets.map((x,j)=>x+j*(g.new.length-g.old.length));
    check(prefix+".new-positions",eq(mapped,g.new_offsets)&&g.new_offsets.every(x=>next.slice(x,x+g.new.length)===g.new),{offsets:mapped});
    pincheck(prefix+".after",next,g.after);s=next;
   }
   check("inverse."+d.role+".forward",s===c,{groups:d.groups.length,regions:d.groups.reduce((n,g)=>n+g.count,0)});
   for(const [i,g]of [...d.groups].reverse().entries()){
    check("inverse."+d.role+".reverse."+i,pinEq(pin(s),g.after),{label:g.label});
    for(const at of [...g.new_offsets].reverse()){
     if(s.slice(at,at+g.new.length)!==g.new)throw Error("Reverse region mismatch");
     s=s.slice(0,at)+g.old+s.slice(at+g.new.length);
    }
    check("inverse."+d.role+".reverse-before."+i,pinEq(pin(s),g.before),{label:g.label});
   }
   check("inverse."+d.role+".reverse",s===b,{});
  }
  const recorded=packet.derivation_counts.find(x=>x.role===d.role);
  check("inverse."+d.role+".packet-count",recorded.groups===d.groups.length&&(d.kind==="JSON_ROOTS"||recorded.regions===d.groups.reduce((n,g)=>n+g.count,0)),recorded);
 }
 for(const role of api.full_changed_and_unchanged_functions){
  const [br,cr]=roles[role.role],bp=parseDefs(F[br].text),cp=parseDefs(F[cr].text);
  check("functions."+role.role+".exhaustive",eq(bp.map(x=>x.name),role.spans.map(x=>x.name))&&eq(cp.map(x=>x.name),role.spans.map(x=>x.name))&&role.count===cp.length,{count:cp.length});
  const changed=[];
  for(const s of role.spans){
   for(const which of ["baseline","current"]){
    const text=F[which==="baseline"?br:cr].text,sp=s[which],parsed=(which==="baseline"?bp:cp).find(x=>x.name===s.name);
    check("functions."+role.role+"."+s.name+"."+which+".full-span",text.slice(sp.start,sp.end).trimEnd()===sp.text&&parsed.text===sp.text&&parsed.start===sp.start,{start:sp.start,end:sp.end,bytes:sp.bytes});
    pincheck("functions."+role.role+"."+s.name+"."+which+".pin",sp.text,sp);
   }
   const unchanged=s.baseline.text===s.current.text;
   check("functions."+role.role+"."+s.name+".equality-claim",unchanged===s.unchanged,{unchanged});
   if(!unchanged)changed.push(s.name);
  }
  check("functions."+role.role+".changed-set",eq(changed,role.changed)&&role.unchanged===role.count-changed.length,{changed,unchanged:role.count-changed.length});
 }
 for(const helper of api.full_unchanged_helper_functions){
  const file=Object.values(F).find(f=>f.pin.git_blob===helper.pin.git_blob);
  check("helper."+helper.role+".complete-body-present",!!file,{pin:helper.pin});
  if(!file)continue;
  pincheck("helper."+helper.role+".body-pin",file.text,helper.pin);
  const defs=parseDefs(file.text);
  check("helper."+helper.role+".exhaustive",eq(defs.map(x=>x.name),helper.complete_functions.map(x=>x.name)),{count:defs.length});
  for(const s of helper.complete_functions){
   const parsed=defs.find(x=>x.name===s.name);
   check("helper."+helper.role+"."+s.name+".full-span",file.text.slice(s.start,s.end).trimEnd()===s.text&&parsed.text===s.text&&parsed.start===s.start,{start:s.start,end:s.end});
   pincheck("helper."+helper.role+"."+s.name+".pin",s.text,s.pin);
  }
 }
 check("functions.inverse-API-exact",eq(inverse.full_functions,api.full_changed_and_unchanged_functions),{});
 return{schema:"p196.prefix-clock-crop624.independent-derivations.v1",check_count:checks.length,passed:checks.filter(x=>x.status==="PASS").length,failed:checks.filter(x=>x.status==="FAIL").length,checks};
};
  const scope=function verifyPrefixScope(F,outerParts,H,G){
 const checks=[],eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
 const check=(id,ok,detail={})=>checks.push({id,status:ok?"PASS":"FAIL",detail});
 const V=r=>F[r].value??JSON.parse(F[r].text);
 const P=V("SOURCE_PACKET"),A=V("ACCEPTED_PREFIX_ROOT"),M=V("NATIVE_MASTER"),T=V("NATIVE_TARGET"),N=V("NATIVE_PLAN"),C=V("CROP_MAP"),D=V("DEPENDENCIES"),R=V("COMPLETE_REQUIRED"),O=V("CURRENT_OUTER_PLAN"),RP=V("CURRENT_RESULT_PLAN"),S=V("SCOPE"),API=V("API"),Pub=V("ORIGINAL_PUBLICATION"),W=V("ORIGINAL_WHOLE_MANIFEST");
 const module="P196.NeutralNineCap.EightBulkFourHeadPrefixClockExclusion",endpoint="NeutralNineCap.EightBulkFourHeadPrefixClockExclusion.returning_phase_eight_seven_prefix_classes_impossible";
 const px="reports/research/EightPrefixClockCrop623Native01/52186955465";
 const pinEq=(a,b)=>a.git_blob===b.git_blob&&a.sha256===b.sha256&&a.bytes===b.bytes;
 const wrapper=F.CURRENT_WRAPPER.text,wf=F.CURRENT_WORKFLOW.text,as=F.CURRENT_RESULT_ASSEMBLER.text;
 const globals={}; for(const line of wrapper.split("\n")){const m=line.match(/^([A-Z][A-Z_0-9]*) = (.*)$/);if(m)try{globals[m[1]]=JSON.parse(m[2]);}catch{}}
 for(const [g,v]of Object.entries({REPO:P.repository,BRANCH:P.branch,WORKFLOW:P.workflow,SCHEMA:O.schema,HELPERS:O.helpers,SOURCE_BINDING:O.source,ORIGINAL_INTAKE:O.original_intake,PARENT:O.accepted_parent,APPROVALS:O.approvals,LIMITS:O.limits,EXPECTED_RESULT:O.expected_result,RESULT_ARTIFACT:O.artifacts.original_result,ORIGINAL_RESULT_FILE:O.artifacts.original_result.file,TARGET_ORDER:[module],ACCEPTED_TARGET_ORDER:[module]}))check("literal."+g,eq(globals[g],v),{global:g});
 check("scope.acceptance-exact",A.schema==="p196.e8.prefix-clock.native01.root-acceptance.v1"&&A.status==="ACCEPTED_EXACT_ONE_MODULE_ONE_ENDPOINT"&&A.accepted_module_count===1&&A.accepted_endpoint_count===1&&A.module===module&&A.endpoint===endpoint,{status:A.status,module,endpoint});
 check("scope.native-source-object",pinEq(A.source,F.ACCEPTED_SOURCE.pin)&&A.object.sha256===T.object_sha256&&A.source.sha256===T.source_sha256&&pinEq(A.target_receipt,F.NATIVE_TARGET.pin)&&pinEq(A.master_receipt,F.NATIVE_MASTER.pin),{source:A.source,object:A.object});
 check("scope.same-source-tuple",A.original_source.commit===O.source.commit&&A.original_source.tree===O.source.tree&&pinEq(A.original_source.source_plan,F.NATIVE_PLAN.pin)&&pinEq(A.original_source.context,F.NATIVE_CONTEXT.pin)&&A.original_source.remote_GET_permitted===false,{commit:O.source.commit,tree:O.source.tree});
 check("scope.original-producer",eq(A.producer,{head:"0da2ba0ee4fefeb58f41a12787e152ebfe59115c",run:52186955465,job:161377456558,attempt:1,conclusion:"success"})&&Pub.original_run===A.producer.run&&Pub.original_head===A.producer.head&&Pub.original_job===A.producer.job,{producer:A.producer});
 check("scope.native-master",M.status==="passed"&&M.proof_gate_status==="passed"&&eq(M.completed_targets,[module])&&eq(Object.keys(M.targets),[module])&&eq(M.targets[module],T),{status:M.status,target_count:Object.keys(M.targets).length});
 check("scope.unchanged-object-original-audit",T.object_unchanged_after_replay===true&&T.object_unchanged===true&&T.source_unchanged===true&&T.strict_object_and_replayed_object_identical===true&&A.strict_object_and_replayed_object_identical===true,{});
 for(const [phase,receipt]of Object.entries({strict:T.build,replay:T.replay,imported_axioms:T.endpoint_audit}))check("scope.original-"+phase,receipt.exit_code===0&&receipt.wall_timeout===false&&receipt.status==="passed"&&receipt.cpu_limit_seconds===1200&&receipt.wall_limit_seconds===1210&&receipt.address_space_limit_bytes===8589934592,{name:receipt.name,exit_code:receipt.exit_code,log_sha256:receipt.log_sha256});
 check("scope.original-standard-axioms",eq(A.standard_axioms,{[endpoint]:["propext","Classical.choice","Quot.sound"]})&&eq(T.axioms,A.standard_axioms)&&eq(T.build_axioms,A.standard_axioms),A.standard_axioms);
 check("scope.type-binding",A.exact_public_type===API.exact_public_type&&F.ACCEPTED_SOURCE.text.includes(A.exact_public_type)&&pinEq(G.textPin(A.exact_public_type),A.exact_type_pin),{type_pin:A.exact_type_pin});
 check("scope.imported-audit-qualification",A.type_audit_qualification.includes("axioms only")&&A.type_audit_qualification.includes("no separate type-print"),{qualification:A.type_audit_qualification});
 check("scope.original-runtime-identity",M.compiler_sha256===RP.runtime.compiler_sha256&&M.checker_sha256===RP.runtime.checker_sha256&&M.checker_commit===RP.runtime.checker_commit&&A.compiler_sha256===M.compiler_sha256&&A.checker_sha256===M.checker_sha256,{runtime:RP.runtime});
 check("scope.native-target-plan",eq(N.target_order,[module])&&N.modules[module].sha256===A.source.sha256&&N.modules[module].bytes===A.source.bytes&&eq(N.modules[module].endpoints,[endpoint])&&eq(N.native_input,O.accepted_parent),{module:N.modules[module]});
 check("scope.parent-identities",pinEq(A.accepted_inputs.map,F.CROP_MAP.pin)&&pinEq(A.accepted_inputs.receipt,F.CROP_RECEIPT.pin)&&pinEq(A.accepted_inputs.plan,F.EXACT_CROP623_PLAN.pin)&&pinEq(A.accepted_inputs.root_admission,F.ACCEPTED_CROP_ROOT.pin)&&pinEq(A.accepted_inputs.complete_required,F.COMPLETE_REQUIRED.pin),{pairs:A.accepted_inputs.pairs,required:A.accepted_inputs.required_project_suppliers});
 check("scope.single-admitted-parent",Object.keys(C).length===623&&Object.keys(M.verified_import_bindings).length===623&&!(module in C)&&A.accepted_inputs.kind==="EXACT_ORIGINAL622_PLUS_ACCEPTED_CROP", {pairs:Object.keys(C).length});
 for(const [name,record]of Object.entries(C))check("parent.complete."+name,eq(record,M.verified_import_bindings[name]),{source_sha256:record.source_sha256,object_sha256:record.object_sha256});
 check("scope.no-reproof",M.existing_pairs_compilation===false&&M.existing_pairs_replay===false&&A.existing_proof_rebuilds===0&&A.existing_proof_replays===0&&S.output_specification.new_mathematical_results===0&&S.output_specification.source_object_copy_only===true,{});
 const visited=new Set(),tools=new Set();function visit(name){if(visited.has(name)||tools.has(name))return;if(!C[name]){tools.add(name);return;}visited.add(name);for(const dep of C[name].imports)visit(dep);}
 for(const dep of N.modules[module].imports)visit(dep);
 check("dependencies.transitive-exact",visited.size===101&&eq([...visited].sort(),D.transitive_closure)&&eq([...tools].sort(),D.toolchain_imports),{count:visited.size,toolchain:[...tools].sort()});
 check("dependencies.no-toolchain-shadow",[...tools].every(x=>!(x in C))&&R.pending_provider_records===0&&R.complete_required_records===101&&R.original_required_records===100&&R.accepted_crop_records===1,{});
 check("dependencies.same-authority",R.records.length===101&&eq(D.complete_required_records.map(x=>x.module).sort(),[...visited].sort()),{count:R.records.length});
 const committed=Pub.files.slice(W.committed_file_slice.start_inclusive,W.committed_file_slice.end_exclusive);
 const published=new Map(committed.map(x=>[x.path,x]));
 const authorityRecords=new Map(R.records.map(x=>[x.module,x]));
 for(const name of [...visited].sort()){
  const d=D.complete_required_records.find(x=>x.module===name),a=authorityRecords.get(name);
  check("dependency.record."+name,eq(d,a)&&eq(d.complete_accepted_record,C[name]),{});
  for(const kind of ["source","object"]){
   const row=d[kind+"_original"],actual=published.get(row.path);
   check("dependency."+kind+"."+name,!!actual&&actual.git_blob_sha===row.git_blob_sha&&actual.sha256===row.sha256&&actual.bytes===row.bytes&&row.sha256===C[name][kind+"_sha256"]&&committed[row.ordinal]?.path===row.path,{path:row.path,git_blob:row.git_blob_sha});
  }
 }
 check("scope.future-output-null",S.output_specification.actual_map===null&&S.output_specification.actual_receipt===null&&S.output_specification.actual_packed_transport===null&&S.output_specification.pairs===624&&S.output_specification.new_pair_count===1&&eq(S.output_specification.excluded_target_order,[])&&eq(S.output_specification.unaccepted_objects,{}),{pairs:624});
 check("scope.parent-resource-identity",eq(O.limits,V("BASELINE_OUTER").limits)&&eq(RP.runtime,V("BASELINE_RESULT_PLAN").runtime)&&eq(RP.limits,V("BASELINE_RESULT_PLAN").limits)&&eq(RP.storage,V("BASELINE_RESULT_PLAN").storage),{limits:O.limits});
 const pack=V("NATIVE_PACKER_RECEIPT"),gm=V("NATIVE_GATE_MANIFEST"),np=pack.native_source_packet;
 const targets=Object.fromEntries(M.completed_targets.map(name=>[name,{source_sha256:M.targets[name].source_sha256,object_sha256:M.targets[name].object_sha256,receipt_sha256:F.NATIVE_TARGET.pin.sha256}]));
 const reconstructed={...pack.outer_zip,gate_prefix:"gate",gate_manifest:"gate/artifact_files.json",gate_manifest_sha256:F.NATIVE_GATE_MANIFEST.pin.sha256,gate_manifest_entries:Object.keys(gm).length,execution_sha256:F.NATIVE_MASTER.pin.sha256,source_plan_sha256:M.source_plan_sha256,master_status:M.status,source_commit:M.source_commit,baseline_intake_prefix:null,baseline_intake_receipt_sha256:N.native_input.intake_receipt_sha256,baseline_modules_sha256:N.native_input.modules_sha256,baseline_pair_count:N.native_input.pairs,accepted_target_order:M.completed_targets,accepted_targets:targets,accepted_pair_count:N.native_input.pairs+M.completed_targets.length,execution_mode:"native",native_run_id:M.native_run_id,source_tree:M.source_tree,native_context_sha256:M.native_context_sha256,baseline_source_plan_sha256:N.native_input.source_plan_sha256,native_source_packet:np};
 const reconstructedText=JSON.stringify(reconstructed,null,2)+"\n";
 let crc=0xffffffff;for(const b of H.utf8(reconstructedText)){crc^=b;for(let n=0;n<8;n++)crc=(crc>>>1)^((crc&1)?0xedb88320:0);}crc=(crc^0xffffffff)>>>0;
 const reco=V("RECONSTRUCTION");
 check("reconstruction.full-packer-span",F.NATIVE_PACKER_SOURCE.text.includes(reco.source_span),{span_sha256:H.sha256(reco.source_span)});
 check("reconstruction.full-exact-bytes",reconstructedText===F.TRANSPORT.text&&pinEq(G.textPin(reconstructedText),reco.reconstructed)&&eq(reconstructed,RP.transport_artifact),{computed:G.textPin(reconstructedText)});
 check("reconstruction.original-crc-and-binding",crc===4158530308&&crc===reco.original_zip_crc32&&pack.transport_artifact.sha256===F.TRANSPORT.pin.sha256&&pack.transport_artifact.bytes===2123,{crc32:crc});
 for(const [k,path]of [["manifest","native_source/manifest.json"],["bundle","native_source/native_source.bundle"],["delta","native_source/source_delta.zip"]]){
  const member=V("NATIVE_PACKET_FILES").members_excluding_this_manifest[path];
  check("reconstruction.packet-"+k,member.bytes===np[k+"_bytes"]&&member.sha256===np[k+"_sha256"],{path,...member});
 }
 check("original.partial-exact",Pub.status==="FAILED_PRESERVE_ORIGINAL_ATTEMPT_NO_RETRY"&&Pub.failed_api_request.status===401&&Pub.files.length===1953&&committed.length===1950&&W.entry_count===1950&&reco.prepared_unflushed.length===3,{status:Pub.status,committed:committed.length,prepared:Pub.files.length});
 check("original.three-unflushed-distinct",eq(reco.prepared_unflushed.map(x=>({path:x.path,git_blob_sha:x.git_blob_sha,bytes:x.bytes,sha256:x.sha256,origin:x.origin})),Pub.files.slice(1950)),{});
 check("original.no-uncreated-input-selection",!Object.keys(V("CHECKOUT").bindings).some(p=>p.endsWith("/native_source/manifest.json")||p.endsWith("/native_source/source_delta.zip"))&&V("CHECKOUT").unprocessed_original_transport_not_required_at_runtime===true,{});
 const obs=V("CURRENT_ORIGINAL_DIRECTORY").historical_first_collector_directory_observation,rows=obs.members;
 const names=new Set(),sum=rows.reduce((n,r)=>n+r.bytes,0),max=Math.max(...rows.filter(x=>!x.directory).map(x=>x.bytes));
 check("archive.full-directory",rows.length===1922&&sum===298312428&&max===39635184&&obs.member_count===1922&&obs.expanded_bytes===sum,{members:rows.length,expanded:sum,max});
 for(const [i,r]of rows.entries()){
  const split=r.name.replace(/\/$/,"").split("/"),mode=parseInt(r.original_zip_mode.replace(/^0o/,""),8);
  const safe=!r.name.startsWith("/")&&!r.name.includes("\\")&&!r.name.includes("\0")&&split.every(x=>x!==""&&x!=="."&&x!=="..")&&!names.has(r.name);
  names.add(r.name);
  check("archive.member."+i,safe&&Number.isSafeInteger(r.bytes)&&r.bytes>=0&&(r.directory?(mode&0o170000)===0o040000&&r.bytes===0:(mode&0o170000)===0o100000&&r.bytes<=64*1024**2),{name:r.name,bytes:r.bytes});
 }
 check("archive.outer-authority",outerParts.value.archive_bytes===113072618&&outerParts.value.archive_sha256===obs.archive_sha256&&outerParts.value.artifact_id===18006919212&&outerParts.value.recompression===false&&outerParts.value.parts.length===27&&pinEq(outerParts.pin,V("CURRENT_ORIGINAL_DIRECTORY").archive_manifest),{pin:outerParts.pin});
 for(const [i,part]of outerParts.value.parts.entries()){
  const p=published.get(part.path);
  check("archive.part."+i,part.offset===i*4194304&&part.bytes===Math.min(4194304,113072618-part.offset)&&part.path===px+"/original_archives/18006919212/part-"+String(i).padStart(3,"0")+".bin"&&p&&p.git_blob_sha===part.git_blob_sha&&p.sha256===part.sha256&&p.bytes===part.bytes,{path:part.path,bytes:part.bytes,git_blob:part.git_blob_sha});
 }
 const selected=V("CURRENT_ORIGINAL_DIRECTORY").selected_member,match=rows.filter(x=>x.name==="result_packet/native_result.zip");
 check("archive.unique-result-member",match.length===1&&["bytes","compressed_bytes","crc32","directory","name","original_zip_mode"].every(k=>eq(match[0][k],selected[k]))&&selected.bytes===27480927&&selected.compressed_bytes===27121103&&selected.crc32===1360236432&&selected.sha256===pack.outer_zip.sha256&&selected.bytes===pack.outer_zip.bytes,{member:selected.name,bytes:selected.bytes});
 const asmGuards=["observation['member_count']==1922 and observation['expanded_bytes']==298312428","len(infos)==len(set(names))==1922","sum(info.file_size for info in infos)==298312428<=EXPANDED_CAP","observed==observation['members']","not info.flag_bits&1","resource.RLIMIT_AS,(512*1024**2,512*1024**2)","part_git.hexdigest()==binding['git_blob_sha']","for path in [out,receipt,archive,partial,member_partial]","assert not os.path.lexists(path)"];
 for(const g of asmGuards)check("archive.guard."+g,as.includes(g),{guard:g});
 const wfGuards=["sparse-checkout-cone-mode: false","persist-credentials: false","assert os.environ['GITHUB_RUN_ATTEMPT']=='1'","assert os.environ['GITHUB_EVENT_NAME']=='push'","assert os.environ['GITHUB_JOB']=='original-prefix-intake'","path: e8-prefix-clock-after-crop623-intake01-source","timeout --signal=TERM --kill-after=30s 90s python3","timeout --signal=TERM --kill-after=30s 3660s python3","all(d[k]=='success' for k in ['RECONSTRUCT_OUTCOME','RESTORE_OUTCOME','INTAKE_OUTCOME','PACK_OUTCOME'])","proof_actions=0,runtime_downloads=0","original_prefix_clock_native_retried=False"];
 for(const g of wfGuards)check("workflow.guard."+g,wf.includes(g),{guard:g});
 for(const phase of ["RECONSTRUCT","RESTORE","INTAKE","PACK","ARCHIVE","RECEIPT"])check("workflow.final."+phase,wf.includes('test "$'+phase+'_OUTCOME" = success'),{phase});
 const ids=["reconstruct","restore","intake","pack","archive","terminal","receipt_archive"].map(s=>wf.indexOf("        id: "+s+"\n"));
 check("workflow.phase-order",ids.every(x=>x>=0)&&ids.every((x,i)=>i===0||x>ids[i-1]),{positions:ids});
 check("workflow.fixed-plan",wf.includes(F.CURRENT_OUTER_PLAN.pin.sha256)&&wf.includes("assert hashlib.sha256(source.read_bytes()).hexdigest()==runner['sha256']")&&wf.includes("assert hashlib.sha256(helper.read_bytes()).hexdigest()==parts['sha256']"),{plan:F.CURRENT_OUTER_PLAN.pin});
 const audit=V("ARCHIVE_AUDIT"),bindings=V("ORIGINAL_BINDING");
 check("original.custody-reuse",pinEq(S.original_custody.publication,F.ORIGINAL_PUBLICATION.pin)&&pinEq(S.original_custody.binding,F.ORIGINAL_BINDING.pin)&&pinEq(S.original_custody.whole,F.ORIGINAL_WHOLE_MANIFEST.pin)&&pinEq(S.original_custody.archive_audit,F.ARCHIVE_AUDIT.pin)&&audit.binary_reads===0&&audit.original_requests===0,{whole:W.subtree});
 return{schema:"p196.prefix-clock-crop624.independent-scope.v1",check_count:checks.length,passed:checks.filter(x=>x.status==="PASS").length,failed:checks.filter(x=>x.status==="FAIL").length,checks,reconstructed_transport:{text:reconstructedText,pin:G.textPin(reconstructedText),crc32:crc},derived_closure:[...visited].sort()};
};
  const candidate=function verifyPrefixCandidate(F,meta,outerParts,H,G){
 const checks=[],eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b)),check=(id,ok,detail={})=>checks.push({id,status:ok?"PASS":"FAIL",detail});
 const P=F.SOURCE_PACKET.value,C=F.CHECKOUT.value,O=F.CURRENT_OUTER_PLAN.value,B=F.BASELINE_OUTER.value;
 const norm=e=>({path:e.path,mode:e.mode,type:e.type,sha:e.sha}),norms=es=>es.map(norm).sort((a,b)=>a.path.localeCompare(b.path));
 function resolve(root,path){let sha=root;for(const [i,name]of path.split("/").entries()){const t=meta.trees[sha];if(!t)return{exists:false,missing_tree:sha};const e=t.tree.find(x=>x.path===name);if(!e)return{exists:false};if(i===path.split("/").length-1)return{exists:true,entry:e};if(e.type!=="tree")return{exists:false};sha=e.sha;}return{exists:false};}
 for(const [sha,t]of Object.entries(meta.trees))check("tree.canonical."+sha,t.sha===sha&&t.truncated!==true&&G.treeHash(t.tree)===sha,{entries:t.tree.length});
 const cm=meta.commits;
 check("commit.candidate",cm.candidate.sha==="af06c3c2ca5438f7d5eafce558083512c27d6be5"&&cm.candidate.tree.sha===meta.predicted_root&&eq(cm.candidate.parents.map(x=>x.sha),[P.fixed_parent.commit]),{candidate:cm.candidate.sha,tree:cm.candidate.tree.sha});
 check("commit.parent",cm.parent.sha===P.fixed_parent.commit&&cm.parent.tree.sha===P.fixed_parent.tree,{parent:cm.parent.sha,tree:cm.parent.tree.sha});
 check("commit.executed-baseline",cm.baseline.sha==="34366a32808be1ea14271829882a93a09d7a5c8a"&&cm.baseline.tree.sha==="a75e5c0a21812444e980b659513a64b70f12d07a",{baseline:cm.baseline.sha,tree:cm.baseline.tree.sha});
 const additions=P.members.map(x=>({path:x.path,mode:"100644",type:"blob",sha:x.git_blob}));
 for(const r of["SOURCE_PACKET","CORE_INVENTORY"])additions.push({path:F[r].path,mode:"100644",type:"blob",sha:F[r].pin.git_blob});
 additions.push({path:P.complete_original_subtree.path,mode:"040000",type:"tree",sha:P.complete_original_subtree.sha});
 check("overlay.exact-declared-additions",additions.length===64&&new Set(additions.map(x=>x.path)).size===64&&eq(norms(additions),norms(meta.additions))&&eq(norms(additions),norms(F.PREDICTION.value.additions)),{ordinary:62,opaque:1,subtree:1});
 for(const n of meta.predicted_nodes){
  const before=n.before_sha?meta.trees[n.before_sha].tree:[],after=meta.trees[n.after_sha].tree;
  const bm=new Map(before.map(x=>[x.path,x])),am=new Map(after.map(x=>[x.path,x]));
  const changed=[...new Set([...bm.keys(),...am.keys()])].filter(k=>!eq(bm.get(k)&&norm(bm.get(k)),am.get(k)&&norm(am.get(k)))).sort();
  check("overlay.node."+n.directory,eq(norms(before),norms(n.before_entries))&&eq(norms(after),norms(n.expected_entries))&&eq(changed,n.changed_children)&&before.every(x=>am.has(x.path)),{before:n.before_sha,after:n.after_sha,changed});
  for(const name of n.changed_children){
   const path=n.directory?n.directory+"/"+name:name,a=additions.find(x=>x.path===path);
   check("overlay.child."+path,a?(!bm.has(name)&&eq(norm(am.get(name)),{...a,path:name})):(am.get(name)?.type==="tree"&&meta.predicted_nodes.some(x=>x.directory===path&&x.after_sha===am.get(name).sha)),{kind:a?.type??"derived-directory"});
  }
 }
 check("overlay.changed-node-count",meta.predicted_nodes.length===19&&meta.predicted_root===cm.candidate.tree.sha, {count:meta.predicted_nodes.length,root:meta.predicted_root});
 for(const a of additions){
  const resolved=resolve(meta.predicted_root,a.path);
  check("overlay.added."+a.path,resolved.exists&&resolved.entry.sha===a.sha&&resolved.entry.mode===a.mode&&resolved.entry.type===a.type,{sha:a.sha,type:a.type});
 }
 const inv=F.CORE_INVENTORY.value;
 check("overlay.core-inventory",inv.ordinary.length===60&&inv.opaque_aliases.length===1&&inv.subtree_aliases.length===1&&P.members.every(m=>m.opaque?inv.opaque_aliases.some(x=>x.path===m.path&&x.pin.git_blob===m.git_blob):inv.ordinary.some(x=>x.path===m.path&&x.pin.git_blob===m.git_blob)),{ordinary:inv.ordinary.length});
 const sparse=F.CURRENT_WORKFLOW.text.split("          sparse-checkout: |\n")[1].split("          sparse-checkout-cone-mode:")[0].trim().split("\n").map(s=>s.trim().replace(/^\//,""));
 check("checkout.exact-selector",new Set(sparse).size===118&&eq([...sparse].sort(),[...C.paths].sort())&&eq(Object.keys(C.bindings).sort(),[...C.paths].sort()),{paths:sparse.length});
 const pub=new Map(F.ORIGINAL_PUBLICATION.value.files.slice(0,1950).map(x=>[x.path,x]));
 for(const path of C.paths){
  const b=C.bindings[path],r=resolve(meta.predicted_root,path),expected=b.pin??{git_blob:b.git_blob,bytes:b.bytes};
  check("checkout.binding."+path,r.exists&&r.entry.type==="blob"&&r.entry.mode==="100644"&&r.entry.sha===expected.git_blob&&r.entry.size===expected.bytes,{kind:b.kind,sha:r.entry?.sha,size:r.entry?.size});
  if(b.kind==="EXACT_FIXED_PARENT_LEAF"){const p=resolve(P.fixed_parent.tree,path);check("checkout.parent."+path,p.exists&&eq(norm(p.entry),norm(r.entry)),{});}
  if(b.kind==="EXACT_ORIGINAL_SUBTREE_ALIAS_LEAF"){const p=pub.get(path);check("checkout.original."+path,!!p&&p.git_blob_sha===r.entry?.sha&&p.bytes===r.entry?.size,{ordinal:F.ORIGINAL_PUBLICATION.value.files.findIndex(x=>x.path===path)});}
  if(b.kind==="NEW_DIRECT_ALIAS")check("checkout.new."+path,additions.some(a=>a.path===path&&a.sha===r.entry?.sha),{opaque:b.opaque??false});
 }
 const descriptors=[O.runner,...Object.values(O.helpers),...Object.values(O.approvals),O.source.bundle,O.original_intake.plan,O.result_intake.plan,O.artifacts.base.parts_manifest,O.artifacts.delta.parts_manifest,O.artifacts.original_result.outer_manifest,O.artifacts.original_result.directory,{path:O.result_intake.controller_path,bytes:O.result_intake.controller_bytes,sha256:O.result_intake.controller_sha256}];
 const bodies=new Map(Object.values(F).map(x=>[x.pin.git_blob,x]));
 bodies.set(outerParts.pin.git_blob,outerParts);
 for(const d of descriptors){
  const r=resolve(meta.predicted_root,d.path),f=r.exists?bodies.get(r.entry.sha):undefined;
  check("checkout.descriptor."+d.path,C.paths.includes(d.path)&&r.exists&&r.entry.size===d.bytes&&(f?f.pin.sha256===d.sha256:(d.path===O.source.bundle.path&&r.entry.sha==="6bf7dd9b32ef3ec2a2296856a0e46740c8c1a2c3")), {bytes:d.bytes,opaque:!f});
 }
 const parts=[...F.BASE_PARTS_MANIFEST.value.parts.map(p=>({...p,path:O.artifacts.base.parts_manifest.path.replace(/[^/]+$/,"")+p.path})),...F.CROP_PARTS_MANIFEST.value.parts,...outerParts.value.parts];
 for(const p of parts){const r=resolve(meta.predicted_root,p.path);check("checkout.part."+p.path,C.paths.includes(p.path)&&r.exists&&r.entry.size===p.bytes&&(!p.git_blob_sha||p.git_blob_sha===r.entry.sha),{bytes:p.bytes,git_blob:r.entry?.sha});}
 const retainedReceipt=F.CROP_PARTS_MANIFEST.value.original_member_path.replace(/[^/]+$/,"")+"PACK_RECEIPT.json";
 const consumers=new Set([retainedReceipt,P.workflow,O.runner.path.replace(/hosted_prefix_intake.py$/,"plan.json"),...descriptors.map(x=>x.path),...parts.map(x=>x.path)]);
 check("checkout.retained-parent-receipt",F.BASELINE_WORKFLOW.text.includes("/"+retainedReceipt)&&C.paths.includes(retainedReceipt),{path:retainedReceipt,purpose:"Unchanged retained original Crop pack receipt; not a new proof action."});
 check("checkout.complete-consumer-set",consumers.size===118&&eq([...consumers].sort(),[...C.paths].sort()),{count:consumers.size});
 check("checkout.generated-results",C.generated_not_sparse_selected.length===2&&C.generated_not_sparse_selected.every(d=>!C.paths.includes(d.path))&&meta.unflushed.every(x=>!x.exists),{generated:C.generated_not_sparse_selected.map(x=>x.path),unflushed:meta.unflushed.map(x=>({path:x.path,exists:x.exists}))});
 const baselineExpected=[{path:B.runner.path,sha:F.BASELINE_WRAPPER.pin.git_blob},{path:B.workflow_path,sha:F.BASELINE_WORKFLOW.pin.git_blob},{path:B.result_intake.plan.path,sha:F.BASELINE_RESULT_PLAN.pin.git_blob},{path:"research/ci/e8_four_edge_after_crop623_intake01_v1/plan.json",sha:F.BASELINE_OUTER.pin.git_blob},{path:B.result_intake.controller_path,sha:F.UNCHANGED_CURRENT_DF79_INTAKE.pin.git_blob}];
 for(const d of Object.values(B.helpers)){const f=Object.values(F).find(f=>f.pin.sha256===d.sha256&&f.pin.bytes===d.bytes);baselineExpected.push({path:d.path,sha:f?.pin.git_blob});}
 for(const d of baselineExpected){const r=resolve(cm.baseline.tree.sha,d.path);check("baseline.executed."+d.path,!!d.sha&&r.exists&&r.entry.sha===d.sha,{sha:d.sha});}
 check("graft.exact-original-root",meta.graft.exists&&meta.graft.entry.type==="tree"&&meta.graft.entry.sha===P.complete_original_subtree.sha&&F.ORIGINAL_WHOLE_MANIFEST.value.subtree.git_tree===P.complete_original_subtree.sha&&F.ORIGINAL_WHOLE_MANIFEST.value.entry_count===1950,{sha:P.complete_original_subtree.sha,files:1950});
 return{schema:"p196.prefix-clock-crop624.independent-candidate-checkout.v1",check_count:checks.length,passed:checks.filter(x=>x.status==="PASS").length,failed:checks.filter(x=>x.status==="FAIL").length,checks};
};
  const custody=function verifyPrefixCustody(F,meta,extra,H,G){
 const checks=[],eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b)),check=(id,ok,detail={})=>checks.push({id,status:ok?"PASS":"FAIL",detail});
 const pinEq=(a,b)=>a.git_blob===b.git_blob&&a.sha256===b.sha256&&a.bytes===b.bytes;
 const man=extra.manifest.value,cu=extra.custody.value,h=extra.handoff.value,old=extra.historical_handoff.value,cor=extra.correction.value,rb=extra.readback.value,pub=extra.publication.value,cf=extra.closure;
 check("custody.author-total",man.files.length===67&&man.ordinary_file_count===67&&man.unique_ordinary_payloads===67&&man.total_ordinary_bytes===15269846&&new Set(man.files.map(f=>f.pin.git_blob)).size===67&&man.files.reduce((n,f)=>n+f.pin.bytes,0)===15269846,{count:67,bytes:15269846});
 for(const row of man.files){
  const f=F[row.role],record=rb.records.find(x=>x.role===row.role);
  check("custody.full-payload."+row.role,!!f&&f.path===row.path&&pinEq(f.pin,row.pin)&&f.full_readback===true,{path:row.path,pin:row.pin});
  check("custody.author-readback."+row.role,!!record&&record.path===row.path&&pinEq(record.pin,row.pin)&&record.full_readback===true&&record.result==="PASS",{});
 }
 check("custody.exact-subject",cu.candidate===meta.commits.candidate.sha&&cu.tree===meta.predicted_root&&cu.parent===meta.commits.parent.sha&&man.candidate===cu.candidate&&man.tree===cu.tree&&man.parent===cu.parent,{candidate:cu.candidate,tree:cu.tree});
 for(const [key,pin]of Object.entries({source_packet:F.SOURCE_PACKET.pin,author:F.AUTHOR.pin,whole:F.WHOLE.pin,manifest:extra.manifest.pin,readback:extra.readback.pin}))check("custody.binding."+key,pinEq(cu[key],pin),{pin});
 check("custody.nonactivation",cu.actual_map624===null&&cu.activation===null&&cu.runtime_invoked===false&&cu.root_owns_activation===true&&h.root_retains_activation===true&&Object.values(cu.actions).every(x=>x===0),{});
 check("custody.hand-off-fixed-control",h.candidate.commit===cu.candidate&&h.candidate.tree===cu.tree&&pinEq(h.packet,F.SOURCE_PACKET.pin)&&pinEq(h.api,F.API.pin)&&pinEq(h.inverse,F.INVERSE.pin)&&pinEq(h.manifest,extra.manifest.pin)&&pinEq(h.custody,extra.custody.pin),{});
 check("custody.original-readback-count",rb.file_count===67&&rb.total_bytes===15269846&&rb.identity_checks===201&&rb.opaque_body_reads===0,{});
 for(let i=0;i<3;i++)check("custody.part-receipt."+i,pinEq(cf["readback"+i].pin,rb.part_receipts[i]),{pin:cf["readback"+i].pin});
 const keys=[...new Set([...Object.keys(old),...Object.keys(h)])].filter(k=>!eq(old[k],h[k])).sort();
 check("metadata.handoff-exact-four-roots",eq(keys,["handoff_metadata_correction","historical_handoff","original_source_tuple","source_and_object"]),{keys});
 check("metadata.historical-source-tuple",eq(old.source_and_object,cor.root_changes[0].before)&&eq(h.source_and_object,cor.root_changes[0].after)&&eq(h.original_source_tuple,cor.root_changes[1].after)&&eq(h.original_source_tuple,F.ACCEPTED_PREFIX_ROOT.value.original_source),{});
 check("metadata.current-source-object",pinEq(h.source_and_object.source,F.ACCEPTED_SOURCE.pin)&&pinEq(h.source_and_object.object,F.ACCEPTED_PREFIX_ROOT.value.object)&&pinEq(h.source_and_object.root_acceptance,F.ACCEPTED_PREFIX_ROOT.pin),h.source_and_object);
 check("metadata.correction-authority",pinEq(h.handoff_metadata_correction,extra.correction.pin)&&pinEq(h.historical_handoff,extra.historical_handoff.pin)&&cor.candidate_change===false&&cor.executable_change===false&&cor.source_change===false&&cor.scope_change===false,{});
 check("closure.commit",cf.commit.sha===pub.detached_commit&&cf.commit.tree.sha===pub.detached_tree&&eq(cf.commit.parents.map(x=>x.sha),[cu.candidate])&&pub.candidate===cu.candidate&&pub.sole_parent===cu.candidate,{commit:cf.commit.sha,tree:cf.commit.tree.sha});
 check("closure.evidence-only",pub.additions.length===11&&pub.additions.every(x=>x.path.startsWith("research/checkpoints/e8-prefix-clock-after-crop623-intake01-v1/evidence/"))&&pub.source_and_control_bytes_unchanged_from_candidate===true&&pub.ref_actions===0&&pub.runtime===false,{count:pub.additions.length});
 const norm=e=>({path:e.path,mode:e.mode,type:e.type,sha:e.sha}),norms=es=>es.map(norm).sort((a,b)=>a.path.localeCompare(b.path));
 const fresh=new Map(pub.complete_fresh_nodes.map((x,i)=>[x.directory,cf["node"+i]]));
 for(const n of pub.complete_prediction.nodes){
  const actual=fresh.get(n.directory),before=meta.trees[n.before_sha]?.tree??n.before_entries;
  check("closure.node."+n.directory,actual&&actual.sha===n.after_sha&&G.treeHash(actual.tree)===actual.sha&&eq(norms(actual.tree),norms(n.after_entries))&&eq(norms(before),norms(n.before_entries)),{before:n.before_sha,after:n.after_sha});
 }
 for(const a of pub.additions){
  const dir=a.path.slice(0,a.path.lastIndexOf("/")),name=a.path.slice(a.path.lastIndexOf("/")+1),tree=fresh.get(dir),entry=tree?.tree.find(x=>x.path===name);
  check("closure.leaf."+name,entry?.sha===a.sha&&entry.mode==="100644"&&entry.type==="blob",{path:a.path,sha:a.sha});
 }
 check("closure.readback-pin",pinEq(h.detached.publication,extra.publication.pin),{publication:extra.publication.pin});
 const p=extra.crop_receipt.value;
 check("checkout.retained-crop-receipt",extra.crop_receipt.pin.sha256===F.CROP_PARTS_MANIFEST.value.pack_receipt_binding.pack_receipt.sha256&&extra.crop_receipt.pin.bytes===1326&&p.status==="EXACT_DELTA_CONTENT_TRANSPORT_PACK_PASS"&&eq(p.accepted_input,F.CURRENT_OUTER_PLAN.value.accepted_parent),{pin:extra.crop_receipt.pin});
 return{schema:"p196.prefix-clock-crop624.independent-full-custody.v1",check_count:checks.length,passed:checks.filter(x=>x.status==="PASS").length,failed:checks.filter(x=>x.status==="FAIL").length,checks};
};
  const suites=[["Derivation",derivations(F,H,G)],["Scope",scope(F,outer,H,G)],["Tree",candidate(F,meta,outer,H,G)],["Custody",custody(F,meta,extra,H,G)]];
  const expected=(await get(fixed.checks)).value;
  const checks=suites.flatMap(([suite,r])=>r.checks.map(c=>({suite,...c})));
  if(!eq(checks,expected.checks))throw Error("Reproduced checks differ");
  const failed=checks.filter(x=>x.status!=="PASS");
  if(failed.length)throw Error("Independent review failed");
  return{schema:"p196.prefix-clock-crop624.independent-reproduction-result.v1",status:"PASS_ALL_SAVED_TEXT_CHECKS_REPRODUCED",candidate:expected.candidate,check_count:checks.length,failed:0,checks:fixed.checks,complete_ordinary_inputs:cache.size,original_acquisitions:0,opaque_reads:0,LOCAL_GETs:0,compiler:0,proof_replay:0,refs:0};
}
