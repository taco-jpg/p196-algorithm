"use strict";
function verifySevenAncestorIntakePreparation(files,U){
 const DS=makeStreamingDigests(),pin=s=>{const b=U.utf8encode(s),h=DS.gitCreate(b.length);DS.update(h,b);return {bytes:b.length,sha256:U.sha256(b),git_blob:DS.finish(h)};};
 const checks=[],C=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass)throw Error("PREPARATION_CHECK_FAILED_"+name);};
 const keys=["archive_stream","zip_reader","storage_review","core","binder","utilities","digests","inflate"];
 for(const k of keys){C("complete_source_"+k,typeof files[k]==="string"&&files[k].length>0);new Function(files[k]);C("javascript_syntax_"+k,true);}
 const E=JSON.parse(files.expected),T=JSON.parse(files.template),A=JSON.parse(files.original_acceptance),S=JSON.parse(files.original_scope),R=JSON.parse(files.source_review);
 C("fixed_original_binding",E.run===51877532942&&E.job===160388932250&&E.head==="9c54690b47d359abe2f0bbe40aa0cccc3b4d9e7e"&&E.artifact===17883099432&&E.archiveBytes===8296168&&E.archiveSHA==="59abfa0b943f42fcaf3bb835185bb084f33bbac4be370d9dc752847dfeddae78");
 C("original_acceptance_partition",A.accepted_modules===1&&A.accepted_endpoints===4&&A.native_process_count===3&&A.accepted_module.object.bytes===1325736&&A.accepted_module.object.sha256==="abddd9ff421e8b36dbb9f9fe1f2971c8ee0ac8d2ed71b371eb85a0a281a9e676");
 C("saved_original_full_bytes",["bytes","sha256","git_blob"].every(k=>pin(files.original_acceptance)[k]===E.original_acceptance_file[k]));
 C("frozen_scope_full_bytes",["bytes","sha256","git_blob"].every(k=>pin(files.original_scope)[k]===E.scope_file[k]));
 C("genuine_source_review_full_bytes",["bytes","sha256","git_blob"].every(k=>pin(files.source_review)[k]===E.source_api_review[k]));
 C("four_exact_public_types",Object.keys(E.full_public_types).length===4&&JSON.stringify(E.full_public_types)===JSON.stringify(R.full_public_types)&&JSON.stringify(E.full_expanded_types)===JSON.stringify(R.full_expanded_types));
 C("template_is_pending",T.schema==="p196-r95-original-standalone-module-intake-v1"&&T.status==="PENDING_ORIGINAL_BYTE_INTAKE"&&T.object===null&&T.intake_review===null&&T.archive.commit===null&&T.archive.path===null&&T.archive.git_blob===null&&T.original_artifact_metadata.raw_payload_status===null);
 C("one_selected_module",T.expected.module===E.module&&T.expected.endpoints.length===4&&S.targets.length===1&&S.new_native_stages===3&&S.old_module_count===7);
 C("selected_member_count_and_bound",E.required_members.length===24&&new Set(E.required_members).size===24&&E.object.bytes<=2097152);
 C("four_chunk_arithmetic",3*2097152+2004712===8296168);
 const parse=new Function(files.core+"\nreturn sevenAncestorObservedAxioms;")();
 C("synthetic_empty_axiom_output",JSON.stringify(parse("'Fixture.zero' does not depend on any axioms\n"))===JSON.stringify({"Fixture.zero":[]}));
 C("synthetic_standard_axiom_output",JSON.stringify(parse("'Fixture.dep' depends on axioms: [propext, Quot.sound]\n"))===JSON.stringify({"Fixture.dep":["Quot.sound","propext"]}));
 C("synthetic_mixed_axiom_output",Object.keys(parse("'Fixture.zero' does not depend on any axioms\n'Fixture.dep' depends on axioms: [propext]\n")).length===2);
 for(const [name,value] of [["unapproved","'Fixture.bad' depends on axioms: [sorryAx]\n"],["duplicate","'Fixture.bad' depends on axioms: [propext]\n'Fixture.bad' does not depend on any axioms\n"]]){
  let failed=false;try{parse(value);}catch{failed=true;}C("synthetic_reject_"+name,failed);
 }
 const a=files.baseline_zip,b=files.zip_reader;
 for(const name of ["append","finish","inflateSelected"]){
  const extract=s=>{const at=s.indexOf(" function "+name+"(");if(at<0)throw Error("Missing "+name);const next=s.indexOf("\n function ",at+1),last=s.indexOf("\n return {begin,append,finish,inflateSelected};",at);return s.slice(at,next<0?last:Math.min(next,last<0?next:last));};
  C("unchanged_bounded_zip_body_"+name,extract(a)===extract(b));
 }
 const bad=[];for(const m of files.storage_review.matchAll(/original_zip_chunk_count===([0-9]+)/g))if(m[1]!=="4")bad.push(m[0]);
 C("all_recorded_chunk_counts_four",bad.length===0&&files.storage_review.includes("K.chunk_count===4")&&files.storage_review.includes("K.chunks.length===4"));
 return {schema:"p196-seven-ancestor-intake-preparation-checks-v1",status:"STATIC_PREPARATION_CHECKS_PASS",checks_passed:checks.length,checks_failed:0,checks,source_pins:Object.fromEntries(keys.map(k=>[k,pin(files[k])])),original_data_core_invocations:0,original_artifact_endpoint_requests:0,original_job_log_endpoint_requests:0,carrier_chunk_requests:0,proof_native_commands:0,qualification:"JavaScript syntax, immutable prepared input bindings and synthetic axiom-parser fixtures only; no original carrier bytes or original-data core were consumed."};
}
