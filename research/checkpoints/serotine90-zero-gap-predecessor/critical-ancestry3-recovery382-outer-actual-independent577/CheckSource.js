function checkRecovery382OuterActualSource(I,U){
 const checks=[],req=(x,m)=>{if(!x)throw Error("Independent recovery382 source: "+m);checks.push(m);};
 const same=(a,b,m)=>req(U.equalLosslessValues(a,b),m);
 const norm=r=>({bytes:r.bytes===undefined?r.size:r.bytes,computed_git_blob:r.computed_git_blob||r.git_blob,sha256:r.sha256});
 function auth(p,label,pin){req(p&&typeof p.body==="string"&&p.record,"Complete body "+label);const id=U.rawIdentity(U.utf8Encode(p.body,33554432));same(id,norm(p.record),"Complete byte identity "+label);if(pin)req(id.computed_git_blob===pin,"Exact Git pin "+label);return p.body;}
 const json=(p,l,pin)=>JSON.parse(auth(p,l,pin));
 const has=(s,p,l)=>req(s.includes(p),l);
 function span(s,a,b){const x=s.indexOf(a),y=s.indexOf(b,x+a.length);req(x>=0&&y>x,"Bounded source span "+a.slice(0,42));return s.slice(x,y);}
 req(I.schema==="p196-critical-ancestry3-recovery382-outer-actual-independent-source-input-v1","Independent input schema");
 auth(I.utility,"utility","1d78ea55b85fed2cc301e3a398b0a5569ad07dfa");
 const idx=json(I.roots.author_index,"author index","2b85623008a83e820a1861633eb1f5b7c145c1e7");
 const ci=json(I.roots.construction_input,"author whole input","c41221300827a3820594ebe0df83f9631e9e4caa");
 const made=json(I.roots.construction,"whole construction and inverse","29174cafd0467661aef4981de6c7536dcaada1b5");
 const contract=json(I.roots.contract,"contract","31786c7fa5c22db97ea376a35c1c1d631a14558d");
 const recipe=auth(I.roots.recipe,"recipe","150bbf7715079574e2fe2397b593908e72373509");
 const old=auth(ci.donor.verifier,"donor reader","4ec1576c5a5cd2885f1a337934ea539ddd0b77cb"),oldT=json(ci.donor.template,"donor template","05df98dcef47ee325938d434d3250458b8ff4e3a");
 const v=auth(made.selected.verifier,"selected reader","3187507f0daa94a16346f004d53f301c4b65ce14"),t=json(made.selected.template,"selected template","3ca96385e256da77028b518a10cda12ad8814899");
 const h=auth(ci.selected.host,"producer host","668acaa30f51b7e12c020fe462eb2c4083573fca"),s=json(ci.selected.spec,"producer spec","5870895794fe8d7ee87c2cf4cfafd06f0b2844c4");
 const w=auth(ci.selected.workflow,"workflow","6eaf96aafd7e39947a6d10298bd6e2209ec10613"),ia=json(ci.selected.inactive,"inactive activation","9a9dcafa6cbb39c4821767f15fbeacf9ff99fbf9");
 const a=json(ci.selected.authority,"current382 authority","1f36b0b7f3e91886736463ee4543e095d1b9e8ef");
 const nv=auth(ci.selected.native_verifier,"matching native reader","92400fc6039ab48719b88249a80676694a5c2c09"),nt=json(ci.selected.native_template,"matching native template","17ee5ee65895259c1e61bf220f4b5ca355e9bded");
 const ab=auth(ci.authority_block,"authority insertion","eb2c8635718e616972d0f6df168044ad3f32ea14");
 auth(ci.builder,"Root builder retained, not called","dc16b1f3c22780f6a856729a6b585357664b61ce");auth(ci.utility,"author utility","1d78ea55b85fed2cc301e3a398b0a5569ad07dfa");
 req(made.status==="PASS_SOURCE_CONSTRUCTION_ACTUAL_UNINVOKED"&&made.check_count===86&&made.checks.length===86,"Preserve original first-call86 without rerun");
 for(const k of ["actual_reader_invocations","native_invocations","decoder_invocations","provider_requests"])req(made[k]===0,"Author preserved zero "+k);
 req(made.mathematical_admission===false,"Author no admission");
 req(made.inverse.pairs.length===2&&made.inverse.stages.length===37,"Two complete pairs and37 positioned stages");
 for(const [i,role] of ["verifier","template"].entries()){same(made.inverse.pairs[i].before,ci.donor[role],"Whole pair before "+role);same(made.inverse.pairs[i].after,made.selected[role],"Whole pair after "+role);}
 let cur=old,positions=0;
 for(const [i,st] of made.inverse.stages.entries()){
  same(U.rawIdentity(U.utf8Encode(cur,33554432)),norm(st.before_record),"Stage"+i+" before identity");req(st.positions.length===1,"Stage"+i+" bounded single position");
  const before=cur;positions+=st.positions.length;
  for(const p of st.positions.slice().sort((a,b)=>b-a)){req(Number.isSafeInteger(p)&&p>=0&&cur.slice(p,p+st.before.length)===st.before,"Stage"+i+" exact forward span");cur=cur.slice(0,p)+st.after+cur.slice(p+st.before.length);}
  same(U.rawIdentity(U.utf8Encode(cur,33554432)),norm(st.after_record),"Stage"+i+" after identity");
  let back=cur;for(const p of st.positions.slice().sort((a,b)=>a-b)){req(back.slice(p,p+st.after.length)===st.after,"Stage"+i+" exact reverse span");back=back.slice(0,p)+st.before+back.slice(p+st.after.length);}
  req(back===before,"Stage"+i+" complete reversibility");
 }
 req(cur===v&&positions===37,"All37 stages yield exact selected reader");
 for(const st of made.inverse.stages.slice().reverse())for(const p of st.positions.slice().sort((a,b)=>a-b)){req(cur.slice(p,p+st.after.length)===st.after,"Whole reverse span "+st.label);cur=cur.slice(0,p)+st.before+cur.slice(p+st.after.length);}
 req(cur===old,"Whole reverse returns exact donor");
 new Function(v);req(true,"Syntax only; selected actual reader not invoked");
 const fixed=JSON.parse(v.split("\n").find(x=>x.startsWith("const FIXED=")).slice("const FIXED=".length,-1));
 same(Object.keys(fixed).sort(),Object.keys(t.fixed).sort(),"Exactly matched fixed role set");req(Object.keys(fixed).length===13,"13 complete fixed roles");
 for(const [k,p] of Object.entries(t.fixed)){auth(p,"fixed "+k);same(norm(p.record),norm(fixed[k]),"Literal fixed pin "+k);}
 for(const k of ["host_source","host_spec","host_workflow","inactive_activation","runtime_companion_authority"])same(t[k],t.fixed[k],"Complete duplicate role agrees "+k);
 for(const k of ["component_source","component_scope","component_binding_template","foundation_authority","prior_failure_authority","prior_failure_root","prior_failure_peer","runtime_companion_authority"])same(t.fixed[k],oldT.fixed[k],"Unchanged native/history role "+k);
 const nulls=["execution","runner_temp","os_defpath","terminal_jobs","original_log","activation","activation_delta","root_source_review","fresh_clearance","native_decoder","binding_decoder","artifacts_metadata_original","original_log_acquisition_requests","current_output_archive_body_requests","current_output_archive_bodies_held"];
 for(const k of nulls)req(t[k]===null,"Current unbound "+k);
 same(Object.entries(t).filter(([,x])=>x===null).map(([k])=>k).sort(),nulls.slice().sort(),"Exactly15 NULL current fields");
 req(Object.keys(nt.external_expected).length===22&&Object.values(nt.external_expected).every(x=>x===null)&&Object.keys(nt.raw_files).length===0,"22 NULL native externals and empty raw_files");
 same(norm(nt.fixed_recovery382_host_spec.record),norm(ci.selected.spec.record),"Native fixed current spec");same(norm(nt.fixed_recovery382_authority.record),norm(ci.selected.authority.record),"Native fixed current authority");
 const scope=JSON.parse(t.fixed.component_scope.body);same(JSON.parse(nt.fixed_scope.body),scope,"Whole native scope literal");
 const counts={fresh_modules:3,new_full_endpoints:6,explicit_arguments:27,source_compiles:3,same_object_replays:3,full_audit_files:3,native_stages:9,retained_parent_objects:1,retained_parent_context_files:2,new_fixed_source_audit_files:6,initial_context_objects:1,initial_context_files:8,final_context_objects:4,final_context_files:11,accepted_dependency_compiles:0,accepted_dependency_replays:0,accepted_dependency_audits:0};
 for(const [k,x] of Object.entries(counts))req(scope.counts[k]===x,"Exact scope "+k);
 same(s.native_group_caps,{wall_seconds:1200,cpu_seconds:1200},"Group1200 caps literal");same(s.native_prior_debits,{attempts:1,wall_seconds:154,cpu_seconds:141},"Prior1/154/141 unchanged");
 req(s.native_limits.virtual_memory_bytes===8589934592&&s.native_limits.one_cpu===true&&s.native_limits.threads===1&&s.native_limits.per_audit_wall_seconds===60,"8GiB j1 audit60 unchanged");
 req(s.source_files.length===24&&s.source_file_count===24&&s.source_preflight_count===27&&s.root_authority_source_pending===false,"24 supplied sources27 preflight, complete authority");
 req(s.counts.success_native_originals===67&&s.counts.native_stages===9&&s.counts.compiler_observations===2,"67 originals9 stages2 compiler observations");
 req(s.counts.old25_restoration===0&&s.counts.old31_restoration===0&&s.counts.other_parent_project_objects===0&&s.counts.accepted_dependency_native_runs===0,"Only Foundation restored, no accepted native reruns");
 const pst=made.inverse.stages.find(x=>x.label==="retain old378 authority in explicit historical scope");
 req(!!pst&&pst.after.startsWith("{\nconst p=spec.retained378;"),"Explicit lexical historical378 p");
 let projected=pst.after.replace("{\nconst p=spec.retained378;\n","").replace(/\n}\s*$/,"").replaceAll("spec.retained378_producer","spec.current_parent_producer").replace('spec.current_parent_producer.whole_retained378_member==="original/current378-primary.zip"','spec.paths.archive==="original/current378-primary.zip"').replace("spec.limits.retained378_regular_files===107","spec.limits.parent_regular_files===107");
 req(projected.trim()===pst.before.trim(),"Historical378 block changes only role projection");
 same(span(v,"{\nconst p=spec.retained_companion;","/* RECOVERY382_CURRENT_AUTHORITY */").trim(),span(old,"{\nconst p=spec.retained_companion;","const e=I.execution;").trim(),"Historical376 block byte-literal");
 same(span(v,"const native=text(I.native_decoder,","const currentBinding="),span(old,"const native=text(I.native_decoder,","const currentBinding="),"Whole native67 and binding2 transport validation literal");
 same(span(v,"const parentNative=nativeValues[","const nativeReady="),span(old,"const parentNative=nativeValues[","const nativeReady="),"Candidate epoch/stage/budget joins literal");
 has(v,ab,"Complete Root current-authority block literal");
 req(a.schema==="p196-critical-ancestry3-recovery382-root-authority-v1"&&a.state==="ROOT_REVIEWED_FAILED_382_CUSTODY_NO_NEW_NATIVE_ATTEMPT","Failed382 custody-only authority");
 req(a.new_native_attempts===0&&a.new_native_attempt_qualification==="SOURCE_ORDER_DEDUCTION_NOT_MEASURED_COUNTER","Zero new attempt is source-order deduction, not measurement");
 same(s.parent.new_native_attempts_basis,a.new_native_attempt_qualification,"Spec qualified zero agrees");same(a.prior_native_costs,scope.prior_native_costs,"No reset to historical native charges");
 req(a.native_admission===false&&a.archive_body_held===false&&a.binding_body_held===false&&a.host_result_body_held===false,"No synthesized historical body or new admission");
 same(a.artifact,{...s.parent.artifact,name:s.parent.artifact_name},"Current382 physical input authority including original artifact name");same(a.retained378_artifact,s.retained378.artifact,"Historical378 remains separate");
 same(norm(a.primary_binding_record),norm(s.parent.primary_binding_record),"Current382 binding pin");same(norm(a.retained378_binding_record),norm(s.retained378.primary_binding_record),"Historical378 binding pin");
 req(s.parent.artifact.id===17985147567&&s.retained378.artifact.id===17982840804&&s.retained_companion.artifact.id===17981385223,"Exact three physical/virtual artifact roles");
 req(a.payload_files===84&&a.regular_files===85&&s.limits.parent_regular_files===85&&s.limits.retained378_regular_files===107,"84+1 current versus106+1 historical inventory");
 same(Object.keys(a.originals).sort(),["terminal_jobs","artifacts","source_marker","failure_marker","custody_marker","root_failure_review","independent_failure_review"].sort(),"Complete seven historical authority originals");
 for(const [k,p] of Object.entries(a.originals))auth(p,"historical original "+k);
 const values={};
 for(const [k,name] of Object.entries({source_marker:"ANCESTRY3_RECOVERY378_SOURCE",failure_marker:"ANCESTRY3_RECOVERY378_HOST_FAILURE",custody_marker:"ANCESTRY3_RECOVERY378_CUSTODY"})){
  const lines=a.originals[k].body.split(/\r?\n/).filter(x=>x.length);req(lines.length===1&&/^\d{4}-\d{2}-\d{2}T/.test(lines[0]),"Retained complete timestamped original "+k);
  const line=lines[0].replace(/^\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}(?:\.\d+)?Z[ \t]+/,"");req(line.startsWith(name+" "),"Exact original marker namespace "+k);values[k]=U.parseLosslessJSON(line.slice(name.length+1)).value;
 }
 same(values.failure_marker,{message:"'computed_git_blob'",type:"KeyError"},"Genuine historical KeyError untouched");
 same(norm(a.originals.root_failure_review.record),norm(s.parent.root_failure_review_record),"Whole Root failed382 original pin");same(norm(a.originals.independent_failure_review.record),norm(s.parent.independent_failure_review_record),"Whole independent failed382 original pin");
 for(const token of ["153.95206555099998","140.23218999999997"])has(v,token,"Lossless prior measured token "+token);
 has(v,"same(scope.prior_native_costs","Native prior-cost comparison retained");
 const cs=span(h,"        copy = {","        raw = h.json_bytes(copy)");
 const pk=Array.from(cs.matchAll(/"([^"]+)"\s*:/g),x=>x[1]).concat(["source_commit","base_commit","run_id","job_id","attempt"]);
 const ok=JSON.parse(v.split("\n").find(x=>x.startsWith(" const keys=")).slice(" const keys=".length,-1));
 const nm=nv.match(/keys\(copy,(\[[^\n]+\]),"Literal recovery382 Foundation-copy fields"\)/);req(!!nm,"Native whole copy dictionary present");const nk=JSON.parse(nm[1]);
 req(pk.length===39&&new Set(pk).size===39&&ok.length===39&&nk.length===39,"Exact39 unique copy fields");
 same(pk.slice().sort(),ok.slice().sort(),"Literal writer and outer39-field bijection");same(nk.slice().sort(),ok.slice().sort(),"Matching native and outer39-field bijection");
 for(const k of ["retained378_record","retained378_primary_binding_record","retained378_recovery_authority_record","retained378_virtual"])has(cs,'"'+k+'"',"Actual writer new historical378 field "+k);
 for(const [needle,label] of [
 ['const actualPathsObserved=safeAbs(I.runner_temp)&&typeof I.os_defpath==="string"&&I.os_defpath.length>0&&!/[\\0\\r\\n]/.test(I.os_defpath);',"Both original paths define readiness"],
 ['(actualPathsObserved||e.terminal_outcome==="FAILURE")',"Unavailable paths limited to failure"],
 ['const materialization=safeAbs(I.runner_temp)?{',"Materialization derives only observed root"],
 ['}:null;\nlet currentCarrier=',"Absent-root materialization stays NULL"],
 ['const nativeReady=haveBoth&&completeBindingExport&&source!==null&&currentCarrier!==null&&actualPathsObserved;',"Native bridge still requires complete both originals and paths"],
 ['compilerStart.environment.TMPDIR===I.runner_temp&&compilerStart.environment.PATH===materialization.runtime_root+"/runtime/toolchain/bin:"+I.os_defpath',"Genuine compiler-start path join"],
 ['native_raw_members_added===0',"Separate exports cannot add native originals"],
 ['current_output_archive_body_requests===0',"No current output archive acquisition claimed"],
 ['current_output_archive_bodies_held===false',"No held output body invented"],
 ['mathematical_admission:false,current_project_object_admission:false',"Outer result grants no proof/object admission"]
 ])has(v,needle,label);
 const bs=span(v,"if(currentBinding){","if(copyOriginal){");has(bs,"req(materialization!==null","Present binding demands observed root");req(bs.indexOf("req(materialization!==null")<bs.indexOf("const expected"),"Root guard before binding projection");has(bs,"same(b,expected","Whole expected binding equality");
 const ss=span(v,"if(fullHostCandidate){","const bridge=nativeReady?");
 for(const part of ['source!==null&&hostFailure===null&&completeCustody&&primary!==null','c.whole_current382_verified===true&&c.exact_runtime_archive_verified===true','current_job_metadata_requests:1,parent_archive_endpoint_requests:1,parent_storage_transfers:1','nativeReady&&completeNative67&&parentNative!==null&&acceptance!==null&&attempt!==null&&attemptMarker!==null','Object.keys(attempt.accepted_fresh_modules).length===3','empty(attempt.raw_export_errors)','same(attempt.accepted_fresh_modules,acceptance.fresh_modules','same(attempt.completed_stage_records,acceptance.current_stage_records'])has(ss,part,"Success fail-closed "+part);
 const bridge=span(v,"const bridge=nativeReady?{","const result = {");for(const k of Object.keys(nt.external_expected))has(bridge,k+":","Native22 exact bridge field "+k);has(bridge,"host_actual_output_review:null","Later saved-result join avoids circular identity");
 for(const marker of ["ANCESTRY3_RECOVERY382_SOURCE","ANCESTRY3_RECOVERY382_CUSTODY","ANCESTRY3_RECOVERY382_HOST_FAILURE"]){has(v,'marker("'+marker+'")',"Reader current marker "+marker);has(h,'"'+marker+' ',"Writer current marker "+marker);}
 for(const title of ["Checkout exact isolated sources","Verify exact ancestry retry and failed382 authority before any request","Authenticate one failed382 primary and run the exact ancestry retry","Preserve whole current382 and complete or partial retry originals","Upload whole current382 primary and ancestry retry evidence"]){has(v,title,"Reader step "+title);has(w,title,"Workflow step "+title);}
 req(s.paths.archive==="original/current382-primary.zip","Physical current382 whole path exact");
 req(ia.base_commit===null||JSON.stringify(ia).includes('"base_commit":null'),"Current inactive base remains NULL");
 for(const [key,p] of [["reader",made.selected.verifier],["template",made.selected.template],["contract",I.roots.contract],["recipe",I.roots.recipe],["matching_native_reader",ci.selected.native_verifier],["matching_native_template",ci.selected.native_template]])same(norm(idx[key]),norm(p.record),"Author index closes "+key);
 req(idx.publication_rows.length===9&&idx.publication_paths_including_index===10&&new Set(idx.publication_rows.map(x=>x.path)).size===9,"Exact ten-path author publication map");
 req(contract.native_entry==="verifyCriticalAncestry3Recovery382Actual(input,U)","Contract separate native entry");
 for(const text of ["log_record,require_both:false","original_log.body","no default paths are invented","host_actual_output_review"])has(recipe,text,"Literal safe intake instruction "+text);
 for(const [k,x] of Object.entries(I.operations))req(x===0,"No prohibited operation "+k);
 req(I.authorship_disclosure.includes("92400/17ee"),"Matching native-control authorship disclosed");
 return {schema:"p196-critical-ancestry3-recovery382-outer-actual-independent-source-checks-v1",status:"PASS_INDEPENDENT_SOURCE_ONLY_NO_CURRENT_ACTUAL_INVOCATION",checks,check_count:checks.length,selected:{reader:norm(made.selected.verifier.record),template:norm(made.selected.template.record),matching_native_reader:norm(ci.selected.native_verifier.record),matching_native_template:norm(ci.selected.native_template.record)},inverse:{pairs:2,stages:37,positions:37,forward_exact:true,reverse_exact:true},scope:{modules:3,full_endpoints:6,arguments:27,native_stages:9,native_originals:67,separate_originals:2,context_sequence:[[1,2],[1,8],[4,11]],prior:{attempts:1,wall_seconds:154,cpu_seconds:141},caps:{wall_seconds:1200,cpu_seconds:1200}},runtime_corrections:[],current_originals_unbound:true,operations:I.operations,authorship_disclosure:I.authorship_disclosure,qualification:"Source construction and fixed past original authority only; no current actual-reader/decoder/fixture/native/original acquisition and no mathematical or object admission."};
}
