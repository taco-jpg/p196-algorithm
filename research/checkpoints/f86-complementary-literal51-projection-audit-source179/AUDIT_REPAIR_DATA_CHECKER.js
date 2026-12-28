function decls(t){const ms=[...t.matchAll(/^(private )?(theorem|def|abbrev|lemma) ([A-Za-z0-9_]+)/gm)];return ms.map((m,i)=>{const end=i+1<ms.length?ms[i+1].index:t.length;const block=t.slice(m.index,end).split(/^#print axioms/m)[0].replace(/\nend [^\n]*\n?$/,"");const split=block.indexOf(":=");const head=block.slice(0,split);let dep=0,colon=-1;for(let j=0;j<head.length;j++){if("([{".includes(head[j]))dep++;if(")]}".includes(head[j]))dep--;if(head[j]===":"&&dep===0)colon=j;}return {name:m[3],private:!!m[1],block,header:head,type:head.slice(colon+1).trim(),telescope:head.slice(m[0].length,colon),proof:block.slice(split+2)};});}
function strip(s){s=s.trim();while(s[0]==="("){let d=0,end=-1;for(let i=0;i<s.length;i++){if(s[i]==="(")d++;if(s[i]===")")d--;if(d===0){end=i;break;}}if(end!==s.length-1)break;s=s.slice(1,-1).trim();}return s;}function splitTop(s,sep){let d=0,a=[],last=0;for(let i=0;i<s.length;i++){if("([{".includes(s[i]))d++;else if(")]}".includes(s[i]))d--;else if(d===0&&s.startsWith(sep,i)){a.push(s.slice(last,i).trim());last=i+sep.length;i+=sep.length-1;}}a.push(s.slice(last).trim());return a;}function args(t){let d=0,start=0,out=[];for(let i=0;i<t.length;i++){if(t[i]==="("){if(d===0)start=i+1;d++;}if(t[i]===")"){d--;if(d===0){const a=t.slice(start,i).match(/^\s*([^:]+):/);if(a)out.push(...a[1].trim().split(/\s+/));}}}return out;}
function verifyLiteral51ProjectionRepair(files,H) {
 const records=[]; const check=(name,ok,detail={})=>{records.push({name,ok:!!ok,...detail});};
 const fp=t=>H.fingerprint(t), eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const source=files["source/NormalSixteenHighBoundaryComplementaryEntry.lean"];
 const old=files["prior/NormalSixteenHighBoundaryComplementaryEntryAudit.lean"];
 const current=files["audit/NormalSixteenHighBoundaryComplementaryEntryAudit.lean"];
 const delta=JSON.parse(files["AUDIT_PROOF_DELTA.json"]);
 const pins=JSON.parse(files["PUBLIC_INTERFACE_BINDINGS.json"]);
 const partition=JSON.parse(files["PROJECTION_BINDINGS.json"]);
 const scope=JSON.parse(files["CURRENT_SCOPE.json"]);
 const prior=decls(old), now=decls(current), suppliers=decls(source);
 check("exact_compiled_source",fp(source).sha256==="2c87641a552a43334f43aecc0e41ade4ec5e75c3dc7c690fd97737dd699f5923"&&fp(source).bytes===32016);
 check("exact_failed_canonical_direct_audit",fp(old).sha256==="3006f5dd6aa8918fa98b7415a449922d1e5a09832a9bfd2a9ad53aba321822fa"&&fp(old).bytes===77389);
 check("exact_current_file_fingerprint",eq(fp(current),delta.after_file_binding));
 check("three_literal_declarations",prior.length===3&&now.length===3&&eq(now.map(x=>x.name),prior.map(x=>x.name)));
 for(let i=0;i<3;i++){
  check("whole_literal_header_"+i,now[i].header===prior[i].header);
  check("whole_literal_telescope_"+i,now[i].telescope===prior[i].telescope);
  check("whole_literal_conclusion_"+i,now[i].type===prior[i].type);
  check("original_arity_"+i,args(now[i].telescope).length===[13,14,51][i]);
  check("interface_pin_"+i,eq(fp(now[i].header),pins.entries[i].complete_literal_header)&&eq(fp(now[i].type),pins.entries[i].literal_conclusion));
 }
 check("literal13_whole_declaration_exact",now[0].block===prior[0].block);
 check("literal14_whole_declaration_exact",now[1].block===prior[1].block);
 check("literal51_complete_conclusion_69446",fp(now[2].type).bytes===69446&&fp(now[2].type).sha256==="5b5abba1340ab0ce1c591d14a01a47bede1fff032b0abd61154e16d912311abe");
 check("before_proof_exact",delta.before===prior[2].proof);
 check("after_proof_exact",delta.after===now[2].proof);
 check("whole_forward_inverse",old.split(delta.before).length===2&&old.replace(delta.before,delta.after)===current&&current.split(delta.after).length===2&&current.replace(delta.after,delta.before)===old);
 const beforeQueries=old.slice(old.indexOf("#print axioms")),afterQueries=current.slice(current.indexOf("#print axioms"));
 check("whole_three_query_and_namespace_tail_exact",beforeQueries===afterQueries&&[...afterQueries.matchAll(/^#print axioms /gm)].length===3);
 check("imports_options_namespace_outside_target_exact",old.slice(0,old.indexOf(prior[2].header))===current.slice(0,current.indexOf(now[2].header)));
 const application=prior[2].proof.trim(), tokens=application.split(/\s+/),supplierName=now[2].name.replace(/^literal_/,"");
 const supplier=suppliers.find(x=>x.name===supplierName);
 check("exact_qualified_supplier",tokens[0]==="P196.Research.NormalSixteenHighBoundaryComplementaryEntry."+supplierName);
 check("same_source_and_literal51_telescope",supplier.telescope===now[2].telescope);
 check("all51_application_arguments_exact_order",tokens.length===52&&eq(tokens.slice(1),args(now[2].telescope))&&eq(tokens.slice(1),args(supplier.telescope)));
 check("single_unchanged_source_application",delta.application===application&&current.split(application).length===2);
 function apart(v){
  const s=strip(v);
  if(s.startsWith("∀")||s.startsWith("∃")||["→","↔","∨"].some(k=>splitTop(s,k).length>1))return null;
  const a=splitTop(s,"∧");
  return a.length<2?null:[a[0],a.slice(1).join(" ∧ ")];
 }
 const leaves=[],branches=[];
 function joint(s,a,path){
  const sp=apart(s),ap=apart(a);
  if(!sp||fp(a).bytes<=2048){const idx=leaves.length;leaves.push({projection:path,source:fp(s),literal:fp(a)});return{leaf:idx,path};}
  check("matching_existing_and_"+path,!!ap);
  if(!ap)throw new Error("Missing literal And at "+path);
  branches.push(path);
  return {path,left:joint(sp[0],ap[0],path+".1"),right:joint(sp[1],ap[1],path+".2")};
 }
 const tree=joint(supplier.type,now[2].type,"checkedSourceResult");
 function emit(node,indent){const pad=" ".repeat(indent);if(node.leaf!==undefined)return pad+"exact "+node.path;return pad+"refine ⟨?_, ?_⟩\n"+pad+"· "+emit(node.left,indent+2).trimStart()+"\n"+pad+"· "+emit(node.right,indent+2).trimStart();}
 const expected=" by\n  have checkedSourceResult :=\n    "+application+"\n"+emit(tree,2)+"\n\n";
 check("entire_expected_projection_proof",now[2].proof===expected);
 check("complete_partition_binding",eq(branches,partition.branches)&&eq(leaves,partition.leaves));
 check("all30_branches_and31_leaves",branches.length===30&&leaves.length===31&&partition.branch_count===30&&partition.leaf_count===31);
 check("no_missing_or_duplicate_leaf",new Set(leaves.map(x=>x.projection)).size===31&&leaves.every(x=>expected.split("exact "+x.projection+"\n").length===2));
 check("leaf_statistics",Math.max(...leaves.map(x=>x.literal.bytes))===12677&&partition.largest_literal_leaf_bytes===12677);
 check("only_inference_and_existing_and_projections",!/\b(?:sorry|admit|axiom|unsafe|native_decide|simp|omega|aesop|assumption|exact_mod_cast)\b/.test(now[2].proof));
 check("no_new_declaration_or_import",eq(decls(current).map(x=>x.name),decls(old).map(x=>x.name))&&eq([...current.matchAll(/^import .+$/gm)].map(x=>x[0]),[...old.matchAll(/^import .+$/gm)].map(x=>x[0])));
 const readback=JSON.parse(files["evidence/marker/SOURCE_READBACK.json"]);
 check("exact_current_failure_pair",readback.candidate.commit==="beb74de5675d3db4c9a0562853e589d3b7964741"&&scope.current_marker_failure.readback==="d2fc10da8329104da8761a973198e8be2b2ebe19");
 for(const n of ["LEAN_VERIFICATION.json","ROOT_DIAGNOSTIC_REVIEW.json","ROOT_EXACT_MARKER_TIMES.json","EXEC_SESSION.json"]){
  check("whole_saved_marker_body_"+n,eq(fp(files["evidence/marker/"+n]),readback.files[n]));
 }
 const report=JSON.parse(files["evidence/marker/LEAN_VERIFICATION.json"]),review=JSON.parse(files["evidence/marker/ROOT_DIAGNOSTIC_REVIEW.json"]);
 check("actual_last_marker_literal51",report.status==="DIAGNOSTIC_FAILED"&&report.marker_observation.last_complete_label==="06_BEFORE_LITERAL_51"&&review.last_complete==="06_BEFORE_LITERAL_51");
 check("one_saved_audit_timeout",report.stages.length===1&&report.stages[0].returncode===-9&&report.stages[0].timed_out===true&&report.native_processes_started===1);
 check("saved_compile_replay_not_repeated",report.source_compile_processes_started===0&&report.official_replay_processes_started===0&&report.new_objects_created===0);
 check("all_cost_retained",report.current_charge_seconds==="70.720351606"&&report.all_component_seconds==="237.226625980"&&scope.costs.all_component_seconds==="237.226625980"&&scope.costs.parent_high_boundary_separate_seconds==="155.096689046"&&scope.costs.reset===false);
 check("saved_object_exact_unadmitted",report.stages[0].object.sha256===scope.saved_object.sha256&&report.stages[0].object.bytes===1081720&&scope.saved_object.accepted===false);
 check("uncertain_internal_cause_retained",scope.current_marker_failure.internal_cause==="UNESTABLISHED"&&delta.internal_timeout_cause==="UNESTABLISHED");
 check("no_current_native_or_acceptance",scope.current_native_calls===0&&scope.current_provider_calls===0&&scope.new_audit_executed===false&&scope.component_acceptance===false&&scope.canonical_pool_admission===false&&scope.full_original196_endpoint_compiled===false);
 check("entire_parent_guards_and_witnesses_retained",scope.entire_parent_and_eight_guards_retained===true&&scope.same_j_base_run_and_A_P_U===true&&delta.all_outside_bytes_exact===true);
 return {schema:1,status:records.every(x=>x.ok)?"PASS_SOURCE_ONLY_CURRENT_AUDIT_PROOF_DELTA":"FAIL",checks:records.length,failures:records.filter(x=>!x.ok),records,native_calls:0,author_or_historical_suites_replayed:0,runtime_effect:"UNVERIFIED"};
}
