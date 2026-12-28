function auditSavedNumeric0005(){
const H=eval(load("rootHashModuleCode")+";({describe})"),j=k=>load("N5AUDIT:json:"+k),r=k=>load("N5AUDIT:raw:"+k),p=k=>load("N5AUDIT:pin:"+k),rows=[];
const norm=x=>Array.isArray(x)?x.map(norm):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,norm(x[k])])):x;
const str=x=>JSON.stringify(norm(x===undefined?null:x)),same=(a,b)=>str(a)===str(b),I=o=>o===null?null:({bytes:o.bytes,sha256:o.sha256,git_blob:o.git_blob});
const brief=x=>str(x).length>1500?{json_value_identity:H.describe(str(x)),summary:"Exact comparison; source record retained."}:x;
function check(n,b,e){const row={name:n,status:b?"PASS":"FAIL",evidence:brief(e)};rows.push(row);store("N5AUDIT:audit2row:"+rows.length,row);store("N5AUDIT:audit2rowCount",rows.length);}
function eq(n,a,b){check(n,same(a,b),{actual:brief(a),expected:brief(b)});}
function id(n,a,b){eq(n,I(a),I(b));}
const m=j("manifest"),b=j("baseline25"),br=j("baseline_Root_0"),cr=j("baseline_Root_1"),a=j("runtime_admission"),f=j("Root_hosted_freeze"),d=j("driver_manifest"),rec=j("reconstruction_manifest"),budget=j("diagnostic_budget"),lc=j("baseline_locators"),contract=j("integration_contract");
const actual={source_commit:"97ecc5cadcbf533eed9a0e0accc8c63448d2f76a",source_tree:"5898c1ace7cafaf2d4b5be29006befcd78892b43",source_parent:"fe6ee6f515ba0a66531170aacc07b32105186a57",run_id:52212527146,job_id:161459516289,run_attempt:1,event:"push",branch:"research/41ada-length-five398-hosted-continuation-0005",workflow_path:".github/workflows/research-41ada-length-five398-hosted-continuation-0005.yml",job_name:"continuation"};
for(const[k,v]of Object.entries(actual))eq("custody.actual."+k,m.actual[k],v);
eq("custody.closed_counts",[m.original_requests,m.decoder_invocations,m.archive_requests,m.original_and_decoder_permanently_closed],[1,1,0,true]);
eq("custody.counts",[m.files.length,m.exported_files,m.records,m.frames],[23,23,37,1896]);
eq("baseline.acceptances",[br.status,cr.status],["PASS_ROOT_CURRENT_BASELINE25_COPY","PASS_ROOT_CURRENT_SAVED_BATCHES24_25"]);
eq("baseline.batch",[b.final_batch,br.last_confirmed_batch],[25,25]);
id("baseline.root_full",b.final_full_identity,br.last_confirmed_full_identity);id("baseline.chain_full",b.final_full_identity,cr.last_confirmed_full_identity);
eq("baseline.completed_ledger",a.known_completed_attempt_ids,br.known_completed_attempt_ids);
eq("baseline.retired_unknowns",a.retired_attempt_ids,br.retired_unknown_attempt_ids);
eq("baseline.original_raw",lc.original_plan.raw,r("baseline25"));id("baseline.original_pin",lc.original_plan.locator,p("baseline25"));
const runtimePlan=JSON.parse(lc.runtime_plan.raw);
id("baseline.runtime_plan_hash",H.describe(lc.runtime_plan.raw),lc.runtime_plan.identity);
id("baseline.runtime_plan_admission",lc.runtime_plan.identity,a.baseline_plan);
eq("baseline.runtime_plan_copy",runtimePlan,b);
eq("baseline.locators_count_bytes",[lc.ordered.length,lc.total_transport_bytes],[25,b.transport_total_bytes]);
eq("baseline.custody_qualification",[lc.payload_retransmitted,lc.full_identities_are_not_raw_Git_custody],[false,true]);
const project=x=>({batch:x.batch,attempt:x.attempt,commit:x.commit,transport:{repository:x.transport.repository,commit:x.transport.commit,repository_path:x.transport.repository_path,...I(x.transport)},base_full_identity:I(x.base_full_identity),full_identity:I(x.full_identity)});
eq("baseline.locator_projection",lc.ordered.map(project),b.ordered.map(project));
eq("baseline.restoration_receipt",[j("baseline_restored").ordered_transports,j("baseline_restored").transport_bytes,j("baseline_restored").search_calls],[25,19173335,0]);
id("baseline.restored_identity",j("baseline_restored").full_identity,b.final_full_identity);
eq("baseline.restored_computed_only",j("baseline_restored").prior_full_git_field,"COMPUTED_IDENTITY_NOT_A_CLAIM_OF_RAW_GIT_RESIDENCE");
const runtimeActual={...actual,attempt:1};delete runtimeActual.run_attempt;runtimeActual.repository="taco-jpg/p196-algorithm";
for(const name of ["provider_context","runtime_admission","reconstruction_manifest"]){
 const v=name==="runtime_admission"?j(name).provider_actual:j(name).actual;
 eq(name+".actual",Object.fromEntries(Object.keys(runtimeActual).map(k=>[k,v[k]])),runtimeActual);
 eq(name+".runtime_not_terminal",[v.provider_run_status,v.provider_job_status,v.terminal_outcome],["in_progress","in_progress","NOT_YET_OBSERVED"]);
}
const observed={repository:"taco-jpg/p196-algorithm",source_commit:actual.source_commit,run_id:String(actual.run_id),attempt:1,event:"push",branch:actual.branch,job_name:"continuation",provider_numeric_job_id:actual.job_id};
eq("driver.observed",d.observed,observed);eq("scope_entered.observed",j("scope_entered").observed,observed);
id("scope_entered.admission",j("scope_entered").admission,p("runtime_admission"));
for(const name of ["provider_context","runtime_admission"])id(name+".freeze",j(name).Root_freeze,p("Root_hosted_freeze"));
for(const name of ["provider_context","runtime_admission","reconstruction_manifest","source_identity_receipt"])id(name+".manifest",j(name).source_manifest||j(name).manifest,p("accepted_source_manifest"));
eq("source_receipt.19_pinned_rows",j("source_identity_receipt").rows,j("accepted_source_manifest").rows.map(({mode,...x})=>x));
eq("source_receipt.calls",j("source_identity_receipt").source_calls,0);
eq("admission.source_owner_pause",[a.source_packet_commit,a.exclusive_continuation_owner,a.v8_owner_paused,a.old_scopes_reopened],[actual.source_parent,"THIS_HOSTED_SCOPE",true,false]);
eq("admission.freeze_reservations",a.reservations,f.reservations);eq("admission.freeze_retired",a.retired_attempt_ids,f.retired_attempt_ids);
eq("admission.logical_reservations",a.reservations.map(x=>x.logical_batch),[26,27,28,29,30,31,32,33]);
check("admission.distinct_attempts",a.reservations.every(x=>!a.known_completed_attempt_ids.includes(x.attempt_id)&&!a.retired_attempt_ids.includes(x.attempt_id)),{attempts:a.reservations.map(x=>x.attempt_id)});
eq("admission.unknown_step4_preserved",[a.runtime6_step4_reconciliation.invoked,a.runtime6_step4_reconciliation.result_unknown,a.runtime6_step4_reconciliation.not_assumed_uninvoked,a.runtime6_step4_reconciliation.reentry_of_old_attempt_authorized],[true,true,true,false]);
const run=j("provider_run"),job=j("provider_jobs").jobs[0],commit=j("provider_commit");
eq("provider.run",[run.id,run.head_sha,run.run_attempt,run.event,run.head_branch,run.path],[actual.run_id,actual.source_commit,1,"push",actual.branch,actual.workflow_path]);
eq("provider.job",[job.id,job.run_id,job.head_sha,job.name],[actual.job_id,actual.run_id,actual.source_commit,"continuation"]);
eq("provider.commit",[commit.sha,commit.tree.sha,commit.parents.map(x=>x.sha)],[actual.source_commit,actual.source_tree,[actual.source_parent]]);

const roleMap=Object.fromEntries(contract.roles.map(x=>[x.role,x]));
for(const x of m.files){const q=roleMap[x.role];check("role."+x.role,!!q&&x.original_path===q.path&&x.bytes<=q.cap&&x.bytes<=contract.maximum_file_bytes,{path:x.original_path,bytes:x.bytes,cap:q?.cap});}
const absent=contract.roles.map(x=>x.role).filter(x=>!m.files.some(y=>y.role===x));
eq("roles.absence_inventory",absent.sort(),["wrapper_failure",...rec.absent_roles].sort());
eq("roles.coverage",m.files.length+absent.length,37);
for(const x of rec.available_role_identities)id("reconstruction.role."+x.role,x,m.files.find(y=>y.role===x.role));
eq("reconstruction.status",rec.status,"COMPLETE_NEW_BATCH_TRANSPORT_CUSTODY_WITH_EXISTING_GIT_BASELINE");
eq("reconstruction.calls",[rec.driver_invocations,rec.search_calls_by_wrapper,rec.transport_helper_calls],[1,0,0]);
eq("reconstruction.no_false_custody_or_proof",[rec.raw_full_Git_custody_claimed,rec.new_Lean_result,rec.proof_acceptance,rec.baseline_transport_payloads_exported],[false,false,false,false]);
eq("driver.counts",[d.search_calls,d.completed.length,d.reserved_batches],[6,6,8]);
eq("driver.no_resume_or_proof",[d.automatic_resume,d.new_Lean_result,d.full_kernel_acceptance,d.P196],[false,false,false,"UNRESOLVED"]);
eq("driver.unentered",d.remaining_reserved_attempts,a.reservations.slice(6).map(x=>x.attempt_id));
eq("budget.status",[budget.status,budget.search_calls,budget.stop_reason,budget.entered_attempt],["COMPLETE_NEW_OUTPUTS_WITH_BASELINE_GIT_LOCATORS",6,null,null]);
check("budget.total_bound",budget.total_reserved_or_saved_bytes<=contract.maximum_total_bytes,{reported:budget.total_reserved_or_saved_bytes,maximum:contract.maximum_total_bytes});
check("exports.total_bound",m.files.reduce((z,x)=>z+x.bytes,0)<=contract.maximum_total_bytes,{raw_bytes:m.files.reduce((z,x)=>z+x.bytes,0),maximum:contract.maximum_total_bytes});
let prevId=b.final_full_identity,prev=br.last_confirmed_counters;
const batchRecords=[],extracts=[],countPairs=[["productNodes","newProductNodes"],["edges","newEdges"],["terminalOccurrences","newTerminalOccurrences"],["implications","newImplications"],["forcedSlots","newForcedSlots"],["hornTraversals","newHornTraversals"],["totalActions","actions"]];
const shapes={queue:["base36-triples",3,"productNodes"],parent:["base36",1,"productNodes"],parentEdge:["base36",1,"productNodes"],implications:["base36-tuple-implications",6,"implications"],forced:["base36-slot-tuples",2,"forcedSlots"],forceParent:["base36",1,"forcedSlots"],forceEdge:["base36",1,"forcedSlots"]};
for(let n=1;n<=6;n++){
 const nn=String(n).padStart(2,"0"),x=j("descriptor"+nn),s=j("summary"+nn),cp=j("checkpoint"+nn),t=j("batch_"+nn+"_transport_part_01"),tp=p("batch_"+nn+"_transport_part_01"),dp=n===6?p("descriptor06"):p("batch_"+nn+"_descriptor"),name="batch."+nn+".";
 const status=n===6?"REJECTED_BY_FINITE_SEEDED_HORN_WITNESS":"RUNNING";
 eq(name+"attempt",[x.ordinal,x.logical_batch,x.attempt],[n,25+n,a.reservations[n-1].attempt_id]);
 id(name+"previous_full",x.base_full_identity,prevId);id(name+"raw_transport",x.transport_identity,tp);
 eq(name+"one_part",x.transport_parts.map(y=>({offset:y.offset,...I(y)})),[{offset:0,...tp}]);
 id(name+"summary_raw",H.describe(r("summary"+nn)),x.summary_identity);
 id(name+"checkpoint_raw",H.describe(r("checkpoint"+nn)),x.checkpoint_identity);
 eq(name+"status",[s.status,cp.status,d.completed[n-1].status],[status,status,status]);
 eq(name+"checkpoint_attempt",[cp.attempt,cp.logical_batch,cp.search_calls_this_attempt],[x.attempt,x.logical_batch,1]);
 eq(name+"checkpoint_actual",cp.observed,observed);
 for(const[key,target]of [["base_full_identity","base_full_identity"],["full_identity","full_checkpoint_identity"],["append_transport","transport_identity"],["summary","summary_identity"],["complete_output","complete_output_identity"]])id(name+"checkpoint."+key,cp[key],x[target]);
 for(const[key,target]of [["checkpoint","checkpoint_identity"],["full_checkpoint","full_checkpoint_identity"],["append_transport","transport_identity"],["complete_output","complete_output_identity"]])id(name+"driver."+key,d.completed[n-1][key],x[target]);
 const rb=rec.batches[n-1],bb=budget.batches[n-1];
 eq(name+"reconstruction_attempt",[rb.ordinal,rb.logical_batch,rb.attempt],[n,x.logical_batch,x.attempt]);
 id(name+"reconstruction_descriptor",rb.descriptor,dp);id(name+"reconstruction_transport",rb.transport,x.transport_identity);id(name+"reconstruction_full",rb.full_checkpoint,x.full_checkpoint_identity);
 id(name+"budget_descriptor",bb.descriptor,dp);eq(name+"budget_bytes",bb.raw_export_bytes,dp.bytes+tp.bytes);
 eq(name+"transport_envelope",[t.schema,t.kind,t.finalLF,t.body.schema],["length-five398-tuple-checkpoint-exact-text-transport-v1","delta",true,"sparse-length-five398-tuple-Horn-append-checkpoint-v1"]);
 for(const[key,[encoding,arity,count]]of Object.entries(shapes)){
  const v=t.body.append[key],items=v.text===""?[]:v.text.split(arity===1?",":";");
  check(name+"encoded_lexical_shape."+key,v.encoding===encoding&&items.length===v.length&&items.every(y=>y.split(",").length===arity&&y.split(",").every(z=>/^-?[0-9a-z]+$/.test(z))),{encoding:v.encoding,declared_length:v.length,lexical_length:items.length,arity,numeric_decoding:false});
  eq(name+"append_lengths."+key,[t.body.baseLengths[key],t.body.baseLengths[key]+v.length],[prev[count],s.cumulative[count]]);
 }
 for(const[cum,delta]of countPairs)eq(name+"counter."+cum,prev[cum]+s[delta],s.cumulative[cum]);
 check(name+"bounded_work",s.actions>=0&&s.actions<=75000&&s.newProductNodes>=0&&s.newProductNodes<=15000,{actions:s.actions,new_nodes:s.newProductNodes,max_actions:75000,max_new_nodes:15000});
 const h=t.body.header;
 eq(name+"header_counters",[h.productCursor,h.productPhase,h.productSubcursor,h.edgesTraversed,h.terminalOccurrences,h.hornTraversals,h.batches,h.totalActions],[s.cumulative.productCursor,s.cumulative.productPhase,s.cumulative.productSubcursor,s.cumulative.edges,s.cumulative.terminalOccurrences,s.cumulative.hornTraversals,s.batch,s.cumulative.totalActions]);
 eq(name+"header_coordinate",[h.status,h.states,h.slotEncoding,h.slotCountDecimal],[status,5990310891379200,"state,centerSlot","65893419805171200"]);
 eq(name+"summary_coordinate",[s.states,s.slotCountDecimal,s.Number_slot_packing,s.implicitProduct,s.coordinate],[5990310891379200,"65893419805171200",false,true,cr.last_confirmed_summary.coordinate]);
 eq(name+"no_proof",[s.full_kernel_acceptance,s.P196,cp.no_new_Lean_result,cp.full_kernel_acceptance,cp.P196,x.full_identity_is_not_raw_Git_custody,x.new_Lean_result],[false,"UNRESOLVED",true,false,"UNRESOLVED",true,false]);
 eq(name+"witness_presence",[s.witness===null,h.contradiction===null],[n!==6,n!==6]);
 if(n===6)for(const[k,v]of Object.entries(h.contradiction))eq("terminal.header."+k,s.witness[k],v);
 prevId=x.full_checkpoint_identity;prev=s.cumulative;
 extracts.push({logical_batch:x.logical_batch,summary:I(x.summary_identity),checkpoint:I(x.checkpoint_identity),descriptor:dp,transport:tp,base_full:I(x.base_full_identity),computed_full:I(x.full_checkpoint_identity),status});
 batchRecords.push({logical_batch:x.logical_batch,attempt:x.attempt,status,actions:s.actions,new_nodes:s.newProductNodes,cumulative:s.cumulative,raw_transport:tp,computed_full:I(x.full_checkpoint_identity)});
}
id("final.driver_full",d.final_full_identity,prevId);
eq("final.counters",prev,{productNodes:454855,productCursor:241564,productPhase:"terminals",productSubcursor:2,edges:458164,terminalOccurrences:132627,implications:132309,forcedSlots:873,hornTraversals:886,totalActions:590791});
eq("budget.sum",budget.total_reserved_or_saved_bytes,budget.metadata_reserved_bytes+budget.batches.reduce((z,x)=>z+x.raw_export_bytes,0));

const w=j("summary06").witness,boundaries=w.aliasLinks.map(x=>x.beforeImplication),aliases=new Map(w.aliasLinks.map(x=>[x.beforeImplication,x]));
eq("witness.counts_boundaries",[w.chain.length,boundaries],[142,[106,120,133,138]]);
eq("witness.root_terminal",[w.rootWord,w.terminalWord],[{pairs:[2,15,3,2],center:null},{pairs:[4,6,4,7,7],center:null}]);
eq("witness.terminal_report",[w.directBad,w.violatesUnitGuard,w.badMode,w.globallyShortest,w.physicalSeedTrajectory,w.retainedNegativeIndices,w.retainedNegativeWord],[true,false,1,false,false,[],null]);
eq("witness.inherited_seed_boundary",[w.acceptedSeedPrefix.length,w.acceptedSeedPrefix.at(-1)],[11,w.rootWord]);
const centerSlot=c=>c===null?0:c/2+1,slot=(s,z)=>String(s)+","+String(centerSlot(z.center));
const wordOK=z=>!!z&&Array.isArray(z.pairs)&&z.pairs.every(x=>Number.isInteger(x)&&x>=0&&x<19)&&(z.center===null||(Number.isInteger(z.center)&&z.center>=0&&z.center<=18&&z.center%2===0));
for(let n=0;n<w.chain.length;n++){
 const e=w.chain[n],before=n===0?w.rootWord:w.chain[n-1].output,alias=aliases.get(n);
 check("witness.row_structure."+n,wordOK(e.input)&&wordOK(e.output)&&Number.isSafeInteger(e.fromState)&&Number.isSafeInteger(e.toState)&&e.fromState>=0&&e.toState>=0&&e.fromState<5990310891379200&&e.toState<5990310891379200&&e.from===slot(e.fromState,e.input)&&e.to===slot(e.toState,e.output)&&Array.isArray(e.physicalEdgeIndices)&&e.physicalEdgeIndices.length===e.input.pairs.length&&e.physicalEdgeIndices.every(x=>Number.isInteger(x)&&x>=0&&x<872)&&[0,1].includes(e.initialPhysicalState)&&Number.isInteger(e.terminalIndex)&&e.terminalIndex>=0&&e.terminalIndex<251,{index:n,input:e.input,output:e.output,from:e.from,to:e.to,physical_predicates_evaluated:false});
 if(alias){
  eq("witness.alias_words."+n,[before,e.input],[alias.acceptedWord,alias.physicalInput]);
  eq("witness.alias_state_center."+n,[w.chain[n-1].toState,e.fromState,before.center,e.input.center],[alias.commonState,alias.commonState,alias.commonCenter,alias.commonCenter]);
 }else eq("witness.contiguous_word."+n,e.input,before);
 if(n>0)eq("witness.logical_slot."+n,e.from,w.chain[n-1].to);
}
eq("witness.terminal_output",w.chain.at(-1).output,w.terminalWord);
eq("witness.terminal_slot",[w.chain.at(-1).to,w.chain.at(-1).toState],[w.slot,w.state]);
eq("witness.final_forced_index",w.forcedIndex,j("summary06").cumulative.forcedSlots-1);
const sr=r("summary06"),start=sr.indexOf('"witness":')+'"witness":'.length,end=sr.lastIndexOf(',"full_kernel_acceptance":');
check("witness.raw_span_delimiters",start>=10&&end>start,{start,end,summary_bytes:j("descriptor06").summary_identity.bytes});
const witnessRaw=sr.slice(start,end);eq("witness.exact_JSON_extraction",JSON.parse(witnessRaw),w);
const parseWords=text=>[...text.matchAll(/⟨\[([0-9, ]*)\], (none|some ([0-9]+))⟩/g)].map(x=>({pairs:x[1].trim()===""?[]:x[1].split(",").map(z=>Number(z.trim())),center:x[2]==="none"?null:Number(x[3])}));
const six=r("Six_source"),block=six.slice(six.indexOf("def segmentTail"),six.indexOf("/-- New canonical checks"));
const tails=[...block.matchAll(/  \| (0|1|2|3|4|_) => \[([\s\S]*?)\n    \]/g)].map(x=>({branch:x[1],words:parseWords(x[2])}));
eq("reuse.six_branch_lengths",tails.map(x=>x.words.length),[90,8,13,30,4,12]);
const incoming=parseWords(six.slice(six.indexOf("def incomingWord"),six.indexOf("def segmentStart"))),accepted=parseWords(six.slice(six.indexOf("def acceptedWord"),six.indexOf("def incomingWord"))),old=[];
for(let z=0;z<6;z++){let prev=z===0?{pairs:[2,15,3,2],center:null}:incoming[z-1];for(let k=0;k<tails[z].words.length;k++){const output=tails[z].words[k];old.push({segment:z,index:k,input:prev,output});prev=output;}}
const key=e=>str([e.input,e.output]),oldMap=new Map(old.map(e=>[key(e),{segment:e.segment,index:e.index}]));
const overlap=w.chain.map((e,index)=>({index,supplier:oldMap.get(key(e))||null}));
let prefix=0;while(prefix<w.chain.length&&overlap[prefix].supplier?.segment===0&&overlap[prefix].supplier?.index===prefix)prefix++;
eq("reuse.initial90",prefix,90);eq("reuse.old_first_endpoint",w.chain[89].output,accepted[0]);
check("reuse.four_exact_pairs_not_old_six",w.aliasLinks.every(x=>!accepted.some((p,n)=>same(p,x.acceptedWord)&&same(incoming[n],x.physicalInput))),{scope:"Exact six-pair supplier only; no repository-wide novelty claim."});
const reuse={source:p("Six_source"),old_certified_physical_edges:157,exact_prefix_edges:prefix,old_prefix_endpoint:accepted[0],overlap,matching_edges:overlap.filter(x=>x.supplier).length,new_not_in_this_supplier:overlap.filter(x=>!x.supplier).map(x=>x.index),finite_or_physical_calls:0};
const result={schema:"p196.independent.lengthfive398.numeric0005.saved_chain_checks.v1",scope:"New batches26..31 and exact literal witness only",checks:rows,passes:rows.filter(x=>x.status==="PASS").length,failures:rows.filter(x=>x.status==="FAIL").length,batch_records:batchRecords,extracts,reuse,absent_roles:absent,unentered_retired_attempts:d.remaining_reserved_attempts,prior_checks_replayed:0,search_calls:0,restoration_calls:0,physical_evaluator_calls:0,compiler_calls:0,decoder_calls:0,original_requests:0,archive_requests:0};
return {result,witnessRaw};
}
