function resolveQ14NineExclusionMetadataComparisons(input,U){
const obs=[],check=(label,ok)=>obs.push({label,pass:!!ok});
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const rid=b=>U.rawIdentity(U.utf8Encode(b,33554432));
for(const role of ["original_input","first_checks","correction"]){const x=input[role];check("Complete correction role "+role,same(rid(x.body),x.record));}
const I=JSON.parse(input.original_input.body),F=JSON.parse(input.first_checks.body),C=JSON.parse(input.correction.body);
check("Original226 with exactly9 metadata failures",F.check_count===226&&F.failed.length===9&&F.observations.filter(x=>x.pass).length===217);
check("Unchanged selected source/audit",same(F.selected,C.selected)&&same(I.selected,C.selected));
check("Only1 checker pair/2 spans",C.pair_count===1&&C.stage_count===2&&C.position_count===2&&C.stages.length===2);
let current=C.before.body;for(const s of C.stages){check("Exact checker forward span "+s.ordinal,current===s.before_body&&same(rid(current),s.before_record)&&current.slice(s.start_utf16,s.start_utf16+s.before_text.length)===s.before_text);current=current.slice(0,s.start_utf16)+s.after_text+current.slice(s.start_utf16+s.before_text.length);check("Whole checker successor "+s.ordinal,current===s.after_body&&same(rid(current),s.after_record));}
check("Whole corrected checker",current===C.after.body&&same(rid(current),C.after.record));
for(const s of [...C.stages].reverse()){current=current.slice(0,s.start_utf16)+s.before_text+current.slice(s.start_utf16+s.after_text.length);}
check("Whole exact checker inverse",current===C.before.body);
const resolved=[];
const pins=["6574f791de451da670332c0fa5303d55fd10e959","35837f3057d24dbc5462f1f386a282edec9a118e","988505a6e5803f5827ec656d092b8b6059a3b503","096e8fa65e35e3c7dea0ebce844ebdb6d2ce0ad7"];
for(const pin of pins){const x=I.pool[pin],triple={bytes:x.record.bytes,computed_git_blob:x.record.computed_git_blob,sha256:x.record.sha256};resolved.push({label:"Whole pooled body "+pin,pass:same(rid(x.body),triple)&&x.record.git_blob===pin&&x.record.readback==="EXACT",detail:"Exact identity triple verified; original extra fields retained."});}
const M=JSON.parse(I.pool[I.refs.map].body),names=["small_next_back_zero","small_zero_back_bound","small_small_zero_low","small_nine_after_ten","small_zero_after_twenty"];
for(const name of names){const h=M.new_scalar_helpers.find(x=>x.name===name);resolved.push({label:"Manual symbolic assessment "+name,pass:typeof h?.manual_assessment==="string"&&h.manual_assessment.length>0&&h.verification==="MANUAL_SYMBOLIC_SOURCE_IMPLICATION_ONLY_NO_LEAN_OR_ENUMERATION",detail:h?.manual_assessment});}
check("Exactly first nine labels resolved",same([...F.failed.map(x=>x.label)].sort(),resolved.map(x=>x.label).sort()));
for(const x of resolved)check("Focused resolution: "+x.label,x.pass);
const observations=F.observations.map(x=>resolved.find(y=>y.label===x.label)??x);
check("Effective original226 complete",observations.length===226&&observations.every(x=>x.pass));
return {schema:"p196-root179-b16-q14-nine-exclusion60-focused-source-resolution-v1",status:obs.every(x=>x.pass)?"PASS_SOURCE_ONLY_UNCOMPILED":"FAIL_FOCUSED_SOURCE_RESOLUTION",focused_check_count:obs.length,focused_observations:obs,resolved_original_comparisons:resolved,original_check_count:226,retained_first_pass:217,effective_source_check_count:226,effective_source_observations:observations,first_result:input.first_checks.record,original_input:input.original_input.record,correction:input.correction.record,selected:I.selected,full_checker_replayed:false,operations:I.operations,qualification:"Only the nine failed metadata comparisons and their exact two-span checker correction are evaluated. No selected Lean theorem, arithmetic helper, native process or historical gate is invoked."};
}