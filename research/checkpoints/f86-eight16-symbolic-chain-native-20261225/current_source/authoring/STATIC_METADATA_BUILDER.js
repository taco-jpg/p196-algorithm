const H=eval(load("cloud_hash_utility_source"));
const f=load("eight16:files"),s=load("eight16:source"),audit=load("eight16:audit"),types=load("eight16:types"),a=load("eight16:assembly"),spec=load("eight16:accepted43");
const mod="P196.Actual196NongrowthAdjacency.OuterElevenTenEightFourNineSixteen";
const checks=[];function check(id,pass,detail){checks.push({id,pass:!!pass,detail});if(!pass)throw Error(id);}
function json(p,j){f[p]=JSON.stringify(j,null,2)+"\n";}
const parseImports=s=>Array.from(s.matchAll(/^import\s+([^\n]+)/gm)).flatMap(m=>m[1].split("--")[0].trim().split(/\s+/));
check("source_exact_recovery",H.textPin(s).sha256==="7e958092e5a53bf91066f0d70b22ebb2bc071ce8d5d9254b4549da758147889f",H.textPin(s));
check("source_original_bytes",H.textPin(s).bytes===40779);
check("audit_literal_size",H.textPin(audit).bytes===3341);
check("only_accepted49_import",JSON.stringify(parseImports(s))===JSON.stringify(["P196.Actual196NongrowthAdjacency.OuterElevenTenEightFourNineNext"]));
check("one_public_theorem",Array.from(s.matchAll(/^theorem /gm)).length===1);
check("no_holes_or_native_decide",!/\b(?:sorry|admit|native_decide)\b/.test(s));
check("no_new_axiom_declaration",!/^axiom\s/m.test(s));
check("no_global_simp_all",!/\bsimp_all\b/.test(s));
check("fixed_source_options",s.includes("set_option maxRecDepth 1024\nset_option maxHeartbeats 8000000"));
check("telescope_reused_exactly",types.type.startsWith(types.telescope));
check("audit_telescope_reused_exactly",types.literal.startsWith(types.telescope));
check("original17_names",JSON.stringify(Array.from(types.telescope.matchAll(/\((\w+)\s*:/g)).map(m=>m[1]))===JSON.stringify(["t","ht","d","L","hcan","hL","hcU","hcT","hcR","hQ","hg","h0","h1","h2","hpal","hQone","hUthree"]));
check("five_branch_implications",types.type.slice(types.telescope.length).split("17 ≤ L")[0].split("→").length-1===5);
check("literal_support_expansion",!types.literal.includes("SixteenTenthSupport"));
const pairs=Array.from(types.def.matchAll(/\(w = (\d+) ∧ q = (\d+)\)/g)).map(m=>[Number(m[1]),Number(m[2])]);
const expected=[[9,10],[9,11],[11,14],[12,14],[13,14],[14,14],[14,15],[15,15],[16,15],[16,16],[17,16],[18,16]];
check("exact12_literal_pairs",JSON.stringify(pairs)===JSON.stringify(expected));
check("all43_records_retained",spec.imports.length===43&&JSON.stringify(spec.pending_roots)===JSON.stringify([]));
const allNames=new Set(spec.imports.map(x=>x.module));const nodes=[],edges=[];
for(const r of spec.imports){
 const p="reference/accepted_sources/"+r.module.replaceAll(".","/")+".lean.txt",body=f[p],pin=H.textPin(body);
 check("accepted_source_sha:"+r.module,pin.sha256===r.source.sha256);
 check("accepted_source_bytes:"+r.module,pin.bytes===r.source.bytes);
 check("accepted_source_imports:"+r.module,JSON.stringify(parseImports(body))===JSON.stringify(r.imports));
 for(const dep of r.imports){check("accepted_import_resolved:"+r.module+":"+dep,dep==="Std"||allNames.has(dep));edges.push({from:r.module,to:dep,kind:dep.startsWith("P196.")?"project":"standard"});}
 nodes.push({module:r.module,status:"ACCEPTED_INHERITED_RECORD_UNCHANGED",source_file:p,source:pin,original_source_record:r.source,original_object_record:r.object,original_receipt:r.original_acceptance??null});
}
nodes.push({module:mod,status:"NEW_SOURCE_ONLY_UNCOMPILED",source_file:"draft/OuterElevenTenEightFourNineSixteen.lean.txt",source:H.textPin(s)});
edges.push({from:mod,to:"P196.Actual196NongrowthAdjacency.OuterElevenTenEightFourNineNext",kind:"project"});
const active=new Set(),done=new Set();function visit(n){check("no_cycle:"+n,!active.has(n));if(done.has(n))return;active.add(n);for(const e of edges.filter(e=>e.from===n&&e.kind==="project"))visit(e.to);active.delete(n);done.add(n);}
visit(mod);
check("all44_reachable",done.size===44);
check("80_project_edges",edges.filter(e=>e.kind==="project").length===80);
check("5_standard_edges",edges.filter(e=>e.kind==="standard").length===5);
json("EXACT_SOURCE_CLOSURE.json",{schema:1,new_root:mod,accepted_inputs:43,pending_inputs:0,new_modules:1,new_endpoints:1,source_nodes:44,project_edges:80,standard_edges:5,nodes,edges,cycle:false,unreachable:[],runtime_execution:false});
const bindings=[];
const apis=["carry_bounded","folded_carry_transition","folded_emission_no_overflow","folded_delay_update","folded_emission_overflow","canonical_next_no_overflow","canonical_next_overflow","canonical_admissible","admissible_next","orbit_add","canonical_three_nongrowth_adjacent","canonical_three_nongrowth_small","canonical_successor_two_forces_third_seven","actual196_0001000_ten_ninth_eight_continuation","actual196_0001000_ten_eight_four_nine_next","Compatible"];
for(const name of apis){
 const re=new RegExp("^(?:private )?(?:theorem|def) "+name+"(?:\\s|\\()","m");
 const ms=Object.entries(f).filter(([p,b])=>p.startsWith("reference/accepted_sources/")&&re.test(b));
 check("unique_API_provider:"+name,ms.length===1);
 const [p,b]=ms[0],m=re.exec(b),start=m.index,stop=b.indexOf(":=",start);check("API_header_terminator:"+name,stop>start);
 const header=b.slice(start,stop).trimEnd();
 bindings.push({declaration:name,provider_module:p.replace("reference/accepted_sources/","").replace(".lean.txt","").replaceAll("/","."),packet_file:p,source:H.textPin(b),header,byte_start:H.utf8(b.slice(0,start)).length,byte_end:H.utf8(b.slice(0,stop)).length});
}
json("API_BINDINGS.json",{schema:1,status:"EXACT_ACCEPTED_PROVIDER_HEADERS",bindings,qualification:"Only supplied fixed accepted bodies are used. No external API guess, controller or Lean query was executed."});
const segments=[];
for(const [id,text,provider]of [["generic_carry_transports",a.helpers,"reference/uncompiled_Eight18Tenth_transport_reference.lean.txt"],["accepted_same_history_incoming",a.incoming,"reference/accepted_sources/P196/Actual196NongrowthAdjacency/OuterElevenTenEightFourNineNext.lean.txt"],["seven_index",a.seven,"reference/accepted_sources/P196/Actual196NongrowthAdjacency/OuterElevenTenEightFourNineNext.lean.txt"],["canonical_actual_future_constraints",a.future,"reference/uncompiled_Eight18Tenth_transport_reference.lean.txt"]]){
 check("exact_copied_segment:"+id,s.includes(text));
 segments.push({id,provider,status:"COPIED_NEW_PROOF_TEXT_NO_UNCOMPILED_IMPORT",...H.textPin(text),text,new_byte_start:H.utf8(s.slice(0,s.indexOf(text))).length});
}
let back=a.tail;for(const r of [...a.delta].reverse())back=back.replaceAll(r.new,r.old);check("tail_exact_inverse",back===a.oldtail);
segments.push({id:"actual_tail_16_adaptation",provider:"reference/uncompiled_Eight18Tenth_transport_reference.lean.txt",old:H.textPin(a.oldtail),current:H.textPin(a.tail),old_text:a.oldtail,current_text:a.tail,groups:a.delta,complete_inverse:true});
json("SOURCE_COMPOSITION.json",{schema:1,segments,accepted_helper_body_qualification:"The eight accepted incoming helper declarations are copied as proof text and are rechecked only with the new module in a future separately authorized native gate.",uncompiled_transport_qualification:"Generic carry and canonical transport text is copied from ca99, whose source is independently reviewed but not imported. The target closure contains no Eight18Tenth or Eight18 dependency."});
f["reference/uncompiled_Eight18Tenth_transport_reference.lean.txt"]=load("eight16:provider:draft/OuterElevenTenEightEighteenTenthSupport.lean.txt");
f["reference/ORIGINAL_PUBLIC_TELESCOPE.txt"]=types.telescope;
json("INPUT_BINDINGS.json",{schema:1,accepted_manifest:{provider_commit:"ca99c1896aedfe1ea893bbfc80fab73f24048517",provider_path:"research/checkpoints/f86-eight18-tenth-correlated-source-20261225/authority/ACCEPTED_INPUTS43.json",packet_file:"authority/ACCEPTED_INPUTS43.json",...H.textPin(f["authority/ACCEPTED_INPUTS43.json"])},inputs:spec.imports,providers:spec.providers,authority:spec.authority,accepted_roots:spec.accepted_roots,source_body_reads:load("eight16:accepted_source_reads"),source_or_object_record_changes:0,pending_inputs:0,original_nulls_and_modes_preserved:true,old_source_compilations:0,old_replays:0,original_artifact_acquisitions:0,raw_old_object_rehashes_by_author:0});
const out=JSON.parse(f["authority/Eight49/OUTCOME.json"]),rv=JSON.parse(f["authority/Eight49/INDEPENDENT_ACTUAL_REVIEW.json"]),row=spec.imports.find(r=>r.module.endsWith(".OuterElevenTenEightFourNineNext"));
check("accepted49_source_outcome",out.source.sha256===row.source.sha256);
check("accepted49_object_outcome",out.object.sha256===row.object.sha256&&out.object.bytes===row.object.bytes);
check("accepted49_three_successful_stages",out.stages.length===3&&out.stages.every(x=>x.returncode===0));
check("accepted49_genuine_custody",rv.status==="PASS_INDEPENDENT_ORIGINAL_EIGHT49_CUSTODY"&&rv.all_checks_passed===true);
check("accepted49_full17_14",out.original_binders===17&&out.original_premises===14);
json("AUTHORITY_BINDINGS.json",{schema:1,accepted49_commit:"d7493b9d9a69416f562034db819e02e266ce8e36",accepted49_source:row.source,accepted49_object:row.object,original_acceptance_record:row.original_acceptance??null,original_outcome:{file:"authority/Eight49/OUTCOME.json",...H.textPin(f["authority/Eight49/OUTCOME.json"])},genuine_original_review:{file:"authority/Eight49/INDEPENDENT_ACTUAL_REVIEW.json",...H.textPin(f["authority/Eight49/INDEPENDENT_ACTUAL_REVIEW.json"])},original_audit_and_stage_bytes:load("eight16:e49_authority_reads"),accepted_source_body_reads:load("eight16:accepted_source_reads"),parent_role:"New source author reuses genuine original acceptance; does not issue a new custody approval or reinterpret unknown original modes.",new_source_review:null,new_native_acceptance:false});
json("ENDPOINTS.json",{schema:1,module:mod,endpoint:types.endpoint,source:{file:"draft/OuterElevenTenEightFourNineSixteen.lean.txt",...H.textPin(s)},audit:{file:"draft/FullTypeAudit.lean.txt",...H.textPin(audit)},original_binders:17,original_premises:14,conclusion_implications:["U4=9","U5=8","U7=4","U8=9","U9=16"],support_pairs:expected,additional_conclusions:["17<=L","Q6=Q7=Q8=9","carry Q 9=0","9<=U10<=18","SAME actual two growing ancestors and full active-column equalities","A8 in {6,15}; A9 in {2,11}; P8=P9=8; 1<=P10<=12; actual low/high P carry and U10 emission"],full_type:types.type,full_literal_type:types.literal,source_only:true});
json("ROOT_SCOPE_AUTHORIZATION.json",{schema:1,authority:"Root-provided source assignment; author does not claim or renew a lease.",taskId:"p196-r64-eight16-actual-incoming-tenth-support",root_agentNumber:64,root_owner:"bowen",source_task_fence:1,issuance_updatedAt:1798260784934,scoped_event:8885,native_authorization:false,native_attempts:0,model_execution_authorized:false,original_provider_actions_authorized:false});
json("NOVELTY_AND_LIMITS.json",{schema:1,root_reported_bounded_search:{exact_name_default_searches:2,precise_matches:0,current505_comments_checked:62,room_boundary_event:8876,whole481_fetch:"Transport closed; no completeness claim"},peer_report:"Uniform reported no retained Eight16 model or result in its lane.",existing_reused_result:"Accepted Eight49 supplies necessary U9/Q9 support and SAME growing ancestry. That is not new here.",new_result:"On the U9=16 branch, actual A9 is2 or11; actual P10 is1..12; U10 is at least9; canonical Q2=7 yields low Q9=0; the actual future B pair9,8 excludes Q9=9; exact12 joint U10/Q9 alternatives remain.",no_whole_word_existence:true,no_actual196_contradiction:true,no_model_census_or_repeat:true,proof_case_split:"Ten explicit possible U10 values and three carry bits inside an unexecuted Lean Nat proof.",native_status:"UNCOMPILED",independent_source_review:"PENDING_GENUINE_PEER_REVIEW"});
json("STATUS.json",{schema:1,status:"SOURCE_ONLY_UNCOMPILED",source_freeze_commit:load("eight16:early_commit"),endpoint:types.endpoint,source:H.textPin(s),audit:H.textPin(audit),exact_source_scope:{new_modules:1,endpoints:1},accepted_inputs:43,pending_inputs:0,closure:{nodes:44,project_edges:80,standard_edges:5},independent_source_approval:null,native_acceptance:false,executions:{Lean:0,checker:0,controller:0,helper:0,model:0,provider_original:0,ref_mutation:0},author:"/root/audit_existing",author_role_qualification:"The source author previously reviewed related source/control/custody packets. This packet is authored mathematics and static preparation, not an independent approval of itself."});
json("AUTHOR_STATIC_CHECKS.json",{schema:1,status:"PASS_STATIC_TEXT_AND_AUTHORITY_CHECKS_ONLY",check_count:checks.length,checks,Lean_executed:false,model_executed:false,mathematical_evaluation_claim:false});
store("eight16:files",f);store("eight16:static_checks",checks);
return {files:Object.keys(f).length,checks:checks.length,source:H.textPin(s),audit:H.textPin(audit)};