function reviewHead25Preparation(v,H){
const checks=[],ck=(name,pass,detail)=>{checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});if(!pass)throw Error(name);},eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pin=x=>H.pin(x);
for(const [key,a] of Object.entries(v.artifacts))ck("artifact."+key,eq(pin(a.text),a.pin));
const api=v.artifacts.api.value,input=v.artifacts.input.value,bound=v.artifacts.boundary.value;
const sources=new Map();v.references.forEach((a,i)=>{ck("source."+i,eq(pin(a.text),api.source_map[i].pin));sources.set(a.pin.git_blob,a);});
ck("record_count",api.records.length===16);ck("source_count",api.source_map.length===5);
for(let i=0;i<api.records.length;i++){
const r=api.records[i],a=sources.get(r.source.git_blob);ck("api."+i+".source",!!a&&eq(a.pin,r.source));
const bytes=H.utf8(a.text),full=String.fromCharCode(...bytes.slice(r.start_byte,r.end_byte));
const fullBytes=H.utf8(r.full);ck("api."+i+".interval",eq(bytes.slice(r.start_byte,r.end_byte),fullBytes));
ck("api."+i+".assembly",r.type+r.separator+r.body===r.full);
ck("api."+i+".full_pin",eq(pin(r.full),r.full_pin));ck("api."+i+".type_pin",eq(pin(r.type),r.type_pin));ck("api."+i+".body_pin",eq(pin(r.body),r.body_pin));
ck("api."+i+".module",api.source_map.some(x=>x.module===r.module&&x.path===r.source_file&&eq(x.pin,r.source)));
ck("api."+i+".name",r.qualified_name===r.namespace+"."+r.name);
}
const named=n=>api.records.find(r=>r.name===n);
ck("left_rows_literal",eq(JSON.parse(named("leftRows").body.trim()),input.left_rows));
ck("head25_literal",eq(JSON.parse(named("head25").body.trim()),input.head25));
ck("input_exact_head",eq(input.head25,[8,12,10,5,11,10,9,13,16,11,11,8]));
ck("input_two_inlets",eq(input.inlets,[0,1]));
ck("input_two_stages",input.source_phase===25&&input.terminal_phase===27&&input.depth===12);
ck("fixed_limits",eq(input.limits,{max_pairs:6,max_nodes:7,wall_ms:15000,max_output_bytes:65536}));
ck("rows_all_fixed",input.left_rows.length===8&&input.left_rows.every(r=>r.length===20&&r.every(x=>Number.isSafeInteger(x)&&0<=x&&x<=18)));
ck("input_ascii",H.utf8(v.artifacts.input.text).every(x=>x<128));
const old=v.artifacts.prior_program.text,current=v.artifacts.program.text,cor=v.artifacts.correction.value;
const before="const target=dropped.slice(input.depth);",after="const target=dropped.slice(0,input.depth);";
ck("one_correction_only",old.split(before).length===2&&current===old.replace(before,after));
ck("whole_reverse",current.split(after).length===2&&current.replace(after,before)===old);
ck("correction_prior_pin",eq(cor.prior,v.artifacts.prior_program.pin));
ck("correction_current_pin",eq(cor.current,v.artifacts.program.pin));
ck("correction_input",eq(cor.input,v.artifacts.input.pin));
ck("correction_one_edit",eq(cor.exact_edits,[{before,after}]));
ck("no_prior_call",cor.original_calls===0&&cor.prior_source_retained===true);
const inv=v.artifacts.inverse.value,base=v.artifacts.base_program;
ck("base_pin",eq(inv.base_program,base.pin));
ck("math_block_interval",eq(H.utf8(base.text).slice(inv.start_byte,inv.end_byte),H.utf8(inv.exact_block)));
ck("math_block_pin",eq(pin(inv.exact_block),inv.block_pin));
ck("math_block_1182",inv.block_pin.bytes===1182);
ck("math_block_current_once",current.split(inv.exact_block).length===2);
ck("math_block_target_pin",eq(inv.target_program,v.artifacts.program.pin));
for(const [field,key]of[["program","program"],["input","input"],["api","api"],["math_block_inverse","inverse"],["program_correction","correction"]])ck("boundary."+field,eq(bound[field],v.artifacts[key].pin));
ck("boundary_limits",eq(bound.limits,input.limits));
ck("boundary_scope",bound.scope===input.scope);
ck("inert",bound.status==="INERT_INDEPENDENT_REVIEW_AND_FROZEN_INPUT_OVERLAP_PENDING"&&bound.source_calls===0&&bound.native_calls===0);
for(const field of["physical_edge_filter","gate_filter","guard_filter","provider_lookup","recursion"])ck("boundary_false."+field,bound[field]===false);
const required=[
"for(let phase=25;phase<=26;phase++)",
"for(let source_index=0;source_index<sources.length;source_index++)",
"for(const inlet of input.inlets)",
"checkTime();ck(result.pairs<input.limits.max_pairs",
"const raw=partialRaw(phase,source,inlet);",
"const dropped=raw.slice(advance(phase));",
"const target=dropped.slice(0,input.depth);",
"if(!seen.has(key)){seen.add(key);next.push(target);}",
"result.layers.push({phase:phase+1,depth:12,rows:next});",
"ck(result.node_count<=input.limits.max_nodes",
"ck(JSON.stringify(result).length<=input.limits.max_output_bytes"
];required.forEach((s,i)=>ck("driver_shape."+i,current.includes(s)));
ck("four_retention_sites",(current.match(/retain\(result\);/g)||[]).length===4);
ck("no_old_or_filter_call",!/\b(?:eval|require|fetch|exec|contains|partialEdgeB|oneGuard|gateThree)\s*\(/.test(current));
ck("no_filter_method",!current.includes(".filter("));
ck("forward_take_equation",named("forwardPrefix").body.includes("((partialRaw s src c).drop (advance s)).take r"));
ck("same_actual_inward_equation",named("caps_forward_prefix").type.includes("c.val = (norm ((rows.getD (b+s) []).drop k).reverse (scalarCarry (b+s))).2"));
ck("finite_mem_all_inlets",named("caps_forward_mem").type.includes("∀ c : Fin 2")&&named("caps_forward_mem").type.includes("srcs.all (fun q => decide (forwardPrefix s q c.val r ∈ dsts)) = true"));
ck("same_actual_mem_conclusion",named("caps_forward_mem").type.includes("(rows.getD (b+(s+1)) []).take r ∈ dsts"));
ck("prior_width_and_context_retained",named("caps_step24_head25").type.includes("(hw15 : 15≤width)")&&named("caps_step24_head25").type.includes("(hremaining : code.val/2=1)")&&named("caps_step24_head25").type.includes("(hcode : code.val="));
ck("qualified_forward_preserved",api.qualified_forward.includes("qualified local")&&api.records.filter(r=>r.module.endsWith(".ActualPrefixForward")).every(r=>r.qualification.includes("QUALIFIED_LOCAL_DIAGNOSTIC_ONLY")));
ck("fixed_structural_pair_bound",2+2*2===input.limits.max_pairs);
ck("fixed_structural_node_bound",1+2+4===input.limits.max_nodes);
return{schema:"p196-independent-head25-program-preparation-comparison-v1",status:"STATIC_CHECKS_PASS_CURRENT_PROGRAM_NOT_INVOKED",counts:{checks:checks.length,full_API_records:16,whole_Lean_sources:5,unchanged_math_block_bytes:1182,prior_defect_corrected:1},checks,scope:{stages:[25,26],terminal:27,depth:12,max_pairs:6,max_nodes:7},actions:{subject_program_calls:0,predicate_calls:0,transition_calls:0,host_calls:0,native_calls:0},remaining:["Parent-controlled consumed marker and exactly one original invocation.","Future result identity/custody and finite Lean certificates remain separate.","Frozen-input field-tuple count4239 versus historical4238 is retained, with exact phase25 ONE absence established directly."]};
}