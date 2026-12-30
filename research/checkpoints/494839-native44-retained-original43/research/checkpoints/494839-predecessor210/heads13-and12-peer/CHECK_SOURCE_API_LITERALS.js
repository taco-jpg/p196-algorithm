function checkHeadPairIdentity(){
const H=eval("("+load("fresh18_integrity_typed_source")+")")(),api=load("head_peer_complete_api"),map=load("head_peer_source_map"),records=[];
const C=(id,pass)=>records.push({id,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
for(const s of api.whole_sources){const f=load(map[s.source.git_blob]);C("source.pin."+s.module,eq(H.pin(f.text),s.source));C("source.imports."+s.module,eq([...f.text.matchAll(/^import ([A-Za-z0-9_.]+)/gm)].map(m=>m[1]),s.imports));}
for(const category of ["own","called"])for(const r of api[category]){
 const f=load(map[r.source.git_blob]),id=category+"."+r.qualified_name,start=f.text.indexOf(r.full);
 C(id+".source",eq(f.pin,r.source));
 C(id+".span",start>=0&&H.utf8(f.text.slice(0,start)).length===r.start_byte&&H.utf8(f.text.slice(0,start+r.full.length)).length===r.end_byte);
 C(id+".recombine",r.type+r.separator+r.body===r.full);
 for(const k of ["full","type","body"])C(id+"."+k+"_pin",eq(H.pin(r[k]),r[k+"_pin"]));
 C(id+".name_header",new RegExp("^(?:private )?"+r.kind+"\\s+"+r.name+"(?:\\s|\\(|:)").test(r.full));
}
C("api.counts",api.own.length===13&&api.called.length===37&&api.whole_sources.length===17&&api.prints.length===10);
for(const [key,count,ns] of [["head13_source",8,"W20ScalarT240.Terminal22Selected16Forced24Code0Head25"],["head12_source",5,"W20ScalarT240.Terminal22Selected16Forced24Code0Reduced"]]){
 const f=load(key),own=api.own.filter(r=>r.source.git_blob===f.pin.git_blob);
 C(key+".decls",eq([...f.text.matchAll(/^(?:private )?(?:def|theorem|abbrev|structure)\s+([A-Za-z0-9_]+)/gm)].map(m=>m[1]),own.map(r=>r.name))&&own.length===count);
 C(key+".prints",eq([...f.text.matchAll(/^#print axioms ([A-Za-z0-9_]+)/gm)].map(m=>ns+"."+m[1]),api.prints.filter(n=>n.startsWith(ns+"."))));
 C(key+".no_admissions",!/\b(?:sorry|admit|axiom|unsafe|native_decide)\b/.test(f.text.replace(/^#print axioms .*$/gm,"")));
 C(key+".options",f.text.includes("set_option autoImplicit false")&&f.text.includes("set_option Elab.async false"));
}
const amendment=load("head13_api_amendment"),reverse=JSON.parse(JSON.stringify(load("head13_corrected_author_api")));reverse.called[amendment.record_path[1]]=amendment.old_record;
C("metadata.whole_inverse",JSON.stringify(reverse,null,2)+"\n"===load("head13_api").text);
C("metadata.exact_four_fields",eq(amendment.changed_fields,["type","body","type_pin","body_pin"]));
C("metadata.unchanged_full",amendment.old_record.full===amendment.current_record.full&&eq(amendment.old_record.source,amendment.current_record.source));
C("metadata.complete_let_type",amendment.current_record.type.includes("let Q :=")&&amendment.current_record.type.includes("R.take ((n+3)-advance s)=(partialRaw s (p++[x,y,z]) eta).drop (advance s)")&&amendment.current_record.body.startsWith(" by\n"));
return records;
}

function checkHeadPairLiterals(){
const api=load("head_peer_complete_api"),records=[],C=(id,pass,detail)=>records.push({id,pass:!!pass,...(detail?{detail}:{})}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),all=[...api.own,...api.called],find=n=>all.find(r=>r.name===n);
const h24=JSON.parse(find("heads24").body.trim()),h25=JSON.parse(find("heads25").body.trim()),remaining=JSON.parse(find("remainingHeads25").body.trim()),closed=JSON.parse(api.called.find(r=>r.qualified_name==="W20ScalarT240.Terminal22Selected16FreshHead25Through27.head25").body.trim());
const tree=find("forced24_0Tree"),pattern=/\[\s*\d+(?:\s*,\s*\d+)*\s*\]/g,rows=[...tree.body.matchAll(pattern)].map(m=>JSON.parse(m[0]));
const stripped=tree.body.replace(pattern,"ROW").replace(/\.node\b|\.empty\b|ROW|[()\s]/g,"");
C("tree.literal_grammar",stripped===""&&(tree.body.match(/\.node\b/g)||[]).length===4504&&rows.length===4504);
C("tree.members_inorder",find("members").body.includes("| .node left value right => members left ++ [value] ++ members right"));
C("tree.exact_at_alias",find("forced24_0At").body.trim()==="members forced24_0Tree");
C("head24.count_shape",h24.length===34&&new Set(h24.map(q=>JSON.stringify(q))).size===34&&h24.every(q=>q.length===13));
C("head25.count_shape",h25.length===13&&new Set(h25.map(q=>JSON.stringify(q))).size===13&&h25.every(q=>q.length===12));
C("source.depth_literal_bounds",rows.every(q=>q.length===15&&q.every(x=>Number.isInteger(x)&&x>=0&&x<=18)));
const p=load("head13_literal_projection").value,indices=new Map();
C("projection.pin_scope",eq(p.source,tree.source)&&p.source_rows===4504&&p.source_depth===15&&p.projected_depth===13&&p.distinct_heads===34);
C("projection.no_evaluation",p.operation==="LITERAL_TAKE13_PROJECTION_ONLY"&&p.physical_transition_calls===0&&p.carry_or_guard_evaluations===0&&p.proof_evaluations===0);
C("projection.group_count",p.groups.length===34);
for(let g=0;g<p.groups.length;g++){const v=p.groups[g];C("projection.group."+g,eq(v.head,h24[g])&&v.source_indices.length>0);for(const i of v.source_indices){if(!indices.has(i))indices.set(i,[]);indices.get(i).push(g);}}
C("projection.all_source_indices",indices.size===4504&&[...indices.keys()].every(i=>Number.isInteger(i)&&i>=0&&i<4504));
for(let i=0;i<rows.length;i++){const g=indices.get(i);C("literal_take13."+i,g?.length===1&&eq(rows[i].slice(0,13),h24[g[0]]),{source_index:i,head_index:g?.[0]});}
C("projection.exact_distinct_heads",eq([...new Set(rows.map(q=>JSON.stringify(q.slice(0,13))))],h24.map(q=>JSON.stringify(q))));
const target=[[8,12,10,5,11,10,9,13,15,11,5,9],[8,12,10,5,11,10,9,13,15,11,5,10],...Array.from({length:11},(_,i)=>[8,12,10,5,11,10,9,13,16,11,11,8+i])];
C("target.literal_families",eq(h25,target));
C("remaining.author_index",eq(remaining,load("head12_index").value.remaining_heads));
C("remaining.exact_head_removal",eq(remaining,h25.filter(q=>!eq(q,closed)))&&h25.filter(q=>eq(q,closed)).length===1&&remaining.length===12);
for(let i=0;i<h25.length;i++)C("partition.literal."+i,eq(h25[i],closed)||remaining.some(q=>eq(q,h25[i])));
return records;
}

function checkHeadPairProofBindings(){
const api=load("head_peer_complete_api"),all=[...api.own,...api.called],find=n=>all.find(r=>r.name===n),compact=s=>s.replace(/\s+/g,""),records=[],C=(id,pass)=>records.push({id,pass:!!pass});
C("step.exact_universal_type",compact(find("head_step24").type)===compact("theorem head_step24 : ∀ eta : Fin 2, heads24.all (fun q => decide (Terminal22Preimage171Earlier.gateOne 0 q eta.val=true → forwardPrefix 24 q eta.val 12∈heads25))=true "));
C("step.ordinary_kernel_source",compact(find("head_step24").body)==="bydecide+kernel");
C("projection.exact_finite_type",compact(find("source_projection_check").type)===compact("theorem source_projection_check : Terminal22Selected16Fresh.forced24_0At.all (fun q => decide (q.take 13∈heads24))=true "));
C("projection.source_prefix_application",find("source_prefix_mem").body.includes("of_decide_eq_true (List.all_eq_true.mp source_projection_check q hq)"));
const packed=find("packed_zero_carry24");
C("packed.original_Fin8_equation",packed.type.includes("(code : Fin 8)")&&packed.type.includes("(hremaining : code.val/4=0)")&&packed.type.includes("4*highCarry (b+24)")&&compact(packed.body)==="byomega");
const actual=find("caps_forced24_code0_head25_cover");
for(const literal of ["width rows hc b hb 24 (by decide) hw15 0 hcarry","source_prefix_mem ((rows.getD (b+24) []).take 15) hsrc","Nat.min_eq_left (by decide : 13≤15)","width rows hc b hb 24 (by decide) 13 (by decide) (by omega)","12 (by decide)","simpa only [highCarry] using heta","simpa only [hsame] using hgate","(head_step24 eta) _ hsmall","simpa only [hout] using hstep hgateEta"])C("actual13.same_row."+literal,actual.body.includes(literal));
C("actual13.no_future_guard_or_certificate_premise",!/\(h27|\(h36|Certificate/.test(actual.type));
C("forward.actual_suffix_witness",find("caps_forward_prefix").type.includes("c.val = (norm ((rows.getD (b+s) []).drop k).reverse (scalarCarry (b+s))).2")&&find("caps_forward_prefix").type.includes("(r : Nat) (hr : r ≤ k - advance s)"));
C("forward.definition_drop_before_take",compact(find("forwardPrefix").body)===compact("((partialRaw s src c).drop (advance s)).take r"));
C("gate.actual_depth13",find("caps_gate_one").type.includes("((rows.getD (b+s) []).take 13)")&&find("caps_gate_one").type.includes("(highCarry (b+s) (rows.getD (b+s) []) 13)=true"));
C("gate.depth12_equation",find("gateOne").body.includes("decide ((q.getD 12 0+eta)/10=required)"));
const reduce=find("caps_forced24_code0_remaining_heads"),code3=find("caps_code3_remaining_heads");
C("actual12.same_cover_call",reduce.body.includes("width rows hc b hb hw15 code hcode hremaining hsrc"));
C("actual12.same_exclusion_call",reduce.body.includes("width rows hc b hb hw15 h27 h36 hclosed"));
C("actual12.complete_disjunction",reduce.body.includes("List.all_eq_true.mp head_partition _ hp")&&reduce.body.includes("rcases ht with hclosed | hrest")&&reduce.body.includes("exact hrest"));
C("code3.same_entry_call",code3.body.includes("width rows hc b hb hw15 h27 h36 code hcode hthree hsrc"));
C("code3.same_code",code3.body.includes("code hcode (by omega) h24")&&code3.type.includes("(hthree : code.val=3)"));
C("code3.target_definitional_alias",find("forced24_0At").body.trim()==="members forced24_0Tree"&&find("caps_code3_fresh24").type.includes("members Terminal22Selected16Fresh.forced24_0Tree"));
for(const r of [reduce,code3])for(const literal of ["(hc : capsB width rows=true)","(hb : b=0 ∨ b=80 ∨ b=160)","(hw15 : 15≤width)","(h27 : (rows.getD (b+27) []).take 7=[14,13,6,4,6,5,2])","(h36 : (rows.getD (b+36) []).getD 4 0=13)","(code : Fin 8)"])C(r.name+".retained."+literal,r.type.includes(literal));
C("actual12.only_cover_conclusions",reduce.type.endsWith("(rows.getD (b+25) []).take 12∈remainingHeads25")&&code3.type.endsWith("(rows.getD (b+25) []).take 12∈remainingHeads25"));
C("all_called_types_complete",!api.called.some(r=>r.kind==="theorem"&&/\blet\s+\w+\s*$/.test(r.type)));
return records;
}
