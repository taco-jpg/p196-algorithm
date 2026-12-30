function reviewFresh43Sources(input,H) {
"use strict";
const checks=[],failures=[],literal_bindings=[],partitions=[],step_obligations=[],source_summaries=[],own=[],called=[];
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
function check(ok,id,detail=null){const r={id,pass:!!ok};if(detail!==null)r.detail=detail;checks.push(r);if(!ok)failures.push(r);}
function pinCheck(d,id){const p=H.pin(d.text);check(eq(p,d.pin),id,{expected:d.pin,actual:p});}
function natRows(text){if(!/^[\s0-9,\[\]]+$/.test(text))throw Error("Nonliteral row syntax");
 const v=JSON.parse(text);if(!Array.isArray(v)||v.some(q=>!Array.isArray(q)||q.some(n=>!Number.isSafeInteger(n)||n<0)))throw Error("Non-Nat literal");return v;}
function parseTree(text){let p=0,count=0;
 const ws=()=>{while(/\s/.test(text[p]??"")&&p<text.length)p++;};
 const tok=s=>{ws();if(text.slice(p,p+s.length)!==s)throw Error("Tree token "+s+" at "+p);p+=s.length;};
 function go(){ws();if(text.slice(p,p+6)===".empty"){p+=6;return [];}tok("(");tok(".node");const l=go();ws();
 const st=p;if(text[p]!=="[")throw Error("Tree row");let depth=0;do{if(text[p]==="[")depth++;if(text[p]==="]")depth--;p++;}while(depth&&p<text.length);
 const q=natRows("["+text.slice(st,p)+"]")[0];const r=go();tok(")");count++;return l.concat([q],r);}
 const rows=go();ws();if(p!==text.length)throw Error("Tree trailing syntax");return {rows,nodes:count};}
function records(d){
 const text=d.text, commands=[...text.matchAll(/^(?:(?:private\s+)?(?:def|abbrev|theorem|lemma|inductive|structure)\s|import\s|namespace\s|open\s|set_option\s|#print\s|end(?:\s|$)|\/--)/gm)].map(m=>m.index);
 const out=[];
 for(const m of text.matchAll(/^(private\s+)?(def|abbrev|theorem|lemma|inductive|structure)\s+([^\s(:]+)/gm)){
  const start=m.index,limit=commands.find(x=>x>start)??text.length,full=text.slice(start,limit).trimEnd();
  const ns=[...text.slice(0,start).matchAll(/^namespace\s+([^\s]+)/gm)].at(-1)?.[1]??"";
  let at=full.indexOf(":="),end=at+2;
  if(at<0){const w=/\bwhere\b/.exec(full);if(w){at=w.index;end=at+5;}else{const e=/\n[ \t]*\|/.exec(full);if(!e)throw Error("Declaration separator "+m[3]);at=e.index;end=at;}}
  const type=full.slice(0,at).trimEnd();while(end<full.length&&/\s/.test(full[end]))end++;
  const separator=full.slice(type.length,end),body=full.slice(end);
  const qualified_name=ns+"."+m[3],source_file=d.path;
  out.push({name:m[3],kind:m[2],private:!!m[1],namespace:ns,qualified_name,module:d.module,source_file,source:d.pin,
   start_byte:H.utf8(text.slice(0,start)).length,end_byte:H.utf8(text.slice(0,start+full.length)).length,
   full,type,separator,body,full_pin:H.pin(full),type_pin:H.pin(type),body_pin:H.pin(body)});
 }
 return out;
}
const sourceMap=new Map(input.sources.map(d=>[d.module,d]));
const ns="W20ScalarT240.Terminal22Selected16Fresh43Through53",stem="P196.W20ScalarT240.Terminal22Selected16Fresh43Through53";
check(input.sources.length===12,"twelve_sources");
for(const d of input.sources){
 pinCheck(d,"source_pin:"+d.module);
 const stated=input.index.sources.find(s=>s.module===d.module);
 check(!!stated&&eq(d.pin,{git_blob:stated.git_blob,bytes:stated.bytes,sha256:stated.sha256}),"source_index:"+d.module);
 const imports=[...d.text.matchAll(/^import ([^\s]+)/gm)].map(m=>m[1]),prints=[...d.text.matchAll(/^#print axioms ([^\s]+)/gm)].map(m=>m[1]);
 check(eq(imports,stated.imports),"imports:"+d.module);
 check(eq(prints,stated.prints),"prints:"+d.module);
 check(!/\b(?:sorry|admit|native_decide|unsafe|noncomputable)\b/.test(d.text),"no_unapproved_proof_mechanism:"+d.module);
 const ds=records(d);own.push(...ds);
 for(const r of ds){check(r.full===r.type+r.separator+r.body,"own_reconstruction:"+r.qualified_name);
 check(eq(H.pin(r.full),r.full_pin)&&eq(H.pin(r.type),r.type_pin)&&eq(H.pin(r.body),r.body_pin),"own_three_subpins:"+r.qualified_name);
 check(r.namespace===ns,"own_namespace:"+r.qualified_name);}
 source_summaries.push({module:d.module,pin:d.pin,imports,prints,own:ds.length});
}
const ownMap=new Map(own.map(r=>[r.name,r]));
check(ownMap.size===own.length,"own_names_unique");
const decl=n=>{const r=ownMap.get(n);if(!r)throw Error("Missing own "+n);return r;};
const oldSourceMap=new Map(input.old_sources.map(d=>[d.pin.git_blob,d]));
let insertions=0;
for(const r of input.inverse.repairs){
 const before=oldSourceMap.get(r.before.git_blob),after=input.sources.find(d=>d.pin.git_blob===r.after.git_blob);
 if(!before||!after)throw Error("Repair source missing");
 pinCheck(before,"old_source_pin:"+r.path);
 const count=before.text.split(r.rule.before).length-1;insertions+=count;
 check(count===r.insertions,"repair_count:"+r.path);
 check(before.text.split(r.rule.before).join(r.rule.after)===after.text,"whole_forward_inverse:"+r.path);
 check(after.text.split(r.rule.after).join(r.rule.before)===before.text,"whole_reverse_inverse:"+r.path);
 const old=records(before),cur=records(after);
 check(eq(old.map(x=>[x.name,x.type]),cur.map(x=>[x.name,x.type])),"all_types_unchanged:"+r.path);
 check(eq([...before.text.matchAll(/^#print axioms .+$/gm)].map(x=>x[0]),[...after.text.matchAll(/^#print axioms .+$/gm)].map(x=>x[0])),"all_prints_unchanged:"+r.path);
}
check(insertions===132&&input.inverse.total_insertions===132,"exact_132_preventive_unfolds");
check(input.generator.text===input.old_generator.text.split(input.inverse.generator_inverse.before).join(input.inverse.generator_inverse.after),"single_generator_template_repair");
check(input.old_generator.text===input.generator.text.split(input.inverse.generator_inverse.after).join(input.inverse.generator_inverse.before),"generator_inverse");
for(const s of input.old_index.sources.filter(x=>!input.inverse.repairs.some(r=>r.path===x.path))){
 const now=input.index.sources.find(x=>x.path===s.path);
 check(eq(s,now),"untouched_index_source:"+s.path);
}
const saved=input.saved;
check(saved.status==="COMPLETE"&&saved.counts.physical_nodes===1156,"saved_complete_basis");
const deadRoots=new Set(saved.root_summaries.filter(r=>r.status==="DEAD_BY53").map(r=>r.root));
const cmp=(a,b)=>{for(let i=0;i<Math.min(a.length,b.length);i++){if(a[i]!==b[i])return a[i]-b[i];}return a.length-b.length;};
const sorted=qs=>qs.slice().sort(cmp),key=q=>JSON.stringify(q),rowKey=q=>q.reduce((a,x)=>a*19+x,0);
const phaseSets={},rowsByPhase={};
for(const layer of saved.layers){
 const s=layer.phase,allNodes=layer.node_ids.map(id=>saved.nodes[id]),full=sorted(allNodes.map(n=>n.prefix));
 const deadNodes=allNodes.filter(n=>n.context_ids.some(c=>deadRoots.has(saved.context_table[c].root)));
 const dead=sorted(deadNodes.map(n=>n.prefix));
 rowsByPhase[s]={full,dead};phaseSets[s]={full:new Set(full.map(key)),dead:new Set(dead.map(key))};
 check(new Set(full.map(key)).size===full.length&&new Set(dead.map(key)).size===dead.length,"saved_distinct_literal_rows:"+s);
 for(const kind of ["full","dead"]){
  const qs=rowsByPhase[s][kind],literal=natRows(decl(kind+"At"+s).body);
  check(eq(qs,literal),"complete_saved_layer_literal:"+kind+s,{rows:qs.length});
  const t=parseTree(decl(kind+"Tree"+s).body);
  check(eq(t.rows,qs)&&t.nodes===qs.length,"complete_tree_inorder:"+kind+s);
  check(decl(kind+"Forest"+s).body===".leaf "+kind+"Tree"+s,"forest_leaf_exact:"+kind+s);
  check(decl(kind+"_members"+s).body==="by\n  rfl","members_rfl:"+kind+s);
  check(decl(kind+"_members"+s).type==="theorem "+kind+"_members"+s+" : forestMembers "+kind+"Forest"+s+"="+kind+"At"+s,"members_type:"+kind+s);
  for(let j=0;j<qs.length;j++){
   const q=qs[j],depth=13-Math.floor((s-21)/4);
   check(q.length===depth&&q.every(x=>Number.isInteger(x)&&x>=0&&x<19),"literal_shape:"+kind+s+":"+j);
   if(j)check(cmp(qs[j-1],q)<0&&rowKey(qs[j-1])<rowKey(q),"tree_key_order:"+kind+s+":"+j);
   const n=allNodes.find(n=>eq(n.prefix,q));
   literal_bindings.push({kind,phase:s,row_index:j,prefix:q,node_id:n.id,context_ids:n.context_ids,dead_context_ids:n.context_ids.filter(c=>deadRoots.has(saved.context_table[c].root))});
  }
  if(s<53){
   const names=[],concatenated=[];
   const expectedCount=Math.max(1,Math.ceil(qs.length/16));
   for(let j=0;j<expectedCount;j++){
    const pname=kind+"Part"+s+"_"+j,ps=natRows(decl(pname).body),want=qs.slice(16*j,16*(j+1));
    check(eq(ps,want)&&ps.length<=16,"exact_chunk:"+pname,{rows:ps.length});names.push(pname);concatenated.push(...ps);
    const proof=decl(kind+"Step"+s+"_part"+j);
    check(proof.type==="theorem "+kind+"Step"+s+"_part"+j+" :\n    forestStepClaim "+s+" "+pname+" "+kind+"Forest"+(s+1)+" (guard "+(s+1)+")","part_full_predicate_type:"+proof.name);
    check(proof.body==="by\n  unfold forestStepClaim\n  decide","part_kernel_proof:"+proof.name);
    partitions.push({phase:s,kind,index:j,rows:ps.length,source:pname,theorem:proof.qualified_name,full:proof.full_pin});
   }
   check(eq(concatenated,qs),"all_chunks_exact:"+kind+s);
   const step=decl(kind+"Step"+s);
   check(step.type==="theorem "+kind+"Step"+s+" :\n    forestStepClaim "+s+" "+kind+"At"+s+" "+kind+"Forest"+(s+1)+" (guard "+(s+1)+")","step_type:"+kind+s);
   let proof=kind+"Step"+s+"_part"+(names.length-1);
   for(let j=names.length-2;j>=0;j--)proof="(append_sources "+s+" _ _ "+kind+"Forest"+(s+1)+" (guard "+(s+1)+") "+kind+"Step"+s+"_part"+j+" "+proof+")";
   const body="by\n  change forestStepClaim "+s+" ("+names.join(" ++ ")+") "+kind+"Forest"+(s+1)+" (guard "+(s+1)+")\n  exact "+proof;
   check(step.body===body,"entire_append_sources_assembly:"+kind+s);
  }
 }
}
const edgeBySource=new Map();
for(const e of saved.edges){const k=e.source_id+"|"+e.eta;if(edgeBySource.has(k))throw Error("Duplicate saved edge");edgeBySource.set(k,e);}
for(let s=45;s<=52;s++)for(const kind of ["full","dead"])for(const q of rowsByPhase[s][kind]){
 const n=saved.nodes.find(n=>n.phase===s&&eq(n.prefix,q));if(!n)throw Error("No literal node");
 for(const eta of [0,1]){
  const e=edgeBySource.get(n.id+"|"+eta);check(!!e,"saved_branch_exists:"+kind+s+":"+n.id+":"+eta);
  if(!e)continue;
  const accepted=e.partial_edge.value&&e.target_guard.value;
  check(accepted===(e.target_id!==null),"saved_acceptance_flags:"+kind+s+":"+n.id+":"+eta);
  if(accepted)check(phaseSets[s+1][kind].has(key(e.destination)),"saved_target_literal:"+kind+s+":"+n.id+":"+eta);
  step_obligations.push({kind,phase:s,source_id:n.id,eta,edge_id:e.id,target_id:e.target_id,partial_edge_stored:e.partial_edge.value,guard_stored:e.target_guard.value,accepted,finite_claim_retains_both_premises:true});
 }
}
check(partitions.length===132,"132_finite_parts");
check(step_obligations.length===3962,"3962_source_bit_obligation_bindings");
check(rowsByPhase[53].dead.length===0,"empty_dead_terminal_literal");
const initial=natRows(decl("initial45").body),live=natRows(decl("live45").body);
check(eq(initial,saved.root_summaries.map(r=>r.prefix)),"initial43_in_original_order");
check(eq(live,sorted(saved.root_summaries.filter(r=>r.status==="SURVIVES_THROUGH53").map(r=>r.prefix))),"live7_saved_rows");
check(initial.every(q=>phaseSets[45].full.has(key(q))),"initial_full_membership_literal");
check(initial.every(q=>phaseSets[45].dead.has(key(q))||live.some(x=>eq(x,q))),"initial_dead_or_live_literal");
check(decl("initial_full_cover").full==="theorem initial_full_cover : initial45.all (fun q => decide (q∈fullAt45))=true := by decide","initial_full_closed_statement");
check(decl("initial_partition").full==="theorem initial_partition : initial45.all (fun q => decide (q∈deadAt45 ∨ q∈live45))=true := by decide","initial_partition_closed_statement");
check(decl("dead_empty53").full==="theorem dead_empty53 : deadAt53=[] := rfl","dead_empty_rfl");
check(decl("saved_counts").full==="theorem saved_counts : initial45.length=43 ∧ deadAt45.length=36 ∧ live45.length=7 ∧ fullAt53.length=44 := by decide","saved_count_statement");
const matched=natRows(decl("matched53").body),residual=natRows(decl("residual53").body);
check(eq(matched,sorted(input.lookup.matched.map(r=>r.prefix))),"matched26_saved_lookup_literal");
check(eq(residual,sorted(input.lookup.missing.map(r=>r.prefix))),"residual18_saved_lookup_literal");
check(matched.length===26&&residual.length===18,"matched_residual_counts");
check(eq(sorted(matched.concat(residual)),rowsByPhase[53].full),"endpoint_partition_exact");
const oldAt53=natRows(records(input.old53_tree).find(r=>r.name==="fullAt53").body);
for(const r of input.lookup.matched){
 check(r.provider_indices.length>0,"provider_record_nonempty:"+r.query_index);
 for(const i of r.provider_indices)check(eq(oldAt53[i],r.prefix),"provider_saved_index_literal:"+r.query_index+":"+i);
}
for(const r of input.lookup.records){
 const node=saved.nodes[r.node_id];
 check(node.phase===53&&eq(node.prefix,r.prefix)&&eq(node.context_ids,r.context_ids),"lookup_same_terminal_context:"+r.query_index);
}
check(decl("initial45_eq_unmatched").full==="theorem initial45_eq_unmatched : initial45=Terminal22Selected16FreshPhase45Partition.unmatched45 := by decide","unmatched_equality_statement");
const partitionRows=records(input.partition_finite).find(r=>r.name==="unmatched45");
check(eq(initial,natRows(partitionRows.body)),"initial_equals_existing_unmatched43");
check(decl("endpoint_partition").full==="theorem endpoint_partition : fullAt53.all (fun q => decide (q∈matched53 ∨ q∈residual53))=true := by decide","endpoint_partition_statement");
check(decl("matched53_provider").full==="theorem matched53_provider : matched53.all (fun q => decide (q∈Terminal22Selected16CodeOneThirdResidualThrough53.fullAt53))=true := by decide","matched_provider_statement");
check(decl("endpoint_counts").full==="theorem endpoint_counts : matched53.length=26 ∧ residual53.length=18 := by decide","endpoint_counts_statement");
const oldns="Terminal22Selected16CodeOneThirdResidualThrough53",newns="Terminal22Selected16Fresh43Through53";
const expectedActual=input.old_actual.text.split(oldns).join(newns)
 .replaceAll("have hg := caps_guards46_to53","have hg := "+oldns+".caps_guards46_to53")
 .replace("forty-nine","thirty-six").replace("set_option maxRecDepth 10000","set_option maxRecDepth 100000");
const actual=sourceMap.get(stem+"Actual").text;
check(actual===expectedActual,"complete_accepted_eight_step_skeleton_copy");
const calls=[...actual.matchAll(/\(caps_forest_forward_mem width rows hc b hb (\d+) \(by decide\)\s+(\d+) \(by decide\) \(by omega\) (full|dead)At(\d+) (full|dead)Forest(\d+) \(guard (\d+)\)\s+(\w+) \(hg (\d+) \(by decide\) \(by decide\)\) (full|dead)Step(\d+)\)/g)];
check(calls.length===16,"sixteen_actual_calls");
for(let i=0;i<calls.length;i++){
 const m=calls[i],kind=i<8?"full":"dead",s=45+(i%8),k=13-Math.floor((s-21)/4),nextDepth=13-Math.floor((s+1-21)/4);
 check(+m[1]===s&&+m[2]===k&&m[3]===kind&&+m[4]===s&&m[5]===kind&&+m[6]===s+1&&+m[7]===s+1&&+m[9]===s+1&&m[10]===kind&&+m[11]===s,"same_actual_call:"+kind+s);
 check(k-(s%4===0?1:0)===nextDepth&&k>0&&k<=15&&s<=52,"actual_depth_and_range:"+kind+s);
 check(m[8]===(s===45?"hentry":"h"+s),"actual_chain_input:"+kind+s);
}
for(const name of ["caps_full_from45_to53","caps_dead45_excluded","caps_initial45_cover","caps_unmatched45_cover18","caps_residual24_cover18"]){
 const r=decl(name);
 for(const fragment of ["(width : Nat)","(rows : List (List Nat))","(hc : capsB width rows=true)","(b : Nat)","(hb : b=0 ∨ b=80 ∨ b=160)","(hw15 : 15≤width)","(h27 : (rows.getD (b+27) []).take 7=[14,13,6,4,6,5,2])","(h36 : (rows.getD (b+36) []).getD 4 0=13)"])
  check(r.type.includes(fragment),"actual_scope:"+name+":"+fragment);
}
const context=decl("caps_residual24_cover18");
check(context.type.includes("(code : Fin 8)")&&context.type.includes("(hremaining : code.val/2=1)"),"original_Fin8_division_restriction");
check(context.type.includes("code.val=highCarry (b+22) (rows.getD (b+22) []) 12+\n      2*highCarry (b+23) (rows.getD (b+23) []) 12+\n      4*highCarry (b+24) (rows.getD (b+24) []) 12"),"same_packed_carry_expression");
check(context.type.includes("(rows.getD (b+24) []).take 15∈Terminal22Selected16FreshPhase23Code1Residual.residual24Rows"),"actual_residual24_entry");
check(context.body==="by\n  have h45 := Terminal22Selected16FreshPhase45Partition.caps_residual24_unmatched45\n    width rows hc b hb hw15 h27 h36 code hcode hremaining hsrc\n  exact caps_unmatched45_cover18 width rows hc b hb hw15 h27 h36 h45","complete_same_context_composition");
check(decl("caps_unmatched45_cover18").body.includes("Terminal22Selected16CodeOneThirdClosed.caps_full53_excluded\n      width rows hc b hb (by omega) hold"),"matched_provider_same_caps_base_width");
check(decl("guard").body==="Terminal22Selected16CodeOneThirdResidualThrough53.guard","full_inherited_guard_alias");
const basisMap=new Map(input.basis.map(d=>[d.pin.git_blob,d]));
for(const d of input.basis)pinCheck(d,"basis_source_pin:"+d.module);
const declaredNewBasis=new Map();
for(const d of input.local_basis)for(const r of records(d))declaredNewBasis.set(r.qualified_name,r);
const wantedLocal=[
"W20ScalarT240.PrefixTreeMembership.PrefixTree","W20ScalarT240.PrefixTreeMembership.key","W20ScalarT240.PrefixTreeMembership.members","W20ScalarT240.PrefixTreeMembership.contains","W20ScalarT240.PrefixTreeMembership.contains_mem",
"W20ScalarT240.PrefixTreeForest.Forest","W20ScalarT240.PrefixTreeForest.forestMembers","W20ScalarT240.PrefixTreeForest.forestContains","W20ScalarT240.PrefixTreeForest.forest_contains_mem","W20ScalarT240.PrefixTreeForest.forestStepClaim","W20ScalarT240.PrefixTreeForest.append_sources","W20ScalarT240.PrefixTreeForest.caps_forest_forward_mem",
"W20ScalarT240.Terminal22Selected16CodeOneThirdResidualThrough53.guard","W20ScalarT240.Terminal22Selected16CodeOneThirdResidualThrough53.guard_eq_oneGuard","W20ScalarT240.Terminal22Selected16CodeOneThirdResidualThrough53.caps_guards46_to53",
"W20ScalarT240.Terminal22Selected16ShorterProviders.oneGuard","W20ScalarT240.Terminal22Selected16ShorterProviders.thirdDepth","W20ScalarT240.Terminal22Selected16ShorterProviders.caps_shorter_guards",
"W20ScalarT240.Terminal22Selected16FreshPhase45Partition.unmatched45",
"W20ScalarT240.Terminal22Selected16FreshPhase45Partition.caps_phase45_unmatched",
"W20ScalarT240.Terminal22Selected16FreshPhase45Partition.caps_residual24_unmatched45",
"W20ScalarT240.Terminal22Selected16CodeOneThirdResidualThrough53.fullAt53",
"W20ScalarT240.Terminal22Selected16CodeOneThirdClosed.caps_full53_excluded"
];
for(const n of wantedLocal){const r=declaredNewBasis.get(n);if(!r)throw Error("Missing called local "+n);called.push({...r,role:"complete_current_called_declaration"});}
const extraNames=new Set([
"W20ScalarT240.leftRows","W20ScalarT240.leftRow","W20ScalarT240.clock","W20ScalarT240.advance","W20ScalarT240.cut","W20ScalarT240.norm","W20ScalarT240.leftLow","W20ScalarT240.leftHigh","W20ScalarT240.leftHighDigit",
"W20ScalarT240.ExceptionalPrefix.partialRaw","W20ScalarT240.ExceptionalPrefix.partialEdgeB","W20ScalarT240.headDigit","W20ScalarT240.headDomain",
"W20ScalarT240.Terminal22N12OneCoefficientRestriction.restrictionGuard","W20ScalarT240.Terminal22TenOneTwoSevenCut.targetGuard","W20ScalarT240.Terminal22TenOneEightEighteenNextColumn.extendedGuard","W20ScalarT240.Terminal22Preimage171Earlier.oneGuard",
"W20ScalarT240.PrefixWindow45.Terminal53.terminalDomain","W20ScalarT240.PrefixWindow45.profileWidth","W20ScalarT240.Terminal53CarryDomain.pairDomain",
"W20ScalarT240.capsB","W20ScalarT240.JointChargeSupport.highCarry",
"W20ScalarT240.Terminal22Selected16FreshPhase23Code1Residual.residual24Rows"
]);
for(const original of input.inherited_records){const r={...original,source:original.source??original.source_pin,start_byte:original.start_byte??original.start_utf8,end_byte:original.end_byte??original.end_utf8};if(extraNames.has(r.qualified_name)&&!called.some(x=>x.qualified_name===r.qualified_name))called.push({...r,role:"retained_complete_called_declaration"});}
check(extraNames.size===called.filter(r=>extraNames.has(r.qualified_name)).length,"all_required_retained_calls_present");
for(const r of called){
 const d=basisMap.get(r.source.git_blob);if(!d)throw Error("Called whole source missing "+r.qualified_name);
 check(r.type+r.separator+r.body===r.full,"called_reconstruction:"+r.qualified_name);
 check(eq(H.pin(r.full),r.full_pin)&&eq(H.pin(r.type),r.type_pin)&&eq(H.pin(r.body),r.body_pin),"called_three_subpins:"+r.qualified_name);
 const bytes=H.utf8(d.text),actualBytes=bytes.slice(r.start_byte,r.end_byte);
 check(eq(Array.from(actualBytes),Array.from(H.utf8(r.full))),"called_full_source_interval:"+r.qualified_name);
 check(r.module===d.module,"called_physical_module:"+r.qualified_name);
}
const calledMap=new Map(called.map(r=>[r.qualified_name,r]));
const claim=calledMap.get("W20ScalarT240.PrefixTreeForest.forestStepClaim").full;
check(claim.includes("∀ c : Fin 2")&&claim.includes("partialEdgeB s q ((partialRaw s q c.val).drop (advance s)) c.val = true →")&&claim.includes("guard ((partialRaw s q c.val).drop (advance s)) = true →")&&claim.includes("forestContains ((partialRaw s q c.val).drop (advance s)) dst = true"),"full_physical_guard_both_bit_claim");
check(!claim.includes("saved")&&!claim.includes("edge_id"),"graph_absence_is_not_a_Lean_premise");
const excluded=calledMap.get("W20ScalarT240.Terminal22Selected16CodeOneThirdClosed.caps_full53_excluded");
check(excluded.type.includes("(hw6 : 6≤width)")&&!excluded.type.includes("hcode")&&!excluded.type.includes("h27")&&!excluded.type.includes("h36"),"provider_has_no_old_code_or_profile_premise");
const srcOrder=input.sources.map(s=>s.module),basisModules=new Set(input.basis.map(d=>d.module)),dependency_status=[];
for(const s of source_summaries)for(const m of s.imports){
 const pos=srcOrder.indexOf(m),here=srcOrder.indexOf(s.module);
 check((pos>=0&&pos<here)||basisModules.has(m),"direct_import_resolves:"+s.module+":"+m);
 dependency_status.push({source:s.module,import:m,kind:pos>=0?"current_source":"retained_exact_reference",native_acceptance_claimed:false});
}
const prints=source_summaries.reduce((a,s)=>a+s.prints.length,0);
check(prints===179,"179_exact_print_selectors");
check(own.length===370,"370_complete_own_declarations");
return {schema:"p196-fresh43-source-math-api-comparison-v1",status:failures.length?"FAILED":"PASS",checks:checks.length,failures,
 counts:{sources:input.sources.length,own:own.length,called:called.length,prints,parts:partitions.length,literal_bindings:literal_bindings.length,source_bit_obligations:step_obligations.length,preventive_insertions:insertions},
 check_records:checks,source_summaries,literal_bindings,partitions,step_obligations,dependency_status,
 complete_api:{schema:"p196-fresh43-complete-source-api-v1",status:"SOURCE_ONLY_NATIVE_PENDING",own,called,whole_sources:input.sources.concat(input.basis),direct_imports:dependency_status,prints:source_summaries.map(s=>({module:s.module,selectors:s.prints}))},
 qualification:{physical_or_guard_evaluations:0,query_calls:0,generator_calls:0,Lean_or_native_calls:0,fixture_or_controller_calls:0,
 source01_status:"SOURCE_INFERRED_PREVENTIVE_NOT_INVOKED",current_status:"SOURCE02_EXPLICIT_UNFOLD_NATIVE_PENDING",same_caps_rows_base_width15_h27_h36:true,
 final_context:"Retains the original Fin8 packed code and code.val/2=1; only matched phase53 rows use an arbitrary-entry width6 exclusion.",
 live45_count:7,residual53_count:18,global_exclusion_claim:false}};
}
