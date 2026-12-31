function sameWrapperChecks(I,H){
const A=I.api,S=I.source,R=I.registry,L=I.ledger,Sel=I.selection,Inv=I.inverse;
const C=[],add=(id,pass,detail)=>{const r={id,pass:!!pass};if(detail!==undefined)r.detail=detail;C.push(r);},eq=(x,y)=>JSON.stringify(x)===JSON.stringify(y),pin=p=>({git_blob:p?.git_blob,bytes:p?.bytes,sha256:p?.sha256}),norm=s=>s.replace(/\s+/g," ").trim();
const W=new Map(A.whole_sources.map(w=>[w.module,w])),N=new Map(A.current_boundary.nodes.map(n=>[n.module,n])),reg=new Map(R.map(r=>[r.module,r])),sel=new Map(Sel.subjects.map(s=>[s.module,s])),consumed=new Set(L.consumed_source_ids),own=A.subjects[0];
const imports=s=>[...s.matchAll(/^import\s+([^\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/));
add("subject.one",A.subjects.length===1);add("subject.identity",eq(H(S),pin(own.source))&&own.full_source===S);add("subject.independent_identity",eq(pin(own.source),pin(I.sourcePin)));
add("subject.imports",eq(imports(S),own.imports)&&eq(own.imports,["P196.W20ScalarT240.Terminal69FiveSeventhThirteenReturnActual","P196.W20ScalarT240.Terminal69FiveFourteenNextThirteenActual"]));
add("subject.options",eq(S.match(/^set_option .+$/gm),own.options));add("subject.namespace",S.includes("namespace W20ScalarT240.Terminal69FiveSeventhNextPhase2\n")&&S.trimEnd().endsWith("end W20ScalarT240.Terminal69FiveSeventhNextPhase2"));
add("subject.no_holes",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(S.replace(/^#print axioms.*$/gm,"")));
add("subject.notselected",!sel.has(own.module));add("subject.notconsumed",!consumed.has(own.source.git_blob));add("subject.notaccepted",!reg.has(own.module));
const heads=[...S.matchAll(/^(?:(private|protected)\s+)?(abbrev|def|structure|theorem)\s+([A-Za-z0-9_]+)/gm)];
add("own.seven_declarations",heads.length===7&&A.own_declarations.length===7);add("own.declaration_order",eq(heads.map(m=>m[3]),A.own_declarations.map(d=>d.name)));
add("own.no_private_alias",A.direct_private_helper_bindings.length===0&&A.own_elaborators.length===0&&!/^private /m.test(S));
add("own.literal_audits",eq(S.match(/^#print axioms .+$/gm),own.literal_ordered_audits)&&own.literal_ordered_audits.length===4);
for(const [i,a]of own.audit_records.entries()){const d=A.own_declarations.find(d=>d.name===a.name);add("audit.public."+i,d?.visibility==="public"&&a.visibility==="public");add("audit.literal."+i,a.command===own.literal_ordered_audits[i]);add("audit.expected."+i,a.expected_printed_name===d?.qualified_name&&own.audits[i]===a.expected_printed_name);}
add("inverse.single",Inv.operations.length===1);const op=Inv.operations[0];add("inverse.before_absent",op.before===null);add("inverse.after",eq(pin(op.after),pin(own.source))&&op.full_after===S);add("inverse.reverse",op.reverse.operation==="DELETE_EXACT_ADDED_FILE"&&eq(pin(op.reverse.expected_source),pin(own.source)));add("inverse.path",op.path==="lean/P196/W20ScalarT240/Terminal69FiveSeventhNextPhase2Actual.lean");
add("canonical.registry",R.length===1053&&eq(A.current_boundary.registry,pin(I.registryPin)));add("canonical.ledger",L.count===732&&consumed.size===732&&eq(A.current_boundary.consumption,pin(I.ledgerPin)));add("canonical.selection",Sel.subjects.length===76&&eq(A.current_boundary.native61_selection,pin(I.selectionPin)));
const expectedWhole=new Map(I.expectedWhole.map(w=>[w.module,w]));add("whole.count68",W.size===68&&A.whole_sources.length===68&&expectedWhole.size===68);
for(const [i,w]of A.whole_sources.entries()){const e=expectedWhole.get(w.module);add("whole.hash."+i,eq(H(w.full_source),pin(w.source)));add("whole.imports."+i,eq(imports(w.full_source),w.imports));add("whole.composition."+i,!!e&&e.full_source===w.full_source&&eq(pin(e.source),pin(w.source)));add("whole.boundary."+i,eq(pin(N.get(w.module)?.source),pin(w.source))&&eq(N.get(w.module)?.imports,w.imports));}
const expectedDecl=new Map([...I.r13.own_declarations,...I.r13.retained_defining_contracts,...I.r14.own_declarations].map(d=>[d.module+"."+d.name,d]));
add("retained.count1002",expectedDecl.size===1002&&A.retained_defining_contracts.length===1002);
for(const [i,d]of A.retained_defining_contracts.entries()){const e=expectedDecl.get(d.module+"."+d.name);add("retained.parent_body."+i,!!e&&e.full_declaration===d.full_declaration&&e.full_type===d.full_type&&eq(pin(e.source),pin(d.source)));}
for(const [scope,rows]of [["own",A.own_declarations],["direct",A.direct_contracts],["retained",A.retained_defining_contracts]])for(const [i,d]of rows.entries()){const w=W.get(d.module),k=scope+"."+i+"."+d.name;add("decl.source."+k,!!w&&eq(pin(w.source),pin(d.source)));add("decl.nonempty."+k,!!d.full_type&&d.full_declaration.length>d.full_type.length);add("decl.body."+k,!!w&&w.full_source.includes(d.full_declaration));add("decl.hash."+k,eq(H(d.full_declaration),pin(d.declaration_identity)));add("decl.typeprefix."+k,d.full_declaration.startsWith(d.full_type));if(scope==="own")add("decl.offset."+k,w.full_source.slice(d.source_start_utf16,d.source_start_utf16+d.full_declaration.length)===d.full_declaration);}
add("direct.nine",A.direct_contracts.length===9);
add("aliases.r13_six_exact",A.inherited_alias_closures.r13.length===6&&eq(A.inherited_alias_closures.r13,I.r13.direct_private_helper_bindings));
add("aliases.r14_five_exact",A.inherited_alias_closures.r14.length===5&&eq(A.inherited_alias_closures.r14,I.r14Contracts.private_bindings));
const reachable=(from,to)=>{const seen=new Set(),q=[from];while(q.length){const n=q.pop();if(n===to)return true;if(seen.has(n))continue;seen.add(n);for(const x of N.get(n)?.imports||[])if(x.startsWith("P196."))q.push(x);}return false;};
for(const [g,aliases]of [["r13",A.inherited_alias_closures.r13],["r14",A.inherited_alias_closures.r14]])for(const [i,b]of aliases.entries()){
 const binding=W.get(b.binding_module),target=W.get(b.target_module),k=g+"."+i;
 add("alias.binding_pin."+k,eq(pin(binding?.source),pin(b.binding_source)));add("alias.binding_text."+k,!!binding&&binding.full_source.includes(b.full_binding));add("alias.target_pin."+k,eq(pin(target?.source),pin(b.target_source)));add("alias.target_text."+k,!!target&&target.full_source.includes(b.target_declaration.full_declaration));add("alias.target_type."+k,b.target_declaration.full_declaration.startsWith(b.target_declaration.full_type));add("alias.import_binding."+k,reachable(own.module,b.binding_module));add("alias.import_target."+k,reachable(own.module,b.target_module));}
add("parents.r13_source_peer",I.r13Peer.status==="CLOSED_NO_SOURCE_AMENDMENT_NO_EXECUTION"&&eq(pin(I.r13Peer.api),pin(I.r13Pin))&&I.r13Peer.actual.git_blob==="9534a6dd887687075e49bbf29ead5ea480fa1438");
add("parents.r14_source_peer",I.r14Peer.status==="CLOSED_NO_SOURCE_AMENDMENT_SOURCE_ONLY"&&I.r14Peer.subjects.some(s=>s.source.git_blob==="db9903fd1a3ed5aa05e95168ea66b5215e465b03"));
add("parents.r14_historical_pending_preserved",I.historicalApi.parents.r14.actual_independent_peer==="PENDING_FRONTIER_COMPLETE_PAIR_REVIEW");
add("overlay.historical_api",eq(I.peerOverlay.historical_api,pin(I.apiPin)));
const typeEdit=I.peerOverlay.updates.find(u=>u.path==="/retained_defining_contracts/985/full_type"),peerEdit=I.peerOverlay.updates.find(u=>u.path==="/parents/r14/actual_independent_peer");
add("overlay.two_fields_only",I.peerOverlay.updates.length===2&&!!typeEdit&&!!peerEdit);
add("overlay.r14_completion",peerEdit?.before===I.historicalApi.parents.r14.actual_independent_peer&&peerEdit?.after.index.git_blob==="aa2bef63e6e70922ffb93d1022b913f59e6c7fd3"&&eq(peerEdit.after,A.parents.r14.actual_independent_peer));
add("overlay.complete_type",typeEdit?.before===I.historicalApi.retained_defining_contracts[985].full_type&&typeEdit?.after===I.r14.own_declarations.find(d=>d.name==="selected_of_equations").full_type&&typeEdit.after===A.retained_defining_contracts[985].full_type);
add("overlay.complete_body_unchanged",I.historicalApi.retained_defining_contracts[985].full_declaration===A.retained_defining_contracts[985].full_declaration);
let forward=I.historicalRaw;for(const op of I.peerOverlay.field_reverse_delta){add("overlay.forward_span."+op.field,forward.slice(op.offset_utf16,op.offset_utf16+op.before.length)===op.before);forward=forward.slice(0,op.offset_utf16)+op.after+forward.slice(op.offset_utf16+op.before.length);}
add("overlay.whole_forward",forward===JSON.stringify(A)+"\n");
let reverse=forward;for(const op of I.peerOverlay.field_reverse_delta.slice().reverse()){add("overlay.reverse_span."+op.field,reverse.slice(op.offset_utf16,op.offset_utf16+op.after.length)===op.after);reverse=reverse.slice(0,op.offset_utf16)+op.before+reverse.slice(op.offset_utf16+op.after.length);}
add("overlay.whole_reverse",reverse===I.historicalRaw&&eq(H(reverse),pin(I.apiPin)));
const digest=H(forward);add("overlay.materialized_digest",digest.bytes===I.peerOverlay.materialized_view.bytes&&digest.sha256===I.peerOverlay.materialized_view.sha256);
add("overlay.sources_exact",eq(A.subjects,I.historicalApi.subjects)&&eq(A.whole_sources,I.historicalApi.whole_sources)&&eq(A.current_boundary,I.historicalApi.current_boundary));
add("overlay.no_source_delta",I.peerOverlay.source_mutations===0&&I.peerOverlay.acceptance_changes===0);
const B=A.current_boundary,counts={accepted:0,selected:0,outside:0};
add("boundary.count596",B.nodes.length===596&&N.size===596);add("boundary.no_missing_cycles",B.missing.length===0&&B.cycles.length===0);
const outsideKnown=new Map([...I.r13.subjects,...I.r14.subjects,...I.root5.subjects,A.subjects[0]].map(x=>[x.module,x]));
for(const [i,n]of B.nodes.entries()){const r=reg.get(n.module),s=sel.get(n.module);if(r){counts.accepted++;add("boundary.accepted.source."+i,eq(pin(r.source),pin(n.source)));add("boundary.accepted.imports."+i,eq(r.imports,n.imports));add("boundary.accepted.status."+i,n.status==="ACCEPTED1053_RESTORE_ONLY");add("boundary.accepted.object."+i,eq(n.current_authority?.object||n.authority?.object,r.object));}else if(s){counts.selected++;add("boundary.selected.source."+i,eq(pin(s.source),pin(n.source)));add("boundary.selected.imports."+i,eq(s.imports,n.imports));add("boundary.selected.position."+i,s.index===n.native61_index);add("boundary.selected.status."+i,n.status==="SELECTED_NATIVE61_OUTCOME_UNKNOWN");add("boundary.selected.unconsumed_baseline."+i,!consumed.has(n.source.git_blob));}else{counts.outside++;const x=outsideKnown.get(n.module);add("boundary.outside.exact."+i,!!x&&eq(pin(x.source),pin(n.source)));add("boundary.outside.status."+i,n.status.includes("OUTSIDE_NATIVE61"));add("boundary.outside.unconsumed."+i,!consumed.has(n.source.git_blob));}}
add("boundary.status_counts",eq(counts,{accepted:536,selected:53,outside:7}));
const expectedEdges=B.nodes.flatMap(n=>n.imports.map(to=>({from:n.module,to,kind:to.startsWith("P196.")?"project":"sdk"}))),edgeKey=e=>e.from+"->"+e.to+":"+e.kind;
add("boundary.exact_edges",eq(B.edges.map(edgeKey).sort(),expectedEdges.map(edgeKey).sort()));
const order=new Map(B.topological_modules.map((n,i)=>[n,i]));add("boundary.complete_order",order.size===N.size&&[...N.keys()].every(n=>order.has(n)));
for(const [i,e]of B.edges.entries())if(e.kind==="project")add("boundary.order."+i,order.get(e.to)<order.get(e.from));
for(const [i,n]of B.nodes.entries())add("boundary.reachable."+i,reachable(own.module,n.module));
const ownDecl=new Map(A.own_declarations.map(d=>[d.name,d])),profile=ownDecl.get("OriginalProfile").full_declaration,args=profile.match(/prior : Terminal69FiveSeventhColumnRefined\.OriginalProfile ([^\n]+)/)?.[1];
const list=args.trim().split(/\s+/);add("witnesses105.args",list.length===108);
for(const [field,ns]of [["prior","Terminal69FiveSeventhColumnRefined"],["thirteen","Terminal69FiveSeventhThirteenReturn"],["fourteen","Terminal69FiveFourteenNextThirteen"]])add("witnesses.same_field."+field,profile.includes("  "+field+" : "+ns+".OriginalProfile "+args+"\n"));
const callArgs="width rows hc base hb "+list.slice(3).join(" ")+" old";
add("witnesses.same_r13_call",norm(S).includes("have thirteen := Terminal69FiveSeventhThirteenReturn.profile_original "+callArgs));
add("witnesses.same_r14_call",norm(S).includes("have fourteen := Terminal69FiveFourteenNextThirteen.profile_original "+callArgs));
add("witnesses.original105_manifest",A.witnesses.original_count===105&&A.witnesses.new_count===0);
add("witnesses.retain_both",S.includes("prior := old")&&S.includes("thirteen := thirteen")&&S.includes("fourteen := fourteen"));
const oldProfile=A.direct_contracts.find(d=>d.name==="OriginalProfile"&&d.module.endsWith(".Terminal69FiveSeventhColumnRefinedActual"));
add("witnesses.same_binder_types",ownDecl.get("OriginalProfile").full_type===oldProfile.full_type);
const parentCaller=A.direct_contracts.find(d=>d.name==="caps_phase57_five_seventeen_four69two_seventh69_five_refined_profile");
const caller=ownDecl.get("caps_phase57_five_seventeen_four69two_seventh69_five_return_profile");
add("caller.whole_type_preserved",caller.full_type.replace(caller.name,parentCaller.name)===parentCaller.full_type);
add("caller.same_original_application",norm(S).includes("Terminal69FiveSeventhColumnRefined."+parentCaller.name+" width rows hc base hb hfive hseventeen hfifth hone htwo"));
add("branch.exhaustive_cover_twice",(S.match(/rcases \(old\.five_eighth_values five\)\.1 with h13 \| h14/g)||[]).length===2);
add("branch.r13_selected_projection",norm(S).includes("rcases thirteen.thirteen_coupling five h13 with ⟨n9,a76one,v11,b77zero,v2,v4,d79one,z10,a1zero,y2,p4⟩"));
add("branch.r13_row_projection",S.includes("(thirteen.thirteen_actual five h13).2.2.1"));
add("branch.r14_selected_projection",S.includes("rcases fourteen.selected five h14 with ⟨p13,z5,y6,a0one,a1one⟩"));
add("branch.r14_row_projection",S.includes("fourteen.next_row five h14"));
add("return_port.free_a0_first",ownDecl.get("ReturnPort").full_declaration.includes("(r69=13 ∧ p2=4 ∧ z0=10 ∧ y1=2 ∧ a1=0) ∨"));
add("return_port.second_complete",ownDecl.get("ReturnPort").full_declaration.includes("(r69=14 ∧ p2=13 ∧ z0=5 ∧ y1=6 ∧ a0=1 ∧ a1=1)"));
add("row_correlation.preserved",profile.includes("(Q rows base 69).getD 7 0=13 ∧")&&profile.includes("(Q rows base 69).getD 7 0=14 ∧")&&profile.includes("[3,9,15,4]")&&profile.includes("[3,9,15,13]"));
add("wrapper.no_new_arithmetic_certificate",!/\b(decide|omega|native_decide)\b/.test(S));
return {schema:"P196_SAME_RETURN_WRAPPER_INDEPENDENT_STATIC_REVIEW_V1",count:C.length,passed:C.filter(c=>c.pass).length,failed:C.filter(c=>!c.pass),checks:C,statusCounts:counts,qualification:"Text/hash/API/interface/dependency checks only; no Lean, theorem, certificate, provider or native execution."};
}
