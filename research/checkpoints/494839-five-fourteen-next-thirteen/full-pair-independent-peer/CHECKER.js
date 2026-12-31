function r14PairBindingChecks(I,H){
const A=I.api,P=I.parent,D=I.contracts,X=I.composition,B=I.boundary,R=I.registry,L=I.ledger,S=I.selection;
const C=[],add=(id,pass,detail)=>{const r={id,pass:!!pass};if(detail!==undefined)r.detail=detail;C.push(r);},eq=(x,y)=>JSON.stringify(x)===JSON.stringify(y),pin=p=>({git_blob:p?.git_blob,bytes:p?.bytes,sha256:p?.sha256});
const imports=s=>[...s.matchAll(/^import\s+([^\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/));
const W=new Map(P.whole_sources.map(x=>[x.module,x])),reg=new Map(R.map(x=>[x.module,x])),sel=new Map(S.subjects.map(x=>[x.module,x])),consumed=new Set(L.consumed_source_ids),own=new Set(A.subjects.map(x=>x.module)),nodes=new Map(B.nodes.map(x=>[x.module,x]));
add("canonical.registry_count",R.length===1053&&reg.size===1053);add("canonical.ledger_count",L.count===732&&consumed.size===732);add("canonical.selection_count",S.subjects.length===76&&sel.size===76);
add("canonical.registry_pin",eq(B.registry,pin(I.registryPin)));add("canonical.ledger_pin",eq(B.consumption,pin(I.ledgerPin)));add("canonical.selection_pin",eq(B.native61_selection,pin(I.selectionPin)));
add("authority.parent_api",eq(X.parent_api,pin(I.parentPin))&&eq(A.exact_parents.api,pin(I.parentPin)));add("authority.parent_overlay",eq(X.parent_current_overlay,pin(I.overlayPin)));
add("authority.contracts",eq(A.direct_callee_contracts,pin(I.contractsPin)));add("authority.composition",eq(A.complete_source_composition,pin(I.compositionPin)));add("authority.boundary",eq(A.current_dependency_boundary,pin(I.boundaryPin)));
add("authority.pure_corrected_type",eq(A.pure_authority.corrected_contracts,pin(I.pureContractsPin)));
add("authority.pure_prior_peer",A.pure_authority.independent_peer.git_blob==="7e962546fabcfd480838908adf1b011072e573a7");
add("composition.parent55",W.size===55&&P.whole_sources.length===55);
add("composition.replacements2",X.replacement_whole_sources.length===2);
add("composition.additions8",X.additional_whole_sources.length===8);
for(const [i,x]of X.replacement_whole_sources.entries()){add("composition.replace_existing."+i,W.has(x.module));const ov=I.overlay.current_whole_sources.find(y=>y.module===x.module);add("composition.replace_authority."+i,!!ov&&ov.full_source===x.full_source&&eq(pin(ov.source),pin(x.source)));W.set(x.module,x);}
for(const [i,x]of X.additional_whole_sources.entries()){add("composition.add_new."+i,!W.has(x.module));W.set(x.module,x);}
add("composition.current63",W.size===63&&X.complete_current_index.length===63);
const index=new Map(X.complete_current_index.map(x=>[x.module,x]));
for(const [m,w]of W){add("whole.hash."+m,eq(H(w.full_source),pin(w.source)));add("whole.imports."+m,eq(imports(w.full_source),w.imports));add("whole.index."+m,eq(pin(index.get(m)?.source),pin(w.source))&&eq(index.get(m)?.imports,w.imports));add("whole.boundary."+m,eq(pin(nodes.get(m)?.source),pin(w.source))&&eq(nodes.get(m)?.imports,w.imports));}
for(const [i,s]of A.subjects.entries()){
 const raw=i===0?I.pure:I.actual;
 add("own.raw."+i,s.full_source===raw);add("own.pin."+i,eq(H(raw),pin(s.source)));add("own.imports."+i,eq(imports(raw),s.imports));add("own.options."+i,eq(raw.match(/^set_option .+$/gm)||[],s.options));add("own.literal_audits."+i,eq(raw.match(/^#print axioms .+$/gm)||[],s.literal_ordered_audits));add("own.namespace."+i,raw.includes("namespace "+s.namespace+"\n")&&raw.trimEnd().endsWith("end "+s.namespace));add("own.no_holes."+i,!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(raw.replace(/^#print axioms.*$/gm,"")));
 add("own.outside_native61."+i,!sel.has(s.module));add("own.unconsumed."+i,!consumed.has(s.source.git_blob));add("own.not_accepted."+i,!reg.has(s.module));
 const records=A.own_declarations.filter(d=>d.module===s.module),heads=[...raw.matchAll(/^(?:(private|protected)\s+)?(abbrev|def|structure|theorem)\s+([A-Za-z0-9_]+)/gm)];
 add("own.declaration_count."+i,records.length===heads.length);
 add("own.declaration_order."+i,eq(records.map(d=>d.name),heads.map(m=>m[3])));
 add("own.audit_count."+i,s.audits.length===(i===0?10:4));
 for(const [j,line]of s.literal_ordered_audits.entries()){const n=line.slice("#print axioms ".length);const d=records.find(d=>d.name===n);add("own.public_audit."+i+"."+j,d?.visibility==="public"&&s.audits[j]===s.namespace+"."+n);}
}
const replacements=new Map(X.all_inherited_contracts.current_contract_replacements.map(x=>[x.module+"."+x.name,x.current]));
const inherited=[...P.own_declarations,...P.retained_defining_contracts].map(x=>replacements.get(x.module+"."+x.name)||x);
add("inherited.replacements40",replacements.size===40);
for(const [i,x]of X.all_inherited_contracts.current_contract_replacements.entries()){const old=[...P.own_declarations,...P.retained_defining_contracts].find(d=>d.module===x.module&&d.name===x.name);add("inherited.type_preserved."+i,!!old&&old.full_type===x.current.full_type&&x.type_preserved===true);}
const all=[["own",A.own_declarations],["direct",D.contracts],["inherited",inherited]];
for(const [scope,rows]of all)for(const [i,d]of rows.entries()){
 const w=W.get(d.module),id=scope+"."+i+"."+d.name;
 add("decl.source."+id,!!w&&eq(pin(w.source),pin(d.source)));
 add("decl.nonempty."+id,typeof d.full_type==="string"&&d.full_type.trim().length>0&&typeof d.full_declaration==="string"&&d.full_declaration.length>d.full_type.length);
 add("decl.body."+id,!!w&&w.full_source.includes(d.full_declaration));
 add("decl.identity."+id,eq(H(d.full_declaration),pin(d.declaration_identity)));
 add("decl.type_prefix."+id,d.full_declaration.startsWith(d.full_type));
 if(scope==="own")add("decl.offset."+id,w?.full_source.slice(d.source_start_utf16,d.source_start_utf16+d.full_declaration.length)===d.full_declaration);
}
const selected=A.own_declarations.find(d=>d.name==="selected_of_equations");
add("own.selected_complete_record",selected.full_type===I.pureContracts.declarations.find(d=>d.name==="selected_of_equations").full_type&&selected.full_type.endsWith("p2:=p2}"));
add("own.all44",A.own_declarations.length===44);add("direct.all46",D.contracts.length===46);
add("aliases.five",D.private_bindings.length===5);
for(const [i,b]of D.private_bindings.entries()){
 const use=W.get(b.use_module),binding=W.get(b.binding_module),target=W.get(b.target_module),local=A.own_declarations.find(d=>d.module===b.use_module&&d.name===b.local_alias);
 add("alias.use_identity."+i,eq(pin(use?.source),pin(b.use_source)));add("alias.local_exact."+i,!!local&&eq(local,b.local_declaration)&&local.full_declaration.includes(":= "+b.elaborator));
 add("alias.binding_identity."+i,eq(pin(binding?.source),pin(b.binding_source)));add("alias.binding_body."+i,!!binding&&binding.full_source.includes(b.full_binding));
 add("alias.private_target."+i,b.full_binding.includes("Lean.mkPrivateNameCore")&&b.full_binding.includes(String.fromCharCode(96)+b.target_module)&&b.full_binding.includes(String.fromCharCode(96)+b.target_qualified_name));
 add("alias.target_identity."+i,eq(pin(target?.source),pin(b.target_source)));add("alias.target_body."+i,!!target&&target.full_source.includes(b.target_declaration.full_declaration));add("alias.target_header."+i,b.target_declaration.full_declaration.startsWith(b.target_declaration.full_type));
 for(const [label,route,last]of [["binding",b.import_route,b.binding_module],["target",b.target_import_route,b.target_module]]){add("alias.route_endpoints."+i+"."+label,route[0]===b.use_module&&route.at(-1)===last);for(let j=1;j<route.length;j++)add("alias.route."+i+"."+label+"."+j,!!nodes.get(route[j-1])?.imports.includes(route[j]));}
}
add("boundary.nodes591",B.nodes.length===591&&nodes.size===591);
add("boundary.empty_missing_cycles",B.missing.length===0&&B.cycles.length===0);
const counts={accepted:0,selected:0,parent:0,own:0};
for(const [i,n]of B.nodes.entries()){
 const r=reg.get(n.module),s=sel.get(n.module);
 if(r){counts.accepted++;add("boundary.accepted.source."+i,eq(pin(n.source),pin(r.source)));add("boundary.accepted.imports."+i,eq(n.imports,r.imports));add("boundary.accepted.object."+i,eq(n.authority.object,r.object));add("boundary.accepted.status."+i,n.status==="ACCEPTED1053_RESTORE_ONLY");}
 else if(s){counts.selected++;add("boundary.selected.source."+i,eq(pin(n.source),pin(s.source)));add("boundary.selected.imports."+i,eq(n.imports,s.imports));add("boundary.selected.position."+i,n.selection_position===s.index);add("boundary.selected.status."+i,n.status==="SELECTED_NATIVE61_ORIGINAL_OUTCOME_UNKNOWN");add("boundary.selected.unconsumed_baseline."+i,!consumed.has(n.source.git_blob));}
 else if(own.has(n.module)){counts.own++;add("boundary.own.status."+i,n.status==="OWN_SOURCE_ONLY_UNCOMPILED_OUTSIDE_NATIVE61");add("boundary.own.unconsumed."+i,!consumed.has(n.source.git_blob));}
 else{counts.parent++;const p=P.subjects.find(s=>s.module===n.module);add("boundary.parent.source."+i,!!p&&eq(pin(p.source),pin(n.source)));add("boundary.parent.status."+i,n.status==="SOURCE_ONLY_OUTSIDE_NATIVE61");add("boundary.parent.unconsumed."+i,!consumed.has(n.source.git_blob));}
}
add("boundary.measured_status_counts",eq(counts,{accepted:535,selected:52,parent:2,own:2}));
const edgeKey=e=>e.from+"->"+e.to+":"+e.kind;
const expected=B.nodes.flatMap(n=>n.imports.map(m=>({from:n.module,to:m,kind:m.startsWith("P196.")?"project":"sdk"})));
add("boundary.edge_multiset",eq(B.edges.map(edgeKey).sort(),expected.map(edgeKey).sort()));
const order=new Map(B.topological_modules.map((m,i)=>[m,i]));add("boundary.order_complete",order.size===nodes.size&&[...nodes.keys()].every(m=>order.has(m)));
for(const [i,e]of B.edges.entries())if(e.kind==="project")add("boundary.topological_edge."+i,order.get(e.to)<order.get(e.from));
const seen=new Set(),queue=[...own];while(queue.length){const m=queue.pop();if(seen.has(m))continue;seen.add(m);for(const d of nodes.get(m)?.imports||[])if(d.startsWith("P196."))queue.push(d);}
add("boundary.reachable_only",seen.size===nodes.size&&[...nodes.keys()].every(m=>seen.has(m)));
const orig=A.witnesses.original;add("witnesses105",orig.length===105&&new Set(orig.map(x=>x.name)).size===105);
const profile=A.own_declarations.find(x=>x.name==="OriginalProfile"),body=profile.full_declaration,spine=body.match(/prior : Terminal69FiveSeventhColumnRefined\.OriginalProfile ([^\n]+)/)?.[1].trim().split(/\s+/);
add("witnesses105.exact_prior_order",eq(spine,["width","rows","base",...orig.map(x=>x.name)]));
add("witnesses.new6each",A.witnesses.new_nat_coordinates.length===6&&A.witnesses.new_finite_cuts.length===6&&A.witnesses.trace_field_count===29);
add("execution.zero",Object.values(A.execution).every(v=>v===0));
return {schema:"P196_R14_FULL_PAIR_BINDING_REVIEW_V1",count:C.length,passed:C.filter(x=>x.pass).length,failed:C.filter(x=>!x.pass),checks:C,statusCounts:counts,sourceComposition:{whole:W.size,inheritedDeclarations:inherited.length,direct:D.contracts.length,own:A.own_declarations.length},qualification:"Static text, byte, contract, alias and dependency comparisons only; no source/certificate/Lean/provider/controller execution."};
}

function r14ActualFocusChecks(I,H){
const C=[],add=(id,pass,detail)=>{const r={id,pass:!!pass};if(detail!==undefined)r.detail=detail;C.push(r);},eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),strip=s=>s.replace(/\s+/g," ").trim();
const S=I.actual,P=I.parent,inv=I.inverse;
add("actual.identity",eq(H(S),I.actualPin));
add("actual.imports",eq(S.match(/^import .+$/gm),["import P196.W20ScalarT240.Terminal69FiveFourteenNextThirteenAlgebra","import P196.W20ScalarT240.Terminal69FiveSeventhColumnRefinedActual"]));
add("actual.options",eq(S.match(/^set_option .+$/gm),["set_option autoImplicit false","set_option Elab.async false","set_option maxHeartbeats 8000000","set_option maxRecDepth 100000"]));
add("actual.no_holes",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(S.replace(/^#print axioms.*$/gm,"")));
const decls=[...S.matchAll(/^(?:(private|protected)\s+)?(abbrev|def|structure|theorem)\s+([A-Za-z0-9_]+)/gm)].map(m=>({visibility:m[1]||"public",kind:m[2],name:m[3],start:m.index}));
add("actual.declarations16",decls.length===16);
const rawDecl=n=>{const i=decls.findIndex(d=>d.name===n);return i<0?"":S.slice(decls[i].start,i+1<decls.length?decls[i+1].start:S.indexOf("\n#print axioms"));};
const aliases={take_value:"p196SeventySixOneNextTakeValue",actual_extend:"p196SeventySixOneNextExtend",actual_edge:"p196SeventySixOneNextEdge",actual_link:"p196SeventySixOneNextLink",take_succ_getD:"p196LateLowerTakeSucc"};
for(const [k,v]of Object.entries(aliases))add("actual.alias."+k,S.includes("private abbrev "+k+" := "+v+"\n"));
const auditNames=["profile_tail","profile_original","caps_phase57_five_seventeen_four69two_seventh69_five_fourteen_profile","caps_phase57_five_seventeen_four69two_seventh69_five_fourteen_next_phase2"];
add("actual.audits4",eq(S.match(/^#print axioms .+$/gm),auditNames.map(n=>"#print axioms "+n)));
for(const n of auditNames)add("actual.public_audit."+n,decls.find(d=>d.name===n)?.visibility==="public");
let old=S;for(const o of inv.operations.slice().reverse()){add("inverse.after_span",old.slice(o.offset_utf16,o.offset_utf16+o.after.length)===o.after);old=old.slice(0,o.offset_utf16)+o.before+old.slice(o.offset_utf16+o.after.length);}
add("inverse.old_identity",eq(H(old),inv.old_partial));
for(const o of inv.operations){add("inverse.before_span",old.slice(o.offset_utf16,o.offset_utf16+o.before.length)===o.before);old=old.slice(0,o.offset_utf16)+o.after+old.slice(o.offset_utf16+o.before.length);}
add("inverse.whole_roundtrip",old===S);add("inverse.whole_addition",inv.new_module_addition.whole_source===S);add("inverse.current_identity",eq(inv.new_source,H(S)));
const bounds=[["c71cut","t.c71=H rows base 71 8"],["e73cut","t.e73=H rows base 73 7"],["g75cut","t.g75=H rows base 75 7"],["t73value","t.t73=(Q rows base 73).getD 6 0"],["a73cut","t.a73=H rows base 73 6"],["u74value","t.u74=(Q rows base 74).getD 5 0"],["v75value","t.v75=(Q rows base 75).getD 5 0"],["p74value","t.p74=(Q rows base 74).getD 6 0"],["z75value","t.z75=(Q rows base 75).getD 6 0"],["c75cut","t.c75=H rows base 75 6"],["n76value","t.n76=(Q rows base 76).getD 5 0"],["x76value","t.x76=(Q rows base 76).getD 6 0"],["a76cut","t.a76=H rows base 76 6"],["r77value","t.r77=(Q rows base 77).getD 4 0"],["x77value","t.x77=(Q rows base 77).getD 5 0"],["b77cut","t.b77=H rows base 77 5"],["r78value","t.r78=(Q rows base 78).getD 4 0"],["x78value","t.x78=(Q rows base 78).getD 5 0"],["c78cut","t.c78=H rows base 78 5"],["r79value","t.r79=(Q rows base 79).getD 4 0"],["x79value","t.x79=(Q rows base 79).getD 5 0"],["d79cut","t.d79=H rows base 79 5"],["z0value","t.z0=(Q rows (nextBase base) 0).getD 4 0"],["x0value","t.x0=(Q rows (nextBase base) 0).getD 5 0"],["a0cut","t.a0=H rows (nextBase base) 0 5"],["y1value","t.y1=(Q rows (nextBase base) 1).getD 3 0"],["x1value","t.x1=(Q rows (nextBase base) 1).getD 4 0"],["a1cut","t.a1=H rows (nextBase base) 1 4"],["p2value","t.p2=(Q rows (nextBase base) 2).getD 3 0"]];
const tail=rawDecl("TailProfile");
for(const [n,v]of bounds)add("trace.actual_binding."+n,tail.includes("  "+n+" : "+v+"\n"));
const fresh=[["P76",76,7],["P77",77,6],["P78",78,6],["P79",79,6],["P0",0,6],["P1",1,5]];
for(const [n,p,d]of fresh){const base=p<2?"(nextBase base)":"base";add("fresh.cut."+n,tail.includes(n+"cut : "+n+".val=H rows "+base+" "+p+" "+d));add("fresh.derived."+n,S.includes("change "+n+".val=H rows "+base+" "+p+" "+d+" at "+n+"cut"));}
const coordinates=[["x76",76,6],["x77",77,5],["x78",78,5],["x79",79,5],["x0",0,5],["x1",1,4]];
for(const [n,p,d]of coordinates){const b=p<2?"(nextBase base)":"base";add("fresh.coordinate."+n,S.includes("let "+n+" := (Q rows "+b+" "+p+").getD "+d+" 0"));}
for(const v of ["width_seven := hw7","have hw7 : 7≤width := by have := late.width_eight; omega","have hw6 : 6≤width := by omega","have hw5 : 5≤width := by omega","have hbnext := nextBase_allowed base hb"])add("width."+v,S.includes(v));
const edges=[["76",76,7,6],["77",77,6,6],["78",78,6,6]];
for(const [n,p,k,r]of edges)add("forward.late."+n,strip(S).includes("Terminal73ThirdLower.late_forward width rows hc base hb "+p+" (by decide) (by decide) "+k+" (by decide) hw"+k+" "+r+" (by decide)"));
add("forward.wrap79",strip(S).includes("LatePrefixBoundary.caps_phase79_inlet width rows hc base hb 6 (by decide) hw6"));
add("forward.wrap0",strip(S).includes("caps_forward_prefix width rows hc (nextBase base) hbnext 0 (by decide) 6 (by decide) hw6 5 (by decide)"));
add("forward.wrap1",strip(S).includes("caps_forward_prefix width rows hc (nextBase base) hbnext 1 (by decide) 5 (by decide) hw5 5 (by decide)"));
const recs=[["76","flow.acut","P76cut"],["77","flow.bcut","P77cut"],["78","flow.ccut","P78cut"],["79","flow.dcut","P79cut"],["0","sixone.A0cut","P0cut"],["1","sixone.A1cut","P1cut"]];
for(const [n,o,f]of recs)add("recurrence."+n,S.includes("rw [←"+o+",←"+f+"] at rec"+n));
add("trace.certificate_same_bits",strip(S).includes("selected_of_equations c71 J73 J74 J75 P76 P77 P78 P79 P0 P1"));
add("trace.certificate_gates",strip(S).includes("sixone.pimage late.incoming flow.selected sixone.selected"));
add("trace.return_same_early",S.includes("refine ⟨t,P76,P77,P78,P79,P0,P1,?_,rfl,rfl,rfl,rfl,rfl⟩"));
const prior=rawDecl("OriginalProfile"), oldType=P.own_declarations.find(d=>d.name==="OriginalProfile"&&d.module.endsWith(".Terminal69FiveSeventhColumnRefinedActual")).full_type;
const oldBind=oldType.slice(oldType.indexOf("(width"),oldType.indexOf(": Prop where")>=0?oldType.indexOf(": Prop where"):oldType.lastIndexOf(": Prop")).trim();
const newBind=prior.slice(prior.indexOf("(width"),prior.indexOf(": Prop where")).trim();
add("original105.binder_spine",strip(oldBind)===strip(newBind));
const args=prior.match(/prior : Terminal69FiveSeventhColumnRefined\.OriginalProfile ([^\n]+)/)?.[1];
add("original105.prior_literal",!!args&&args.split(/\s+/).length===108);
const oldCaller=P.own_declarations.find(d=>d.name==="caps_phase57_five_seventeen_four69two_seventh69_five_refined_profile");
const newCaller=rawDecl("caps_phase57_five_seventeen_four69two_seventh69_five_fourteen_profile");
const params=s=>s.slice(s.indexOf("(width"),s.indexOf(" :\n")).trim();
add("original105.public_premises",params(newCaller)===params(oldCaller.full_declaration));
const ownName="caps_phase57_five_seventeen_four69two_seventh69_five_fourteen_profile";
const oldName="caps_phase57_five_seventeen_four69two_seventh69_five_refined_profile";
const ownType=newCaller.slice(0,newCaller.indexOf(" := by")).trim();
add("original105.public_fulltype",ownType.replace(ownName,oldName)===oldCaller.full_type);
add("original105.wrapper_args",strip(S).includes("Terminal69FiveSeventhColumnRefined."+oldName+" width rows hc base hb hfive hseventeen hfifth hone htwo"));
add("early.shared_prior_route",S.includes("have no9 := remaining.prior.prior.prior")&&S.includes("have refined := no9.prior.prior")&&S.includes("root.prior.prior.prior.prior.prior.fifth"));
add("early.same_base",strip(S).includes("Terminal0SixOneFifth.ActualProfile width rows (nextBase base) p2 z0 y1 J0 J1 J2 J3 J4 A0 A1"));
add("early.same72",S.includes("late.w72value.trans early.w72value.symm"));
add("early.r14",S.includes("have r14 : r69=14 := early.rvalue.trans fourteen"));
add("early.J71_actual_cut8",S.includes("late sixone early.J71cut ht"));
add("early.same_nextrow",S.includes("simpa only [p13] using sixone.phase2"));
for(const r of I.route)add("prior_route."+r.i,r.full_source.includes("namespace "+r.q.slice(0,r.q.lastIndexOf(".")))&&r.full_declaration.includes(r.target+".OriginalProfile"));
const fields=[...tail.matchAll(/^  ([A-Za-z0-9_]+) :/gm)].map(m=>m[1]);
for(const n of fields)add("tail.constructor."+n,S.includes("    "+n+" :="));
return {schema:"P196_R14_ACTUAL_FOCUSED_STATIC_REVIEW_V1",execution:{lean:0,source_evaluation:0,finite_queries:0,native:0,ref_mutation:0},count:C.length,passed:C.filter(c=>c.pass).length,failed:C.filter(c=>!c.pass),checks:C};}
