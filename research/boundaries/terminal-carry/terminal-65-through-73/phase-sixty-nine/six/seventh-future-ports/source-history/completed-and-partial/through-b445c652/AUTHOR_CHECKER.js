function checkSixFuture(I,P,parse){
const c=[],q=(id,ok)=>c.push({id,ok:!!ok}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pe=(a,b)=>a&&b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
const actual=I.subjects[1],pure=I.subjects[0],inv=I.inverse,sm=new Map(I.whole.map(s=>[s.module,s])),nodes=new Map(I.boundary.nodes.map(n=>[n.module,n])),reg=new Map(I.registry.map(n=>[n.module,n])),sel=new Map(I.selection.subjects.map(n=>[n.module,n])),consumed=new Set(I.ledger.consumed_source_ids);
const own=n=>actual.declarations.find(d=>d.name===n);


for(const s of I.subjects){
 const r=parse(s.full_source,s.module,s.source,P),h=P.textPin(s.full_source);
 for(const f of["git_blob","bytes","sha256"])q(s.module+":identity:"+f,h[f]===s.source[f]);
 for(const f of["namespace","imports","options","audits","declarations"])q(s.module+":inventory:"+f,eq(r[f],s[f]));
 q(s.module+":no-admission",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(s.full_source.replace(/^#print axioms.*$/gm,"")));
 for(const a of s.audits)q(s.module+":audit:"+a.name,s.declarations.some(d=>d.qualified_name===a.qualified_name&&d.kind==="theorem"));
}
const apply=(s,ops,label)=>{for(let i=0;i<ops.length;i++){const o=ops[i],a=o.offset_utf16;q(label+":literal:"+i,s.slice(a,a+o.old.length)===o.old);q(label+":offset:"+i,P.textPin(s.slice(0,a)).bytes===o.offset_bytes);s=s.slice(0,a)+o.replacement+s.slice(a+o.old.length);}return s;};
q("one-addition",inv.operations.length===1&&inv.operations[0].kind==="insert"&&inv.operations[0].old==="");
q("one-deletion",inv.inverse_operations.length===1&&inv.inverse_operations[0].kind==="delete"&&inv.inverse_operations[0].replacement==="");
q("forward-whole",apply(inv.full_old_actual,inv.operations,"forward")===inv.full_new_actual);
q("reverse-whole",apply(inv.full_new_actual,inv.inverse_operations,"reverse")===inv.full_old_actual);
q("current-actual",inv.full_new_actual===actual.full_source);q("root-pure",inv.pure_source===pure.full_source);
q("old-pin",pe(P.textPin(inv.full_old_actual),inv.old_actual));q("new-pin",pe(P.textPin(inv.full_new_actual),inv.new_actual));


const partial=parse(inv.full_old_actual,actual.module,inv.old_actual,P);
q("partial-imports",eq(partial.imports,actual.imports));q("partial-options",eq(partial.options,actual.options));
for(const d of partial.declarations){const n=own(d.name);q("partial-header:"+d.name,n?.full_type===d.full_type);q("partial-body:"+d.name,n?.full_declaration===d.full_declaration);}
q("whole44",I.whole.length===44);q("unique-whole",sm.size===I.whole.length);
for(const s of I.whole){const h=P.textPin(s.full_source);for(const f of["git_blob","bytes","sha256"])q(s.module+":whole:"+f,h[f]===s.source[f]);q(s.module+":imports",eq([...s.full_source.matchAll(/^import\s+(\S+)/gm)].map(m=>m[1]),s.imports));}
const ds=[...I.own,...I.retained];q("own33",I.own.length===33);q("retained633",I.retained.length===633);q("unique-contracts",new Set(ds.map(d=>d.module+":"+d.qualified_name)).size===ds.length);
for(const d of ds){const k=d.module+":"+d.qualified_name,s=sm.get(d.module),h=P.textPin(d.full_declaration);q(k+":provider",!!s);q(k+":source",pe(s?.source,d.source));q(k+":body",!!s&&s.full_source.includes(d.full_declaration.trimEnd()));q(k+":header",d.full_declaration.startsWith(d.full_type));for(const f of["git_blob","bytes","sha256"])q(k+":declaration:"+f,h[f]===d.declaration_identity[f]);q(k+":virtual",d.declaration_identity.kind==="VIRTUAL_CONTENT_ID_FULL_BODY_EMBEDDED");}
q("direct17",I.direct.length===17);
for(const d of I.direct){q("direct:"+d.qualified_name,eq(I.retained.find(r=>r.module===d.module&&r.qualified_name===d.qualified_name),d));q("reachable:"+d.qualified_name,nodes.has(d.module)&&pe(nodes.get(d.module).source,d.source));}


const original=own("OriginalProfile");
q("original-header",original.full_type===I.parentOriginal.full_type);
const witness=[];
for(const m of original.full_type.slice(original.full_type.indexOf("(m ")).matchAll(/\(([^():]+)\s*:\s*(Fin 19|Fin 2|Nat)\)/g))for(const name of m[1].trim().split(/\s+/))witness.push({name,type:m[2]});
q("witness105",witness.length===105);for(let i=0;i<I.witnesses.length;i++)q("witness:"+i,eq(witness[i],I.witnesses[i]));
const caller=d=>d.full_type.slice(d.full_type.indexOf("(width"),d.full_type.indexOf(") :")+1),wrap=own("caps_phase57_five_seventeen_four69two_seventh69_six_future_profile");
for(const name of["caps_phase57_five_seventeen_four69two_seventh69_six_future_profile","caps_phase57_five_seventeen_four69two_seventh69_six_future_refinement","caps_phase57_five_seventeen_four69two_seventh69_six_phase75_values"])q(name+":caller",caller(own(name))===I.caller.trim());
q("parent-caller",caller(wrap)===caller(I.parentWrapper));
q("existential-order",wrap.full_type.slice(wrap.full_type.indexOf("∃"))===I.parentWrapper.full_type.slice(I.parentWrapper.full_type.indexOf("∃")));
q("full-prior",original.full_declaration.includes("prior : Terminal69SixSeventhColumnRefined.OriginalProfile width rows base "+I.witnessArgs));
q("parent-input",own("profile_original").full_type.includes("(old : Terminal69SixSeventhColumnRefined.OriginalProfile width rows base "+I.witnessArgs+")"));
q("late16",original.full_declaration.includes("∃ new70 new71 new72 new73 new74 new75 new76 new77 : Nat,\n    ∃ j70 j71 j72 j73 j74 j75 j76 j77 : Fin 2,"));


const required=[["profile_original","old.late_columns six"],["profile_original","old.six_early_port six"],["profile_original","simpa only [col.v71value] using actual_bounds"],["profile_high_shape","old.link75.symm.trans one"],["profile_high_shape","have bound : v75≤18 := old.bounds.2.2.2.2.2.1"],["profile_high_shape","rw [←old.image75,←old.image76_high one] at shape"],["FutureColumns","old75cut : V75.val=H rows base 75 6"],["profile_future_columns","old75cut := old.prior.prior.ccut"],["profile_original","col.old75cut.trans one"],["SixFutureRefinement","(H rows base 75 7) (H rows base 76 7) (H rows base 77 6)"],["OriginalProfile","future : (Q rows base 69).getD 6 0=6 → SixFutureRefinement"]];
for(let i=0;i<required.length;i++)q("actual-binding:"+i,own(required[i][0]).full_declaration.includes(required[i][1]));
const col=I.direct.find(d=>d.name==="LateColumnProfile");
for(const[field,v,t,d]of[["u70value","u70e",70,7],["v71value","v71e",71,7],["w72value","w72e",72,7],["t73value","t73",73,6],["u74value","u74",74,6],["v75value","v75",75,6],["z76value","z76",76,6],["r77value","r77",77,5]])q("value:"+field,col.full_declaration.includes(field+" : "+v+"=(Q rows base "+t+").getD "+d+" 0"));
for(const[j,t,d]of[["J70",70,8],["J71",71,8],["J72",72,8],["J73",73,7],["J74",74,7],["J75",75,7],["J76",76,7],["J77",77,6]])q("cut:"+j,col.full_declaration.includes(j+"cut : "+j+".val=H rows base "+t+" "+d));
q("retained75cut6",I.direct.find(d=>d.name==="IncomingProfile").full_declaration.includes("ccut : V75.val=H rows base 75 6"));
for(const f of["six_width_nine","six_high70_one","six_early_port","six_late_forbidden","six_twelve_cut","six_thirteen_cut"])q("retained-result:"+f,own("profile_original").full_declaration.includes("old."+f+" six"));
q("isolated-early-lemma",own("early_phase71_bounds").full_type.includes("(r u v a : Nat)")&&!own("early_phase71_bounds").full_type.includes("rows"));q("no-new-elab",!/^elab\s/m.test(actual.full_source));


q("pure-audit-order",eq(pure.audits.map(a=>a.name),["late_certificate","late_port","late_values","nine_port","twelve_port","high_shape_certificate","high_late_shape"]));
q("actual-audit-order",eq(actual.audits.map(a=>a.name),["profile_high_gate","profile_late_port","profile_high_shape","profile_future_columns","profile_original","caps_phase57_five_seventeen_four69two_seventh69_six_future_profile","caps_phase57_five_seventeen_four69two_seventh69_six_future_refinement","caps_phase57_five_seventeen_four69two_seventh69_six_phase75_values"]));
q("registry1038",I.registry.length===1038);q("consumed710",consumed.size===710&&I.ledger.count===710);q("selection72",I.selection.subjects.length===72);q("unique-nodes",nodes.size===I.boundary.nodes.length);
const statuses={},edges=[];
for(const n of nodes.values()){
 statuses[n.status]=(statuses[n.status]||0)+1;
 q(n.module+":pin-format",/^[a-f0-9]{40}$/.test(n.source.git_blob)&&/^[a-f0-9]{64}$/.test(n.source.sha256)&&Number.isInteger(n.source.bytes));
 if(n.status==="ACCEPTED1038_RESTORE_ONLY"){const r=reg.get(n.module);q(n.module+":registry-source",pe(r?.source,n.source));q(n.module+":registry-imports",eq(r?.imports,n.imports));}
 else if(n.status==="SELECTED_NATIVE60_OUTCOME_NOT_YET_RECONCILED"){const s=sel.get(n.module);q(n.module+":selected-source",pe(s?.source,n.source));q(n.module+":selected-imports",eq(s?.imports,n.imports));q(n.module+":selected-index",s?.index===n.native60_index);q(n.module+":selected-observed",n.native60_selection_observed===true);q(n.module+":unconsumed-basis",!consumed.has(n.source.git_blob));}
 else{q(n.module+":source-only-status",["PARENT_SOURCE_ONLY_UNINVOKED_OUTSIDE_NATIVE60","OWN_SOURCE_ONLY_UNCOMPILED_OUTSIDE_NATIVE60"].includes(n.status));q(n.module+":outside-selected",!sel.has(n.module));q(n.module+":outside-registry",!reg.has(n.module));q(n.module+":unconsumed-basis",!consumed.has(n.source.git_blob));}
 for(const to of n.imports){const kind=to.startsWith("P196.")?"project":"official_sdk";edges.push({from:n.module,to,kind});q("edge:"+n.module+"->"+to,kind==="project"?nodes.has(to):["Std","Lean"].includes(to));}
}


const es=e=>e.map(x=>JSON.stringify(x)).sort();q("exact-edges",eq(es(edges),es(I.boundary.edges)));q("unique-edges",new Set(es(edges)).size===edges.length);
const seen=new Set(),stack=I.subjects.map(s=>s.module);while(stack.length){const m=stack.pop();if(seen.has(m))continue;seen.add(m);for(const d of nodes.get(m)?.imports||[])if(nodes.has(d))stack.push(d);}
q("all-reachable",seen.size===nodes.size);const topo=new Map(I.boundary.topological_modules.map((m,i)=>[m,i]));q("topo-count",topo.size===nodes.size);for(const e of edges.filter(e=>e.kind==="project"))q("topo:"+e.from+"->"+e.to,topo.get(e.to)<topo.get(e.from));
const computed={nodes:nodes.size,project_edges:edges.filter(e=>e.kind==="project").length,sdk_edges:edges.filter(e=>e.kind==="official_sdk").length,total_edges:edges.length,unique_edges:new Set(es(edges)).size,reachable_nodes:seen.size,statuses};q("computed-counts",eq(computed,I.boundary.counts));
const support=[];for(const s of I.whole){const n=nodes.get(s.module);if(n)q("whole-graph:"+s.module,pe(s.source,n.source));else{support.push(s.module);const r=reg.get(s.module),t=sel.get(s.module);q("support-current:"+s.module,r?pe(r.source,s.source):t?pe(t.source,s.source):!consumed.has(s.source.git_blob));}}
q("support-three",support.length===3);
for(const b of I.bindings){const s=sm.get(b.binding_module),t=sm.get(b.target_module),u=sm.get(b.use_module);q(b.alias+":source",pe(s?.source,b.binding_source));q(b.alias+":body",!!s&&s.full_source.includes(b.full_binding));q(b.alias+":target-source",pe(t?.source,b.target_source));q(b.alias+":target-body",!!t&&t.full_source.includes(b.target_declaration.full_declaration.trimEnd()));q(b.alias+":use-source",pe(u?.source,b.use_source));q(b.alias+":use-body",!!u&&u.full_source.includes(b.local_declaration.full_declaration.trimEnd()));for(const r of[b.import_route,b.target_import_route])for(let i=1;i<r.length;i++)q(b.alias+":route:"+r[i-1]+"->"+r[i],nodes.get(r[i-1])?.imports.includes(r[i]));}
return {schema:"P196_SIX_FUTURE_PORTS_SHARED_AUTHOR_STATIC_CHECKS_V1",status:c.some(x=>!x.ok)?"FINDINGS_OPEN":"AUTHOR_STATIC_COMPLETE_NOT_INDEPENDENT_PEER",check_count:c.length,failed_count:c.filter(x=>!x.ok).length,failures:c.filter(x=>!x.ok),computed_boundary:computed,supporting_whole_sources_outside_import_cone:support,checks:c,execution:{lean:false,source:false,provider:false,finite_certificate:false,controller:false,guard:false,ref:false},qualification:"Identity, text, import, declaration and caller-binding checks only. Not Lean elaboration, proof acceptance or independent peer."};
}
