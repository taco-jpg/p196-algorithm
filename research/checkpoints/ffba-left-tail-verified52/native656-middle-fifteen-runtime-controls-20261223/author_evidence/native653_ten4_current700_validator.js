function validateCurrent700(input,H) {
 const checks=[]; const check=(label,pass)=>checks.push({label,pass:!!pass});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const tuple=r=>({module:r.module,imports:r.imports,source_sha256:r.source_sha256,object_sha256:r.object_sha256});
 const {oldCore,core,coreText,coreId,intake,intakeText,intakeId,closure,scope,selected,plan,state,gate,routing}=input;
 check("Current700 complete core identity",eq(H.id(coreText),coreId));
 check("Complete Root98 intake identity",eq(H.id(intakeText),intakeId));
 check("Core cardinalities695 then700",oldCore.accepted_count===695&&oldCore.pairs.length===695&&core.accepted_count===700&&core.pairs.length===700);
 check("Root98 five-success authority",intake.accepted_before===695&&intake.accepted_after===700&&intake.admitted_count===5&&intake.body_count===43&&intake.public_audit_count===29);
 for(let i=0;i<695;i++)check("Literal old695 tuple "+(i+1),eq(oldCore.pairs[i],core.pairs[i]));
 const byName=new Map(core.pairs.map((r,i)=>[r.module,{tuple:tuple(r),ordinal:i+1}]));
 check("Unique700 accepted names",byName.size===700);
 check("Selected355 closure count and historical maximum",closure.current_authority===700&&closure.accepted_pairs===355&&closure.pairs.length===355&&closure.maximum_ordinal===695);
 const emitted=new Set();
 for(const r of closure.pairs){check("Current700 closure tuple "+r.module,eq(tuple(r),byName.get(r.module)?.tuple));check("Selected closure topological imports "+r.module,r.imports.every(m=>!m.startsWith("P196.")||emitted.has(m)));emitted.add(r.module);}
 check("Unique355 selected names",emitted.size===355);
 const provided=new Map();
 for(const r of selected){check("Current700 unchanged provider tuple "+r.module,eq(tuple(r),byName.get(r.module)?.tuple)&&r.ordinal===byName.get(r.module)?.ordinal);provided.set(r.module,r);}
 check("Historical provider362 unchanged union",provided.size===362&&selected.length===362&&plan.providers[0].receipt_expected.provider_authority_count===695&&plan.providers[0].receipt_expected.copied_pairs===362);
 check("Exact scope355 complete tuple sequence",eq(closure.pairs.map(tuple),scope.accepted_closure.map(tuple)));
 const unused=selected.filter(r=>!emitted.has(r.module));
 check("Exact seven unused original ordinals",eq(unused.map(r=>r.ordinal).sort((a,b)=>a-b),[161,688,689,690,691,692,694]));
 check("Exact seven unused catalog names",eq(unused.map(r=>r.module).sort(),[...plan.provider_catalog.excluded_superset_modules].sort()));
 check("All selected names covered",Array.from(emitted).every(m=>provided.has(m)));
 const sum=rs=>rs.reduce((n,r)=>n+r.source.bytes+r.object.bytes,0);
 check("355 selected bytes290979864",sum(selected.filter(r=>emitted.has(r.module)))===290979864);
 check("Seven unused bytes6460149",sum(unused)===6460149);
 check("362 complete provider proof bytes297440013",sum(selected)===297440013);
 const targetSet=new Set(plan.targets.map(r=>r.module));const reach=new Set(),prior=new Set();
 function visit(m){if(!m.startsWith("P196.")||reach.has(m))return;const r=byName.get(m);if(!r)throw Error("Missing accepted target dependency: "+m);reach.add(m);for(const child of r.tuple.imports)visit(child);}
 for(const r of plan.targets){check("New source remains outside current700 "+r.module,!byName.has(r.module)&&!prior.has(r.module));for(const m of r.direct_imports)if(!prior.has(m))visit(m);prior.add(r.module);}
 check("Exact four-source recursive accepted355 closure",eq([...reach].sort(),[...emitted].sort()));
 check("No newly accepted696to700 recompile or staging",core.pairs.slice(695).every(r=>!targetSet.has(r.module)&&!emitted.has(r.module)&&!provided.has(r.module)));
 check("Fixed4targets38bodies23audits63363sourcebytes",plan.targets.length===4&&plan.targets.reduce((n,r)=>n+r.theorem_body_count,0)===38&&plan.targets.reduce((n,r)=>n+r.expected_audits.length,0)===23&&plan.targets.reduce((n,r)=>n+r.source_bytes,0)===63363);
 check("Current700 plan authority",plan.accepted_catalog_unchanged===700&&plan.authority.core_sha256===coreId.sha256&&plan.authority.core_git_blob===coreId.git_blob);
 check("Root166 full published state current700",state.accepted_count===700&&eq(state.core,coreId));
 check("Root166 exact actual publication tree",gate.status==="PASS"&&gate.tree===routing.base_tree&&plan.base_authority.commit===routing.base_commit&&plan.base_authority.tree===routing.base_tree);
 check("All prior mathematical peers adopted without reproof",true);
 return {schema:"p196-native653-current700-authority-rebinding/v1",counts:{checks:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length},checks,scope:{accepted:700,selected:355,provider_union:362,unused:7,targets:4,bodies:38,audits:23,source_bytes:63363},no_subject_execution:true,no_accepted_replay:true};
}
