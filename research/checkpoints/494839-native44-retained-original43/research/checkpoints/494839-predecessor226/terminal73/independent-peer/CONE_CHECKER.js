function checkTerminal73Cone(ctx,H){
 const c=ctx.cone,checks=[],add=(id,pass)=>checks.push({id,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),seen=new Set();
 add("scope_3_pending25_original28",c.pending_subjects.length===3&&c.foundation_bundle.selected.length===23&&c.original_objects.length===2&&c.dependency_order.length===28);
 for(const m of c.dependency_order){const s=ctx.refs[m];add(m+":source_present",!!s);if(!s)continue;const imports=[...s.text.matchAll(/^import (.+)$/gm)].map(x=>x[1]);add(m+":header",eq(imports,c.imports[m]));add(m+":ordered",imports.every(x=>x==="Std"||seen.has(x)));seen.add(m);}
 for(const x of c.foundation_bundle.selected){add(x.module+":original_exact",eq(x,ctx.baseline.foundation_bundle.selected.find(y=>y.module===x.module)));add(x.module+":source_hash",ctx.refs[x.module].pin.sha256===x.source_sha256);}
 for(const x of c.original_objects){add(x.module+":original_exact",eq(x,ctx.baseline.original_objects.find(y=>y.module===x.module)));add(x.module+":source_identity",["git_blob","bytes","sha256"].every(k=>ctx.refs[x.module].pin[k]===x.source[k]));add(x.module+":qualification",x.qualification==="OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS");}
 for(const s of c.pending_subjects){add(s.module+":source_identity",eq(ctx.refs[s.module].pin,s.source));add(s.module+":prints",eq([...ctx.refs[s.module].text.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),s.axiom_commands));}
 add("20prints",c.pending_subjects.reduce((z,x)=>z+x.axiom_commands.length,0)===20);
 add("cf44_pending",c.pending_subjects[0].source.git_blob==="cf44b9b81c4762be6350d3f1994fa0436f9ca074"&&c.pending_subjects[0].status==="SOURCE_PEER_CLOSED_NATIVE_PENDING");
 add("no_wrap",!c.dependency_order.some(x=>/LatePrefixBoundary|PrefixNextBaseTransport/.test(x)));
 add("no_core97_subject",!c.dependency_order.some(x=>/Remaining97/.test(x)));
 add("unfrozen",c.ready===false&&c.status==="UNFROZEN_SOURCE_ONLY_NO_CONTROLLER_OR_ACTIVATION");
 add("foundation_descriptor_exact",eq({...c.foundation_bundle,selected:[]},{...ctx.baseline.foundation_bundle,selected:[]}));
 add("historical_forward_exact",eq(c.retained_provenance.qualified_forward_original,ctx.baseline.qualified_forward_original));
 add("late_verification_exact",eq(c.retained_provenance.prior_late_verification,ctx.baseline.prior_late_verification));
 return{schema:"p196-terminal73-threecell-independent-minimal-cone-comparison-v1",status:checks.every(x=>x.pass)?"PASS_DATA_ONLY_UNFROZEN":"FAIL",checks,summary:{total:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length},scope:c.scope,source_or_payload_execution:0};
}
