function validateK3Seven(i,h){
 const checks=[];const ck=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass)throw Error(name);};
 ck("source_sha",h.sha256(i.source)==="f7d1ad046170ca4dbc043c40b2220832864bcd61806eb131d502c2cdcee3243b");ck("source_bytes",h.utf8(i.source).length===8181);ck("accepted607",i.core.accepted_count===607);
 ck("guards",i.source.includes("set_option maxHeartbeats 4000000")&&i.source.includes("set_option Elab.async false"));ck("no_escapes",!/\b(?:sorry|admit|axiom|unsafe|native_decide)\b/.test(i.source));
 ck("four_bodies",[...i.source.matchAll(/^(?:private )?theorem /gm)].length===4);ck("two_public",[...i.source.matchAll(/^theorem /gm)].length===2);ck("two_audits",[...i.source.matchAll(/^#print axioms /gm)].length===2);
 ck("fourteen_suppliers",i.deps.suppliers.length===14);let accepted=0,pending=0;
 for(const d of i.deps.suppliers){const t=i.support[d.module],p=i.core.pairs.find(p=>p.module===d.module);ck(d.module+":bytes",h.utf8(t).length===d.source_bytes);ck(d.module+":sha",h.sha256(t)===d.source_sha256);
 if(d.accepted_tuple){accepted++;ck(d.module+":current_source",p?.source_sha256===d.source_sha256);ck(d.module+":current_object",p?.object_sha256===d.accepted_tuple.object_sha256);ck(d.module+":imports",JSON.stringify(p?.imports)===JSON.stringify(d.accepted_tuple.imports));}
 else{pending++;ck(d.module+":pending_not_accepted",!p);ck(d.module+":full_peer_source",i.uniform_peer.source.sha256===d.source_sha256&&i.uniform_peer.native_status==="SOURCE_ONLY_NATIVE_PENDING_ROOT_OWNED");}}
 ck("thirteen_accepted_one_pending",accepted===13&&pending===1);ck("twentyone_apis",i.apis.length===21);
 for(const a of i.apis){const t=i.support[a.module],full=a.text??a.full_text;ck(a.name+":full_contract",t.includes(full));const d=i.deps.suppliers.find(d=>d.module===a.module);ck(a.name+":supplier_identity",h.sha256(t)===d.source_sha256);if(a.source_sha256)ck(a.name+":recorded_source",a.source_sha256===d.source_sha256);}
 for(const [n,t]of Object.entries(i.headers))ck(n+":complete_header",i.source.includes(t));ck("four_headers",Object.keys(i.headers).length===4);
 for(const d of i.definitions)ck(d.name+":complete_definition",i.source.includes(d.full_text));ck("three_definitions",i.definitions.length===3);
 ck("same_J_from_parent",i.source.includes("have hHseven : H=7::J"));ck("J_nonempty_derived",i.source.includes("have hJne : J≠[]"));
 ck("actual_J_forward",i.source.includes("have hJf : exitCarry J 0=1"));ck("actual_J_reverse",i.source.includes("have hJr : exitCarry J.reverse 1=1"));
 ck("complete_words_returned",i.source.includes("NineDownstreamWords W V A D Z G H ∧\n      NineHeadRelations W A D Z G H ∧ NineSevenRelations"));
 ck("nine_old_predicates_returned",i.source.includes("∧ ThreeActualTrace Q ∧ ThreeLaterTrace Q ∧ ThreeLaterHeadTrace Q ∧ ThreeHeadSevenTrace Q"));
 return{summary:{total:checks.length,passed:checks.length,failed:0},checks};
}
