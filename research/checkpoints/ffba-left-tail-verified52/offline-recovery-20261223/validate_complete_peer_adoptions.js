function adoptSourcePeer(pack,map,mapText,authorText,core,H){
 const checks=[],ck=(name,pass)=>checks.push({name,pass:!!pass}),ident=t=>({bytes:H.bytesOf(t).length,sha256:H.sha256(t),git_blob:H.gitBlob(t)}),samePin=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===(b.git_blob||b.actual_git_blob||b.actual_git||b.actual_blob);
 const files=map.files,binding=JSON.parse(files[pack.binding]),report=JSON.parse(files["review.json"]),author=JSON.parse(authorText),source=files[pack.source],rSource=report.subject;
 ck("complete_actual_map_identity",samePin(ident(mapText),pack.mapIdentity));ck("binding_covers_all_other_files",binding.files.length===Object.keys(files).length-1&&new Set(binding.files.map(r=>r.path)).size===binding.files.length);
 for(const r of binding.files)ck("complete_member:"+r.path,typeof files[r.path]==="string"&&samePin(ident(files[r.path]),r));
 ck("complete_subject_identity",samePin(ident(source),rSource));ck("subject_byte_identical_to_author",Object.entries(author.files).some(([k,v])=>k.endsWith(rSource.module.split(".").at(-1)+".lean")&&v===source));
 const aPin=report.author_map||report.author_packet;ck("complete_author_map_identity",samePin(ident(authorText),aPin));ck("report_full_pass",/^PASS/.test(report.status||report.decision||""));
 const v=report.validation;ck("exact_independent_check_count",(v.independent_static_checks??v.independent_checks)===pack.checks&&v.passed===pack.checks&&v.failed===0);
 const findings=report.body_findings||report.complete_body_findings;ck("complete_body_findings",Array.isArray(findings)&&findings.length===pack.bodies);
 ck("no_subject_native_acceptance",!core.pairs.some(p=>p.module===rSource.module)&&(/UNCOMPILED|PENDING/.test(report.status))&&(report.source_corrections?.length??report.history?.source_changes??report.author_packet?.source_changes??report.history?.source_corrections?.length??0)===0);
 if(report.companion){const d=report.companion,t=Object.values(files).find(x=>typeof x==="string"&&H.bytesOf(x).length===d.bytes&&H.sha256(x)===d.sha256);ck("companion_exact_uncompiled",!!t&&H.gitBlob(t)===d.git_blob&&!core.pairs.some(p=>p.module===d.module));}
 const frozenFile=Object.entries(author.files).find(([k])=>/core655\.json$/.test(k));if(frozenFile){const frozen=JSON.parse(frozenFile[1]);ck("frozen655_tuples_preserved_by_current667",frozen.pairs.length===655&&JSON.stringify(core.pairs.slice(0,655))===JSON.stringify(frozen.pairs));}
 return{checks,report,binding,author,source_identity:ident(source),peer_map:pack.mapIdentity,peer_report:ident(files["review.json"]),peer_binding:ident(files[pack.binding]),author_map:ident(authorText),independent_peer_checks_adopted_not_rerun:pack.checks,complete_body_findings_adopted_not_reproved:pack.bodies};
}
