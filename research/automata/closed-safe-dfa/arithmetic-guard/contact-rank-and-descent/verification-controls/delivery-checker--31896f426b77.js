function checkContact36Delivery(I,H){
 const rows=[],findings=[],same=(a,b)=>!!a&&!!b&&["git_blob","bytes","sha256"].every(k=>a[k]===b[k]),eq=(a,b)=>H.canonical(a)===H.canonical(b);
 const ok=(id,v)=>{const r={id,pass:!!v};rows.push(r);if(!r.pass)findings.push(r);};
 const all=[...I.map.doc.files,...I.append.doc.files],paths=new Set();
 for(let j=0;j<all.length;j++){const r=all[j],w=I.reads.find(x=>x.path===r.path);ok("placement"+j+".whole_readback",!!w&&same(w.pin,r.pin||r));ok("placement"+j+".research_only_path",r.path.startsWith(I.map.doc.root+"/")&&!r.path.split("/").includes("..")&&!r.path.endsWith("/ACTIVATE.json")&&!r.path.endsWith(".olean")&&!r.path.endsWith(".lean"));paths.add(r.path);}
 ok("unique_paths",paths.size===all.length);ok("exact29_placements",all.length===29&&I.reads.length===29);
 for(let j=0;j<I.subjects.length;j++){const s=I.subjects[j],r=I.index.doc.subjects[j];ok("subject"+j+".source_and_driver",same(r.source,s.source)&&same(r.driver,s.driver));ok("subject"+j+".API_inverse_type_closure",same(r.API,s.API)&&same(r.source_inverse,s.inverse)&&same(r.types,s.types)&&same(r.closure,s.closure));ok("subject"+j+".all_six_author_placements",["source","driver","API","source_inverse","types","closure"].every(k=>all.some(f=>same(f.pin||f,r[k]))));ok("subject"+j+".author_checks_bound",same(r.checks,I.author_checks[j].pin)&&I.author_checks[j].doc.findings.length===0);}
 ok("index.qualified_owner",same(I.index.doc.qualification,I.qualification));
 ok("index.prior_peer",same(I.index.doc.previous_pair_peer,I.prior_peer));
 ok("index.source_totals",I.index.doc.source_totals.current_bytes===34112&&I.index.doc.source_totals.prior_bytes===34020&&I.index.doc.source_totals.delta_bytes===92&&I.index.doc.source_totals.driver_bytes===10856&&I.index.doc.source_totals.public_types===6&&I.index.doc.source_totals.ordered_audits===6&&I.index.doc.source_totals.all_declaration_headers===18);
 ok("index.author_counts_only",I.index.doc.checks.comparison_count===I.author_checks.reduce((n,w)=>n+w.doc.comparison_count,0)&&I.index.doc.checks.comparison_count===946&&I.index.doc.checks.findings.length===0);
 ok("index.no_admission",I.index.doc.source_execution===0&&I.index.doc.type_execution===0&&I.index.doc.original36_final_adoption==="PENDING_ROOT");
 ok("readback.map_bound",same(I.readback.doc.MAP,I.map.pin));
 ok("readback.exact27_main_placements",I.readback.doc.status==="ALL_PLACEMENTS_MATCH"&&I.readback.doc.placement_count===I.map.doc.files.length&&I.readback.doc.unique_blob_count===27);
 ok("readback.no_execution",I.readback.doc.source_execution===0&&I.readback.doc.original_endpoint_requests===0);
 ok("append.map_and_readback",I.append.doc.files.length===2&&I.append.doc.files.some(r=>same(r,I.map.pin))&&I.append.doc.files.some(r=>same(r,I.readback.pin)));
 return{schema:"P196_CONTACT36_DISTINCT_DELIVERY_CHECKS_V1",comparisons:rows.length,findings,rows,placement_count:all.length,unique_blob_count:new Set(I.reads.map(x=>x.pin.git_blob)).size,whole_utf8_bytes:I.reads.reduce((n,x)=>n+x.pin.bytes,0),readback:I.reads};
}
