function verifyCurrentFilterCustody(files,H,descriptor,raw,sides){
 const checks=[];const check=(id,p)=>checks.push({id,pass:!!p});
 const fpEq=(a,b)=>["bytes","sha256","git_blob_sha1","mode"].every(k=>a[k]===b[k]);
 const d=descriptor,rc=JSON.parse(raw.candidate_commit),rt=JSON.parse(raw.candidate_tree),rr=JSON.parse(raw.readback_commit),rst=JSON.parse(raw.readback_tree);
 check("actual_candidate_commit_tree_parent",rc.sha===d.candidate.commit&&rc.tree.sha===d.candidate.tree&&JSON.stringify(rc.parents.map(x=>x.sha))===JSON.stringify([d.candidate.parent]));
 check("actual_source_packet_tree",rt.sha===d.candidate.packet_tree&&!rt.truncated&&rt.tree.filter(x=>x.type==="blob").length===45);
 check("actual_readback_commit_tree_parent",rr.sha===d.readback.commit&&rr.tree.sha===d.readback.tree&&JSON.stringify(rr.parents.map(x=>x.sha))===JSON.stringify([d.candidate.commit]));
 check("actual_readback_packet_tree",rst.sha===d.readback.packet_tree&&!rst.truncated&&rst.tree.filter(x=>x.type==="blob").length===5);
 const rows=new Map(rt.tree.filter(x=>x.type==="blob").map(x=>[x.path,x])),held=[];
 for(const [p,body]of Object.entries(files)){const b=H.fingerprint(body),r=rows.get(p);check("whole_candidate_body:"+p,!!r&&r.sha===b.git_blob_sha1&&r.size===b.bytes&&r.mode===b.mode);held.push({file:p,binding:b,origin:{commit:d.candidate.commit,root:d.candidate.root,path:p}});}
 for(const [p,body]of Object.entries(sides)){const b=H.fingerprint(body),r=rst.tree.find(x=>x.path===p);check("whole_current_side_body:"+p,!!r&&r.sha===b.git_blob_sha1&&r.size===b.bytes&&r.mode===b.mode);}
 for(const [p,b]of Object.entries(d.source_files))check("four_exact_current_source:"+p,fpEq(H.fingerprint(files[p]),b));
 const peer=JSON.parse(sides["PARENT_CURRENT_SOURCE_REVIEW.json"]),join=JSON.parse(sides["PARENT_REVIEW_CURRENT_JOIN.json"]);
 check("genuine_parent_whole_main_identity",H.fingerprint(sides["PARENT_CURRENT_SOURCE_REVIEW.json"]).sha256==="524f2f636a0ed0f33f8b34016976dbbbe6c375ceb806b290c86742c29a74dfeb");
 check("genuine_parent_whole_readback_identity",H.fingerprint(sides["PARENT_CURRENT_SOURCE_READBACK.json"]).sha256==="9d0b8d55caa1c1bc12d3cd953f0897eec229d28c7fd8a0d437e0ab00ba2905bc");
 check("genuine_parent_actual_candidate",JSON.stringify(peer.candidate).includes("ee26ab1a5feb3601a41199886b546a3339bf107e"));
 check("current_parent_addendum_exact",join.status==="PARENT_SOURCE_PEER_COMPLETE_NATIVE_PENDING"&&join.review.commit==="886d981bc33fe33514e3e668d6ca1855667f197c"&&join.readback.commit==="4d118bb44156a6eafc4ec68312b81e696cfbc763");
 for(const r of join.exact_source_and_locator_joins)check("parent_exact_whole_source:"+r.file,fpEq(H.fingerprint(files["parent/"+r.file]),r)&&r.commit==="ee26ab1a5feb3601a41199886b546a3339bf107e");
 const scope=JSON.parse(files["SOURCE_SCOPE.json"]);
 check("current_source_only_native_null",scope.status==="SOURCE_ONLY_UNCOMPILED"&&scope.native_runs===0&&scope.new_object===null&&scope.native_acceptance===false&&scope.control_approval===false);
 check("no_added_caller_premises_or_guards",scope.new_caller_premises===0&&scope.guard_counts.inherited_leading===12&&scope.guard_counts.inherited_later===5&&scope.guard_counts.new===0);
 check("same_retained_names",JSON.stringify(scope.same_witnesses)===JSON.stringify(["A","P","U","V","W","L","j","exit","finish","base"]));
 for(const [p,s]of Object.entries(files).filter(([p])=>p.startsWith("draft/"))){check("no_admit_or_axiom:"+p,!/\b(?:sorry|admit|unsafe)\b|^\s*(?:axiom|opaque)\s/m.test(s));check("strict_autoimplicit_false:"+p,s.includes("set_option autoImplicit false"));check("complete_axiom_queries:"+p,(s.match(/^#print axioms /gm)||[]).length===(p.includes("SeventeenOne")?(p.includes("Audit")?2:1):(p.includes("Audit")?8:4)));}
 return {schema:1,status:checks.every(x=>x.pass)?"PASS_CURRENT_IMMUTABLE_BINDINGS":"FAIL",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,whole_candidate_bodies:held,whole_current_readback_bodies:Object.entries(sides).map(([p,b])=>({file:p,binding:H.fingerprint(b),origin:{commit:d.readback.commit,root:d.readback.root,path:p}})),raw_source_leaves:45,raw_readback_leaves:5,native_runs:0,source_changes:0,old_suite_runs:0};
}
return verifyCurrentFilterCustody;
