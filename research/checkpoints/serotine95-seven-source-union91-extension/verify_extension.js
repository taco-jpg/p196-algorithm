function verifySevenSourceExtensionBase(I,H,L){
 const U=I.prior_union,T=I.targets,S=I.sources,checks=[],add=(name,pass)=>checks.push({name,pass:!!pass}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const edges={...U.restore_closure.edges},seen=new Set(U.restore_closure.order);seen.add("Std");
 for(const t of T){
  const s=S[t.id+":source"].content,a=S[t.id+":audit"].content,D=L.declarations(s).filter(x=>!x.private),E=L.auditExamples(a),imports=s.split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7));
  add(t.id+" source pin",H(s).git_blob===t.source.git_blob);
  add(t.id+" audit pin",H(a).git_blob===t.audit.git_blob);
  add(t.id+" complete public and imported type",D.length===1&&E.length===1&&D[0].raw_type.trim()===E[0].raw_type.trim()&&same(t.full_public_types,{[t.module+"."+D[0].name]:D[0].raw_type}));
  add(t.id+" no unselected dependency",imports.every(x=>seen.has(x))&&same(imports,t.direct_imports));
  for(const role of ["source","audit"]){const b=I.origin_bindings.find(x=>x.id===t.id&&x.role===role),p=t[role];add(t.id+" actual "+role+" origin",!!b&&b.commit===p.commit&&b.path===p.path&&b.entry.sha===p.git_blob&&I.actual_metadata[p.commit].tree.sha===b.root);}
  edges[t.module]=imports;seen.add(t.module);
 }
 function closure(roots){const done=new Set(),active=new Set(),order=[];function visit(x){if(x==="Std"||done.has(x))return;if(active.has(x))throw Error("Cycle "+x);if(!edges[x])throw Error("Missing "+x);active.add(x);edges[x].forEach(visit);active.delete(x);done.add(x);order.push(x);}roots.forEach(visit);return order;}
 const required=closure(T.map(x=>x.module)),newSet=new Set(T.map(x=>x.module)),providers=required.filter(x=>!newSet.has(x)),project=U.restore_closure.order.concat(T.map(x=>x.module));
 add("seven new full1 source targets",T.length===7&&T.every(x=>x.full_imported_types===1));
 add("same88 required provider union",providers.length===88&&providers.every(x=>U.required_provider_modules.includes(x))&&U.required_provider_modules.every(x=>providers.includes(x)));
 add("unchanged91 restoration rows",U.complete_restore_rows.length===91&&U.restore_closure.order.length===91);
 add("minimal95 and preserved98 project",required.length===95&&project.length===98&&new Set(project).size===98);
 const failed=checks.filter(x=>!x.pass);
 return{schema:"p196-seven-source-metadata-checks-v1",status:failed.length?"BLOCKED":"SOURCE_DEPENDENCY_METADATA_PASS_NATIVE_PENDING",checks,checks_passed:checks.length-failed.length,checks_failed:failed.length,required_provider_modules:providers,project_order:project,project_edges:edges,native_actions:0,original_requests:0,binary_reads:0,accepted_proof_replay:0,scalar_census:0};
}

function verifySevenSourceExtension(I,H,L){
 const R=verifySevenSourceExtensionBase(I,H,L),checks=R.checks.slice(),add=(name,pass)=>checks.push({name,pass:!!pass});
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const normalized=x=>Object.fromEntries(Object.entries(x).map(([k,v])=>[k,v.trim()]));
 for(const b of I.genuine_reviews){
  const t=I.targets.find(x=>x.id===b.id),r=JSON.parse(b.content),p=H(b.content);
  add(t.id+" genuine complete report pin",same(p,b.pin));
  add(t.id+" genuine actual commit path",I.actual_metadata[b.commit].tree.sha===b.root&&b.entry.sha===p.git_blob&&b.entry.size===p.bytes&&t.genuine_review.commit===b.commit&&t.genuine_review.path===b.path);
  add(t.id+" genuine unchanged source and audit",r.reviewed_commit===t.source.commit&&r.source.sha256===t.source.sha256&&r.source.bytes===t.source.bytes&&r.audit.sha256===t.audit.sha256&&r.audit.bytes===t.audit.bytes);
  add(t.id+" genuine complete literal public type",same(normalized(r.full_public_types),normalized(t.full_public_types))&&r.explicit_imported_types===1);
  add(t.id+" genuine passes with no requested correction",r.checks_failed===0&&r.checks_passed===(t.id==="three1912"?264:155)&&r.source_corrections_requested.length===0);
  add(t.id+" genuine report contract",r.report_contract_checks.checks_passed===58&&r.report_contract_checks.checks_failed===0);
  add(t.id+" genuine source status retains pending Lean",r.native_acceptance===false&&t.native_acceptance===false&&t.source_review_status==="SOURCE_API_PASS_NATIVE_PENDING");
 }
 const B=I.native_1912_binding,A=B.accepted_record,P=I.prior_union.complete_restore_rows.find(x=>x.module===A.module),O=I.native_result_origin;
 add("1912 exact old provider source now accepted",A.module==="P196.Actual196NongrowthAdjacency.OneNineTwelveIncomingProfile"&&A.status==="STANDALONE_ACCEPTED_MODULE"&&A.source_sha256===P.source.sha256&&A.source_bytes===P.source.bytes&&H(I.native_1912_source).sha256===P.source.sha256);
 add("1912 unchanged exact audit",H(I.native_1912_audit).sha256===P.audit.sha256);
 const d=L.declarations(I.native_1912_source).filter(x=>!x.private),a=L.auditExamples(I.native_1912_audit);
 add("1912 complete public type and caller guards retained",d.length===1&&a.length===1&&d[0].raw_type.trim()===a[0].raw_type.trim()&&same(normalized(B.full_type.full_public_types),{[A.module+"."+d[0].name]:d[0].raw_type.trim()}));
 add("1912 three strict accepted stages",A.stage_receipts.length===3&&A.stage_receipts.every(x=>x.status==="PASS")&&same(A.stage_receipts.map(x=>x.name),["01-compile","01-replay","01-audit"]));
 add("1912 actual saved result path",I.actual_metadata[O.commit].tree.sha===O.root&&O.commit===B.result.commit&&O.path===B.result.path&&O.entry.sha===B.result.git_blob&&O.entry.size===B.result.bytes);
 add("1912 exact new object pin",A.object.bytes===1389736&&A.object.sha256==="e2e32172f1ab0ec5c83fd499e4229482bcf75b341f70105c4437869e35906c70");
 add("1912 original identity and closed original latches",B.identity.head===A.source_commit&&B.identity.head==="121280a017c000da4cc4aa285994e7838b57d05e"&&B.identity.run_id===52076345576&&B.identity.job_id===161022534305&&B.identity.run_attempt===1&&B.terminal_latch==="CLOSED1"&&B.parser_latch==="CLOSED1");
 add("1912 receipt acceptance does not invent payload custody",B.object_payload_state==="UNREAD"&&B.object_receiving_calls===0&&B.canonical_key===null&&B.canonical_verifier_invoked===false);
 const failed=checks.filter(x=>!x.pass);
 return{...R,schema:"p196-seven-source-review-and-native-binding-checks-v2",status:failed.length?"BLOCKED":"SOURCE_REVIEWS_AND_1912_ACCEPTANCE_BOUND_OBJECT_RECEIVING_PENDING",checks,checks_passed:checks.length-failed.length,checks_failed:failed.length};
}
