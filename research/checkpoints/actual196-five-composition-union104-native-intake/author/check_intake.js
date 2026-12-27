function checkFiveComposition(I,H,R){
 const checks=[],add=(id,pass,evidence=null)=>checks.push({id,pass:!!pass,evidence}),eq=R.same;
 const read=p=>{if(typeof I.files[p]!=="string")throw Error("Missing "+p);return I.files[p];};
 const J=p=>JSON.parse(read(p)),imports=s=>s.split(/\r?\n/).filter(x=>/^import /.test(x)).map(x=>x.slice(7).trim());
 const td=J("TARGETS.json"),ts=td.targets,ty=J("FULL_TYPE_INVENTORY.json"),un=J("PROVIDER_UNION104_PROSPECTIVE.json"),base=J("baseline/PROVIDER_UNION94.json"),prior=J("history/three/PROVIDER_UNION103_PROSPECTIVE.json"),pb=J("ACCEPTED_PROVIDER_BINDINGS.json"),cl=J("IMPORT_CLOSURE.json"),rq=J("RECEIVING_REQUIREMENTS.json"),rd=J("READINESS.json"),sd=J("SELECTION_DELTA.json"),origin=J("ADDED_ORIGIN_READBACKS.json"),baseline=J("BASELINE_THREE_BINDING.json");
 const root="P196.Actual196NongrowthAdjacency.";
 const names=["ThreeTenFourteenAcceptedContinuations","ThreeTenFourteenClockCompleteContinuations","ThreeTenFourteenFiveNineContinuations","SixteenNineSmallClockCompleteProfile","ThreeTenFourteenFiveNineGrowthRefinement"].map(n=>root+n);
 add("fixed five order",eq(ts.map(x=>x.module),names));
 add("five full8 fifteen stages",td.new_module_count===5&&td.new_endpoint_count===8&&td.native_stage_count===15&&eq(ts.map(x=>x.endpoints.length),[1,2,1,2,2]));
 add("one exact source-review schema",eq(td.source_review_schema_allowlist,["p196-independent-source-api-review-v1"]));
 add("first three target descriptors unchanged",eq(ts.slice(0,3),J("history/three/TARGETS.json").targets));
 add("first three full interfaces unchanged",eq(ty.modules.slice(0,3),J("history/three/FULL_TYPE_INVENTORY.json").modules));
 add("original three bound",baseline.final.sha==="dd57f86cb86d44abbcd1d55afc68efbc2e3d82fe"&&baseline.core==="0b9e629564e8de9313aee8376e73cf00d638105a");
 add("historical documents immutable",baseline.existing_documents_modified===false&&sd.original_three_and_four_documents_modified===false);
 add("prior checks not rerun",baseline.prior_checks_rerun===false);
 for(const e of baseline.reused_complete_texts)add("literal baseline reuse:"+e.path,eq(H(read(e.path)),e.pin));
 for(const row of I.manifest.files){add("complete input pin:"+row.path,eq(H(read(row.path)),row.pin));add("ordinary text boundary:"+row.path,!/\.(olean|zip|tar|gz|log)$/.test(row.path));}
 let n=0;
 for(const t of ts){
  const s=read(t.source_file),a=read(t.audit_file),g=J(t.review_file),v=ty.modules.find(x=>x.module===t.module);
  for(const[role,text,pin]of[["source",s,t.source],["audit",a,t.audit],["review",read(t.review_file),t.genuine_review]]){const h=H(text);add(role+" exact:"+t.module,h.bytes===pin.bytes&&h.sha256===pin.sha256&&h.git_blob===pin.git_blob);}
  add("genuine source/audit authority:"+t.module,g.source.commit===t.source.commit&&g.audit.commit===t.audit.commit&&g.reviewed_commit===t.source.commit);
  add("genuine result:"+t.module,g.checks_failed===0&&g.native_acceptance===false&&g.schema===t.genuine_review.schema&&td.source_review_schema_allowlist.includes(g.schema));
  add("sole genuine final:"+t.module,t.final_metadata.sha===t.genuine_review.final_commit&&eq(t.final_metadata.parents.map(x=>x.sha),[t.genuine_review.commit]));
  add("literal direct imports:"+t.module,eq(imports(s),t.imports)&&(!Array.isArray(g.direct_imports??g.imports)||eq(g.direct_imports??g.imports,t.imports)));
  add("source pending unchanged:"+t.module,t.source_edited===false&&t.audit_edited===false&&t.native_status==="PENDING");
  add("complete endpoint list:"+t.module,!!v&&eq(g.endpoints,t.endpoints)&&eq(v.endpoints,t.endpoints)&&g.explicit_imported_types===t.endpoints.length);
  const prints=[...s.matchAll(/^\s*#print\s+axioms\s+([A-Za-z0-9_.]+)/gm)].map(m=>({name:m[1],at:m.index}));
  add("source print count:"+t.module,prints.length===t.endpoints.length);
  for(const e of t.endpoints){n++;const raw=g.raw_public_types[e],args=t.argument_order[e],p=prints.find(x=>x.name===e||x.name===e.split(".").at(-1));
   add("raw source/audit type:"+e,typeof raw==="string"&&raw===g.raw_expanded_types[e]&&s.includes(raw)&&a.includes(raw));
   add("four full type maps:"+e,["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types"].every(k=>v[k][e]===g[k][e]));
   add("complete callers:"+e,Array.isArray(args)&&args.length===t.explicit_argument_counts[e]&&(!g.argument_order||eq(args,g.argument_order[e])));
   add("exact qualified or in-namespace print:"+e,!!p&&(p.name===e||(s.indexOf("namespace "+t.module)>=0&&s.indexOf("namespace "+t.module)<p.at&&p.at<s.lastIndexOf("end "+t.module))));
  }
 }
 add("all eight full interfaces",n===8&&ty.new_module_count===5&&ty.new_endpoint_count===8);
 add("base94 rows exact",base.providers.length===94&&eq(un.providers.slice(0,94),base.providers));
 add("prior103 rows and order exact",eq(un.providers.slice(0,103),prior.providers)&&eq(un.order.slice(0,103),prior.order));
 add("104 identities 208 possible files",un.provider_count===104&&un.providers.length===104&&un.source_object_files_if_restored===208&&un.native_restoration_performed===false);
 add("one provider appended after three",un.providers[103].module===root+"SixteenNineSmallFivePredecessorProfile"&&un.providers[103].object.bytes===4081912&&un.providers[103].object.git_blob==="47332c8dd7f7949d8a8c9019c00dbfc9c8a07075");
 add("four existing six pending extras",pb.providers.length===10&&pb.existing_git_provider_count===4&&pb.transport_pending_provider_count===6&&pb.providers.filter(p=>p.existing_carrier).length===4);
 const all=[...un.providers,...ts],order=[...un.order,...ts.map(t=>t.module)],pos=new Map(order.map((m,i)=>[m,i]));
 add("109 unique graph",all.length===109&&new Set(all.map(p=>p.module)).size===109&&order.length===109&&new Set(order).size===109&&cl.total_module_count===109);
 for(const p of all)for(const d of p.imports||[])if(d.startsWith("P196."))add("closed earlier import:"+p.module+" -> "+d,pos.has(d)&&pos.get(d)<pos.get(p.module));
 add("complete edge inventory",eq(cl.edges,all.flatMap(p=>(p.imports||[]).map(to=>({from:p.module,to})))));
 const pending=un.providers.filter(p=>p.restoration==="pending_root_received_git");
 add("six and only six pending transports",pending.length===6&&pending.every(p=>p.object.commit===null&&p.object.path===null&&p.object.git_blob===null));
 for(const p of pb.providers){
  const a=p.accepted_record;
  add("accepted record:"+p.module,a.module===p.module&&a.status==="STANDALONE_ACCEPTED_MODULE"&&a.trace===null&&a.canonical_replay_key===null);
  add("accepted source pin:"+p.module,H(read(p.source_file)).sha256===a.source_sha256&&H(read(p.source_file)).bytes===a.source_bytes);
  add("accepted audit pin:"+p.module,H(read(p.audit_file)).sha256===p.audit.sha256&&H(read(p.audit_file)).bytes===p.audit.bytes);
  add("accepted object pin:"+p.module,p.object.bytes===a.object.bytes&&p.object.sha256===a.object.sha256);
  add("accepted three stage records:"+p.module,a.stage_receipts.length===3&&a.stage_receipts.every(x=>x.status==="PASS"&&/^[0-9a-f]{64}$/.test(x.sha256)));
  add("literal supplier imports:"+p.module,eq(imports(read(p.source_file)),p.imports));
  add("no supplier replay/payload:"+p.module,p.accepted_proof_replays===0&&p.object_payload_reads===0);
 }
 const cp=pb.providers.at(-1),cm=cp.existing_carrier.members,cr=cp.accepted_record;
 for(const [role,pin]of Object.entries(cm)){const proof=origin.origins["clock_provider_"+role];add("actual clock carrier leaf:"+role,proof.commit===pin.commit&&proof.path===pin.path&&proof.binding.entry.sha===pin.git_blob&&proof.binding.entry.size===pin.bytes);if(role!=="object")add("complete ordinary clock carrier:"+role,H(read(cp.existing_carrier.member_files[role])).sha256===pin.sha256);}
 add("clock opaque member remains unread",origin.origins.clock_provider_object.body_read===false&&origin.object_payload_reads===0);
 for(const [i,role]of["compile_receipt","replay_receipt","audit_receipt"].entries())add("clock original stage hash:"+role,H(read(cp.existing_carrier.member_files[role])).sha256===cr.stage_receipts[i].sha256);
 const fp=base.providers.find(p=>p.module==="P196.Foundations.LychrelDigitSums"),fc=cp.existing_carrier.dependency_context.dependencies["P196.Foundations.LychrelDigitSums"];
 add("clock Foundation source/object match",fp.source.bytes===fc.source.bytes&&fp.source.sha256===fc.source.sha256&&fp.object.bytes===fc.object.bytes&&fp.object.sha256===fc.object.sha256);
 add("receiver scope unchanged",eq(rq.receiver_whole_scope,{groups:4,providers:7,original_endpoints:9,members:61})&&eq(rq.composition_scope,{groups:3,providers:6,members:51}));
 const rp=J(rq.receiver_plan_file);add("literal receiver prepared scope",rp.group_count===4&&rp.selected_module_count===7&&rp.selected_member_count===61);
 const selected=rq.groups.flatMap(g=>g.providers.map(p=>p.module)).sort();
 add("exact six receiver slots",eq(selected,pending.map(p=>p.module).sort()));
 for(const group of rq.groups){const c=J(group.case_file);add("exact original case:"+group.case_id,eq(c.original,group.original)&&eq(c.original_partition,group.original_partition));add("current original latch:"+group.case_id,c.archive_latch.state==="UNREQUESTED0"&&c.archive_latch.requests===0&&c.archive_latch.maximum_requests===1);add("no receiving identity inferred:"+group.case_id,group.future_descriptor===null&&group.future_carrier===null);}
 add("accepted174 excluded",!un.order.includes(rq.excluded_received174)&&!names.includes(rq.excluded_received174));
 add("receiver result pending",rq.receiver_result===null&&rq.original_requests===0&&rq.payload_reads===0&&rq.native_processes===0&&rq.ref_changes===0);
 const pi=J("PARSER_STATIC_INPUTS.json");
 add("complete future parser type input",eq(pi.fullTypes,ty));
 add("complete future parser object input",eq(pi.expectedOldObjects,Object.fromEntries(un.providers.map(p=>[p.module,{bytes:p.object.bytes,sha256:p.object.sha256}]))));
 add("official checker unchanged",pi.expectedCheckerSha256==="4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9");
 add("explicit five selection",eq(sd.current,{modules:5,full_endpoints:8,native_stages:15,accepted_providers:104,total_dag:109})&&sd.additional_accepted_providers_beyond_four.length===0);
 add("unarmed source-only readiness",rd.native_ready===false&&rd.status==="SOURCE_FROZEN_SIX_RECEIVED_TRANSPORT_SLOTS_PENDING");
 for(const k of ["actual_receiver_result","future_owned_retirement","current_runtime_core","current_root_control","current_peer_control","activation_commit","activation_branch","native_run"])add("future null:"+k,rd[k]===null);
 add("no original native ref action",[rd.original_requests,rd.original_or_object_payload_reads,rd.native_processes,rd.accepted_proof_replays,rd.ref_changes].every(x=>x===0));
 return {schema:"p196-five-composition-intake-author-checks-v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,summary:{selected_modules:5,full_endpoints:8,native_stages:15,accepted_providers:104,total_dag:109,existing_extra_carriers:4,pending_extra_carriers:6},qualification:"Current source/interface/metadata identity checks only. No old proof, native, original parser, original endpoint or payload execution."};
}
