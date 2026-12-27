function checkThreeIntakePacket(I, hashText) {
  const checks=[], cache=new Map();
  const add=(name,ok,detail=null)=>checks.push({name,pass:!!ok,detail});
  const H=s=>{if(!cache.has(s))cache.set(s,hashText(s));return cache.get(s);};
  const stable=x=>JSON.stringify(x&&typeof x==="object"?(Array.isArray(x)?x.map(v=>JSON.parse(stable(v))):Object.fromEntries(Object.keys(x).sort().map(k=>[k,JSON.parse(stable(x[k]))]))):x);
  const eq=(a,b)=>stable(a)===stable(b);
  const read=p=>{if(typeof I.files[p]!=="string")throw Error("Missing text "+p);return I.files[p];};
  const J=p=>JSON.parse(read(p)), imports=s=>s.split(/\r?\n/).filter(x=>/^import /.test(x)).map(x=>x.slice(7).trim());
  const td=J("TARGETS.json"),ts=td.targets,ty=J("FULL_TYPE_INVENTORY.json"),base=J("baseline/PROVIDER_UNION94.json"),un=J("PROVIDER_UNION103_PROSPECTIVE.json"),ps=J("ACCEPTED_PROVIDER_BINDINGS.json").providers,cl=J("IMPORT_CLOSURE.json"),rd=J("READINESS.json"),rq=J("RECEIVING_REQUIREMENTS.json"),orig=J("ORIGIN_READBACKS.json"),pi=J("PARSER_STATIC_INPUTS.json");
  const root="P196.Actual196NongrowthAdjacency.", checker="4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9";
  add("fixed THREE order",eq(ts.map(t=>t.module),["ThreeTenFourteenAcceptedContinuations","ThreeTenFourteenClockCompleteContinuations","ThreeTenFourteenFiveNineContinuations"].map(s=>root+s)));
  add("3 modules / full4 / 9 stages",td.new_module_count===3&&td.new_endpoint_count===4&&td.native_stage_count===9&&eq(ts.map(t=>t.endpoints.length),[1,2,1]));
  add("exact immutable review schema",eq(td.source_review_schema_allowlist,["p196-independent-source-api-review-v1"]));
  add("fixed nine extra providers",eq(ps.map(p=>p.module),["TwelveSevenNineAffineIncomingProfile","ThreeTenFourteenAffineIncomingProfile","ThreeTenFourteenSelectedIncomingProfile","SixThreeNineIncomingProfile","SixThreeFourteenFourPredecessorProfile","ThreeFourFourIncomingObstruction","FiveNineSmallIncomingProfile","FiveNineUpperSmallIncomingProfile","FiveNineNineIncomingProfile"].map(s=>root+s)));
  add("base94 rows exact",base.provider_count===94&&base.providers.length===94&&eq(un.providers.slice(0,94),base.providers));
  add("prospective103 / 206 files only",un.provider_count===103&&un.providers.length===103&&un.source_object_files_if_restored===206&&un.native_restoration_performed===false);
  add("not executable ready",rd.native_ready===false&&rd.status==="SOURCE_FROZEN_TRANSPORT_PENDING");
  for(const k of["future_owned_retirement","current_six_native_result","current_runtime_core","current_root_control","current_peer_control","activation_commit","activation_branch","native_run"])add("future identity null: "+k,rd[k]===null);
  add("SIX exact baseline",rd.baseline_six_source_core==="7638d53c5a6e78b7289f4de9c327a153460c7b49"&&rd.baseline_six_author_final==="7d4f08b5c7b971b15023f941f11cfb2c5b1c70fe");
  for(const row of I.manifest.files){const h=H(read(row.path));add("input full pin: "+row.path,h.bytes===row.bytes&&h.sha256===row.sha256&&h.git_blob===row.git_blob);add("UTF-8 only: "+row.path,row.content_kind==="utf8"&&!/\.(olean|zip|tar|gz|log)$/.test(row.path));}
  for(const[p,o]of Object.entries(orig.origins)){const h=H(read(p)),pr=orig.proofs[p],leaf=(pr?.binding||pr?.original_binding)?.entry;add("original text: "+p,h.bytes===o.bytes&&h.sha256===o.sha256&&h.git_blob===o.git_blob);add("original leaf: "+p,leaf?.mode==="100644"&&leaf?.type==="blob"&&leaf?.sha===h.git_blob&&leaf?.size===h.bytes);add("original address: "+p,/^[0-9a-f]{40}$/.test(o.commit)&&typeof o.path==="string"&&!o.path.includes(".."));if(pr?.metadata)add("actual commit: "+p,pr.metadata.sha===o.commit);}
  let n=0;
  for(const t of ts){
    const s=read(t.source_file),a=read(t.audit_file),r=J(t.review_file),h=H(s),ah=H(a),v=ty.modules.find(x=>x.module===t.module);
    add("new source exact: "+t.module,h.bytes===t.source.bytes&&h.sha256===t.source.sha256&&h.git_blob===t.source.git_blob&&h.sha256===r.source.sha256);
    add("new audit exact: "+t.module,ah.bytes===t.audit.bytes&&ah.sha256===t.audit.sha256&&ah.git_blob===t.audit.git_blob&&ah.sha256===r.audit.sha256);
    add("approved source and audit origin: "+t.module,r.reviewed_commit===t.source.commit&&r.source.commit===t.source.commit&&r.audit.commit===t.audit.commit);
    add("genuine report exact: "+t.module,H(read(t.review_file)).sha256===t.genuine_review.sha256&&r.schema===t.genuine_review.schema&&td.source_review_schema_allowlist.includes(r.schema));
    add("genuine sole-final chain: "+t.module,t.final_metadata.sha===t.genuine_review.final_commit&&t.final_metadata.parents.length===1&&t.final_metadata.parents[0].sha===t.genuine_review.commit);
    add("all imported endpoints: "+t.module,!!v&&eq(r.endpoints,t.endpoints)&&eq(v.endpoints,t.endpoints)&&r.explicit_imported_types===t.endpoints.length);
    add("literal imports: "+t.module,eq(t.imports,imports(s)));
    add("native pending / zero edit: "+t.module,t.source_edited===false&&t.audit_edited===false&&t.native_status==="PENDING");
    const prints=[...s.matchAll(/^\s*#print\s+axioms\s+([A-Za-z0-9_.]+)/gm)].map(x=>({name:x[1],at:x.index}));
    add("axiom print count: "+t.module,prints.length===t.endpoints.length);
    for(const e of t.endpoints){n++;const raw=r.raw_public_types[e],args=t.argument_order[e],p=prints.find(p=>p.name===e||p.name===e.split(".").pop());add("literal full public/audit type: "+e,typeof raw==="string"&&raw===r.raw_expanded_types[e]&&s.includes(raw)&&a.includes(raw));add("four type maps unchanged: "+e,["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types"].every(k=>v[k][e]===r[k][e]));add("caller count: "+e,Array.isArray(args)&&args.length===t.explicit_argument_counts[e]);add("qualified or in-namespace print: "+e,!!p&&(p.name===e||(s.indexOf("namespace "+t.module)>=0&&s.indexOf("namespace "+t.module)<p.at&&p.at<s.lastIndexOf("end "+t.module))));}
  }
  add("all4 types retained",n===4&&ty.new_module_count===3&&ty.new_endpoint_count===4);
  const rows=[...un.providers,...ts],map=new Map(rows.map(p=>[p.module,p])),order=[...un.order,...ts.map(t=>t.module)],pos=new Map(order.map((m,i)=>[m,i]));
  add("unique106 graph",map.size===106&&rows.length===106&&cl.total_module_count===106&&order.length===106&&new Set(order).size===106);
  for(const p of rows)for(const d of p.imports||[])if(d.startsWith("P196."))add("earlier closed import: "+p.module+" -> "+d,map.has(d)&&pos.get(d)<pos.get(p.module));
  add("complete edge list",eq(rows.flatMap(p=>(p.imports||[]).filter(d=>d.startsWith("P196.")).map(d=>({from:p.module,to:d}))),cl.edges));
  for(const m of cl.excluded_unneeded_modules)add("unneeded module omitted: "+m,!map.has(m));
  const baseMap=new Map(base.providers.map(p=>[p.module,p]));
  for(const p of ps){
    const s=read(p.source_file),a=read(p.audit_file),sh=H(s),ah=H(a),r=p.accepted_record;
    add("accepted source exact: "+p.module,sh.bytes===p.source.bytes&&sh.sha256===p.source.sha256&&sh.git_blob===p.source.git_blob&&sh.bytes===r.source_bytes&&sh.sha256===r.source_sha256);
    add("accepted audit exact: "+p.module,ah.bytes===p.audit.bytes&&ah.sha256===p.audit.sha256&&ah.git_blob===p.audit.git_blob);
    add("accepted imports exact: "+p.module,eq(p.imports,imports(s)));
    add("standalone accepted / null keys: "+p.module,r.status==="STANDALONE_ACCEPTED_MODULE"&&r.trace===null&&r.canonical_replay_key===null&&r.old_module_builds===0&&r.old_module_replays===0);
    add("accepted object exact: "+p.module,p.object.bytes===r.object.bytes&&p.object.sha256===r.object.sha256&&/^[0-9a-f]{64}$/.test(p.object.sha256));
    add("three strict receipts: "+p.module,r.stage_receipts.length===3&&r.stage_receipts.every(x=>x.status==="PASS")&&["compile","replay","audit"].every(k=>r.stage_receipts.some(x=>x.name.endsWith("-"+k))));
    add("official checker unchanged: "+p.module,r.checker.sha256===checker);
    add("accepted full inventory: "+p.module,p.full_type.module===p.module&&eq(p.full_type.endpoints,r.endpoints)&&r.explicit_imported_types===r.endpoints.length);
    for(const e of r.endpoints){const raw=p.full_type.raw_public_types[e];add("accepted type literal: "+e,typeof raw==="string"&&s.includes(raw)&&a.includes(raw)&&raw===p.full_type.raw_expanded_types[e]);add("accepted axioms: "+e,Array.isArray(r.observed_axioms[e])&&r.observed_axioms[e].every(x=>["propext","Quot.sound","Classical.choice"].includes(x)));}
    for(const st of p.saved_stage_records){add("saved PASS stage: "+p.module+"/"+(st.name||st.kind),st.module===p.module&&st.status==="PASS"&&st.returncode===0&&st.timed_out===false&&st.interrupted===false&&st.dependency_context_sha256===r.dependency_context_sha256);for(const[d,pin]of Object.entries(st.direct_dependency_bindings||{}))add("same direct object: "+p.module+"/"+(st.name||st.kind)+"/"+d,!!map.get(d)&&pin.bytes===map.get(d).object.bytes&&pin.sha256===map.get(d).object.sha256);}
    add("no proof/payload action: "+p.module,p.accepted_proof_replays===0&&p.object_payload_reads===0&&p.object.body_read===false);
    if(p.existing_carrier){
      const c=p.existing_carrier,ms=c.members,leaf=c.path_bindings.object.entry;
      add("existing exact object route: "+p.module,p.transport_status==="EXISTING_GIT_CARRIER_METADATA_BOUND"&&p.object.commit===ms.object.commit&&p.object.path===ms.object.path&&p.object.git_blob===ms.object.git_blob);
      add("opaque leaf metadata only: "+p.module,leaf.sha===p.object.git_blob&&leaf.size===p.object.bytes&&leaf.type==="blob"&&leaf.mode==="100644");
      for(const[role,path]of Object.entries(c.member_files)){const h=H(read(path)),pin=ms[role];add("carrier text: "+p.module+"/"+role,h.bytes===pin.bytes&&h.sha256===pin.sha256&&h.git_blob===pin.git_blob);}
      add("carrier accepted record exact: "+p.module,eq(J(c.member_files.accepted_record),r));
      add("carrier original context hash: "+p.module,H(read(c.member_files.dependency_context)).sha256===r.dependency_context_sha256);
      for(const[d,row]of Object.entries(J(c.member_files.dependency_context).dependencies)){const cur=baseMap.get(d);add("carrier context source/object matches: "+p.module+"/"+d,!!cur&&row.source.bytes===cur.source.bytes&&row.source.sha256===cur.source.sha256&&row.object.bytes===cur.object.bytes&&row.object.sha256===cur.object.sha256);}
      for(const k of["compile","replay","audit"]){const st=J(c.member_files[k+"_receipt"]),saved=r.stage_receipts.find(x=>x.name.endsWith("-"+k));add("literal original receipt hash: "+p.module+"/"+k,!!saved&&st.kind===k&&H(read(c.member_files[k+"_receipt"])).sha256===saved.sha256);}
    }else add("unreceived object route null: "+p.module,p.transport_status==="PENDING_ROOT_RECEIVING"&&p.object.commit===null&&p.object.path===null&&p.object.git_blob===null);
  }
  add("existing3 / pending6",ps.filter(p=>p.existing_carrier).length===3&&ps.filter(p=>!p.existing_carrier).length===6);
  add("receiving groups exact pending partition",rq.groups.length===3&&eq(rq.groups.flatMap(g=>g.selected_modules).sort(),ps.filter(p=>!p.existing_carrier).map(p=>p.module).sort()));
  for(const g of rq.groups){add("Root custody pending: "+g.run_id,g.current_archive_latch===null&&g.archive_requests_in_this_preparation===0&&g.receiving_status==="PENDING_ROOT_CUSTODY_AND_EXPLICIT_EXECUTION");add("original and parser remain closed: "+g.run_id,g.original_terminal_latch==="CLOSED_SPENT1_NO_REACQUISITION"&&g.saved_parser_latch==="CLOSED_SPENT1_NO_REPLAY");add("saved exact bundle metadata: "+g.run_id,J(g.saved_artifact_metadata_file).artifacts.some(a=>eq(a,g.saved_bundle_artifact))&&/^sha256:[0-9a-f]{64}$/.test(g.saved_bundle_artifact.digest));for(const p of g.expected_objects)add("receiving object pin: "+p.module,map.get(p.module).object.bytes===p.bytes&&map.get(p.module).object.sha256===p.sha256);}
  add("oversize exact pins / unchanged cap",rq.objects_exceeding_prior_two_mib_cap.length===4&&rq.largest_additional_object_bytes===4061184&&rq.cap_change_applied===false);
  add("parser full type inventory literal",eq(pi.fullTypes,ty));
  add("parser exact103 old object pins",Object.keys(pi.expectedOldObjects).length===103&&un.providers.every(p=>eq(pi.expectedOldObjects[p.module],{bytes:p.object.bytes,sha256:p.object.sha256})));
  add("parser checker exact",pi.expectedCheckerSha256===checker);
  const oe=J("accepted-evidence/run-52119975011/PARSER_STATIC_INPUTS.json");
  for(const d of["P196.Foundations.LychrelDigitSums","P196.Direct196Overflow.ZeroGapASecondActual",root+"Actual196OuterOneGlobal"])add("EIGHT direct old context exact: "+d,eq(oe.expectedOldObjects[d],{bytes:map.get(d).object.bytes,sha256:map.get(d).object.sha256}));
  add("historical EIGHT full93 retained",Object.keys(oe.expectedOldObjects).length===93);
  add("unused SevenSix context remains historical",!!oe.expectedOldObjects[root+"SevenSixElevenAffineIncomingProfile"]&&!map.has(root+"SevenSixElevenAffineIncomingProfile"));
  add("no active/runtime program installed",!Object.keys(I.files).some(p=>p.startsWith(".github/")||/\.py$/.test(p)));
  const failures=checks.filter(c=>!c.pass);
  return {schema:"p196-three-selected310-intake-static-check-v1",status:failures.length?"FAIL":"PASS",checks_passed:checks.length-failures.length,checks_failed:failures.length,checks,summary:{new_modules:3,full_endpoints:4,native_stages_if_later_authorized:9,base_providers:94,prospective_providers:103,dag_modules:106,existing_extra_git_custody:3,missing_object_routes:6,proof_replays:0,native_executions:0,original_requests:0,archive_requests:0,object_payload_reads:0,ref_writes:0},qualification:"Complete text and metadata checks only. Receiving, runtime restoration and native acceptance remain unclaimed."};
}
