return function(I,H){
const cs=[],c=(name,ok)=>cs.push({name,ok:!!ok});
const stable=x=>Array.isArray(x)?x.map(stable):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,stable(x[k])])):x;
const eq=(a,b)=>JSON.stringify(stable(a))===JSON.stringify(stable(b)),pin=(s,p)=>["bytes","sha256","git_blob"].every(k=>H.pin(s)[k]===p[k]);
const P=JSON.parse(I.proposal),T=JSON.parse(I.target),L=JSON.parse(I.plan),R=JSON.parse(I.ready),G=JSON.parse(I.guard);
c("unselected proposal",P.status==="UNSELECTED_NINE_FILE_CONTEXT_PROPOSAL"&&!P.native_entry_policy.selected&&!P.native_entry_policy.activation);
c("target exact pin",pin(I.target,P.target_spec_pin));
c("complete target body",eq(T,P.target_spec));
c("plan exact pin",pin(I.plan,P.plan));
c("ready exact pin",pin(I.ready,P.prepared_basis.ready));
c("original READY copy-only status",R.status==="PASS_PURE_PREPARATION_UNENTERED"&&R.provider_count===125);
c("runtime1497",R.runtime_records.length===1497&&P.prepared_basis.runtime_records===1497);
c("minimal3providers",L.provider_count===3&&L.pending_provider_count===0&&L.node_count===4&&L.project_import_edges===3);
c("literal original provider rows",eq(L.providers,P.provider_original_rows));
c("nine unique work files",P.files.length===9&&new Set(P.files.map(f=>f.relative_path)).size===9&&new Set(P.files.map(f=>f.to)).size===9);
c("six copied provider files",P.files.filter(f=>f.operation==="COPY_EXISTING_PREPARED_FILE").length===6);
c("three reviewed target text files",P.files.filter(f=>f.operation==="WRITE_EXACT_REVIEWED_UTF8_SOURCE").length===3);
for(const f of P.files){c("destination:"+f.relative_path,f.to===P.context+"/"+f.relative_path&&f.mode===292&&!f.relative_path.split("/").includes("..")&&!f.relative_path.startsWith("/"));}
for(const p of P.provider_copies){
const r=R.restored_accepted_objects.find(r=>r.module===p.module),row=L.providers[p.module],s=P.files.find(f=>f.module===p.module&&f.role==="ORIGINAL_ACCEPTED_PROVIDER_SOURCE"),o=P.files.find(f=>f.module===p.module&&f.role==="ORIGINAL_ACCEPTED_PROVIDER_OBJECT");
c(p.module+" original READY row",eq(p.existing_ready_row,r));
c(p.module+" original source pin",r.source_git_blob===row.source.git_blob&&r.source_identity.bytes===row.source.bytes&&r.source_identity.sha256===row.source.sha256&&r.source_identity.permissions===292);
c(p.module+" original object pin",r.object_git_blob===row.object.git_blob&&r.bytes===row.object.bytes&&r.sha256===row.object.sha256&&r.permissions===292);
c(p.module+" exact source copy",s.from===r.source_path&&eq(s.pin,{bytes:row.source.bytes,sha256:row.source.sha256,git_blob:row.source.git_blob}));
c(p.module+" exact object copy",o.from===r.object_path&&eq(o.pin,{bytes:row.object.bytes,sha256:row.object.sha256,git_blob:row.object.git_blob}));
c(p.module+" no provider execution",s.provider_execution_permitted===false&&o.provider_execution_permitted===false);
}
const kinds=[["source","source"],["audit","full"],["imported_axiom","imported"]];
for(const[k,input]of kinds){
c(k+" exact original source",pin(I[input],T[k+"_pin"]));
c(k+" runner relative path",T[k+"_relative_path"]===T[k+"_path"]&&T[k+"_archive_path"]==="source/"+T[k+"_path"]+".txt");
c(k+" staged path",P.files.some(f=>f.relative_path==="work/source/"+T[k+"_path"]&&eq(f.pin,T[k+"_pin"])));
const cmds=I[input].split("\n").filter(s=>/^#(?:print axioms|check)\s/.test(s));
c(k+" exact public commands",eq(cmds,T[k+"_commands"]));
c(k+" query event count",T[k+"_queries"].length===cmds.length);
}
c("ordered4/0/8/4",eq(P.four_stage_event_counts,[4,0,8,4])&&eq([T.source_queries.length,0,T.imported_axiom_queries.length,T.audit_queries.length],[4,0,8,4]));
c("four literal declarations",T.public_theorem_declarations===2&&T.predicate_declarations===2&&T.literal_declarations===4);
c("correct review pin types",typeof T.source_review_blob==="string"&&typeof T.source_review_packet==="string"&&T.required_additional_bridge_review===null);
c("complementary review scope explicit",P.source_reviews.status==="BRIDGE_PACKET_BINDING_PENDING"&&P.source_reviews.bridge===null&&T.source_review_scope==="COMPLEMENTARY_HELPERS_AND_CYCLE_ONLY_ROOT_BRIDGE_PEER_MUST_BE_BOUND");
for(const[key,suffix]of [["lean","/bin/lean"],["checker","/.lake/build/bin/lean4checker"]]){
const r=R.runtime_records.find(r=>r.path.endsWith(suffix));c("exact existing runtime:"+key,eq(P.prepared_basis[key],r)&&r.permissions===493);}
c("exact checker same target",eq(P.four_stage_commands.default_replay,[P.prepared_basis.checker.path,P.module]));
c("compile exact same output object",P.four_stage_commands.compile.includes(P.context+"/work/objects/"+T.object_relative_path));
for(const k of ["compile","imported_axiom_audit","full_literal_audit"]){const cmd=P.four_stage_commands[k];c(k+" fixed strict original flags",eq(cmd.slice(0,6),[P.prepared_basis.lean.path,"-j1","-s65536","-DElab.async=false","-DwarningAsError=true","-DautoImplicit=false"]));}
c("guard snapshot only absent",!G.consumed_source_ids.includes(P.source.git_blob)&&!G.reserved_source_ids.includes(P.source.git_blob)&&P.pinned_snapshot_absence.known_consumed===false&&P.pinned_snapshot_absence.external_reserved===false);
c("no source or provider/audit changes",P.required_preparation.preserve_mathematical_sources===true&&P.required_preparation.effective_provider_count===3&&P.required_preparation.context_files===9);
c("fresh host qualification",P.prepared_basis.live_shared_host_claim===false);
c("original first646 unentered",P.preceding646.source_entry==="UNENTERED"&&P.preceding646.Lean_calls===0);
c("no new adapter or selected guard",P.instantiation_boundary.new_adapter_or_finalizer_created===false&&P.instantiation_boundary.source_guard_selected===false);
c("no native/ref actions",Object.values(P.actions).every(x=>x===0));
return {schema:"P196_SAVED_SEVEN_NATIVE_CONTEXT_REVIEW_V1",status:cs.every(x=>x.ok)?"PASS_DISABLED_CONTEXT_DATA_ONLY":"FAIL",checks:cs.length,failures:cs.filter(x=>!x.ok),all:cs,Lean:"NOT_RUN",context_created:false,provider_replay:0,object_acquisition:0};
}