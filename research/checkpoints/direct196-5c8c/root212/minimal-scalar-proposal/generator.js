return function deriveScalarProposals(materials, readyRaw, guardRaw, H) {
  const R=JSON.parse(readyRaw),F=JSON.parse(guardRaw),foundation=R.restored_accepted_objects.find(r=>r.module==="P196.Foundations.LychrelDigitSums");
  function need(b,m){if(!b)throw Error(m)}
  function pin3(x){return {bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob}}
  function same(a,b){return a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob}
  need(foundation&&foundation.provider_compilation_or_replay===false,"Missing copied Foundation");
  const base=R.context.slice(0,R.context.lastIndexOf("/"));
  return materials.map(m=>{
    const P=JSON.parse(m.plan),T=P.targets[0],peer=JSON.parse(m.peer),leaf=T.module.split(".").pop();
    need(P.provider_count===1&&P.pending_provider_count===0&&P.target_count===1&&P.node_count===2&&P.project_import_edges===1,"Not exact one-provider core");
    need(same(H.pin(m.source),T.source)&&same(H.pin(m.full),T.audit)&&same(H.pin(m.imported),T.imported_audit),"Original scalar bytes differ");
    need(same(peer.source,T.source)&&same(peer.plan,H.pin(m.plan))&&peer.review==="INDEPENDENT_SOURCE_API_REVIEW_CLOSED"&&peer.failures===0,"Missing exact distinct source review");
    const original=P.providers["P196.Foundations.LychrelDigitSums"];
    need(Object.keys(P.providers).length===1&&original.object.git_blob===foundation.object_git_blob&&original.object.sha256===foundation.sha256&&original.object.bytes===foundation.bytes,"Wrong copied object");
    need(original.source.git_blob===foundation.source_git_blob&&original.source.sha256===foundation.source_identity.sha256&&original.source.bytes===foundation.source_identity.bytes,"Wrong copied source");
    need(!F.consumed_source_ids.includes(T.source.git_blob)&&!F.reserved_source_ids.includes(T.source.git_blob),"Core already consumed or reserved in pinned scope");
    const paths={source:T.module.replaceAll(".","/")+".lean",imported_axiom:"audits/"+leaf+"ImportedAxioms.lean",audit:"audits/"+leaf+"FullAudit.lean"};
    const texts={source:m.source,imported_axiom:m.imported,audit:m.full},pins={source:T.source,imported_axiom:T.imported_audit,audit:T.audit};
    const namespace=T.query_names[0].slice(0,T.query_names[0].lastIndexOf("."));
    const spec={module:T.module,enabled:false,activation_authority:"NONE_UNACTIVATED_REVIEW_REQUIRED",source_status:"SOURCE_ONLY_CURRENT_PEER_COMPLETE_UNACTIVATED",object_relative_path:T.module.replaceAll(".","/")+".olean",public_theorem_declarations:T.full_theorem_count,predicate_declarations:T.predicate_bodies,literal_declarations:T.full_theorem_count+T.predicate_bodies,required_leaf_stage_count:4,required_leaf_stage_order:["compile","default_replay","imported_axiom_audit","full_literal_audit"],source_plan_git_sha1:H.pin(m.plan).git_blob,source_review_blob:peer.files.Report.git_blob,source_review_packet:H.pin(m.peer).git_blob,provider_scope:{accepted:1,pending:0,targets:1,nodes:2,provider_project_edges:0,total_project_edges:1,standard_runtime_roots:["Std"],provider_execution_permitted:false,canonical_pool_admission:false}};
    for(const kind of ["source","imported_axiom","audit"]){
      const text=texts[kind],commands=text.split("\n").filter(l=>l.trimStart().startsWith("#"));
      const queries=commands.map(line=>{
        let a=/^#print axioms ([A-Za-z0-9_.]+)$/.exec(line),k="axioms";
        if(!a){a=/^#check ([A-Za-z0-9_.]+)$/.exec(line);k="check"}
        need(a,"Unsupported exact query command");
        const name=a[1].includes(".")?a[1]:namespace+"."+a[1];
        need(T.query_names.includes(name),"Query outside literal public interface");
        return[k,name];
      });
      Object.assign(spec,{[kind+"_path"]:paths[kind],[kind+"_relative_path"]:paths[kind],[kind+"_archive_path"]:"source/"+paths[kind]+".txt",[kind+"_pin"]:[pins[kind].bytes,pins[kind].sha256],[kind+"_git_sha1"]:pins[kind].git_blob,[kind+"_commands"]:commands,[kind+"_queries"]:queries,[kind+"_imports"]:[...text.matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1])});
    }
    spec.imported_axiom_literal_declarations=0;
    const context=base+"/"+m.id;
    const providerCopies=[
      {kind:"source",from:foundation.source_path,to:context+"/work/source/P196/Foundations/LychrelDigitSums.lean",pin:pin3(original.source),mode:292},
      {kind:"object",from:foundation.object_path,to:context+"/work/objects/P196/Foundations/LychrelDigitSums.olean",pin:pin3(original.object),mode:292}
    ].map(x=>({...x,operation:"COPY_EXACT_EXISTING_PREPARED_FILE",network_acquisition:false,provider_execution:false}));
    return {id:m.id,module:T.module,source:T.source,full:T.audit,imported:T.imported_audit,plan:H.pin(m.plan),distinct_source_peer:H.pin(m.peer),author_packet:m.author_packet,context,target_spec:spec,provider_original_authority:original,provider_copies:providerCopies,original_source_staging:["source","imported_axiom","audit"].map(kind=>({operation:"STAGE_ORIGINAL_REVIEWED_TEXT",kind,from_git_blob:pins[kind].git_blob,to:context+"/work/source/"+paths[kind],pin:pin3(pins[kind]),mode:292})),proposed_four_stage_event_counts:[spec.source_queries.length,0,spec.imported_axiom_queries.length,spec.audit_queries.length],axiom_only_counts:[spec.source_queries.filter(x=>x[0]==="axioms").length,0,spec.imported_axiom_queries.filter(x=>x[0]==="axioms").length,spec.audit_queries.filter(x=>x[0]==="axioms").length],original_plan_count_field:T.source_stage_query_contract,consumption_path:"/workspace/scratch/5c8c105226cc/local_first_entry_consumption/"+T.source.git_blob+".json",pinned_guard_absence:{guard:H.pin(guardRaw),consumed:false,conservatively_reserved:false,scope:"PINNED_851_AND44_SNAPSHOT_ONLY_REQUIRES_REFRESH_BEFORE_ENTRY"},source_provider_or_audit_change:false,native_actions:0};
  });
};