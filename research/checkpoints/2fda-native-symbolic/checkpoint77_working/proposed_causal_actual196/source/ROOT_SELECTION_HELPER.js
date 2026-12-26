function(){
 const c=load("actual196CausalCurrentSourceCut"),old=load("actual196CausalSourceCut"),d=load("actual196CausalParentDelta"),h=eval("("+load("rootTextPinsFastHelper")+")"),pin=x=>({blob:x.blob,sha256:x.sha256,bytes:x.bytes}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),checks=[],ck=(name,pass)=>checks.push({name,pass:!!pass});
 ck("exact-cut-current-raw-pin",eq(h(load("actual196CausalCurrentSourceCutBody")),load("actual196CausalCurrentSourceCutPins")));
 ck("complete-root-mathematics-authority",eq(pin(c.source_review),load("actual196OverflowThreeRootReviewPins"))&&eq(pin(c.source_review_audit),load("actual196OverflowThreeRootAuditPins"))&&load("actual196OverflowThreeRootAudit").status==="PASS_SOURCE_API_REVIEW_STRICT_PENDING");
 ck("exact-cp71-parent",c.parent.commit===load("c27SourceParentFreshCommit").sha&&c.parent.tree===load("c27SourceParentFreshCommit").tree.sha&&c.parent.checkpoint===71);
 let f=JSON.parse(JSON.stringify(old));for(const x of d.changes){ck("parent-only-change:"+x.field,Object.hasOwn(f,x.field)===x.old_present&&eq(x.old_present?f[x.field]:null,x.before));f[x.field]=x.after;}ck("four-field-exact-forward-raw",d.changes.length===4&&JSON.stringify(f,null,2)+"\n"===load("actual196CausalCurrentSourceCutBody"));
 let rev=JSON.parse(JSON.stringify(c));for(const x of [...d.changes].reverse()){if(x.old_present)rev[x.field]=x.before;else delete rev[x.field];}ck("four-field-exact-reverse-raw",JSON.stringify(rev,null,2)+"\n"===load("actual196CausalSourceCutBody"));
 ck("source-input-order-unchanged",eq(c.sources,old.sources)&&eq(c.dependency_module_map,old.dependency_module_map)&&eq(c.target_orders,old.target_orders));
 const names=["P196.Actual196OverflowImage","P196.Actual196OverflowEarlier121","P196.Actual196OverflowBlocks"],keys=["actual196OverflowImage","actual196OverflowEarlier121","actual196OverflowBlocks"];
 ck("exact-three-target-order",eq(c.target_orders,{actual_overflow:names})&&eq(Object.keys(c.sources),names)&&c.source_count===3&&c.printed_endpoint_count===12&&c.source_bytes===38742);
 const edges=[];let bytes=0,prints=[];
 for(let i=0;i<names.length;i++){const m=names[i],s=c.sources[m],b=load(keys[i]+"Body"),p=load(keys[i]+"Pins"),pp=m.replaceAll(".","/");
  ck("source-exact-reviewed-bytes:"+m,eq(h(b),p)&&eq(p,{blob:s.source_blob,sha256:s.source_sha256,bytes:s.source_bytes}));
  ck("source-paths:"+m,s.source==="sources/"+pp+".lean"&&s.object==="lib/"+pp+".olean"&&s.control_source==="targets/"+pp+".lean");
  ck("source-exact-imports:"+m,eq(b.split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7)),s.imports));
  ck("source-namespace-and-prints:"+m,b.includes("namespace "+s.namespace+"\n")&&eq(b.split("\n").filter(x=>x.startsWith("#print axioms ")).map(x=>x.slice(14)),s.printed_endpoint_literals)&&eq(s.printed_endpoint_literals.map(x=>s.namespace+"."+x),s.endpoints));
  ck("source-options:"+m,eq(b.split("\n").filter(x=>x.startsWith("set_option ")).map(x=>x.slice(11)),s.resource_options));
  ck("source-status-and-review:"+m,s.accepted===false&&s.new_strict_execution==="NOT_INVOKED"&&s.source_reviews.length===1&&eq(pin(s.source_reviews[0]),load("actual196OverflowThreeRootReviewPins"))&&eq(pin(s.source_provenances[0]),load(keys[i]+"ProvenancePins")));
  bytes+=s.source_bytes;prints.push(...s.endpoints);
  for(const dep of s.imports.filter(x=>x.startsWith("P196."))){const base=Object.hasOwn(c.dependency_module_map,dep);ck("closed-project-edge:"+m+":"+dep,base||(names.indexOf(dep)>=0&&names.indexOf(dep)<i));edges.push({from:m,to:dep,group:"actual_overflow",kind:base?"ORIGINAL_VERIFIED_FOUNDATION":"EARLIER_SAME_GROUP"});}
 }
 ck("exact-total-bytes-prints-edges",bytes===38742&&prints.length===12&&new Set(prints).size===12&&eq(edges,c.project_import_edges)&&edges.length===3);
 const mods=c.dependency_module_map,foundation=mods["P196.Foundations.LychrelDigitSums"],a=c.foundation_authority;
 ck("foundation-only-Std-closure",Object.keys(mods).length===1&&eq(foundation.imports,["Std"])&&load("actual196FoundationBody").startsWith("import Std\n"));
 ck("foundation-source-original-exact",foundation.source_sha256===load("actual196FoundationPins").sha256&&foundation.source_bytes===218799&&a.source.blob===load("actual196FoundationPins").blob);
 ck("foundation-object-original-exact",foundation.object_sha256==="a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4"&&foundation.object_bytes===13922984&&a.object.git_blob_sha1_computed==="63f80c5d3211e3835241337b7622593246519fb3");
 ck("exact-one-pair-two-file-raw-total",c.dependency_pairs===1&&c.input_members===2&&c.raw_input_bytes===14141783&&foundation.source_bytes+foundation.object_bytes===c.raw_input_bytes&&foundation.new_compilation===false);
 ck("original-authority-handoff-exact",eq(pin(c.foundation_authority_handoff),load("actual196CausalFoundationHandoffPins"))&&c.original_full92_replay_key==="24c10ae43ccc9c0a2d3ef3462ba96227cb7ffeff3b78bf0d09cd9cbf9d7289b7");
 ck("strict-limits-unchanged",eq(c.strict_limits,{cpu_seconds:1200,wall_seconds:1210,address_space_bytes:8589934592,threads:1,min_free_output_bytes:67108864}));
 ck("no-new-admissions-or-execution",Object.values(c.execution).every(x=>x===0)&&c.new_accepted_cap_pairs===0&&c.new_accepted_causal_pairs===0&&c.original_foundation_proof_rebuild===false);
 ck("caps-and-causal-global-counts-not-used-as-input-count",c.global_cap373_is_not_the_input_count&&c.causal49_is_not_the_input_count&&!c.C26_outputs_consumed&&!c.C27_outputs_consumed);
 const out={schema:"P196_ROOT_ACTUAL196_OVERFLOW01_SOURCE_SELECTION_AUDIT_V1",status:checks.every(x=>x.pass)?"PASS":"FAIL",checks,check_count:checks.length,cut:load("actual196CausalCurrentSourceCutPins"),source_mathematics_review:load("actual196OverflowThreeRootReviewPins"),source_count:3,prints:12,source_bytes:38742,accepted_input_pairs:1,input_files:2,raw_input_bytes:14141783,project_edges:3,new_proof_invocations:0,old_objects_redecoded:0,new_acceptances:0};
 store("actual196CausalSourceRootAudit",out);if(out.status!=="PASS")throw Error(JSON.stringify(checks.filter(x=>!x.pass)));return {checks:checks.length,status:out.status};
}
