function(){
 const pin=eval("("+load("rootTextPinsFastHelper")+")"),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pe=(a,b)=>["blob","sha256","bytes"].every(k=>a[k]===b[k]),out=[],ck=(name,pass,evidence)=>{out.push({name,pass:!!pass,evidence});if(!pass)throw Error(name);};
 const intake=load("actual196Fix02SourceRuntimeIntake"),rd=load("actual196Fix02RuntimeDelta"),cd=load("actual196Fix02SourceCutDelta"),old=load("actual196Fix01SourceCut"),cur=load("actual196Fix02SourceCut"),ob=load("actual196Fix01SourceCutBody"),cb=load("actual196Fix02SourceCutBody");
 const pos=(s,needle)=>{const a=[];for(let k=s.indexOf(needle);k>=0;k=s.indexOf(needle,k+needle.length))a.push(k);return a;},spans=s=>{const a=[...s.matchAll(/^def\s+(\w+)\(/gm)];return a.map((x,j)=>{let end=a[j+1]?.index??s.length;const stop=s.indexOf("\nif __name__",x.index);if(stop>=0&&stop<end)end=stop;return {name:x[1],body:s.slice(x.index,end)};});};
 let groups=0,occurrences=0,unchanged=0;
 ck("complete-original-runtime-authority",pe(rd.baseline_root_outer283,load("actual196Fix01OuterRootReviewPins"))&&load("actual196Fix01OuterRootReviewComplete")===true&&load("actual196Fix01RuntimeRootReview").check_count===142,rd.baseline_root_outer283);
 for(const[role,title]of [["controller","Controller"],["collector","Collector"],["bootstrap","Bootstrap"]]){
  const before=load("actual196Fix01"+title+"Body"),after=load("actual196Fix02Runtime"+title+"Body"),d=rd.components[role];ck(role+":baseline",pe(pin(before),d.baseline),d.baseline);ck(role+":successor",pe(pin(after),d.current)&&pe(d.current,intake[role]),d.current);
  let text=before;for(const g of d.groups){ck(role+":before:"+g.label,eq(pos(text,g.before),g.before_positions)&&g.before_positions.length===g.count,g.before_positions);text=text.split(g.before).join(g.after);ck(role+":after:"+g.label,eq(pos(text,g.after),g.after_positions)&&g.after_positions.length===g.count,g.after_positions);groups++;occurrences+=g.count;}
  ck(role+":complete-forward",text===after,"Only disclosed replacements.");
  for(const g of [...d.groups].reverse())for(const at of [...g.after_positions].reverse()){ck(role+":reverse:"+g.label+":"+at,text.slice(at,at+g.after.length)===g.after,{offset:at});text=text.slice(0,at)+g.before+text.slice(at+g.after.length);}
  ck(role+":complete-reverse",text===before,"Exact reviewed original full source.");
  const ba=spans(before),bb=spans(after);ck(role+":same-function-inventory",eq(ba.map(x=>x.name),bb.map(x=>x.name)),ba.map(x=>x.name));
  for(const x of d.unchanged_full_function_spans){const b=ba.find(y=>y.name===x.name),a=bb.find(y=>y.name===x.name);ck(role+":full-unchanged-span:"+x.name,b?.body===a?.body&&pin(a.body).sha256===x.sha256&&pin(a.body).bytes===x.bytes,{sha256:x.sha256,bytes:x.bytes});unchanged++;}
  ck(role+":assertions-required",/if not __debug__:\n\s+raise RuntimeError\(["']Assertions must remain enabled["']\)/.test(after),"Optimized Python rejected.");
 }
 ck("complete-runtime-delta-count",groups===39&&occurrences===50&&unchanged===24,{groups,occurrences,unchanged_full_spans:unchanged});
 ck("source-cut-original-and-current",pe(pin(ob),cd.baseline)&&pe(pin(cb),cd.successor)&&pe(pin(cb),intake.source_cut),{baseline:cd.baseline,current:cd.successor});
 const keys=[...new Set([...Object.keys(old),...Object.keys(cur)])],changed=keys.filter(k=>Object.hasOwn(old,k)!==Object.hasOwn(cur,k)||!eq(old[k],cur[k])),sameKeys=keys.filter(k=>!changed.includes(k));
 ck("source-cut-field-inventory",eq(changed,cd.changes.map(x=>x.key))&&eq(sameKeys,cd.unchanged)&&changed.length===42&&sameKeys.length===28,{changed,unchanged_count:28});
 const apply=(from,reverse)=>{const v=JSON.parse(JSON.stringify(from));for(const x of cd.changes){const a=reverse?"after":"before",b=reverse?"before":"after";ck("source-cut:"+a+":"+x.key,Object.hasOwn(v,x.key)===x[a+"_present"]&&(!x[a+"_present"]||eq(v[x.key],x[a])),{present:x[a+"_present"]});if(x[b+"_present"])v[x.key]=x[b];else delete v[x.key];}return Object.fromEntries(Object.keys(reverse?old:cur).map(k=>[k,v[k]]));};
 ck("source-cut-full-forward",JSON.stringify(apply(old,false),null,2)+"\n"===cb,"All current serialized bytes.");
 ck("source-cut-full-reverse",JSON.stringify(apply(cur,true),null,2)+"\n"===ob,"All original serialized bytes.");
 ck("exact-two-pair-input-map",eq(cur.dependency_module_map,load("actual196Accepted2Metadata").modules)&&pe(cur.accepted_registry,load("actual196Accepted2RegistryPins"))&&pe(cur.accepted_module_metadata,load("actual196Accepted2MetadataPins")),"Exact foundation plus admitted Image input.");
 ck("original-foundation-record-unchanged",eq(cur.dependency_module_map["P196.Foundations.LychrelDigitSums"],old.dependency_module_map["P196.Foundations.LychrelDigitSums"]),"Original foundation metadata preserved.");
 ck("image-original-admission",pe(cur.accepted_image_root176,load("actual196ImageOriginalRootAdmissionPins"))&&!Object.hasOwn(cur.sources,"P196.Actual196OverflowImage"),cur.accepted_image_root176);
 ck("exact-two-target-order",eq(cur.target_orders.actual_overflow,["P196.Actual196OverflowEarlier121","P196.Actual196OverflowBlocks"])&&Object.keys(cur.sources).length===2,"Accepted Image removed from execution order.");
 const sources={"P196.Actual196OverflowEarlier121":load("actual196Earlier121Fix01Body"),"P196.Actual196OverflowBlocks":load("actual196OverflowBlocksBody")};let totalBytes=0,totalPrints=0;
 for(const[module,s]of Object.entries(sources)){const x=cur.sources[module],q=pin(s),imports=[...s.matchAll(/^import (\S+)/gm)].map(x=>x[1]),prints=[...s.matchAll(/^#print axioms (\S+)/gm)].map(x=>x[1]),options=[...s.matchAll(/^set_option (.+)$/gm)].map(x=>x[1]);ck("exact-source-interface:"+module,x.source_blob===q.blob&&x.source_sha256===q.sha256&&x.source_bytes===q.bytes&&eq(x.imports,imports)&&eq(x.printed_endpoint_literals,prints)&&eq(x.resource_options,options)&&eq(prints.map(z=>x.namespace+"."+z),x.endpoints),{source:q,imports,prints,options});totalBytes+=q.bytes;totalPrints+=prints.length;}
 ck("unchanged-original-blocks-record",eq(cur.sources["P196.Actual196OverflowBlocks"],old.sources["P196.Actual196OverflowBlocks"]),"Original unattempted Blocks source and metadata unchanged.");
 ck("earlier-current-Root61",pe(cur.current_source_repair_review,load("actual196Earlier121Fix01RootReviewPins"))&&cur.sources["P196.Actual196OverflowEarlier121"].source_reviews.some(x=>pe(x,load("actual196Earlier121Fix01RootReviewPins"))),load("actual196Earlier121Fix01RootReviewPins"));
 ck("exact-scope",cur.dependency_pairs===2&&cur.input_members===4&&cur.raw_input_bytes===15291919&&cur.source_count===2&&cur.printed_endpoint_count===6&&cur.source_bytes===22817&&totalBytes===22817&&totalPrints===6,{inputs:2,members:4,raw_input_bytes:15291919,targets:2,prints:6,source_bytes:22817});
 const edges=[...Object.entries(cur.dependency_module_map),...Object.entries(cur.sources)].flatMap(([from,x])=>x.imports.filter(y=>y.startsWith("P196.")).map(to=>({from,to})));
 ck("three-closed-project-edges",edges.length===3&&edges.every(x=>Object.hasOwn(cur.dependency_module_map,x.to))&&cur.input_project_import_edge_count===1&&cur.project_import_edge_count===2&&cur.earlier_same_group_edges===0,{edges});
 ck("original-terminal-parent",cur.parent.commit==="977e91c811366906458d513a7aedc5d424def0ac"&&cur.parent.tree==="8d39dc85ae6878657feeaa7714f52910fb696136"&&cur.proposed_branch==="research/2fda-hosted-actual196-overflow01-fix02"&&cur.depth_two_checkout_required===true,cur.parent);
 ck("strict-toolchain-and-limits-unchanged",eq(cur.strict_limits,old.strict_limits)&&cur.toolchain===old.toolchain&&cur.toolchain==="leanprover/lean4:v4.19.0",cur.strict_limits);
 const review=load("actual196Fix02RestorationIndependentReview"),audit=load("actual196Fix02RestorationIndependentAudit");
 for(const[field,key]of [["helper","RestorationHelper"],["manifest","RestorationManifest"],["intake","RestorationIntake"],["full_audit","RestorationIndependentAudit"],["pure_data_helpers","RestorationIndependentHelpers"]])ck("helper-independent-binding:"+field,pe(review[field],load("actual196Fix02"+key+"Pins")),review[field]);
 ck("helper-complete-independent299",review.status==="PASS_COMPLETE_SOURCE_DATA_API_REVIEW_HYDRATION_STRICT_EXECUTION_PENDING"&&review.checks===299&&review.all_checks_pass===true&&review.findings.length===0&&pe(review.registry,load("actual196Accepted2RegistryPins"))&&pe(review.metadata,load("actual196Accepted2MetadataPins"))&&pe(review.original_authorities.image_original_root176,load("actual196ImageOriginalRootAdmissionPins")),{checks:299,source:133,data:166});
 const b=load("actual196Fix02RuntimeBootstrapBody"),controller=load("actual196Fix02RuntimeControllerBody"),collector=load("actual196Fix02RuntimeCollectorBody");
 const anchors=[
 ["current-controller-hash",b.includes(intake.controller.sha256)],
 ["exact-registry-hash",b.includes(load("actual196Accepted2RegistryPins").sha256)],
 ["four-argument-hydrate",b.includes('result=hydrator.hydrate(controls/"actual196_foundation_image2_manifest.json",\n                                controls/"ACCEPTED_PAIR_REGISTRY.json",\n                                host/"accepted_inputs",host/"hydration-receipt.json")')],
 ["two-pair-four-member-contract",b.includes('result["dependency_pairs"]==2')&&b.includes('len(result["members"])==result["member_count"]==4')&&b.includes('result["raw_member_bytes"]==15291919')],
 ["no-helper-proof-rebuild",b.includes('result["proof_invocations"]==result["accepted_proof_rebuilds"]==0')],
 ["bounded-shared-transport",b.includes('result["transport_retry_elapsed_budget_seconds"]==300 and result["transport_maximum_retries"]==3')&&b.includes('len(result["transport_diagnostics"])<=4')],
 ["disjoint-target-input-sets",controller.includes("assert not set(plan['targets'])&set(plan['modules'])")],
 ["two-pair-four-file-receipts",controller.includes("all2_inputs_bound_to_root_registry=True,all4_readonly_inputs_verified=True")&&collector.includes('"all2_inputs_bound_to_root_registry"')&&collector.includes('"all4_readonly_inputs_verified"')],
 ["current-counts-all-components",controller.includes("GROUPS={'actual_overflow':(2,6)}")&&collector.includes('GROUPS = {"actual_overflow": (2, 6)}')&&b.includes('GROUPS={"actual_overflow":(2,6)}')],
 ["strict-source-and-replay",controller.includes("util.run_targets(plan,out,payload,compiler,checker,env,receipt,record,generated,check_inputs)")&&controller.includes("3207a1388235d7cb4f44a6e573226b261992a640b61e5eb9d2bf7cadae0940a9")&&controller.includes("assert plan[\'utility_sha256\']==US and sha(ROOT/\'utility.py\')==US")],
 ["original-isolated-output",controller.includes("hosted_actual196_overflow01_fix02_")&&!controller.includes("hosted_actual196_overflow01_fix01_")]
 ];for(const[name,pass]of anchors)ck("runtime-semantics:"+name,pass,name);
 return out;
}
