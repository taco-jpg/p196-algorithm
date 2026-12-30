"use strict";
function verifyB3410Portable(raw,H) {
 const checks=[];const need=(id,ok,detail)=>{checks.push({id,ok:!!ok,...(detail===undefined?{}:{detail})});};
 const J=k=>JSON.parse(raw[k]);const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const norm=p=>({bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob||p.blob});
 const validPin=p=>!!p&&Number.isSafeInteger(p.bytes)&&p.bytes>=0&&/^[a-f0-9]{64}$/.test(p.sha256)&&/^[a-f0-9]{40}$/.test(p.git_blob||p.blob);
 const expected={
  plan:"eb23508c8fe7476b186c954bba25dacaf346214d",
  source:"a2c2e667cbc7f03915fe482694ceb6036cebd7ac",
  audit:"89d723ed818acb749f5918f31e11b6935b0881ea",
  source_peer:"a0a3d998cd170e610ec0aaed5cc5171d033597c3",
  base124_transport_inventory:"c0cb8a41d0626e97e5161d23bbb57f2d247edcc1",
  base124_current_restoration:"1d660971e74d37a07749391f1a977a74033de90e",
  m203_routes:"4f5b9775b58d07c72a6f87feda3a8a6e78172274",
  preparation_observation:"ec2659c30d7c7bde5f7c8700df95f9ca72ba4830",
  original132_manifest:"391ca76c96bc087e24ea4255797714056156f903",
  original131_manifest:"fe76b50eedb971c697200213d9bb19f0296bd86e",
  base128_manifest:"502b42e9edcd965802de4f87431d4bd60075e7af",
  historical_metadata_inventory:"d4012228f59fc48f05ed8f33c9a361c2c0d1869b",
  cp343_index:"7a439c034a2e3146f956e30b15a0dae624384459",
  current_runtime_receipt:"99d00bfe9173fefa7017d4a256d2727a16770553",
  v4_config:"a5d6593333d3a54cd4e4b1548f4b559b234736b0",
  helper_integration:"5b235fbdc9ed136b4f4d75ea54a9c4b771d84298"
 };
 const pins={};
 for(const [k,sha]of Object.entries(expected)){pins[k]=H.pin(raw[k]);need("input."+k,pins[k].git_blob===sha,pins[k]);}
 const P=J("plan"),I=J("base124_transport_inventory"),R=J("base124_current_restoration"),MR=J("m203_routes"),O=J("preparation_observation"),T=J("transport_inventory"),M=J("metadata_closure"),D=J("HANDOFF"),Q=J("receiver_request"),C=J("v4_config"),PR=J("source_peer"),RR=J("current_runtime_receipt"),IN=J("helper_integration");
 const target=P.target.module,names=Object.keys(P.providers),ir=Object.fromEntries((Array.isArray(I.providers)?I.providers:Object.values(I.providers)).map(r=>[r.module,r])),rr=Object.fromEntries(R.providers.map(r=>[r.module,r])),tr=Object.fromEntries(T.rows.map(r=>[r.module,r]));
 need("scope.selected",target==="P196.Direct196Overflow.BThreeFourTenSaturated"&&names.length===129&&P.accepted_provider_count===129&&P.pending_provider_count===0&&P.node_count===130);
 need("scope.fiveFull",P.target.full_theorem_count===5&&P.target.definition_count===0&&P.target.theorem_endpoints.length===5&&P.target.definition_endpoints.length===0);
 need("scope.sourcePin",eq(norm(P.target.source),pins.source));
 need("scope.auditPin",eq(norm(P.target.audit),pins.audit));
 need("scope.peer",PR.source===pins.source.git_blob&&PR.audit===pins.audit.git_blob&&PR.plan===pins.plan.git_blob&&PR.checks===50&&PR.failures===0&&PR.assessments===5&&PR.native_actions===0);
 need("scope.auditExamples",(raw.audit.match(/^example :/gm)||[]).length===5);
 need("scope.auditPrints",(raw.audit.match(/^#print axioms /gm)||[]).length===5);
 need("scope.targetNotSupplier",!(target in P.providers));
 need("scope.transport129",T.provider_count===129&&T.rows.length===129&&Object.keys(tr).length===129&&names.every(n=>n in tr));
 const topo=P.topological_order,pos=new Map(topo.map((n,i)=>[n,i]));let edges=0;
 need("graph.topo130",topo.length===130&&pos.size===130&&topo.at(-1)===target);
 for(const [n,imports]of Object.entries(P.graph)){
  const selected=n===target?P.target:P.providers[n];const project=selected.imports.filter(x=>x.startsWith("P196."));
  need("graph.literal."+n,eq(imports,selected.imports));
  for(const d of imports){
   if(d.startsWith("P196.")){need("graph.edge."+n+"."+d,pos.has(d)&&pos.get(d)<pos.get(n));edges++;}
   else need("graph.runtimeRoot."+n+"."+d,P.standard_runtime_roots.includes(d));
  }
 }
 need("graph.edges200",edges===200);
 need("graph.providerEdges197",edges-P.graph[target].filter(d=>d.startsWith("P196.")).length===197);
 const reached=new Set();function walk(n){if(reached.has(n))return;reached.add(n);for(const d of P.graph[n]||[])if(d.startsWith("P196."))walk(d);}walk(target);
 need("graph.minimal",reached.size===130&&names.every(n=>reached.has(n)));
 let sources=0,objects=0;let whole124=0;const groups={actions:0,carriers:0,accepted_zips:0,m203:0};
 for(const n of names){
  const p=P.providers[n],r=tr[n];
  need("provider.accepted."+n,!!p.object&&validPin(norm(p.source))&&validPin(norm(p.object)));
  need("provider.whole."+n,eq(p,r.selected_record));
  need("provider.source."+n,eq(norm(p.source),r.raw_source));
  need("provider.object."+n,eq(norm(p.object),r.raw_object));
  need("provider.imports."+n,eq(p.imports,r.imports));
  need("provider.destination."+n,r.destination.source==="stage/sources/"+n.replaceAll(".","/")+".lean"&&r.destination.object==="stage/lib/"+n.replaceAll(".","/")+".olean");
  need("provider.receiverBoundary."+n,r.current_receiver_bytes_verified===false);
  sources+=p.source.bytes;objects+=p.object.bytes;
  if(ir[n]){
   const a=ir[n],b=rr[n];whole124++;
   need("old124.literal."+n,eq(p,a.selected_record)&&eq(r.source_transport,a.source_transport)&&eq(r.object_transport,a.object_transport)&&eq(r.original_authority,a.original_authority));
   need("old124.actualTuple."+n,eq(norm(b.source.raw),r.raw_source)&&eq(norm(b.object.raw),r.raw_object)&&eq(b.imports,p.imports));
   need("old124.observedTransport."+n,eq(r.observed_member_receipt.source,b.source.actual_transport)&&eq(r.observed_member_receipt.object,b.object.actual_transport));
   if(a.object_transport.kind==="actions_artifact_member")groups.actions++;
   else if(a.object_transport.archive==="349"||a.object_transport.archive==="1018")groups.accepted_zips++;
   else groups.carriers++;
  }else{
   groups.m203++;const a=MR.rows.find(q=>q.module===n);
   need("m203.originalTuple."+n,!!a&&eq(norm(a.source),r.raw_source)&&eq(norm(a.object),r.raw_object));
   for(const k of ["source","object"]){
    const t=r[k+"_transport"];
    need("m203.route."+n+"."+k,t.kind==="ordinary_git_file"&&t.repository==="taco-jpg/p196-algorithm"&&t.ref==="01d0d35da774b830313f7a4b0f15cb5c2c220a06"&&t.path===MR.prefix+"/"+a[k].path&&!t.path.includes("//")&&t.raw_object_download_performed_in_this_handoff===false);
   }
  }
 }
 need("transports.groups",eq(groups,{actions:84,carriers:38,accepted_zips:2,m203:5}),groups);
 need("transports.literal124",whole124===124);
 need("transports.archiveDescriptors",eq(T.archives,I.archives)&&eq(T.physical_git_inputs,I.physical_git_inputs)&&T.physical_git_inputs.length===90);
 need("transports.actualSourceBytes",sources===1546751&&T.raw_totals.provider_sources===sources);
 need("transports.actualObjectBytes",objects===102177776&&T.raw_totals.provider_objects===objects);
 need("transports.total103744751",sources+objects+P.target.source.bytes+P.target.audit.bytes===103744751);
 need("transports.original334",T.archives.original334_actions.artifact_id===17973092001&&T.archives.original334_actions.bytes===472674181&&T.archives.original334_actions.sha256==="37e63e87654d43afbbe8aca517ea96f6b974f16fd799321ea52e5460935013dc");
 need("transports.noFreshActions",Object.values(T.fresh_activity).every(x=>x===0)&&T.receiver_overlap.overlap_count===null&&T.receiver_overlap.exact_received_manifest_read===false);
 const hist=J("historical_metadata_inventory"),cp=J("cp343_index");
 need("metadata.sixRoots",M.roots.length===6&&M.root_count===6);
 const manifests=[["original132","original132_manifest"],["original131v2","original131_manifest"],["accepted128","base128_manifest"]];
 for(const [label,key]of manifests){
  const r=M.roots.find(x=>x.label===label),m=J(key);
  need("metadata.manifest."+label,eq(r.manifest,pins[key]));
  need("metadata.files."+label,eq(r.files,[...m.files,{relative_path:"controls/manifest.json",...pins[key]}]));
 }
 for(const old of hist.roots){const r=M.roots.find(x=>x.root===old.root);need("metadata.literalRoot."+old.root,!!r&&eq(r.files,old.files));}
 const cpr=M.roots.find(x=>x.label==="originalCP162_metadata");
 need("metadata.cp33Inputs",eq(cpr.files.slice(0,33),cp.input_files.map(r=>({relative_path:r.relative_path,...norm(r)})))&&cpr.files.length===35);
 need("metadata.ownedM203",eq(M.additional_owned_M203_inputs,IN.config_fields.m203_authority));
 const uniq=new Map();let paths=0,bytes=0;
 for(const root of M.roots)for(const f of root.files){
  paths++;bytes+=f.bytes;need("metadata.safePath."+paths,typeof f.relative_path==="string"&&!f.relative_path.startsWith("/")&&!f.relative_path.split("/").includes("..")&&!/\.(olean|so|a)$/.test(f.relative_path)&&validPin(norm(f)));
  const prev=uniq.get(f.git_blob);need("metadata.sameIdentity."+paths,!prev||eq(norm(prev),norm(f)));uniq.set(f.git_blob,f);
 }
 need("metadata.counts",paths===818&&M.path_count===paths&&uniq.size===559&&M.unique_body_count===uniq.size&&M.total_path_bytes===bytes&&M.unique_body_bytes===[...uniq.values()].reduce((a,x)=>a+x.bytes,0));
 need("metadata.noExecutedPreflight",M.portable_boundary.receiver_preflight_required===true&&M.portable_boundary.new_receiver_config_exists===false&&M.portable_boundary.new_receiver_manifest_exists===false&&M.native_actions===0&&M.accepted_provider_replays===0);
 need("observation.literal",eq(D.original_observation.b3410,O.b3410)&&eq(D.original_observation.record,pins.preparation_observation));
 need("observation.9789Only",O.b3410.preflight.passed===9789&&O.b3410.preflight.failed===0&&O.b3410.native_actions===0&&O.b3410.selected_manifest_sealed===false);
 need("observation.noReconstruction",D.original_observation.raw_config_reconstructed===false&&D.original_observation.raw_readiness_reconstructed===false&&O.b3410.unavailable_raw_bodies.length===3);
 need("handoff.targetLiteral",eq(D.target.module,P.target.module)&&eq(D.target.source,P.target.source)&&eq(D.target.audit,P.target.audit)&&eq(D.target.imports,P.target.imports)&&eq(D.target.theorem_endpoints,P.target.theorem_endpoints));
 need("handoff.inventoryPins",eq(D.inventory.provider_transport,H.pin(raw.transport_inventory))&&eq(D.inventory.retained_metadata,H.pin(raw.metadata_closure)));
 need("handoff.runtime",eq(D.runtime.expected_contract,C.runtime)&&eq(D.runtime.limits,C.limits)&&eq(D.runtime.allowed_axioms,C.allowed_axioms)&&eq(D.runtime.compiler,RR.compiler)&&eq(D.runtime.checker,RR.checker));
 need("handoff.compiler",D.runtime.compiler.bytes===8880&&D.runtime.compiler.sha256==="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023");
 need("handoff.checker",D.runtime.checker.bytes===154840392&&D.runtime.checker.sha256==="4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9");
 need("handoff.limits",C.limits.seconds_per_action===1200&&C.limits.address_space_bytes===8589934592&&C.limits.threads===1);
 need("handoff.fourActions",eq(D.required_actions.map(a=>a.name),["strict-build","official-same-object-replay","imported-axiom-audit","full-type-audit"]));
 need("handoff.noActivation",Object.values(D.operations).every(x=>x===0)&&D.remaining_receiver_transport.fresh_receiver_configuration===false&&D.remaining_receiver_transport.fresh_receiver_manifest===false);
 need("handoff.sourceOnly",D.status==="UNINVOKED_SINGLE_TARGET_METADATA_HANDOFF_RECEIVER_BINDING_PENDING"&&D.scope.new_required_actions===4&&D.scope.pending_providers===0);
 need("request.notSent",Q.no_execution_requested_by_this_file===true&&Q.root_owns_public_coordination===true&&Q.status==="PREPARED_FOR_ROOT_COORDINATION_NOT_SENT_BY_ENV");
 need("request.bytesAndPins",Q.required_raw_provider_bytes===sources+objects&&Q.required_total_selected_bytes===103744751&&eq(Q.source,P.target.source)&&eq(Q.audit,P.target.audit));
 return {schema:"p196.b3410.portable-handoff-metadata-checks.v1",status:checks.every(x=>x.ok)?"PASS_METADATA_ONLY":"FAILED_METADATA_CHECKS",passed:checks.filter(x=>x.ok).length,failed:checks.filter(x=>!x.ok).length,checks,groups,paths,unique_metadata_bodies:uniq.size,raw_source_bytes:sources,raw_object_bytes:objects,native_actions:0,object_reads:0,restorations:0,accepted_provider_replays:0};
}
if(typeof module!=="undefined")module.exports=verifyB3410Portable;
