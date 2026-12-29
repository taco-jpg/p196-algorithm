return function reviewC51(H,I){
 const checks=[],ck=(name,condition,detail)=>{const item={name,pass:!!condition};if(detail!==undefined)item.detail=detail;checks.push(item);if(!condition)throw Object.assign(new Error(name),{checks});};
 const sort=v=>Array.isArray(v)?v.map(sort):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,sort(v[k])])):v;
 const eq=(a,b)=>JSON.stringify(sort(a))===JSON.stringify(sort(b)),pinEq=(a,b)=>!!a&&!!b&&["git_blob","bytes","sha256"].every(k=>a[k]===b[k]);
 const parse=p=>JSON.parse(I.records[p]),pin=p=>H.pin(I.records[p]);
 const source=JSON.parse(I.SOURCE),index=JSON.parse(I.INDEX),catalog=new Map(index.records.map(r=>[r.path,r]));
 ck("SOURCE exact subject",H.pin(I.SOURCE).git_blob==="960a0560ddf348e8da9451fe829bf1be6c109c54");
 ck("INDEX binds complete SOURCE",pinEq(index.SOURCE,H.pin(I.SOURCE)));
 ck("47 unique required records",index.records.length===47&&catalog.size===47&&source.records.length===47&&Object.keys(I.records).length===47);
 ck("27 inline and20 complete external",index.records.filter(r=>r.inline).length===27&&index.records.filter(r=>!r.inline).length===20);
 const byOid=new Map();
 for(const r of index.records){
  const actual=pin(r.path),s=source.records.find(v=>v.path===r.path);
  ck("complete record identity "+r.path,pinEq(actual,r.identity)&&r.required===true);
  ck("SOURCE record join "+r.path,!!s&&pinEq(s.identity,r.identity));
  if(r.inline)ck("literal inline body "+r.path,s.complete_utf8===I.records[r.path]);
  if(byOid.has(actual.git_blob))ck("duplicate identity literal "+r.path,byOid.get(actual.git_blob).raw===I.records[r.path]);
  byOid.set(actual.git_blob,{raw:I.records[r.path],pin:actual});
 }
 const P=parse("current/plan.json"),D=parse("current/DATA.json"),C=parse("current/component-C51.json"),F=parse("fit.json"),K=parse("context-domains.json"),BP=parse("predecessor/plan.json"),BD=parse("predecessor/DATA.json"),BF=parse("predecessor/fit.json"),BA=parse("predecessor/Root-adoption.json"),O=parse("context/Main34-overlay.json"),R=parse("context/Main34-routing.json"),N=parse("context/Main34-navigation-pair.json"),S=parse("context/original-source-cut-inventory.json"),T=parse("context/historical222-evidence.json"),CP=parse("count-proof.json"),M=parse("manifest.json"),recipe=parse("recipe.json");
 const actual=JSON.parse(I.Main34RootAdoption),peer=JSON.parse(I.Main34Peer);
 ck("accepted C50 predecessor selected bodies",pinEq(BA.selected.plan,pin("predecessor/plan.json"))&&pinEq(BA.selected.DATA,pin("predecessor/DATA.json"))&&BA.status==="ACCEPTED_INERT_CURRENT_READER_SELECTION");
 ck("exact independent reader review remains accepted",BA.accepted_reader.git_blob==="d402cbe6a0b72b98f9470dc31fd577bbddb18c58");
 ck("actual Root adoption authenticates immutable peer",pinEq(actual.independent_actual_review,H.pin(I.Main34Peer))&&actual.independent_actual_review.git_blob==="d75389a4b8e56d95d21355c609cdd8e6a85bb469");
 ck("Main34 exact adopted subject",actual.commit==="b3abd19b1bfc7feceda2fcdf5bc63a598e6e3325"&&actual.tree==="bbc008045d79104b3462f70537687f0f1758399d"&&eq({commit:actual.commit,tree:actual.tree},P.candidate));
 ck("exact orderedparents and base",eq(actual.ordered_parents,["4b98d64a776f183dc4d5737efcc03f1ccb3879ac","7f5b07e918a796f320152df49987aa22bf8cdeca"])&&eq(peer.actual.ordered_parents,actual.ordered_parents)&&BP.candidate.commit===actual.ordered_parents[0]&&BP.candidate.tree===O.before_tree&&O.after_tree===actual.tree);
 ck("accepted physical SOURCE equality",pinEq(actual.SOURCE,pin("context/Main34-SOURCE.json"))&&pinEq(peer.SOURCE,actual.SOURCE)&&pinEq(actual.Root_independent_SOURCE,pin("context/Main34-Root-SOURCE.json")));
 ck("actual peer closes physical scope",peer.verification?.failed===0||peer.decision==="PASS_EXACT_ACTUAL_PHYSICAL_COMPOSITION_ONLY");
 ck("external adoption does not rewrite author-time nulls",source.pending.Main34_independent_actual_review===null&&source.pending.Main34_Root_actual_adoption===null);
 ck("all C50 parts literal",P.parts.length===48&&BP.parts.length===47&&eq(P.parts.slice(0,47),BP.parts));
 for(let i=0;i<47;i++)ck("part "+i+" literal",eq(P.parts[i],BP.parts[i]));
 const oldAliases=BD.request_template.inputs,aliases=D.request_template.inputs;
 ck("alias cardinalities",Object.keys(oldAliases).length===174&&Object.keys(aliases).length===177);
 for(const [k,v]of Object.entries(oldAliases))ck("unchanged old alias "+k,Object.hasOwn(aliases,k)&&eq(aliases[k],v));
 const added=Object.keys(aliases).filter(k=>!Object.hasOwn(oldAliases,k)).sort(),expectedAdded=["current/plan.json","current/component-C51.json","context/Main34-overlay.json"].map(p=>pin(p).git_blob).sort();
 ck("exact three new aliases",eq(added,expectedAdded));
 for(const [k,v]of Object.entries(aliases))ck("typed bounded alias "+k,v.file==="objects/"+k+".json"&&v.identity.git_blob===k&&Number.isSafeInteger(v.identity.bytes)&&v.identity.bytes>=0&&v.identity.bytes<=33554432&&/^[0-9a-f]{64}$/.test(v.identity.sha256));
 for(const p of ["current/plan.json","current/component-C51.json","context/Main34-overlay.json"])ck("new alias complete identity "+p,pinEq(aliases[pin(p).git_blob].identity,pin(p)));
 ck("plan and DATA operative joins",pinEq(P.parts[47],pin("current/component-C51.json"))&&pinEq(D.source_plan,pin("current/plan.json"))&&pinEq(D.request_template.plan,pin("current/plan.json"))&&eq(D.candidate,P.candidate)&&eq(D.request_template.candidate,P.candidate));
 const omit=(x,names)=>Object.fromEntries(Object.entries(x).filter(([k])=>!names.includes(k)));
 ck("all other complete plan fields literal",eq(omit(P,["status","candidate","counts","parts","current_main34_append"]),omit(BP,["status","candidate","counts","parts","current_main34_append"])));
 ck("all other DATA fields literal",eq(omit(D,["status","candidate","source_plan","request_template","main34_accounting_append"]),omit(BD,["status","candidate","source_plan","request_template","main34_accounting_append"])));
 ck("all other request fields literal",eq(omit(D.request_template,["candidate","plan","inputs"]),omit(BD.request_template,["candidate","plan","inputs"])));
 ck("same account-and-render action",D.request_template.action===BD.request_template.action&&D.request_template.action==="account-and-render");
 ck("worker and reader exact literal selection",eq(P.current_reader_selection,BP.current_reader_selection)&&eq(D.current_reader_selection,BD.current_reader_selection)&&eq(P.required_runtime_source_contexts,BP.required_runtime_source_contexts)&&eq(D.worker_source_manifest,BD.worker_source_manifest));
 ck("no obsolete selected sidecar",!!aliases.e290d5a4164354b4e41028257de73a4461a8e1a9&&!Object.hasOwn(aliases,"99d4b5efa3804ca0cc3a1daba09399657b24be69"));
 const runtime={worker_core:"context/worker.py",bootstrap:"context/bootstrap.py",checkpoint_helper:"context/checkpoint-accounting.py",prerequisites:"context/sidecar-prerequisites.json"};
 for(const [name,p]of Object.entries(runtime))ck("runtime body exact "+name,pinEq(P.current_reader_selection.selected[name],pin(p)));
 const selected=P.current_reader_selection.selected;
 ck("current worker manifest exact",pinEq(D.worker_source_manifest,selected.worker_manifest)&&pinEq(C.required_worker.manifest,selected.worker_manifest));
 const sourceCut=new Map(S.files.map(x=>[x.path,x])),entries=C.components[0].entries,route=new Map(R.rows.filter(x=>!x.reuse).map(x=>[x.canonical_path,x])),origins=new Set(),newPaths=new Set();let additions=0,modifications=0,immutable=0,live=0,netBytes=0,implicit=0;
 ck("source-cut complete typed scope",S.source_commit==="0103aef8bfa7f5d153a4650076caad8e4dd0421c"&&S.files.length===18886&&sourceCut.size===18886);
 ck("component source and slot",C.slot===51&&C.components.length===1&&pinEq(C.components[0].source,pin("context/Main34-overlay.json")));
 ck("611 whole operations",entries.length===611&&O.operations.length===611);
 const history=new Map(parse("context/Main34-original-history.json").commits.map(x=>[x.commit,x.tree])),originCounts=new Map();
 for(let i=0;i<entries.length;i++){
  const e=entries[i],o=O.operations[i],suffix=String(i).padStart(3,"0");
  ck("row "+suffix+" exact physical projection",e.path===o.path&&eq(e.before,o.before)&&eq(e.after,o.after)&&e.source_pointer==="/operations/"+i);
  ck("row "+suffix+" safe distinct research path",e.path.startsWith("research/")&&!e.path.includes("/../")&&!newPaths.has(e.path)&&!sourceCut.has(e.path));newPaths.add(e.path);
  ck("row "+suffix+" exact file mode",e.after.mode==="100644"&&(!e.before||e.before.mode===e.after.mode)&&["ADD","MODIFY"].includes(o.kind));
  if(o.kind==="ADD"){additions++;ck("row "+suffix+" absent preimage",e.before===null);}else{modifications++;ck("row "+suffix+" current navigation only",e.path===N.path&&pinEq(e.before,N.before.identity)&&pinEq(e.after,N.after.identity));}
  netBytes+=e.after.bytes-(e.before?.bytes||0);
  if(o.origin){
   immutable++;const key=JSON.stringify([e.origin?.commit,e.origin?.path]),r=route.get(e.path);
   ck("row "+suffix+" exact original endpoint",!!e.origin&&e.origin.commit===o.origin.commit&&e.origin.tree===o.origin.tree&&e.origin.path===o.origin.path&&pinEq(e.origin.identity,o.origin.identity)&&e.origin.identity.mode===o.origin.mode&&history.get(e.origin.commit)===e.origin.tree);
   ck("row "+suffix+" immutable literal body",e.policy==="historical"&&e.immutable===true&&pinEq(e.origin.identity,e.after)&&eq(e.source_to_current,[])&&!origins.has(key));origins.add(key);
   ck("row "+suffix+" exact selected routing",!!r&&eq(r.selected_origin,{commit:e.origin.commit,tree:e.origin.tree,path:e.origin.path})&&pinEq(r.identity,e.after));
   originCounts.set(e.origin.commit,(originCounts.get(e.origin.commit)||0)+1);
  }else{
   live++;ck("row "+suffix+" live metadata",e.policy==="live"&&e.immutable===false&&Array.isArray(e.source_to_current));
   if(o.kind==="ADD")ck("row "+suffix+" only two authored leaves",e.origin===null&&e.source_to_current.length===0&&[R.subject_root+"/README.md",R.subject_root+"/ORIGIN_MAP.json"].includes(e.path));
   else ck("row "+suffix+" explicit navigation origin and span",e.origin.commit===BP.candidate.commit&&e.origin.tree===BP.candidate.tree&&pinEq(e.origin.identity,N.before.identity)&&eq(e.source_to_current,N.forward_spans.map(h=>({offset:h.start_byte,old:h.delete_utf8,new:h.insert_utf8}))));
  }
  if(e.origin&&e.origin.identity.git_blob!==e.after.git_blob&&e.source_to_current==null)implicit++;
 }
 ck("exact append categories",additions===610&&modifications===1&&immutable===608&&live===3&&origins.size===608&&originCounts.size===12&&netBytes===50786868&&implicit===0);
 ck("three existing reuses not operations",R.rows.filter(x=>x.reuse).length===3&&R.rows.filter(x=>x.reuse).every(x=>!newPaths.has(x.canonical_path)));
 const priorNav=parse("predecessor/component-C50.json").components.flatMap(x=>x.entries).find(x=>x.path===N.path);
 ck("navigation is previously introduced addition",!!priorNav&&pinEq(priorNav.after,N.before.identity)&&!sourceCut.has(N.path));
 const expectedCounts={...BP.counts,change_records:BP.counts.change_records+611,distinct_changed_paths:BP.counts.distinct_changed_paths+610,additions:BP.counts.additions+610,replacement_operations:BP.counts.replacement_operations+1,candidate_files:BP.counts.candidate_files+610,physical_leaf_operations:BP.counts.physical_leaf_operations+611};
 ck("all count keys and values",eq(P.counts,expectedCounts)&&eq(CP.after,expectedCounts)&&eq(CP.selected_previous_counts,BP.counts)&&CP.joins.length===611);
 ck("derived count invariants",P.counts.change_records===22676&&P.counts.physical_leaf_operations===22679&&P.counts.distinct_changed_paths===22614&&P.counts.additions===22281&&P.counts.replacement_operations===395&&P.counts.net_modified_paths===330&&P.counts.candidate_files===41164&&P.counts.candidate_files===18886-P.counts.retired_source_cut_paths+P.counts.additions);
 for(let i=0;i<entries.length;i++)ck("complete source-cut count premise "+i,CP.joins[i].path===entries[i].path&&CP.joins[i].source_cut_presence===false&&CP.joins[i].existing_current_addition_replaced===(entries[i].before!==null));
 ck("history contexts exact12",K.Main34_original_contexts.length===12&&K.Main34_original_contexts.every(x=>history.get(x.commit)===x.tree&&originCounts.get(x.commit)===x.new_literal_rows));
 const oldTuples=T.selected_original_tuples,sidecar=parse("context/sidecar-prerequisites.json");
 ck("222 inherited full tuples literal",eq(K.inherited_selected_implicit_tuples,oldTuples)&&oldTuples.length===222&&new Set(oldTuples.map(x=>JSON.stringify([x.commit,x.path,x.identity.git_blob]))).size===222);
 const fixed=[...new Set([...oldTuples.map(x=>x.commit),...sidecar.contexts.map(x=>x.commit),"517b895d18591aaa1fb7730d1e016de89cc23153","0103aef8bfa7f5d153a4650076caad8e4dd0421c"])].sort(),all=[...new Set([...fixed,P.candidate.commit])].sort();
 ck("actual selected-fetch upper bound",eq(fixed,K.current_bootstrap_fixed_commits)&&fixed.length===24&&all.length===25&&eq(K.bootstrap_candidate,P.candidate)&&K.bootstrap_context_limit===40&&K.selected_tuple_limit===512&&eq(K.new_implicit_fallback_tuples,[]));
 const bootstrap=I.records["context/bootstrap.py"],helper=I.records["context/checkpoint-accounting.py"],hist=I.records["context/checkpoint-history.py"],worker=I.records["context/worker.py"];
 ck("complete live bootstrap predicate retained",bootstrap.includes('if origin and origin["identity"]["git_blob"]!=entry["after"]["git_blob"]')&&bootstrap.includes('and entry.get("source_to_current") is None:')&&bootstrap.includes('need(len(needed)<=512,"Finite selected original tuple count")')&&bootstrap.includes('need(len(fetched)<40,"Finite original context count")')&&bootstrap.includes('need(pin(body)=={k:origin["identity"][k] for k in ("bytes","sha256","git_blob")}'));
 ck("strict sidecar source domain literal",sidecar.context_count===8&&sidecar.original_document_count===99&&sidecar.original_manifest_count===55&&sidecar.strict_consumer.git_blob==="c912ff1761cd05732c4d8972d517333cebd867f0");
 ck("checkpoint gate genuinely separate",helper.includes('1 <= len(selected) <= 256')&&helper.includes('selected == sorted(set(selected))')&&helper.includes('History setup must see the actual newly installed union map')&&helper.includes('HISTORY_TOTAL_SECONDS = 600')&&hist.includes('for origin in frozen_post_baseline_origins(root, migration).values():')&&hist.includes('source = generic_source_context(value, strict_packet_schemas)'));
 ck("no checkpoint or map fit inferred",K.checkpoint_history.canonical_complete_list===null&&K.checkpoint_history.canonical_complete_count===null&&F.checkpoint_history_complete_domain===null&&F.complete_map_bytes===null);
 const total=Object.values(aliases).reduce((s,v)=>s+v.identity.bytes,0),max=Math.max(...Object.values(aliases).map(v=>v.identity.bytes));
 ck("exact serialized declared input fit",total===164492866&&total===F.total_declared_bytes&&max===31124752&&max===F.maximum_declared_input_bytes&&total-BF.total_declared_bytes===2711579);
 ck("fixed capacity envelope",eq(F.limits,{per_input_bytes:33554432,aggregate_input_bytes:335544320,aliases:256,components:64,tracked:65536,logical_operations:32768,map_bytes:167772160})&&F.parts===48&&F.components===49&&F.aliases===177&&total<=F.limits.aggregate_input_bytes&&max<=F.limits.per_input_bytes&&P.counts.change_records<=32768&&P.counts.candidate_files<=65536);
 ck("same worker code resource constants",worker.includes("MAX_CHANGES = 32768")&&worker.includes("MAX_COMPONENTS = 64")&&worker.includes("MAX_MAP = 160 * 1024 ** 2"));
 const bin=H.utf8,bytesEqual=(a,b)=>a.length===b.length&&a.every((x,i)=>x===b[i]);
 function transform(raw,spans,label,format){
  let a=bin(raw);for(let i=0;i<spans.length;i++){let h=spans[i],at=h[format.at],from=bin(h[format.from]),to=bin(h[format.to]);
   ck(label+"/span"+i,Number.isSafeInteger(at)&&at>=0&&at+from.length<=a.length&&bytesEqual(a.slice(at,at+from.length),from));
   const b=new Uint8Array(a.length-from.length+to.length);b.set(a.slice(0,at));b.set(to,at);b.set(a.slice(at+from.length),at+to.length);a=b;
  }return a;
 }
 const pairsA=parse("correspondence/unbound-append.json"),pairsB=parse("correspondence/immutable-candidate-binding.json"),pairs=[...pairsA.pairs,...pairsB.pairs];let forward=0,inverse=0;
 ck("six chronological complete pairs",pairsA.pairs.length===2&&pairsB.pairs.length===4);
 for(const p of pairs){
  ck(p.role+"/whole before",pinEq(H.pin(p.before.complete_utf8),p.before.identity));ck(p.role+"/whole after",pinEq(H.pin(p.after.complete_utf8),p.after.identity));
  for(const [way,from,to]of [["forward",p.before,p.after],["inverse",p.after,p.before]])ck(p.role+"/"+way+" whole exact",bytesEqual(transform(from.complete_utf8,p[way],p.role+"/"+way,{at:"offset_utf8",from:"before",to:"after"}),bin(to.complete_utf8)));
  forward+=p.forward.length;inverse+=p.inverse.length;
 }
 ck("27 forward and inverse spans",forward===27&&inverse===27&&pairsA.forward_spans===12&&pairsB.forward_spans===15);
 ck("complete plan stage chain",pairsA.pairs[0].before.complete_utf8===I.records["predecessor/plan.json"]&&pairsA.pairs[0].after.complete_utf8===I.records["history/unbound-plan.json"]&&pairsB.pairs[2].before.complete_utf8===I.records["history/unbound-plan.json"]&&pairsB.pairs[2].after.complete_utf8===I.records["current/plan.json"]);
 ck("complete DATA stage chain",pairsA.pairs[1].before.complete_utf8===I.records["predecessor/DATA.json"]&&pairsA.pairs[1].after.complete_utf8===I.records["history/unbound-DATA.json"]&&pairsB.pairs[3].before.complete_utf8===I.records["history/unbound-DATA.json"]&&pairsB.pairs[3].after.complete_utf8===I.records["current/DATA.json"]);
 ck("component and context stages",pairsB.pairs[0].before.complete_utf8===I.records["history/unbound-component.json"]&&pairsB.pairs[0].after.complete_utf8===I.records["current/component-C51.json"]&&pairsB.pairs[1].before.complete_utf8===I.records["history/unbound-contexts.json"]&&pairsB.pairs[1].after.complete_utf8===I.records["context-domains.json"]);
 for(const [way,from,to,spans]of [["forward",N.before,N.after,N.forward_spans],["inverse",N.after,N.before,N.inverse_spans]])ck("complete navigation "+way,pinEq(H.pin(from.complete_utf8),from.identity)&&bytesEqual(transform(from.complete_utf8,spans,"navigation/"+way,{at:"start_byte",from:"delete_utf8",to:"insert_utf8"}),bin(to.complete_utf8)));
 for(const [name,obj]of Object.entries({component:C.source_context,plan:P.current_main34_append,DATA:D.main34_accounting_append,fit:F}))ck("original physical acceptance null "+name,obj.physical_ACTUAL===null&&obj.physical_independent_ACTUAL===null&&obj.physical_Root_adoption===null);
 for(const key of ["native31","docs32","final_candidate","final_INPUT","authority","actual_map","complete_final_fit","actual_runtime"])ck("current append stays inert "+key,P.current_main34_append[key]===null&&D.main34_accounting_append[key]===null);
 ck("request authorization stays null",D.request_template.execution_authority===null&&D.request_template.source_review===null&&D.request_template.input_review===null);
 ck("recipe explicit later binding",recipe.next_actual_binding.selected_immutable_candidate.commit===actual.commit&&recipe.next_actual_binding.required_before_runtime.length===3&&recipe.next_actual_binding.native31===null&&recipe.next_actual_binding.docs32===null&&recipe.next_actual_binding.actual_runtime===null);
 ck("recipe current manifest pin",pinEq(recipe.manifest,pin("manifest.json")));
 let joined=0;
 function visit(v,path){if(!v||typeof v!=="object")return;if(typeof v.git_blob==="string"&&Number.isInteger(v.bytes)&&typeof v.sha256==="string"&&byOid.has(v.git_blob)){ck("selected pin join "+path,pinEq(v,byOid.get(v.git_blob).pin));joined++;}for(const [k,w]of Object.entries(v))visit(w,path+"/"+k);}
 for(const [name,obj]of [["SOURCE",source],["manifest",M],["recipe",recipe],["current-append",P.current_main34_append]])visit(obj,name);
 return{schema:"p196.C51.independent-source-check.v1",decision:"PASS_INERT_SOURCE_ONLY",checks,summary:{passed:checks.length,failed:0,whole_records:47,inline:27,required_external:20,rows:611,historical_literal:608,live_metadata:3,reuses_not_operations:3,old_parts_literal:47,old_aliases_literal:174,parts:48,components:49,aliases:177,forward_pairs:6,forward_spans:forward,inverse_spans:inverse,explicit_navigation_pairs:1,joined_metadata_pins:joined,counts:P.counts,total_declared_bytes:total,maximum_input_bytes:max,bootstrap_fixed_contexts:fixed.length,bootstrap_context_upper_bound:all.length,bootstrap_limit:40,implicit_tuples:222,new_implicit_tuples:0,checkpoint_history_limit:256,complete_checkpoint_history_count:null,complete_map_fit:null,actual_runtime:null},next_binding:{candidate:P.candidate,physical_actual:actual.Root_actual_evidence,physical_independent_ACTUAL:actual.independent_actual_review,physical_Root_adoption:H.pin(I.Main34RootAdoption),recipe:pin("recipe.json"),mutations_performed:0}};
};
