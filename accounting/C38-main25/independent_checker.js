return function(H,U,I){
 const checks=[],add=(name,ok,detail)=>{checks.push({name,pass:!!ok,...(detail===undefined?{}:{detail})});};
 const eq=(a,b)=>U.eq(a,b),pin=H.pin,tuple=x=>x===null?null:Object.fromEntries(["mode","bytes","sha256","git_blob"].map(k=>[k,x[k]]));
 const S=JSON.parse(I.source.raw),X=JSON.parse(I.index.raw),P0=JSON.parse(I.predecessor.raw),pairs=JSON.parse(I.pairs.raw),W=JSON.parse(I.worker.raw);
 const recs=new Map(),prior=new Map();
 for(const [name,obj]of Object.entries(I)){if(obj&&typeof obj.raw==="string"&&obj.identity)add("whole input "+name,eq(pin(obj.raw),obj.identity));}
 for(const r of S.records){add("inline whole "+r.role,eq(pin(r.complete_utf8),r.identity));add("inline unique role "+r.role,!recs.has(r.role));recs.set(r.role,r);}
 for(const r of P0.records){add("predecessor inline whole "+r.role,eq(pin(r.complete_utf8),r.identity));prior.set(r.role,r);}
 const r=k=>recs.get(k),j=k=>JSON.parse(r(k).complete_utf8),p=k=>JSON.parse(prior.get(k).complete_utf8);
 add("30 current inline records",recs.size===30);add("four required external records",S.required_external_records.length===4&&eq(X.required_external_records,S.required_external_records));
 add("index source exact",eq(X.SOURCE,I.source.identity));
 add("index 30 inline selectors",X.inline_records.length===30);
 for(const x of X.inline_records)add("index inline join "+x.role,!!r(x.role)&&eq(x.identity,r(x.role).identity)&&x.complete_inline===true);
 const ext={"c37:bound-SOURCE":I.predecessor,"c38:current:correspondence":I.pairs,"c38:current:author-evidence":I.author,"c38:accepted-final-worker":I.worker};
 for(const x of S.required_external_records)add("required external join "+x.role,!!ext[x.role]&&eq(ext[x.role].identity,x.identity)&&x.required===true);
 const C=j("c38:component"),P=j("c38:current:plan"),D=j("c38:current:DATA"),F=j("c38:current:fit"),O=j("main25:overlay"),OP=j("c38:origin-count-proof"),A=j("main25:Root-adoption"),R=j("c38:current:recipe");
 const BP=p("c37:bound:plan"),BD=p("c37:bound:DATA"),BF=p("c37:bound:fit"),BC=p("c37:component-hosted");
 const ps={plan:r("c38:current:plan").identity,DATA:r("c38:current:DATA").identity,component38:r("c38:component").identity,fit:r("c38:current:fit").identity,recipe:r("c38:current:recipe").identity};
 for(const [k,v]of Object.entries(ps))add("outer current join "+k,eq(S.current[k],v)&&eq(X.current[k],v));
 add("source physical adoption",A.status==="ADOPTED_PHYSICAL_SUBJECT_MIGRATION_FINAL_GATES_PENDING"&&eq(A.actual,S.physical.candidate)&&eq(A.actual,C.actual_physical_candidate));
 add("exact actual candidate",A.actual.commit==="4484a6335a61317435be771e4fcc3ce866cb22dc"&&A.actual.tree==="f3f1db631da397c1462cc22e37b61eaea5733d15"&&eq(A.actual.ordered_parents,["f2c84c7e86cbd0728b90bcd6779c2b72dbe4bb07","daf7e978acd3142234f6650160f1d428c6cbeaf5"]));
 add("exact chronological base",eq(BP.candidate,C.canonical_predecessor)&&eq(BP.candidate,O.canonical_base)&&BP.candidate.commit===A.actual.ordered_parents[0]);
 add("accepted source boundary reused",j("main25:peer-source").status==="PASS"&&eq(j("main25:peer-source").source,A.source)&&eq(A.Root_SOURCE,r("main25:peer-source").identity)&&j("main25:peer-source").expected_tree===A.actual.tree);
 add("accepted actual boundary reused",j("main25:peer-actual").status==="PASS_ACTUAL_PHYSICAL_PRESERVATION"&&eq(A.independent_ACTUAL,r("main25:peer-actual").identity)&&j("main25:peer-actual").actual.commit===A.actual.commit);
 const peer=j("c38:accepted-C37-review");
 add("accepted C37 exact SOURCE",peer.status==="PASS_FIXED_C37_SOURCE_AND_ACTUAL_BINDING"&&eq(peer.source,I.predecessor.identity)&&eq(peer.current.plan,prior.get("c37:bound:plan").identity)&&eq(peer.current.DATA,prior.get("c37:bound:DATA").identity));
 add("accepted C37 complete evidence",eq(peer.complete_evidence,I.predecessor_evidence.identity));
 add("final SOURCE peer exact accepted identity",eq(r("c38:final-source-peer").identity,I.final_review.identity)&&r("c38:final-source-peer").complete_utf8===I.final_review.raw);
 add("final SOURCE dependency complete joins",eq(S.final_source_dependency.independent_review,I.final_review.identity)&&eq(S.final_source_dependency.bootstrap,r("c38:final-bootstrap").identity)&&eq(S.final_source_dependency.context_profile,r("c38:final-context-profile").identity));
 add("late peer does not rewrite sealed earlier nulls",P.current_main25_append.context_fit.independent_final_SOURCE_review===null&&D.main25_accounting_append.independent_final_SOURCE_review===null&&F.origin_and_context_fit.independent_final_SOURCE_review===null&&R.required_final_source.independent_review===null);
 function bytesEq(a,b){return a.length===b.length&&a.every((v,i)=>v===b[i]);}
 function apply(start,spans,label,fields){
  let b=Array.from(H.utf8(start));
  for(let n=0;n<spans.length;n++){
   const h=spans[n],offset=h[fields.offset],old=Array.from(H.utf8(h[fields.old])),next=Array.from(H.utf8(h[fields.next]));
   add(label+" "+n+" byte bounds",Number.isInteger(offset)&&offset>=0&&offset+old.length<=b.length);
   add(label+" "+n+" literal preimage",bytesEq(b.slice(offset,offset+old.length),old));
   b=b.slice(0,offset).concat(next,b.slice(offset+old.length));
  }return b;
 }
 const allowed=[
 ["/status","/candidate","/counts","/parts","/current_main25_append"],
 ["/status","/candidate","/source_plan","/request_template/candidate","/request_template/plan","/request_template/inputs","/main25_accounting_append"]
 ];
 const endpoints=[[prior.get("c37:bound:plan"),r("c38:current:plan")],[prior.get("c37:bound:DATA"),r("c38:current:DATA")]];
 add("two whole correspondence pairs",pairs.pairs.length===2);
 let nf=0,ni=0;
 for(let i=0;i<pairs.pairs.length;i++){const q=pairs.pairs[i];nf+=q.forward.length;ni+=q.inverse.length;
  add("pair"+i+" predecessor/current complete bytes",q.before.complete_utf8===endpoints[i][0].complete_utf8&&q.after.complete_utf8===endpoints[i][1].complete_utf8);
  add("pair"+i+" both whole identities",eq(pin(q.before.complete_utf8),q.before.identity)&&eq(pin(q.after.complete_utf8),q.after.identity));
  add("pair"+i+" exact mutation pointer whitelist",eq(q.forward.map(x=>x.path),allowed[i])&&eq(q.inverse.map(x=>x.path),[...allowed[i]].reverse()));
  for(const [name,start,finish,hs]of [["forward",q.before.complete_utf8,q.after.complete_utf8,q.forward],["inverse",q.after.complete_utf8,q.before.complete_utf8,q.inverse]]){const b=apply(start,hs,"pair"+i+" "+name,{offset:"offset_utf8",old:"before",next:"after"});add("pair"+i+" "+name+" complete reconstruction",bytesEq(b,Array.from(H.utf8(finish))));add("pair"+i+" "+name+" whole hash",eq(H.identity(Uint8Array.from(b)),pin(finish)));}
 }add("12 forward and 12 inverse spans",nf===12&&ni===12);
 for(const k of Object.keys(BP))if(!["status","candidate","counts","parts"].includes(k))add("prior plan field unchanged "+k,eq(P[k],BP[k]));
 add("plan has only one new current field",eq(Object.keys(P).filter(k=>!Object.hasOwn(BP,k)),["current_main25_append"]));
 for(const k of Object.keys(BD))if(!["status","candidate","source_plan","request_template"].includes(k))add("prior DATA field unchanged "+k,eq(D[k],BD[k]));
 add("DATA has only one new current field",eq(Object.keys(D).filter(k=>!Object.hasOwn(BD,k)),["main25_accounting_append"]));
 for(const k of Object.keys(BD.request_template))if(!["candidate","plan","inputs"].includes(k))add("prior request field unchanged "+k,eq(D.request_template[k],BD.request_template[k]));
 add("34 part descriptors preserved in order",BP.parts.length===34&&P.parts.length===35&&eq(P.parts.slice(0,34),BP.parts)&&eq(P.parts[34],ps.component38));
 const oldPlan=prior.get("c37:bound:plan").identity,aliases=Object.entries(D.request_template.inputs),oldAliases=Object.entries(BD.request_template.inputs);
 add("exact 136 to138 alias change",oldAliases.length===136&&aliases.length===138);
 add("old plan alias removed",Object.hasOwn(BD.request_template.inputs,oldPlan.git_blob)&&!Object.hasOwn(D.request_template.inputs,oldPlan.git_blob));
 for(const [key,v]of oldAliases)if(key!==oldPlan.git_blob)add("literal inherited alias "+key,eq(D.request_template.inputs[key],v));
 const newKeys=aliases.map(x=>x[0]).filter(k=>!Object.hasOwn(BD.request_template.inputs,k)).sort();
 add("exact three new aliases",eq(newKeys,[ps.plan.git_blob,ps.component38.git_blob,r("main25:overlay").identity.git_blob].sort()));
 for(const pi of [ps.plan,ps.component38,r("main25:overlay").identity])add("new complete alias "+pi.git_blob,eq(D.request_template.inputs[pi.git_blob],{file:"objects/"+pi.git_blob+".json",identity:pi}));
 let bytes=0,max=0;const files=new Set();
 for(const [key,d]of aliases){add("alias identity "+key,key===d.identity.git_blob&&/^[0-9a-f]{40}$/.test(key)&&/^[0-9a-f]{64}$/.test(d.identity.sha256)&&Number.isSafeInteger(d.identity.bytes)&&d.identity.bytes>=0);add("alias unique safe filepath "+key,typeof d.file==="string"&&!d.file.startsWith("/")&&!d.file.split("/").includes("..")&&!files.has(d.file));files.add(d.file);bytes+=d.identity.bytes;max=Math.max(max,d.identity.bytes);}
 add("complete alias measurements exact",eq(F.complete_alias_measurement,aliases.map(([alias,d])=>({alias,file:d.file,identity:d.identity}))));
 add("exact aggregate/max",bytes===143755042&&max===31124752);
 add("descriptor algebra from exact predecessor",bytes===BF.current.declared_input_bytes-oldPlan.bytes+ps.plan.bytes+ps.component38.bytes+r("main25:overlay").identity.bytes&&F.algebra.before===BF.current.declared_input_bytes&&F.algebra.after===bytes);
 add("bounded descriptors only",bytes<=335544320&&max<=33554432&&F.current.declared_input_bytes===bytes&&F.current.maximum_declared_input_bytes===max);
 add("DATA current plan three joins",eq(D.source_plan,ps.plan)&&eq(D.request_template.plan,ps.plan)&&eq(D.main25_accounting_append.current_plan,ps.plan));
 add("DATA and plan exact current candidate",eq(P.candidate,{commit:A.actual.commit,tree:A.actual.tree})&&eq(D.candidate,P.candidate)&&eq(D.request_template.candidate,P.candidate));
 const components=C.components,entries=components[0].entries,operations=O.operations;
 add("exact one new named component",C.slot===38&&components.length===1&&components[0].name==="C38-main25-fourteen-descent-and-growing-continuations"&&eq(components[0].source,r("main25:overlay").identity));
 add("exact302 unique paths",entries.length===302&&operations.length===302&&new Set(entries.map(e=>e.path)).size===302);
 const originalCommits=new Set(),allCommits=new Set();let originals=0,nulls=0,modified=0,adds=0,implicit=0,originalBytes=0,afterBytes=0,beforeBytes=0;
 for(let i=0;i<entries.length;i++){
  const e=entries[i],o=operations[i];add("row"+i+" complete physical tuple",e.path===o.path&&eq(e.before,o.before)&&eq(e.after,o.after));
  add("row"+i+" exact source pointer",e.source_pointer==="/operations/"+i);
  add("row"+i+" research scope and safe path",e.path.startsWith("research/")&&!e.path.endsWith(".lean")&&!e.path.split("/").some(x=>[".","..",""].includes(x)));
  add("row"+i+" explicit source correspondence",Array.isArray(e.source_to_current));
  add("row"+i+" regular mode",["100644","100755"].includes(e.after.mode)&&e.after.type==="blob");
  afterBytes+=e.after.bytes;if(e.before){modified++;beforeBytes+=e.before.bytes;}else adds++;
  if(e.origin){allCommits.add(e.origin.commit);add("row"+i+" origin selectors complete",/^[0-9a-f]{40}$/.test(e.origin.commit)&&/^[0-9a-f]{40}$/.test(e.origin.tree)&&typeof e.origin.path==="string");
   if(e.origin.identity.git_blob!==e.after.git_blob&&e.source_to_current==null)implicit++;
  }else nulls++;
  if(o.scope==="unchanged original literal"){originals++;originalBytes+=e.after.bytes;originalCommits.add(e.origin?.commit);
   add("row"+i+" historical immutable original",e.policy==="historical"&&e.immutable===true&&e.before===null&&e.source_to_current.length===0);
   add("row"+i+" original identity exact",eq(tuple(e.origin.identity),tuple(e.after))&&e.origin.commit===o.origin.commit&&e.origin.tree===o.origin.tree&&e.origin.path===o.origin.path&&e.origin.identity.mode===o.origin.mode&&e.origin.identity.bytes===o.origin.bytes&&e.origin.identity.git_blob===o.origin.git_blob);
  }else if(e.before){add("row"+i+" one live canonical preimage",e.policy==="live"&&e.immutable===false&&eq(tuple(e.origin.identity),tuple(e.before))&&e.origin.commit===BP.candidate.commit&&e.origin.tree===BP.candidate.tree&&e.origin.path===e.path);
  }else{add("row"+i+" authored origin-null exact",e.origin===null&&e.policy==="live"&&e.immutable===false&&e.source_to_current.length===0&&o.origin.author==="/root/union_lean_inputs"&&o.origin.immutable_source_body.git_blob===e.after.git_blob);}
 }
 add("exact operation/origin partition",adds===301&&modified===1&&originals===299&&nulls===2&&originalBytes===44688535);
 add("exact operation byte arithmetic",afterBytes===45483523&&beforeBytes===6335&&afterBytes-beforeBytes===45477188);
 const originalList=[...originalCommits].sort(),allList=[...allCommits].sort();
 add("exact three immutable original contexts",eq(originalList,["80546f58621deec98fab3d8785c03007bbf7f4cb","9db00c7f04652e09b69e7f4b4bb01b468cae002f","daf7e978acd3142234f6650160f1d428c6cbeaf5"]));
 add("one current-preimage origin context",allList.length===4&&allList.includes(BP.candidate.commit)&&eq(OP.source_contexts,allList)&&eq(OP.original_contexts,originalList));
 add("no C38 implicit fallback",implicit===0&&F.selected_implicit_tuple_derivation.C38_new_implicit===0);
 const readme=entries.find(e=>e.before),oldrow=BC.components.flatMap(c=>c.entries).find(e=>e.path===readme.path);
 add("C37 latest after exact C38 before",!!oldrow&&eq(tuple(oldrow.after),tuple(readme.before)));
 const qp=j("main25:correspondence").pairs[0],hunks=qp.forward.spans.map(h=>({offset:h.offset_utf8,old:h.delete_utf8,new:h.insert_utf8}));
 add("README pair current origin and pointers",qp.path===readme.path&&eq(tuple({...qp.before.identity,mode:readme.before.mode}),tuple(readme.before))&&eq(tuple({...qp.after.identity,mode:readme.after.mode}),tuple(readme.after))&&eq(readme.source_to_current,hunks));
 add("README complete before/after hashes",eq(pin(qp.before.complete_utf8),qp.before.identity)&&eq(pin(qp.after.complete_utf8),qp.after.identity));
 add("README one insertion exact",hunks.length===1&&hunks[0].offset===74&&hunks[0].old===""&&H.utf8(hunks[0].new).length===592);
 for(const [name,start,finish,hs]of [["forward",qp.before.complete_utf8,qp.after.complete_utf8,hunks],["inverse",qp.after.complete_utf8,qp.before.complete_utf8,[...hunks].reverse().map(h=>({offset:h.offset,old:h.new,new:h.old}))]])add("README "+name+" complete bytes",bytesEq(apply(start,hs,"README "+name,{offset:"offset",old:"old",next:"new"}),Array.from(H.utf8(finish))));
 add("origin proof complete README equality",OP.complete_source_pairs.length===1&&OP.complete_source_pairs[0].complete_before.complete_utf8===qp.before.complete_utf8&&OP.complete_source_pairs[0].complete_after.complete_utf8===qp.after.complete_utf8&&eq(OP.complete_source_pairs[0].forward_UTF8_hunks,hunks));
 add("six existing reuses are nonoperations",C.existing_reuses.length===6&&O.exact_existing_reuses.length===6&&C.existing_reuses.every(e=>!entries.some(x=>x.path===e.canonical_path)));
 for(let i=0;i<C.existing_reuses.length;i++){const x=C.existing_reuses[i],y=O.exact_existing_reuses[i];add("reuse"+i+" exact selection",eq(x,{canonical_path:y.canonical_path,original_path:y.original_path,mode:y.mode,identity:y.identity}));}
 const nodes=new Map(OP.complete_reused_source_cut_raw_nodes.map(n=>[n.sha,n]));
 add("original source-cut identity",eq(OP.source_cut,P.source_cut));
 for(const n of nodes.values()){add("source-cut raw Git hash "+n.sha,U.treeHash(n.entries)===n.sha);const provider=JSON.parse(n.complete_provider_json);add("source-cut provider identity "+n.sha,provider.sha===n.sha&&provider.truncated===false);}
 add("source-cut absence proof302",OP.complete_source_cut_absence_paths.length===302);
 for(let i=0;i<entries.length;i++){const name=entries[i].path,parts=name.split("/"),chain=[];let sha=P.source_cut.tree,missing=null;
  for(let k=0;k<parts.length;k++){const node=nodes.get(sha);if(!node)break;chain.push({path:parts.slice(0,k).join("/"),sha});const child=node.entries.find(e=>e.path===parts[k]);if(!child){missing=parts.slice(0,k+1).join("/");break;}sha=child.sha;}
  add("source-cut absence "+i,missing==="research/orbit196/nongrowth-windows"&&eq(OP.complete_source_cut_absence_paths[i],{path:name,entry:null,chain,missing_at:missing}));
 }
 const wantedCounts={...BP.counts,change_records:BP.counts.change_records+302,distinct_changed_paths:BP.counts.distinct_changed_paths+301,additions:BP.counts.additions+301,replacement_operations:BP.counts.replacement_operations+1,candidate_files:BP.counts.candidate_files+301};
 add("exact cumulative count derivation",eq(P.counts,wantedCounts)&&eq(F.count_derivation.before,BP.counts)&&eq(F.count_derivation.after,wantedCounts)&&P.counts.candidate_files===37413&&P.counts.change_records===18891);
 add("count consistency preserved",P.counts.candidate_files===P.counts.original_source_cut_files+P.counts.additions&&P.counts.change_records===P.counts.additions+P.counts.replacement_operations&&P.counts.distinct_changed_paths===P.counts.additions+P.counts.net_modified_paths);
 const oldContexts=BF.context_derivation.exact_known_context_union,union=[...new Set([...oldContexts,...allList,A.actual.commit])].sort(),ctx=F.origin_and_context_fit;
 add("context predecessor 34 exact",oldContexts.length===34&&eq(ctx.prior_conservative_contexts,oldContexts));
 add("context conservative union38 exact",union.length===38&&eq(ctx.exact_conservative_union,union)&&eq(D.main25_accounting_append.exact_conservative_context_union,union));
 add("four new conservative contexts",eq(union.filter(c=>!oldContexts.includes(c)),[A.actual.commit,...originalList].sort()));
 add("context counts not runtime telemetry",ctx.actual_runtime_fetches===null&&ctx.actual_complete_final_fit===null&&F.current.actual_runtime_context_fetches===null&&S.measured_current_fit.actual_runtime_fetches===null);
 add("inherited222 no new fallback",BF.current.implicit_original_tuples===222&&F.current.implicit_original_tuples===222&&F.selected_implicit_tuple_derivation.C37_new_implicit===0&&F.selected_implicit_tuple_derivation.C38_new_implicit===0);
 const boot=r("c38:final-bootstrap").complete_utf8;
 add("actual bootstrap selection predicate",boot.includes('origin["identity"]["git_blob"]!=entry["after"]["git_blob"]')&&boot.includes('and entry.get("source_to_current") is None:')&&boot.includes('need(len(needed)<=512,"Finite selected original tuple count")'));
 add("actual unique fetch bound40",boot.includes('need(len(fetched)<40,"Finite original context count")'));
 add("all current fit bounds exact",eq(F.limits,{...BF.limits,original_context_commits:40})&&F.limits.selected_original_tuples===512&&F.limits.aggregate_input_bytes===335544320&&F.limits.complete_input_bytes===33554432);
 add("finite current numerical headrooms",F.current.aggregate_headroom===335544320-bytes&&F.current.individual_headroom===33554432-max&&F.current.operation_headroom===32768-P.counts.change_records&&F.current.tracked_headroom===65536-P.counts.candidate_files);
 add("worker packet exact selected",eq(I.worker.identity,S.selected_worker.packet)&&eq(D.worker_source_manifest,S.selected_worker.manifest));
 for(const wr of W.records)add("unchanged worker record "+wr.path,eq(pin(wr.complete_utf8),{bytes:wr.bytes,sha256:wr.sha256,git_blob:wr.git_blob}));
 const wm=W.records.find(x=>x.path==="source-manifest.json");
 add("worker manifest literal selected",wm.complete_utf8===r("c38:accepted-final-worker-manifest").complete_utf8&&eq(pin(wm.complete_utf8),S.selected_worker.manifest));
 add("final-bootstrap and worker independent review join",eq(S.selected_worker.independent_review,r("c38:accepted-worker-peer").identity));
 for(const k of ["final_candidate","final_counts","final_INPUT","final_source_binding","final_native31","final_docs32","generator_binding","final_context_fit","actual_accounting","actual_generated_map","actual_output_retention_fit","actual_authority","actual_runtime"])add("outer null "+k,S[k]===null);
 for(const k of ["source_manifest","source_review","input_review","interpreter","repository","repository_identity","output","output_parent_identity","execution_authority","input_root"])add("unbound request "+k,D.request_template[k]===null);
 add("owner unbound",Object.values(D.request_template.owner).every(x=>x===null));
 add("unchanged final action",D.request_template.action==="account-and-render"&&D.request_template.action===BD.request_template.action);
 for(const obj of [C.preserved_reserved_slots,F.reserved_slots,D.main25_accounting_append.reserved_slots])add("native31/docs32 reserved literal null",obj.native31===null&&obj.documentation32===null);
 for(const k of ["final_native31_contexts","final_docs32_generator_contexts","final_execution_context","actual_complete_final_fit"])add("context future null "+k,ctx[k]===null);
 add("C38 introduces no executable/gate changes",S.native_execution===0&&S.original_endpoint_calls===0&&S.canonical_or_ref_mutations===0&&C.components.every(c=>c.entries.every(e=>e.path.startsWith("research/"))));
 add("recipe preserves separate binding and exclusions",R.final_candidate===null&&R.final_context_fit===null&&R.final_INPUT===null&&R.authority===null&&R.runtime===null&&R.native31===null&&R.docs32===null);
 for(const [key,current]of Object.entries({plan:ps.plan,DATA:ps.DATA,fit:ps.fit,component38:ps.component38,source_overlay:r("main25:overlay").identity}))add("recipe current "+key,eq(R.current[key],current));
 const modelRows=[
  {label:"literal original explicit empty",entry:{origin:{identity:{git_blob:"a"}},after:{git_blob:"a"},source_to_current:[]},want:false},
  {label:"transformed explicit hunks",entry:{origin:{identity:{git_blob:"a"}},after:{git_blob:"b"},source_to_current:[{}]},want:false},
  {label:"changed missing hunks",entry:{origin:{identity:{git_blob:"a"}},after:{git_blob:"b"}},want:true},
  {label:"changed null hunks",entry:{origin:{identity:{git_blob:"a"}},after:{git_blob:"b"},source_to_current:null},want:true},
  {label:"authored null origin",entry:{origin:null,after:{git_blob:"b"},source_to_current:[]},want:false},
  {label:"literal absent hunks",entry:{origin:{identity:{git_blob:"a"}},after:{git_blob:"a"}},want:false}
 ];
 const models=modelRows.map(t=>({name:t.label,expected:t.want,actual:!!(t.entry.origin&&t.entry.origin.identity.git_blob!==t.entry.after.git_blob&&t.entry.source_to_current==null),qualification:"Qualified JavaScript model of the literal Python fallback-selection predicate; not Python execution."}));
 for(const model of models)add("qualified predicate model "+model.name,model.actual===model.expected);
 return {schema:"p196.C38.independent-checks.v1",reviewer:"/root/union_lean_inputs",counts:{checks:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length},checks,models,measured:{parts:P.parts.length,components:BF.current.components+1,aliases:aliases.length,operations:P.counts.change_records,derived_files:P.counts.candidate_files,input_bytes:bytes,maximum_input_bytes:max,conservative_contexts:union.length,inherited_implicit_tuples:BF.current.implicit_original_tuples,new_implicit_tuples:implicit,rows:entries.length,originals,authored_nulls:nulls,additions:adds,replacements:modified,original_bytes:originalBytes},scope:"Independent fixed C38 append review; exact predecessor and physical acceptance reused. No Python, native, original endpoints, worker, ref or canonical changes; no final-domain fit."};
};