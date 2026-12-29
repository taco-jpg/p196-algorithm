return function checkC52(H,T,I,O){
 const J=JSON.stringify,checks=[],ck=(name,pass)=>{checks.push({check:name,pass:!!pass});if(!pass)throw Object.assign(new Error(name),{checks});},eq=(a,b)=>J(a)===J(b),pin=x=>H.pin(x),samePin=(a,b)=>!!a&&!!b&&["git_blob","bytes","sha256"].every(k=>a[k]===b[k]),sameTuple=(a,b)=>samePin(a,b)&&a.mode===b.mode;
 const p=JSON.parse(I.plan),d=JSON.parse(I.DATA),prior=JSON.parse(I.previousComponent),x0=JSON.parse(I.previousContexts),overlay=JSON.parse(I.overlay),routing=JSON.parse(I.routing),q=JSON.parse(I.sourceCutProof),nav=JSON.parse(I.correspondence),oldfit=JSON.parse(I.baselineFit);
 const c=JSON.parse(O.component),pa=JSON.parse(O.plan),da=JSON.parse(O.DATA),f=JSON.parse(O.fit),counts=JSON.parse(O.countProof),x=JSON.parse(O.contexts),corr=JSON.parse(O.correspondence);
 const entries=c.components[0].entries,byPath=new Map(entries.map(z=>[z.path,z])),live=entries.filter(z=>z.policy==="live");
 ck("single C52 component with exact operation source",c.slot===52&&c.components.length===1&&c.components[0].name==="C52-orbit-bands-and-carry-histories-continuation"&&samePin(c.components[0].source,pin(I.overlay))&&entries.length===649&&byPath.size===649);
 ck("typed chronological row totals",entries.filter(z=>z.before===null).length===648&&live.length===3&&entries.filter(z=>z.policy==="historical").length===646);
 const route=new Map(routing.rows.filter(z=>!z.reuse).map(z=>[z.canonical_path,z])),origins=new Map();
 for(const [i,row]of entries.entries()){
  const physical=overlay.operations[i];
  ck("row field whitelist "+i,eq(Object.keys(row).sort(),["path","before","after","policy","immutable","origin","source_to_current","source_pointer"].sort()));
  ck("row resolves exact complete physical operation "+i,row.source_pointer==="/operations/"+i&&row.path===physical.path&&sameTuple(row.after,physical.after)&&((row.before===null&&physical.before===null)||(row.before&&physical.before&&sameTuple(row.before,physical.before))));
  ck("new paths remain subject scoped "+i,row.path.startsWith(routing.subject_root+"/")&&!row.path.split("/").some(z=>z==="."||z==="..")&&row.after.mode==="100644");
  if(row.policy==="historical"){
   const rr=route.get(row.path),s=row.origin;
   ck("historical literal policy "+i,row.immutable===true&&row.before===null&&row.source_to_current.length===0&&s&&sameTuple(s.identity,row.after));
   ck("complete routing origin "+i,!!rr&&samePin(rr.identity,row.after)&&rr.mode===row.after.mode&&eq(rr.selected_origin,{commit:s.commit,tree:s.tree,path:s.path}));
   ck("physical flat origin maps to typed worker origin "+i,physical.origin.commit===s.commit&&physical.origin.tree===s.tree&&physical.origin.path===s.path&&sameTuple(physical.origin,s.identity));
   if(!origins.has(s.commit))origins.set(s.commit,{tree:s.tree,n:0});
   ck("one exact tree per frozen origin "+i,origins.get(s.commit).tree===s.tree);origins.get(s.commit).n++;
  }else{
   ck("live policy remains mutable "+i,row.immutable===false);
   if(row.before===null)ck("authored addition provenance "+i,row.origin===null&&row.source_to_current.length===0&&["CONTINUATION.md","CONTINUATION_ORIGIN_MAP.json"].some(n=>row.path===routing.subject_root+"/"+n));
   else ck("README explicit original and complete span "+i,row.path===nav.path&&sameTuple(row.origin.identity,row.before)&&row.origin.commit===p.candidate.commit&&row.origin.tree===p.candidate.tree&&eq(row.source_to_current,nav.forward_spans.map(s=>({offset:s.start_byte,old:s.delete_utf8,new:s.insert_utf8}))));
  }
 }
 ck("68 exact physical reuses create no new rows",routing.rows.filter(z=>z.reuse).length===68&&routing.rows.filter(z=>z.reuse).every(z=>!byPath.has(z.canonical_path)));
 const priorOwner=prior.components.flatMap(z=>z.entries).find(z=>z.path===nav.path),now=byPath.get(nav.path);
 ck("README extends exact C51-authored new-file owner",!!priorOwner&&priorOwner.before===null&&priorOwner.origin===null&&priorOwner.policy==="live"&&priorOwner.immutable===false&&sameTuple(priorOwner.after,now.before)&&samePin(now.before,nav.before.identity)&&samePin(now.after,nav.after.identity));
 const as=H.utf8,bytesEq=(a,b)=>a.length===b.length&&a.every((v,k)=>v===b[k]),join=(a,b,c)=>{const z=new Uint8Array(a.length+b.length+c.length);z.set(a);z.set(b,a.length);z.set(c,a.length+b.length);return z;};
 for(const [dir,start,end,spans]of [["forward",nav.before.complete_utf8,nav.after.complete_utf8,nav.forward_spans],["inverse",nav.after.complete_utf8,nav.before.complete_utf8,nav.inverse_spans]]){
  let raw=as(start);for(const [n,s]of spans.entries()){const old=as(s.delete_utf8);ck("navigation "+dir+" preimage "+n,bytesEq(raw.slice(s.start_byte,s.start_byte+old.length),old));raw=join(raw.slice(0,s.start_byte),as(s.insert_utf8),raw.slice(s.start_byte+old.length));}
  ck("navigation "+dir+" entire text",bytesEq(raw,as(end)));
 }
 const rawTrees=new Map();
 for(const [n,z]of q.complete_provider_trees.entries()){const t=JSON.parse(z.raw);ck("source-cut raw body and tree "+n,samePin(pin(z.raw),z.pin)&&t.truncated===false&&T(H,t.tree).sha===t.sha);rawTrees.set(t.sha,t);}
 let cursor=q.source_cut_tree,absent=null;
 for(const [i,part]of q.missing_prefix.split("/").entries()){const node=rawTrees.get(cursor);ck("complete source-cut lookup "+i,!!node);const e=node.tree.find(z=>z.path===part);if(!e){absent=q.missing_prefix.split("/").slice(0,i+1).join("/");break;}ck("source-cut intermediate is tree "+i,e.type==="tree");cursor=e.sha;}
 ck("all 649 destinations are absent in original source cut",q.source_cut_tree===p.source_cut.tree&&q.source_cut_commit===p.source_cut.commit&&absent==="research/orbit196/nongrowth-windows"&&entries.every(z=>z.path.startsWith(absent+"/"))&&counts.joins.length===649&&counts.joins.every((z,i)=>z.path===entries[i].path&&z.source_cut_presence===false));
 const expected={...p.counts,change_records:p.counts.change_records+649,physical_leaf_operations:p.counts.physical_leaf_operations+649,distinct_changed_paths:p.counts.distinct_changed_paths+648,additions:p.counts.additions+648,replacement_operations:p.counts.replacement_operations+1,candidate_files:p.counts.candidate_files+648};
 ck("independent cumulative arithmetic",eq(pa.counts,expected)&&eq(counts.after,expected)&&eq(pa.current_main35_append.counts,expected)&&eq(da.main35_accounting_append.counts,expected));
 ck("exact unchanged net and rename domains",expected.net_modified_paths===330&&expected.rename_operations===3&&expected.retired_source_cut_paths===3&&expected.candidate_files===41812&&expected.change_records===23325&&expected.physical_leaf_operations===23328);
 ck("source-cut census equations",expected.original_source_cut_files-expected.retired_source_cut_paths+expected.additions===expected.candidate_files&&expected.additions+expected.net_modified_paths+expected.retired_source_cut_paths===expected.distinct_changed_paths);
 ck("two complete selected correspondence pairs",corr.pairs.length===2&&corr.forward_spans===12&&corr.inverse_spans===12);
 const pairSpecs=[{role:"C52-plan",before:I.plan,after:O.plan,paths:["/status","/candidate","/counts","/parts","/current_main35_append"]},{role:"C52-DATA",before:I.DATA,after:O.DATA,paths:["/status","/candidate","/source_plan","/request_template/candidate","/request_template/plan","/request_template/inputs","/main35_accounting_append"]}];
 for(const spec of pairSpecs){
  const pair=corr.pairs.find(z=>z.role===spec.role);
  ck(spec.role+" exact selected before and after",pair&&pair.before.complete_utf8===spec.before&&pair.after.complete_utf8===spec.after&&samePin(pair.before.identity,pin(spec.before))&&samePin(pair.after.identity,pin(spec.after)));
  ck(spec.role+" exact field whitelist",eq(pair.forward.map(z=>z.path),spec.paths)&&pair.inverse.length===spec.paths.length);
  for(const [dir,start,end]of [["forward",spec.before,spec.after],["inverse",spec.after,spec.before]]){
   let raw=as(start);
   for(const [n,s]of pair[dir].entries()){const old=as(s.before);ck(spec.role+" "+dir+" preimage "+n,Number.isSafeInteger(s.offset_utf8)&&s.offset_utf8>=0&&bytesEq(raw.slice(s.offset_utf8,s.offset_utf8+old.length),old));raw=join(raw.slice(0,s.offset_utf8),as(s.after),raw.slice(s.offset_utf8+old.length));}
   ck(spec.role+" "+dir+" complete byte result",bytesEq(raw,as(end)));
  }
 }
 const planWhitelist=new Set(["status","candidate","counts","parts"]),dataWhitelist=new Set(["status","candidate","source_plan","request_template"]);
 for(const key of Object.keys(p))if(!planWhitelist.has(key))ck("entire old plan field literal "+key,eq(p[key],pa[key]));
 for(const key of Object.keys(d))if(!dataWhitelist.has(key))ck("entire old DATA field literal "+key,eq(d[key],da[key]));
 for(const key of Object.keys(d.request_template))if(!["candidate","plan","inputs"].includes(key))ck("entire nonselected request field literal "+key,eq(d.request_template[key],da.request_template[key]));
 p.parts.forEach((v,i)=>ck("preserved exact old part "+i,eq(v,pa.parts[i])));
 const oldAliases=d.request_template.inputs,aliases=da.request_template.inputs;
 for(const k of Object.keys(oldAliases))ck("preserved exact old alias "+k,eq(oldAliases[k],aliases[k]));
 const added=Object.keys(aliases).filter(k=>!Object.hasOwn(oldAliases,k)).sort(),newPins=[pin(O.plan),pin(O.component),pin(I.overlay)];
 ck("exact three appended aliases and no replacements",eq(added,newPins.map(z=>z.git_blob).sort())&&Object.keys(aliases).length===180&&pa.parts.length===49);
 newPins.forEach((z,i)=>ck("new alias whole identity "+i,eq(aliases[z.git_blob],{file:"objects/"+z.git_blob+".json",identity:z})));
 ck("current plan and component pointers",samePin(da.source_plan,pin(O.plan))&&samePin(da.request_template.plan,pin(O.plan))&&samePin(pa.parts.at(-1),pin(O.component))&&samePin(pa.current_main35_append.component,pin(O.component)));
 ck("worker and current reader identities unchanged",eq(c.required_worker,prior.required_worker)&&eq(pa.current_reader_selection,p.current_reader_selection)&&eq(da.current_reader_selection,d.current_reader_selection)&&eq(pa.required_runtime_source_contexts,p.required_runtime_source_contexts)&&eq(da.worker_source_manifest,d.worker_source_manifest));
 ck("full 222-tuple and 24 fixed-context literals retained",eq(x.inherited_selected_implicit_tuples,x0.inherited_selected_implicit_tuples)&&eq(x.current_bootstrap_fixed_commits,x0.current_bootstrap_fixed_commits)&&x.inherited_tuple_count===222&&x.current_bootstrap_fixed_commit_count===24);
 ck("new frozen original domain is exact",origins.size===3&&x.Main35_original_contexts.length===3&&x.Main35_original_contexts.every(z=>origins.get(z.commit)?.tree===z.tree&&origins.get(z.commit)?.n===z.new_literal_rows));
 const selectedFallback=z=>!!(z.origin&&z.origin.identity.git_blob!==z.after.git_blob&&z.source_to_current==null);
 ck("actual new entries select zero implicit fallback tuples",entries.filter(selectedFallback).length===0&&x.new_implicit_fallback_tuple_count===0&&x.new_implicit_fallback_tuples.length===0);
 const models=[["null origin",{origin:null,after:{git_blob:"b"},source_to_current:[]},false],["literal original",{origin:{identity:{git_blob:"b"}},after:{git_blob:"b"},source_to_current:null},false],["explicit changed original",{origin:{identity:{git_blob:"a"}},after:{git_blob:"b"},source_to_current:[{offset:0,old:"a",new:"b"}]},false],["changed source without explicit proof",{origin:{identity:{git_blob:"a"}},after:{git_blob:"b"},source_to_current:null},true],["empty explicit array",{origin:{identity:{git_blob:"a"}},after:{git_blob:"b"},source_to_current:[]},false]].map(([name,input,expected])=>({name,expected,actual:selectedFallback(input),qualification:"Pure JS model of the literal unchanged bootstrap selection predicate; no Python execution."}));
 models.forEach(z=>ck("qualified predicate model "+z.name,z.actual===z.expected));
 ck("separate unmeasured full-history domain",x.bootstrap_candidate===null&&x.bootstrap_conservative_context_count_with_one_new_candidate===25&&x.bootstrap_context_limit===40&&x.selected_tuple_limit===512&&x.checkpoint_history.canonical_complete_list===null&&x.checkpoint_history.canonical_complete_count===null&&x.checkpoint_history.limit===256);
 const sum=Object.values(aliases).reduce((n,z)=>n+z.identity.bytes,0),max=Math.max(...Object.values(aliases).map(z=>z.identity.bytes));
 ck("measured declared descriptor sum and unchanged maxima",sum===167943723&&sum===f.total_declared_bytes&&max===31124752&&max===f.maximum_declared_input_bytes&&sum-oldfit.total_declared_bytes===newPins.reduce((n,z)=>n+z.bytes,0));
 ck("all descriptor limits remain literal",eq(f.limits,oldfit.limits)&&sum<=f.limits.aggregate_input_bytes&&max<=f.limits.per_input_bytes&&f.parts===49&&f.components===50&&f.aliases===180&&f.logical_operations===23325&&f.physical_leaf_operations===23328&&f.derived_tracked_files===41812);
 const pending=["native31","docs32","final_candidate","final_INPUT","authority","actual_runtime"];
 ck("fit actual outcomes and complete capacity stay null",pending.every(k=>f[k]===null)&&["complete_map_bytes","complete_output_fit","complete_custody_fit","complete_final_context_fit","checkpoint_history_complete_domain"].every(k=>f[k]===null));
 ck("new physical admission and final execution stay null",pa.candidate===null&&da.candidate===null&&da.request_template.candidate===null&&da.request_template.execution_authority===null&&["candidate","physical_Root_SOURCE","physical_ACTUAL","physical_independent_ACTUAL","physical_Root_adoption","native31","docs32","final_candidate","final_INPUT","authority","actual_map","complete_final_fit","actual_runtime"].every(k=>pa.current_main35_append[k]===null&&da.main35_accounting_append[k]===null));
 ck("original count conflict remains explicit",eq(c.source_context.original_count_conflict,routing.original_count_conflict)&&routing.original_count_conflict.commit_message.checked_pairs===63&&routing.original_count_conflict.complete_manifest_and_acceptance.accepted_pairs===68);
 return{schema:"p196.C52.complete-source-checker-result.v1",checks,checks_passed:checks.length,qualified_JS_models:models,Python:null,actual_worker:null,actual_native:null,actual_candidate:null};
};
