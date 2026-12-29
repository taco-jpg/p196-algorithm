
return function checkC53(H,T,I,O){
 const checks=[],ck=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass)throw Object.assign(new Error(name),{checks});};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pe=(a,b)=>a&&b&&["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
 const BP=JSON.parse(I.plan),BD=JSON.parse(I.DATA),P=JSON.parse(O.plan.after.complete_utf8),D=JSON.parse(O.data.after.complete_utf8),C=JSON.parse(O.component),X=JSON.parse(O.contexts),Q=JSON.parse(O.countProof),F=O.fit,S=JSON.parse(I.source),G=JSON.parse(I.physicalAdoption),A=JSON.parse(I.baselineAdoption),B=JSON.parse(I.previousComponent),BX=JSON.parse(I.contexts);
 const cp=H.pin(O.component),pp=H.pin(O.plan.after.complete_utf8),dp=H.pin(O.data.after.complete_utf8),sp=H.pin(I.source);
 ck("accepted baseline exact",pe(A.selected.plan,H.pin(I.plan))&&pe(A.selected.DATA,H.pin(I.DATA))&&pe(A.selected.component,H.pin(I.previousComponent))&&pe(A.selected.fit,H.pin(I.baselineFit)));
 ck("genuine Main36 physical adoption",G.status==="PASS_SOURCE_AND_ACTUAL_PHYSICAL_SCOPE"&&pe(G.source,sp)&&pe(G.independent_review,H.pin(I.physicalReview))&&sp.git_blob==="dd5ea27cf41979d419cfe7c048da568958c1dd60");
 ck("candidate exact all current places",eq(P.candidate,G.candidate)&&eq(D.candidate,G.candidate)&&eq(D.request_template.candidate,G.candidate)&&eq(C.source_context.physical.candidate,G.candidate)&&eq(F.bootstrap_candidate,G.candidate)&&eq(X.bootstrap_candidate,G.candidate));
 ck("operative plan pins exact",pe(D.source_plan,pp)&&pe(D.request_template.plan,pp)&&pe(D.main36_accounting_append.current_plan,pp)&&pe(F.current_plan,pp));
 ck("operative component pins exact",pe(P.parts.at(-1),cp)&&pe(P.current_main36_append.component,cp)&&pe(D.main36_accounting_append.component,cp)&&pe(F.current_component,cp));
 ck("current DATA pin exact",pe(F.current_DATA,dp));
 for(const [field,raw]of [["context_domains",O.contexts],["count_proof",O.countProof]])ck("current "+field+" pins",pe(P.current_main36_append[field],H.pin(raw))&&pe(D.main36_accounting_append[field],H.pin(raw))&&pe(C.source_context[field],H.pin(raw)));
 ck("one component nine rows",C.slot===53&&C.components.length===1&&C.components[0].entries.length===9&&C.logical_operations===9&&C.physical_operations===9);
 const rows=C.components[0].entries,seen=new Set(),implicit=[];
 for(const [i,e]of rows.entries()){
  ck("valid unique path "+i,!seen.has(e.path)&&!e.path.startsWith("/")&&!e.path.split("/").some(p=>["",".",".."].includes(p)));seen.add(e.path);
  ck("exact source pointer "+i,e.source_pointer==="/operations/"+i);
  const o=S.operations[i];ck("exact source operation "+i,o.path===e.path&&pe(o.after,e.after)&&e.after.mode==="100644"&&(o.before?pe(o.before,e.before)&&e.before.mode==="100644":e.before===null));
  if(e.immutable){const r=S.routes.find(r=>r.new_path===e.path);ck("literal historical provenance "+i,e.policy==="historical"&&e.before===null&&r&&e.origin.commit===r.source_commit&&e.origin.tree===r.original_tree&&e.origin.path===r.old_path&&pe(e.origin.identity,e.after)&&e.origin.identity.mode==="100644"&&eq(e.source_to_current,[]));}
  else if(e.before){const pair=O.physical_text_correspondence.pairs.find(p=>p.path===e.path);ck("current guide explicit complete inverse "+i,e.policy==="live"&&e.origin.commit===BP.candidate.commit&&e.origin.tree===BP.candidate.tree&&e.origin.path===e.path&&pe(e.origin.identity,e.before)&&e.source_to_current.length===1&&pair&&pe(pair.before.identity,e.before)&&pe(pair.after.identity,e.after)&&eq(pair.forward,e.source_to_current));}
  else ck("authored live null origin "+i,e.policy==="live"&&e.origin===null&&eq(e.source_to_current,[]));
  if(e.origin&&e.origin.identity.git_blob!==e.after.git_blob&&e.source_to_current==null)implicit.push(e);
 }
 ck("five historical four live",rows.filter(e=>e.immutable).length===5&&rows.filter(e=>!e.immutable).length===4);
 ck("zero implicit tuples",implicit.length===0&&C.new_implicit_fallback_tuples===0&&X.new_implicit_fallback_tuple_count===0);
 const SQ=JSON.parse(I.sourceCutProof),trees=new Map(SQ.complete_provider_trees.map(p=>[p.tree,p]));
 for(const[id,p]of trees)ck("whole source-cut raw tree "+id,pe(H.pin(p.raw),p.pin)&&eq(JSON.parse(p.raw),p.doc)&&p.doc.truncated===false&&T(H,p.doc.tree).sha===id);
 function lookup(path){let id=BP.source_cut.tree;const bits=path.split("/");for(let i=0;i<bits.length;i++){const p=trees.get(id);ck("complete source-cut traversal "+path+" "+i,!!p);const e=p.doc.tree.find(e=>e.path===bits[i]);if(!e)return null;if(i===bits.length-1)return e;ck("source-cut directory "+path+" "+i,e.type==="tree");id=e.sha;}throw Error("empty path");}
 const delta={logical:rows.length,physical:rows.length,distinct:0,additions:0,replacements:0,net_modified:0,retirements:0,renames:0,files:0};
 for(const e of rows){const cut=lookup(e.path);if(e.before===null){ck("new path absent original-cut "+e.path,cut===null);delta.distinct++;delta.additions++;delta.files++;}else{ck("already modified original-cut tuple remains modified "+e.path,cut&&cut.type==="blob"&&cut.mode===e.before.mode&&cut.sha!==e.before.git_blob&&cut.sha!==e.after.git_blob);delta.replacements++;}}
 ck("independent count delta",eq(delta,Q.delta));
 const old=BP.counts,want={...old,change_records:old.change_records+delta.logical,physical_leaf_operations:old.physical_leaf_operations+delta.physical,distinct_changed_paths:old.distinct_changed_paths+delta.distinct,additions:old.additions+delta.additions,replacement_operations:old.replacement_operations+delta.replacements,net_modified_paths:old.net_modified_paths+delta.net_modified,candidate_files:old.candidate_files+delta.files};
 ck("all count consumers coherent",eq(want,P.counts)&&eq(want,Q.after)&&eq(want,P.current_main36_append.counts)&&eq(want,D.main36_accounting_append.counts));
 ck("exact numeric cumulative counts",want.change_records===23334&&want.physical_leaf_operations===23337&&want.distinct_changed_paths===23269&&want.additions===22936&&want.replacement_operations===398&&want.net_modified_paths===330&&want.candidate_files===41819&&want.rename_operations===3&&want.retired_source_cut_paths===3);
 ck("source-cut census equations",want.original_source_cut_files-want.retired_source_cut_paths+want.additions===want.candidate_files&&want.additions+want.net_modified_paths+want.retired_source_cut_paths===want.distinct_changed_paths);
 ck("all49 old parts plus one",P.parts.length===50&&eq(P.parts.slice(0,-1),BP.parts));
 for(const[i,p]of BP.parts.entries())ck("literal old part "+i,eq(p,P.parts[i]));
 const aliases=D.request_template.inputs,oldAliases=BD.request_template.inputs,added=Object.keys(aliases).filter(k=>!Object.hasOwn(oldAliases,k));
 ck("180 old plus three new aliases",Object.keys(oldAliases).length===180&&Object.keys(aliases).length===183&&eq(added,[pp.git_blob,cp.git_blob,sp.git_blob]));
 for(const[k,v]of Object.entries(oldAliases))ck("literal old alias "+k,eq(v,aliases[k]));
 for(const p of [pp,cp,sp])ck("current exact descriptor "+p.git_blob,eq(aliases[p.git_blob],{file:"objects/"+p.git_blob+".json",identity:p}));
 ck("component source pointer body selected",pe(C.components[0].source,sp)&&Object.hasOwn(aliases,sp.git_blob));
 for(const k of Object.keys(BP).filter(k=>!["status","candidate","counts","parts"].includes(k)))ck("prior plan value literal "+k,eq(BP[k],P[k]));
 for(const k of Object.keys(BD).filter(k=>!["status","candidate","source_plan","request_template"].includes(k)))ck("prior DATA value literal "+k,eq(BD[k],D[k]));
 for(const k of Object.keys(BD.request_template).filter(k=>!["candidate","plan","inputs"].includes(k)))ck("prior request value literal "+k,eq(BD.request_template[k],D.request_template[k]));
 ck("exact one new plan and DATA field",eq(Object.keys(P).filter(k=>!Object.hasOwn(BP,k)),["current_main36_append"])&&eq(Object.keys(D).filter(k=>!Object.hasOwn(BD,k)),["main36_accounting_append"]));
 ck("current reader exact",eq(P.current_reader_selection,BP.current_reader_selection)&&eq(D.current_reader_selection,BD.current_reader_selection)&&eq(P.required_runtime_source_contexts,BP.required_runtime_source_contexts));
 ck("current worker exact",eq(C.required_worker,B.required_worker)&&eq(D.worker_source_manifest,BD.worker_source_manifest));
 ck("all222 inherited tuples literal",eq(X.inherited_selected_implicit_tuples,BX.inherited_selected_implicit_tuples)&&X.inherited_tuple_count===222);
 ck("24 fixed contexts literal",eq(X.current_bootstrap_fixed_commits,BX.current_bootstrap_fixed_commits));
 const domain=[...new Set([...BX.current_bootstrap_fixed_commits,G.candidate.commit])].sort();
 ck("25 exact contexts derived",eq(domain,X.complete_current_bootstrap_selected_commit_domain)&&domain.length===25&&X.bootstrap_selected_context_count===25&&F.bootstrap_selected_context_count===25);
 ck("five separate original contexts unmeasured final history",X.Main36_original_context_count===5&&X.Main36_original_contexts.length===5&&X.checkpoint_history.canonical_complete_list===null&&X.checkpoint_history.canonical_complete_count===null&&X.checkpoint_history.limit===256);
 ck("all limits exact",eq(X.unchanged_limits,BX.unchanged_limits)&&eq(F.limits,JSON.parse(I.baselineFit).limits)&&X.bootstrap_context_limit===40&&X.selected_tuple_limit===512);
 const sizes=Object.values(aliases).map(x=>x.identity.bytes),sum=sizes.reduce((n,x)=>n+x,0);
 ck("exact descriptor measurement",sum===170397270&&F.total_declared_bytes===sum&&F.incremental_declared_bytes===sum-167945550&&F.maximum_declared_input_bytes===Math.max(...sizes)&&F.maximum_declared_input_bytes===31124752);
 ck("current finite capacities",F.parts===50&&F.components===51&&F.aliases===183&&F.components<=64&&F.aliases<=256&&sum<=335544320&&Math.max(...sizes)<=33554432&&want.change_records<=32768&&want.candidate_files<=65536);
 ck("all final fit and acceptance nulls",["checkpoint_history_complete_domain","complete_map_bytes","complete_output_fit","complete_custody_fit","complete_final_context_fit","native31","docs32","final_candidate","final_INPUT","authority","actual_runtime"].every(k=>F[k]===null));
 ck("all genuine runtime controls null",["source_manifest","source_review","input_review","execution_authority"].every(k=>D.request_template[k]===null)&&eq(D.request_template.owner,BD.request_template.owner)&&Object.values(D.request_template.owner).every(v=>v===null));
 const byteEq=(a,b)=>a.length===b.length&&a.every((v,i)=>v===b[i]);
 function apply(raw,spans,label,json){let cur=H.utf8(raw);for(const[i,s]of spans.entries()){const at=json?s.offset_utf8:s.offset,del=H.utf8(json?s.before:s.old),ins=H.utf8(json?s.after:s.new);ck(label+" exact preimage "+i,Number.isSafeInteger(at)&&at>=0&&byteEq(cur.slice(at,at+del.length),del));const n=new Uint8Array(cur.length-del.length+ins.length);n.set(cur.slice(0,at));n.set(ins,at);n.set(cur.slice(at+del.length),at+ins.length);cur=n;}return cur;}
 for(const[i,p]of O.whole_correspondence.pairs.entries()){ck("metadata whole identities "+i,pe(H.pin(p.before.complete_utf8),p.before.identity)&&pe(H.pin(p.after.complete_utf8),p.after.identity));ck("metadata whole forward "+i,byteEq(apply(p.before.complete_utf8,p.forward,"metadata forward"+i,true),H.utf8(p.after.complete_utf8)));ck("metadata whole inverse "+i,byteEq(apply(p.after.complete_utf8,p.inverse,"metadata inverse"+i,true),H.utf8(p.before.complete_utf8)));}
 ck("two metadata pairs twelve spans each direction",O.whole_correspondence.pairs.length===2&&O.whole_correspondence.forward_spans===12&&O.whole_correspondence.inverse_spans===12);
 for(const[i,p]of O.physical_text_correspondence.pairs.entries()){ck("physical whole identities "+i,pe(H.pin(p.before.complete_utf8),p.before.identity)&&pe(H.pin(p.after.complete_utf8),p.after.identity));ck("physical whole forward "+i,byteEq(apply(p.before.complete_utf8,p.forward,"physical forward"+i,false),H.utf8(p.after.complete_utf8)));ck("physical whole inverse "+i,byteEq(apply(p.after.complete_utf8,p.inverse,"physical inverse"+i,false),H.utf8(p.before.complete_utf8)));}
 ck("two physical guide pairs",O.physical_text_correspondence.pairs.length===2&&O.physical_text_correspondence.forward_spans===2&&O.physical_text_correspondence.inverse_spans===2);
 return{schema:"p196.accounting.C53.author-complete-checks.v1",checks,passed:checks.length,failures:checks.filter(x=>!x.pass),counts:want,delta,limits:F.limits,Python_executed:false,actual_map:null};
};