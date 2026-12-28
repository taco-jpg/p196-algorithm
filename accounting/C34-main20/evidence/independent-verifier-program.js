"use strict";
return function verify(H,I) {
  const checks=[], observed={};
  const stable=v=>JSON.stringify((function f(x){if(Array.isArray(x))return x.map(f);return x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,f(x[k])])):x;})(v));
  const need=(label,pass,detail)=>{checks.push({label,pass:!!pass,...(detail===undefined?{}:{detail})});};
  const same=(label,a,b)=>need(label,stable(a)===stable(b));
  const pin=x=>({bytes:x.bytes,git_blob:x.git_blob,sha256:x.sha256});
  const id=(label,raw,expected)=>same(label,H.pin(raw),pin(expected));
  const rec={}; for(const r of I.records){id("whole:"+r.role,r.complete_utf8,r.identity);rec[r.role]={raw:r.complete_utf8,identity:r.identity,value:(()=>{try{return JSON.parse(r.complete_utf8);}catch{return null;}})()};}
  const R=rec, C=I.correspondence, E=R.component.value.components[0].entries, M=R["Main20-source-carrier"].value,
    P=R.plan.value,D=R["input-data"].value,A=R["input-append"].value,F=R.fit.value,
    C33=R["fresh-c33-component"].value,W=R["fresh-worker-manifest"].value,
    CF=R["fresh-c33-fit"].value, CAP=R["capacity-independent-SOURCE-review"].value;
  const pairObserved=[];
  function transformText(raw,spans,label) {
    const ordered=[...spans].sort((a,b)=>a.start_utf16-b.start_utf16);let cursor=0,result="";
    for(let i=0;i<ordered.length;i++){
      const s=ordered[i],n=s.start_utf16;
      need(label+":offset:"+i,Number.isSafeInteger(n)&&n>=cursor&&n<=raw.length);
      need(label+":literal:"+i,raw.slice(n,n+s.before.length)===s.before);
      need(label+":boundary:"+i,!(n>0&&/[\uD800-\uDBFF]/.test(raw[n-1])&&/[\uDC00-\uDFFF]/.test(raw[n])));
      result+=raw.slice(cursor,n)+s.after; cursor=n+s.before.length;
    }
    return result+raw.slice(cursor);
  }
  need("metadata-pair-count",C.pairs.length===3&&C.pair_count===3);
  let nForward=0,nInverse=0;
  const expectedAfter=["plan","input-append","input-data"];
  const allowed=[
    ["status","candidate","counts","parts","current_main20_append"],
    ["candidate","source_plan","request_template","status","main20_accounting_append"],
    ["request_template","worker_source_manifest","status","main20_final_worker_route"]
  ];
  for(let i=0;i<C.pairs.length;i++){
    const p=C.pairs[i],label="metadata:"+i;
    id(label+":before",p.before.complete_utf8,p.before.identity);
    id(label+":after",p.after.complete_utf8,p.after.identity);
    same(label+":selected-after",p.after.identity,R[expectedAfter[i]].identity);
    need(label+":complete-after-selected",p.after.complete_utf8===R[expectedAfter[i]].raw);
    need(label+":whole-forward",transformText(p.before.complete_utf8,p.forward,label+":forward")===p.after.complete_utf8);
    need(label+":whole-inverse",transformText(p.after.complete_utf8,p.inverse,label+":inverse")===p.before.complete_utf8);
    const b=JSON.parse(p.before.complete_utf8),a=JSON.parse(p.after.complete_utf8);
    const changed=[...new Set([...Object.keys(b),...Object.keys(a)])].filter(k=>stable(b[k])!==stable(a[k]));
    same(label+":top-key-allowlist",[...changed].sort(),[...allowed[i]].sort());
    for(const k of Object.keys(b).filter(k=>!allowed[i].includes(k)))same(label+":preserved:"+k,a[k],b[k]);
    pairObserved.push({label:p.label,before:p.before.identity,after:p.after.identity,forward:p.forward.length,inverse:p.inverse.length,changed_top_keys:changed});
    nForward+=p.forward.length;nInverse+=p.inverse.length;
  }
  need("metadata-span-count",nForward===16&&nInverse===16&&C.forward_spans===16&&C.inverse_spans===16);
  need("metadata-intermediate-exact",C.pairs[1].after.complete_utf8===C.pairs[2].before.complete_utf8);
  const oldP=JSON.parse(C.pairs[0].before.complete_utf8),oldD=JSON.parse(C.pairs[1].before.complete_utf8);
  const candidate={commit:"ae68157994121046e1faf9b41e63f75a052850cc",tree:"c905baf5a9ff999f777eaa15a20199c037559ea9"};
  for(const [name,value]of Object.entries({component:R.component.value.candidate,plan:P.candidate,DATA:D.candidate,request:D.request_template.candidate,append:A.candidate}))same("candidate:"+name,value,candidate);
  same("candidate:source-root",M.computed_after.tree,candidate.tree);
  same("candidate:source-parents",M.required_ordered_parents,["00e9c97a41d83ffadd6df6d20d6f8a0c3079adf1","3b922a1cb5c0ebd4d963efed2dc98cb10804f9a6"]);
  same("candidate:adopted-parents",P.current_main20_append.actual_candidate_ordered_parents,M.required_ordered_parents);
  need("component-slot34",R.component.value.slot===34&&R.component.value.components.length===1);
  same("component-name",R.component.value.components[0].name,"C34-main20-sparse-products");
  same("component-source",R.component.value.components[0].source,R["Main20-source-carrier"].identity);
  need("source-rows39",E.length===39&&M.operations.length===39);
  need("source-paths-unique",new Set(E.map(e=>e.path)).size===39);
  const priorRows=new Map(C33.components[0].entries.map(e=>[e.path,e]));
  const sourceRows=[],origins=new Set();let add=0,replace=0,original=0,authored=0,changed=0,hunks=0,immutable=0,afterBytes=0,addBytes=0,beforeBytes=0,replaceBytes=0;
  const sourcePrefix="research/checkpoints/folded-dfa-196-fusion/",destPrefix="research/automata/actual196-folded-dfa/";
  for(let i=0;i<E.length;i++){
    const e=E[i],m=M.operations[i],label="C34:"+i;
    same(label+":path",e.path,m.canonical.path);
    same(label+":source-pointer",e.source_pointer,"/operations/"+i);
    same(label+":after",pin(e.after),m.canonical.after);
    same(label+":mode",e.after.mode,m.canonical.mode);
    need(label+":regular-mode",e.after.mode==="100644");
    need(label+":relative-math-subject",e.path.startsWith(destPrefix)&&!e.path.split("/").some(x=>x===".."||x===""));
    need(label+":no-native-path",!e.path.startsWith("lean/")&&!e.path.startsWith("tools/")&&!e.path.includes("registry_fragments/"));
    afterBytes+=e.after.bytes;
    if(e.before===null){
      add++;addBytes+=e.after.bytes;need(label+":declared-add",m.canonical.operation==="ADD"&&m.canonical.before===null);
      need(label+":absent-C33-added-path",!priorRows.has(e.path));
    }else{
      replace++;beforeBytes+=e.before.bytes;replaceBytes+=e.after.bytes;
      need(label+":declared-replace",m.canonical.operation==="REPLACE");
      same(label+":before",pin(e.before),m.canonical.before);same(label+":before-mode",e.before.mode,m.canonical.mode);
      need(label+":C33-preimage-exists",priorRows.has(e.path));
      if(priorRows.has(e.path))same(label+":exact-C33-after",e.before,priorRows.get(e.path).after);
    }
    if(e.origin){
      original++;
      need(label+":origin-declared",m.original_aliases.some(x=>x.commit===e.origin.commit&&x.tree===e.origin.tree&&x.path===e.origin.path));
      same(label+":origin-commit",e.origin.commit,"3b922a1cb5c0ebd4d963efed2dc98cb10804f9a6");
      same(label+":origin-tree",e.origin.tree,"d6e27a82380efb50a28499e83bddb7262bfa19fb");
      need(label+":original-prefix",e.origin.path.startsWith(sourcePrefix));
      need(label+":origin-mode",e.origin.identity.mode===e.after.mode);
      origins.add([e.origin.commit,e.origin.path,e.origin.identity.git_blob,e.origin.identity.mode].join("\0"));
      if(e.origin.identity.git_blob!==e.after.git_blob){
        changed++;need(label+":explicit-hunks",Array.isArray(e.source_to_current)&&e.source_to_current.length>0);
        hunks+=e.source_to_current.length;
        need(label+":mutable-live",e.immutable===false&&e.policy==="live");
        need(label+":retained-original-declared",typeof e.preserved_original_path==="string"&&e.retained_original!==null);
        const history=E.find(x=>x.path===e.preserved_original_path);
        need(label+":retained-original-exists",!!history);
        if(history){
          same(label+":retained-whole-identity",history.after,e.origin.identity);
          need(label+":retained-is-history",history.before===null&&history.immutable===true&&history.policy==="historical");
        }
      }else{
        same(label+":literal-origin",e.origin.identity,e.after);
        need(label+":literal-empty-transform",Array.isArray(e.source_to_current)&&e.source_to_current.length===0);
        need(label+":manifest-literal",m.literal_body===true);
      }
    }else{
      authored++;need(label+":authored-origin-uninvented",m.original_aliases.length===0&&e.source_to_current===null);
      need(label+":authored-route",e.path.includes("/source-history/sparse-products/"));
    }
    if(e.immutable){immutable++;need(label+":immutable-literal",e.origin&&e.origin.identity.git_blob===e.after.git_blob&&e.policy==="historical");}
    sourceRows.push({index:i,path:e.path,operation:e.before===null?"ADD":"REPLACE",before:e.before,after:e.after,origin:e.origin,source_pointer:e.source_pointer,policy:e.policy,immutable:e.immutable,hunks:e.source_to_current?.length??0});
  }
  same("source-counts",{add,replace,original,authored,changed,hunks,immutable,distinct_originals:origins.size},{add:37,replace:2,original:37,authored:2,changed:2,hunks:8,immutable:2,distinct_originals:35});
  same("source-bytes",{afterBytes,addBytes,beforeBytes,replaceBytes},{afterBytes:590946,addBytes:402340,beforeBytes:184591,replaceBytes:188606});
  function equalBytes(a,b){return a.length===b.length&&a.every((v,i)=>v===b[i]);}
  function joinBytes(parts){const total=parts.reduce((a,p)=>a+p.length,0),out=new Uint8Array(total);let offset=0;for(const p of parts){out.set(p,offset);offset+=p.length;}return out;}
  function byteForward(before,spans,label){
    let cursor=0;const parts=[];
    for(let i=0;i<spans.length;i++){
      const h=spans[i],old=H.utf8(h.old),next=H.utf8(h.new);
      need(label+":offset:"+i,Number.isSafeInteger(h.offset)&&h.offset>=cursor&&h.offset+old.length<=before.length);
      need(label+":old:"+i,equalBytes(before.slice(h.offset,h.offset+old.length),old));
      parts.push(before.slice(cursor,h.offset),next);cursor=h.offset+old.length;
    }
    parts.push(before.slice(cursor));return joinBytes(parts);
  }
  const byteResults=[];
  for(const [i,oldRole,newRole]of [[0,"fresh-readme-original","fresh-readme-current"],[1,"fresh-checksums-original","fresh-checksums-current"]]){
    const e=E[i],old=R[oldRole],next=R[newRole],oldBytes=H.utf8(old.raw),newBytes=H.utf8(next.raw);
    same("byte:"+i+":original-pin",pin(e.origin.identity),old.identity);
    same("byte:"+i+":current-pin",pin(e.after),next.identity);
    const forward=byteForward(oldBytes,e.source_to_current,"byte:"+i+":forward");
    need("byte:"+i+":whole-forward-bytes",equalBytes(forward,newBytes));same("byte:"+i+":whole-forward-pin",H.identity(forward),next.identity);
    let shift=0;const inverse=e.source_to_current.map(h=>{const result={offset:h.offset+shift,old:h.new,new:h.old};shift+=H.utf8(h.new).length-H.utf8(h.old).length;return result;});
    const restored=byteForward(newBytes,inverse,"byte:"+i+":inverse");
    need("byte:"+i+":whole-inverse-bytes",equalBytes(restored,oldBytes));same("byte:"+i+":whole-inverse-pin",H.identity(restored),old.identity);
    const proof=R["byte-coordinate-proof"].value.rows.find(x=>x.entry_index===i);
    same("byte:"+i+":proof-original",proof.before,old.identity);same("byte:"+i+":proof-current",proof.after,next.identity);
    need("byte:"+i+":proof-hunk-count",proof.hunks===e.source_to_current.length);
    for(let j=0;j<e.source_to_current.length;j++){
      const h=e.source_to_current[j],m=proof.unicode_coordinate_translation[j];
      need("byte:"+i+":coordinate:"+j,H.utf8(old.raw.slice(0,m.source_utf16)).length===h.offset&&m.accounting_utf8===h.offset);
    }
    byteResults.push({path:e.path,before:old.identity,after:next.identity,hunks:e.source_to_current.length,forward_exact:true,inverse_exact:true,offset_unit:"UTF8 bytes",inverse});
  }
  const suffix=E[0].source_to_current.at(-1).new;
  need("README:unchanged-inherited-qualification",H.utf8(suffix).length===450&&R["fresh-readme-current"].raw.endsWith(suffix));
  need("README:six-link-rewrites",E[0].source_to_current.slice(0,-1).every(h=>h.old==="P196/FoldedDFAMonitor/"&&h.new==="P196/Automata/Actual196/FoldedDFA/"));
  same("plan:old-plan-admitted",C.pairs[0].before.identity,R["C33-Root-accounting-admission"].value.record_identities["current exact plan"]);
  same("plan:old-DATA-admitted",C.pairs[1].before.identity,R["C33-Root-accounting-admission"].value.record_identities["inert complete input descriptors"]);
  same("plan:C33-admitted",R["fresh-c33-component"].identity,R["C33-Root-accounting-admission"].value.record_identities["current normalized C33"]);
  same("plan:fit-admitted",R["fresh-c33-fit"].identity,R["C33-Root-accounting-admission"].value.record_identities["measured finite input domain"]);
  need("plan:part-count",oldP.parts.length===30&&P.parts.length===31);
  for(let i=0;i<oldP.parts.length;i++)same("plan:preserved-part:"+i,P.parts[i],oldP.parts[i]);
  same("plan:C34-last",P.parts.at(-1),R.component.identity);
  same("plan:C33-penultimate",P.parts.at(-2),R["fresh-c33-component"].identity);
  same("plan:reserved-slots",R.component.value.preserved_reserved_slots,{"31":"native","32":"documentation"});
  const countDelta={change_records:39,distinct_changed_paths:37,additions:37,replacement_operations:2,net_modified_paths:0,candidate_files:37};
  for(const [k,delta]of Object.entries(countDelta))need("plan:count:"+k,P.counts[k]===oldP.counts[k]+delta);
  need("plan:sourcecut-count-retained",P.counts.original_source_cut_files===oldP.counts.original_source_cut_files&&P.counts.original_source_cut_files===18886);
  need("plan:aftercount36540",P.counts.candidate_files===36540);
  same("plan:complete-count-derivation",P.current_main20_append.exact_count_derivation,{base:oldP.counts,delta:countDelta,current:P.counts,reason:P.current_main20_append.exact_count_derivation.reason});
  same("plan:old-counts-accepted",oldP.counts,R["C33-Root-accounting-admission"].value.result.counts);
  need("plan:31-plus1-components",P.current_main20_append.current_executable_components===CF.current.components+1&&P.current_main20_append.preserved_prior_components===31);
  need("plan:old-rows-plus39",P.current_main20_append.preserved_prior_rows===17972&&P.current_main20_append.current_executable_rows===18011);
  need("plan:no-native-additions",P.current_main20_append.new_canonical_lean_modules===0&&P.current_main20_append.new_registry_files===0&&P.current_main20_append.new_endpoints===0);
  const oldAliases=oldD.request_template.inputs,newAliases=D.request_template.inputs,appendAliases=A.request_template.inputs;
  const oldPlanAlias=Object.keys(oldAliases).find(k=>oldAliases[k].identity.git_blob===C.pairs[0].before.identity.git_blob);
  const newPlanAlias=Object.keys(newAliases).find(k=>newAliases[k].identity.git_blob===R.plan.identity.git_blob);
  need("aliases:128-to130",Object.keys(oldAliases).length===128&&Object.keys(newAliases).length===130);
  need("aliases:plan-selected",typeof oldPlanAlias==="string"&&typeof newPlanAlias==="string");
  let preserved=0;for(const [key,value]of Object.entries(oldAliases)){
    if(key===oldPlanAlias)continue;preserved++;same("alias:preserved:"+key,newAliases[key],value);
  }
  need("aliases:127-preserved",preserved===127);
  need("aliases:oldplan-removed",!(oldPlanAlias in newAliases)||oldPlanAlias===newPlanAlias);
  same("aliases:append-final-exact",appendAliases,newAliases);
  const priorNonplan=new Set(Object.keys(oldAliases).filter(k=>k!==oldPlanAlias));
  const newKeys=Object.keys(newAliases).filter(k=>!priorNonplan.has(k));
  same("aliases:three-selected-new-identities",newKeys.map(k=>newAliases[k].identity.git_blob).sort(),[R.plan.identity.git_blob,R.component.identity.git_blob,R["Main20-source-carrier"].identity.git_blob].sort());
  let sum=0,max=0;const files=new Set();
  for(const [key,x]of Object.entries(newAliases)){
    const label="alias:current:"+key;
    need(label+":complete-pin",Number.isSafeInteger(x.identity.bytes)&&x.identity.bytes>=0&&/^[0-9a-f]{40}$/.test(x.identity.git_blob)&&/^[0-9a-f]{64}$/.test(x.identity.sha256));
    need(label+":relative-file",typeof x.file==="string"&&!x.file.startsWith("/")&&!x.file.split("/").some(z=>z===".."||z===""));
    need(label+":file-unique",!files.has(x.file));files.add(x.file);
    need(label+":individual-fit",x.identity.bytes<=F.limits.complete_input_bytes);
    sum+=x.identity.bytes;max=Math.max(max,x.identity.bytes);
    const measured=F.complete_alias_measurement.find(m=>m.alias===key);
    same(label+":measurement",measured,{alias:key,file:x.file,identity:x.identity});
  }
  need("aliases:measurement-count",F.complete_alias_measurement.length===130);
  need("fit:total-exact",sum===141481879&&sum===F.current.aggregate_input_bytes);
  need("fit:max-exact",max===31124752&&max===F.current.maximum_input_bytes);
  need("fit:aggregate-algebra",141050017-354619+360451+383873+42157===sum);
  need("fit:old-total-recomputed",Object.values(oldAliases).reduce((s,x)=>s+x.identity.bytes,0)===141050017);
  need("fit:old-max-recomputed",Math.max(...Object.values(oldAliases).map(x=>x.identity.bytes))===31124752);
  const limits={aggregate_input_bytes:335544320,aliases:256,change_operations:32768,complete_input_bytes:33554432,components:64,global_worker_seconds:7200,map_bytes:167772160,map_fallback_bodies:256,map_fallback_bytes:134217728,original_context_commits:32,retention_seconds:180,selected_original_tuples:512,tracked_files:65536};
  same("fit:exact-limits",F.limits,limits);
  for(const [key,l]of Object.entries(limits))if(!["aliases","components"].includes(key))same("fit:old-limit-preserved:"+key,l,CF.limits[key]);
  for(const [key,n,limitKey]of [["aggregate_input_bytes",sum,"aggregate_input_bytes"],["aliases",130,"aliases"],["components",32,"components"],["operations",18011,"change_operations"],["maximum_input_bytes",max,"complete_input_bytes"],["tracked_files",36540,"tracked_files"]]){
    need("fit:bounded:"+key,n<=limits[limitKey]&&F.current[key]===n);
  }
  same("fit:headrooms",{aggregate:F.current.aggregate_headroom,aliases:F.current.alias_headroom,components:F.current.component_headroom,operations:F.current.operations_headroom,individual:F.current.individual_headroom,tracked:F.current.tracked_headroom},{aggregate:limits.aggregate_input_bytes-sum,aliases:256-130,components:64-32,operations:32768-18011,individual:33554432-max,tracked:65536-36540});
  const contexts=[...new Set([...CF.context_fit.conservative_possible_fetch_commits,candidate.commit])].sort();
  same("contexts:accepted-plus-candidate",F.context_fit.conservative_possible_fetch_commits,contexts);
  need("contexts:27-of32",contexts.length===27&&F.context_fit.count===27&&F.context_fit.limit===32);
  need("contexts:222-retained",F.context_fit.preserved_selected_original_tuples===CF.context_fit.preserved_selected_original_tuples&&F.context_fit.preserved_selected_original_tuples===222);
  need("contexts:no-new-implicit-fetch",F.context_fit.new_implicit_blob_fallback_tuples===0&&E.every(e=>!e.origin||e.origin.identity.git_blob===e.after.git_blob||Array.isArray(e.source_to_current)));
  same("worker:manifest-selected",D.worker_source_manifest,R["fresh-worker-manifest"].identity);
  same("worker:capacity-peer-manifest",CAP.current_selected.worker_manifest,R["fresh-worker-manifest"].identity);
  same("worker:capacity-peer-body",CAP.current_selected.worker,pin(W.files["account_union.py"]));
  same("worker:whole-body-pin",R["fresh-worker"].identity,pin(W.files["account_union.py"]));
  need("worker:complete-source-restore-and-forward",R["fresh-worker"].raw.includes("original = migration.restore_edits(body, hunks)")&&R["fresh-worker"].raw.includes('need(L.forward(original, hunks) == body, "Source/current forward differs")'));
  same("worker:fixture-preserved",pin(W.files["test_checkpoint_output_accounting.py"]),D.main20_final_worker_route.retained_16_method_checkpoint_suite);
  same("worker:final-selection",D.main20_final_worker_route.selected_worker_manifest,R["fresh-worker-manifest"].identity);
  same("worker:capacity-selection",D.main20_final_worker_route.capacity_independent_SOURCE_review,R["capacity-independent-SOURCE-review"].identity);
  need("worker:old-intermediate-exact",A.worker_source_manifest.git_blob==="7f8d047b30f2c6008320329a486d82d39ddbe8d9"&&A.request_template.action==="prepare-unapplied-map");
  need("worker:new-action-explicit",D.request_template.action==="account-and-render"&&D.main20_final_worker_route.historical_action==="prepare-unapplied-map");
  const aReq=A.request_template,dReq=D.request_template;
  const reqDiff=[...new Set([...Object.keys(aReq),...Object.keys(dReq)])].filter(k=>stable(aReq[k])!==stable(dReq[k]));
  same("worker:only-request-action",reqDiff,["action"]);
  need("worker:final-action-independent-pending",D.main20_final_worker_route.final_action_independent_SOURCE_review===null&&D.main20_final_worker_route.final_action_independent_review_must_be_bound_before_final_INPUT===true);
  need("worker:no-controller-change",D.main20_final_worker_route.current_preparation_583907_unmodified===true);
  for(const key of ["source_manifest","source_review","input_review","interpreter","repository","repository_identity","output","output_parent_identity","execution_authority","input_root"])need("request:null:"+key,dReq[key]===null);
  for(const [k,v]of Object.entries(dReq.owner))need("request:owner-null:"+k,v===null);
  for(const key of ["new_ref","outer_observation_directory","transport_output"])need("request:transport-null:"+key,dReq.output_transport[key]===null);
  need("request:required-space-preserved",dReq.required_free_bytes===oldD.request_template.required_free_bytes&&dReq.required_free_bytes===1073741824);
  for(const [label,obj,keys]of [
    ["component",R.component.value,["actual_accounting","native_acceptance"]],
    ["plan",P.current_main20_append,["final_candidate","final_counts","actual_final_native","actual_final_accounting","actual_generated_map_identity","actual_generated_map_fit","actual_control","actual_authority","actual_runtime"]],
    ["DATA",D.main20_accounting_append,["final_candidate","final_counts","final_native","final_INPUT_review","final_authority","final_runtime","final_map","final_output_fit"]],
    ["route",D.main20_final_worker_route,["reserved_native31","reserved_docs32","final_candidate","final_counts","final_native","final_accounting","final_map_fit","actual_runtime"]],
    ["fit",F,["actual_accounting","actual_authority","actual_native","actual_runtime","output_map_retention_fit"]]
  ])for(const key of keys)need("unbound:"+label+":"+key,obj[key]===null);
  for(const [key,v]of Object.entries(R.recipe.value.actuals))need("recipe:actual-null:"+key,v===null);
  const projection=F.final_reserved_completion_projection;
  need("projection:lower-bounds-only",projection.minimum_components===34&&projection.minimum_aliases_if_each_reserved_slot_requires_one_additional_alias===132);
  for(const key of ["final_candidate","final_counts","final_input_aliases","final_input_bytes","final_map_bytes","final_native_acceptance","final_output_custody_fit","final_plan"])need("projection:unbound:"+key,projection[key]===null);
  need("reserved:empty31-32",projection.reserved_slots.length===2&&projection.reserved_slots.every(x=>x.actual===null)&&projection.reserved_slots.map(x=>x.slot).join(",")==="31,32");

  need("packet:exact-inline-and-external-count",I.source_packet.records===14&&I.source_packet.external_records.length===6);
  need("index:complete20roles",I.index.record_count===20&&I.index.inline_count===14&&I.index.external_count===6&&I.index.records.length===20);
  same("index:packet-pin",I.index.packet,I.source_packet.identity);
  for(let i=0;i<14;i++){
    const r=I.records[i],x=I.index.records.find(x=>x.role===r.role);
    need("index:inline:"+r.role+":present",!!x&&x.complete_inline===true);
    if(x){same("index:inline:"+r.role+":pin",x.identity,r.identity);
      same("index:inline:"+r.role+":location",x.location,{json_pointer:"/records/"+i+"/complete_utf8",packet:I.source_packet.identity});}
  }
  for(const r of I.source_packet.external_records){
    const x=I.index.records.find(x=>x.role===r.role);
    need("index:external:"+r.role+":present",!!x&&x.complete_inline===false);
    if(x)same("index:external:"+r.role+":pin",x.identity,r.identity);
  }
  same("index:complete-correspondence-pin",I.source_packet.external_records.find(x=>x.role==="complete-current-three-pair-correspondence").identity,I.correspondence_identity);
  same("Main20:accepted-source-manifest",R["Main20-independent-actual-review"].value.accepted_inputs.manifest,R["Main20-source-carrier"].identity);
  need("Main20:accepted-physical-scope",R["Main20-independent-actual-review"].value.status==="PASS_ACTUAL_PHYSICAL_COMPOSITION_ONLY");
  same("Main20:accepted-actual-subject",R["Main20-independent-actual-review"].value.subject,{...candidate,ordered_parents:M.required_ordered_parents});
  need("capacity:accepted-source-scope",CAP.status==="PASS_CURRENT_CAPACITY_SOURCE_ONLY");
  for(const e of E.filter(x=>x.retained_original))same("retained-original:"+e.path,e.retained_original,e.origin);
  const requests=[oldD.request_template,A.request_template,D.request_template];
  for(const [i,q]of requests.entries()){
    need("request:"+i+":genuine-fields-unbound",q.execution_authority===null&&q.source_manifest===null&&q.source_review===null&&q.input_review===null);
    need("request:"+i+":no-live-control",q.output_transport.new_ref===null&&Object.values(q.owner).every(v=>v===null));
  }
  same("capacity:worker-profile-three-limits",W.current_component_alias_capacity_successor.operative_changes,{MAX_COMPONENTS:{before:32,after:64,global_across_all_parts:true},worker_input_aliases:{before:128,after:256,strict_dict_unchanged:true},bootstrap_input_aliases:{before:128,after:256,positive_count_unchanged:true}});
  need("capacity:current-aliases-require-successor",130>128&&130<=256);
  need("capacity:reserved-future-lowerbound-not-fit",F.final_reserved_completion_projection.final_input_bytes===null&&F.final_reserved_completion_projection.final_output_custody_fit===null);

  const failures=checks.filter(c=>!c.pass);
  return {schema:"p196.independent.C34-main20-accounting-review-checks.v1",status:failures.length?"FAIL":"PASS",checks,failures,
    summary:{checks:checks.length,metadata_pairs:3,metadata_forward_spans:nForward,metadata_inverse_spans:nInverse,source_whole_pairs:2,source_UTF8_hunks:hunks,
      operations:39,additions:add,replacements:replace,deletions:0,original_entries:original,distinct_original_tuples:origins.size,authored_origin_null:authored,
      candidate,derived_files:36540,components:32,parts:31,aliases:130,operation_rows:18011,aggregate_input_bytes:sum,maximum_input_bytes:max,contexts:contexts.length,
      final_action_review_pending:true,actual_native:null,actual_accounting:null,actual_final_fit:null},
    observations:{metadata_pairs:pairObserved,source_rows:sourceRows,source_byte_pairs:byteResults,context_commits:contexts,selected_worker:R["fresh-worker"].identity}};
};