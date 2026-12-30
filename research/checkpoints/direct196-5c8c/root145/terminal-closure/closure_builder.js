"use strict";
function build(I){
  const pin=new Function(I.integrity.body+";return pin;")();
  const imports=function imports(body){let depth=0,out="",i=0;while(i<body.length){if(body.slice(i,i+2)==="/-"){depth++;out+="  ";i+=2;}else if(depth&&body.slice(i,i+2)==="-/"){depth--;out+="  ";i+=2;}else if(depth){out+=body[i]==="\n"?"\n":" ";i++;}else if(body.slice(i,i+2)==="--"){while(i<body.length&&body[i]!=="\n"){out+=" ";i++;}}else out+=body[i++];}if(depth)throw Error("Unterminated block comment");return [...out.matchAll(/^[ \t]*(?:public[ \t]+)?import[ \t]+([^\n]+)/gm)].flatMap(m=>m[1].trim().split(/\s+/));};
  const checks=[],need=(ok,id,detail)=>checks.push({id,pass:!!ok,detail});
  const eq=(a,b,id,detail)=>need(JSON.stringify(a)===JSON.stringify(b),id,detail);
  const wire=p=>({bytes:p.bytes,sha256:p.sha256,git_blob:p.blob});
  const sourcePath=m=>"sources/"+m.replace(/\./g,"/")+".lean.txt";
  const core="P196.DigitCarry.TerminalPrefixCylinderAncestry";
  const nine="P196.DigitCarry.TerminalNineGrowingCylinders";
  const third="P196.DigitCarry.TerminalSurvivingGrowthReturn";
  const oldPrefix="P196.DigitCarry.PrefixCylinderAncestry";
  const oldReceipt=I.original_receipts.prefix;
  const S=JSON.parse(I.env_s_plan.body);
  for(const[k,r]of Object.entries(I.original_receipts))eq(pin(r.body),r.pin,"receipt:"+k,"Exact original receipt bytes retained.");
  eq(pin(I.env_s_plan.body),I.env_s_plan.pin,"env_plan:identity","Exact immutable S plan body.");
  eq(I.pinned_main_commit,"6e62269ce52805b2d07a16b969c8595e7e585d03","pinned_main","No moving-main source selection.");
  eq(I.pinned_main_source_origin.commit.sha,I.pinned_main_commit,"pinned_main_commit_record","Original commit metadata bound.");
  eq(I.pinned_main_source_origin.commit.tree.sha,I.pinned_main_source_origin.root_tree.sha,"pinned_root_tree","Exact root tree linked to commit.");
  const leanEntry=I.pinned_main_source_origin.root_tree.tree.find(x=>x.path==="lean");
  eq(leanEntry.sha,I.pinned_main_source_origin.lean_tree_sha,"pinned_lean_tree","Exact lean subtree linked to root tree.");
  need(I.pinned_main_source_origin.lean_tree_was_untruncated,"pinned_lean_complete","The observed lean subtree response was untruncated.");
  const providers={};
  const fullInputs={};
  const expectedMap=Object.fromEntries(I.original_source_locator_rows.map(x=>[x.module,x.blob]));
  for(const[m,r]of Object.entries(I.actual_provider_sources)){
    eq(pin(r.body),r.pin,"source_pin:"+m,"Whole actual UTF-8 source matches bytes/SHA/Git.");
    const im=imports(r.body);need(im.every(x=>/^(P196\.[A-Za-z0-9_.]+|Std|Lean|Init)$/.test(x)),"imports:"+m,"Every import token belongs to the explicit project/runtime domains.");
    if(r.origin.kind==="original_receipt_source"){
      eq(r.pin.blob,expectedMap[m],"receipt_locator:"+m,"Exact source blob from the original receipt list.");
    }else{
      eq(r.origin.commit,I.pinned_main_commit,"source_commit:"+m,"Exact original baseline commit.");
      const node=I.pinned_main_source_origin.selected_source_entries.find(x=>"lean/"+x.path===r.origin.tree_path);
      need(!!node,"tree_path:"+m,"Selected pinned-main source path exists.");
      eq(node?.sha,r.pin.blob,"tree_blob:"+m,"Actual source blob equals its pinned tree entry.");
      eq(node?.size,r.pin.bytes,"tree_size:"+m,"Actual source byte count equals tree entry.");
      eq(node?.mode,"100644","tree_mode:"+m,"Source is an ordinary archived text file.");
    }
    providers[m]={
      module:m,imports:im,source:{...wire(r.pin),relative_path:sourcePath(m)},
      object:null,
      verification_status:"HISTORICAL_ACCEPTANCE_REPORTED_RAW_OBJECT_METADATA_UNOBSERVED",
      authority:{
        kind:"ORIGINAL_PREFIX_NATIVE_RECEIPT_AND_LITERAL_SOURCE_PROVENANCE",
        original_receipt:wire(oldReceipt.pin),
        historical_qualification:"Strict Lean4.19.0 warning-as-error compile; official same-object checker e11f65c651edd58d68ba260015d2bfde5102cd7f; separate imported 24-endpoint allowed-axiom audit for PrefixCylinderAncestry. Original receipt reports 22 unchanged local source/olean pairs.",
        qualification_scope:"Receipt-level historical authority for Prefix and its exact transitive source basis. No newly executed provider acceptance or individual object-pin reconstruction.",
        original_source_origin:r.origin,
        raw_object_pin:null,raw_object_access_this_task:false,canonical_object_pool_admission_claimed:false
      }
    };
    fullInputs[m]=r.body;
  }
  const targetRows={};
  for(const t of I.pending_target_inputs){
    for(const key of ["source","audit","imported_audit"])eq(pin(t[key].body),t[key].pin,"target_pin:"+t.module+":"+key,"Exact frozen selected target body.");
    const qs=[...t.imported_audit.body.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]);
    eq(qs.length,t.full_count,"target_query_count:"+t.module,"Separate imported audit has the declared endpoint count.");
    eq([...t.audit.body.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]),qs,"target_query_names:"+t.module,"Full and imported audits retain identical ordered names.");
    eq((t.audit.body.match(/^example /gm)||[]).length,t.full_count,"target_full_count:"+t.module,"Complete audit contains the expected full assertions.");
    eq(imports(t.audit.body),[t.module],"target_full_import:"+t.module,"Full audit imports only its exact target.");
    eq(imports(t.imported_audit.body),[t.module],"target_axiom_import:"+t.module,"Separate audit imports only its exact target.");
    const base=t.module.split(".").pop();
    targetRows[t.module]={
      module:t.module,imports:imports(t.source.body),
      source:{...wire(t.source.pin),relative_path:sourcePath(t.module)},
      audit:{...wire(t.audit.pin),relative_path:"audits/"+base+".full"+t.full_count+".audit.lean.txt"},
      imported_axiom_audit:{...wire(t.imported_audit.pin),relative_path:"audits/"+base+".imported"+t.full_count+".audit.lean.txt"},
      theorem_endpoints:qs,full_type_assertions:t.full_count,imported_axiom_queries:t.full_count,
      expanded_predicate_assertions:0,object:null,status:"SOURCE_ONLY_NATIVE_PENDING",
      peer_binding:t.peer,native_actions:0
    };
    fullInputs[t.module]=t.source.body;
  }
  eq(Object.keys(providers).length,22,"literal_closure_count","Actual minimal Prefix closure has 22 project modules including Prefix.");
  eq(Object.keys(providers).filter(m=>m!==oldPrefix).length,21,"literal_prefix_ancestor_count","The Prefix target itself has 21 reachable project ancestors in this exact source graph.");
  eq(targetRows[core].imports,[oldPrefix],"core_direct_import","Sole original Prefix import.");
  eq(targetRows[nine].imports,[core],"nine_direct_import","Sole pending TerminalPrefix import.");
  eq(targetRows[third].imports,[nine],"third_direct_import","Optional third target imports only pending TerminalNine.");
  function plan(label,pp,pend,targets,provenance){
    const records={...pp,...pend,...Object.fromEntries(targets.map(t=>[t.module,t]))};
    const graph=Object.fromEntries(Object.entries(records).map(([m,r])=>[m,r.imports]));
    const seen=new Set(),active=new Set(),order=[],standard=new Set();
    function visit(m){
      if(seen.has(m))return;
      if(active.has(m))throw Error("Cycle "+label+":"+m);
      if(!records[m])throw Error("Missing module "+label+":"+m);
      active.add(m);
      for(const d of graph[m])if(d.startsWith("P196."))visit(d);else standard.add(d);
      active.delete(m);seen.add(m);order.push(m);
    }
    for(const t of targets)visit(t.module);
    eq(seen.size,Object.keys(records).length,"minimal_reachability:"+label,"Every selected project module is reached from a target; no unused provider is inserted.");
    for(const [m,ds]of Object.entries(graph))for(const d of ds.filter(x=>x.startsWith("P196.")))
      need(order.indexOf(d)<order.indexOf(m),"topology:"+label+":"+m+"->"+d,"Every actual project import precedes its consumer.");
    return {
      schema:"p196.terminal.exact-source-dependency-plan.v1",status:"SOURCE_CLOSURE_FROZEN_NATIVE_NOT_RUN",label,
      providers:pp,pending_providers:pend,targets,graph,topological_order:order,
      standard_roots:[...standard].sort(),
      accepted_provider_count:Object.keys(pp).length,pending_provider_count:Object.keys(pend).length,
      target_count:targets.length,node_count:Object.keys(records).length,
      project_import_edges:Object.values(graph).flat().filter(x=>x.startsWith("P196.")).length,
      historical_authority_provenance:provenance,
      object_metadata_qualification:"Original terminal-provider raw object metadata is null. This source plan does not authorize provider rebuilding, replay, or canonical object-pool admission. Actual existing pairs must be bound by the execution owner.",
      native_actions:0,accepted_proof_replays:0,object_reads:0,provider_restorations:0,ref_actions:0
    };
  }
  const provenance={prefix_receipt:wire(I.original_receipts.prefix.pin),surviving_receipt:wire(I.original_receipts.surviving.pin),organized_main_commit:I.pinned_main_commit,reported_historical_pair_counts:{prefix:22,surviving:23},actual_minimal_prefix_module_count:22,prefix_ancestor_count_excluding_itself:21,qualification:"Original receipt counts are preserved verbatim and are not used to invent an extra import or missing object tuple."};
  const plans={};
  plans.core=plan("TerminalPrefix standalone",providers,{},[targetRows[core]],provenance);
  plans.nine=plan("TerminalNine standalone",providers,{[core]:targetRows[core]},[targetRows[nine]],provenance);
  plans.core_nine=plan("TerminalPrefix then TerminalNine fixed2",providers,{},[targetRows[core],targetRows[nine]],provenance);
  plans.extended_three=plan("Optional pending TerminalSurviving addendum",providers,{},[targetRows[core],targetRows[nine],targetRows[third]],provenance);
  const overlap=[],conflicts=[];
  for(const [m,r]of Object.entries(providers))if(S.providers[m]){
    const s=S.providers[m],sb=s.source.git_blob??s.source.blob;
    const sameSource=sb===r.source.git_blob&&s.source.sha256===r.source.sha256&&s.source.bytes===r.source.bytes;
    const sameImports=JSON.stringify(s.imports)===JSON.stringify(r.imports);
    const row={module:m,terminal_source:r.source,env_source:s.source,source_identity_equal:sameSource,literal_imports_equal:sameImports};
    overlap.push(row);if(!sameSource||!sameImports)conflicts.push(row);
    need(sameSource,"overlap_source:"+m,"Exact bytes/SHA/Git source identity.");
    need(sameImports,"overlap_imports:"+m,"Exact complete import list.");
  }
  const unionProviders={...S.providers};
  for(const [m,r]of Object.entries(providers))if(!unionProviders[m])unionProviders[m]=r;
  for(const [m,r]of Object.entries(S.providers))eq(unionProviders[m],r,"env_literal_row:"+m,"Entire existing Env provider row is preserved without schema or authority rewriting.");
  const unionProvenance={...provenance,env_s_plan:wire(I.env_s_plan.pin),env_provider_rows_literal:true,shared_provider_policy:"Retain the entire original Env row at the source-identical overlap. Null terminal-receipt object metadata remains unchanged in the standalone plans; no retrospective original-object pin is inferred."};
  if(!conflicts.length){
    plans.env_union=plan("Env S plus terminal fixed2 source-compatible union",unionProviders,S.pending_providers,[...S.targets,targetRows[core],targetRows[nine]],unionProvenance);
    plans.env_union_three=plan("Env S plus optional terminal fixed3 source-compatible union",unionProviders,S.pending_providers,[...S.targets,targetRows[core],targetRows[nine],targetRows[third]],unionProvenance);
  }
  const compatibility={env_s_plan:wire(I.env_s_plan.pin),overlap,conflicts,source_compatible:conflicts.length===0,env_existing_provider_count:Object.keys(S.providers).length,terminal_provider_count:Object.keys(providers).length,added_modules:Object.keys(providers).filter(m=>!S.providers[m]).sort(),union_historical_provider_count:Object.keys(unionProviders).length,terminal_original_raw_object_metadata_rows_null:Object.keys(providers).length,added_raw_object_metadata_rows_null:Object.keys(providers).filter(m=>!S.providers[m]).length,qualification:"Source/import compatibility only. Existing original gate qualifications remain literal; no runtime ABI or raw-object identity beyond provided metadata has been newly verified."};
  const failed=checks.filter(x=>!x.pass);
  return {plans,compatibility,checks,status:failed.length||conflicts.length?"FINDING":"PASS_EXACT_SOURCE_CLOSURE_RAW_OBJECT_METADATA_UNOBSERVED",passed:checks.length-failed.length,failed:failed.length,failures:failed};
}
if(typeof module!=="undefined")module.exports={build};
