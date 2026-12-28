"use strict";
module.exports=function reviewCompatibility(input,hashText,helpers){
 const checks=[],refs=new Map(input.references.map(r=>[r.id,r]));
 function check(group,id,condition,evidence){checks.push({group,id,pass:condition===true,evidence:evidence??null});}
 function R(id){const r=refs.get(id);if(!r)throw new Error("Missing whole reference "+id);return r;}
 function T(id){return R(id).text;}
 function J(id){return JSON.parse(T(id));}
 function eq(a,b){return JSON.stringify(a)===JSON.stringify(b);}
 function pin(a,b){return ["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);}
 function imports(s){return [...s.matchAll(/^import ([A-Za-z0-9_.]+)\s*$/gm)].map(m=>m[1]);}
 const core="b749926e864b8a74ee7ebccce945805059757622",binding="f7d1384c69a16dc2e49cebdb87dbab0b39aefd6c",author="a06aa6ad6916099b034a8432ba4cb87aaa2bbaf0",final="e5a725d8fbe9632729a78bf8335f685d234fbc43";
 const prefix="research/checkpoints/actual196-return-supplier-by-cases-compatibility-repair";
 const expected=[
  {short:"ZeroArmIncomingObstructions",old:"7dbeb94dc9c88600beb1f6dedf73326c6eda8062",declarations:19,frames:1,bytes:13079,delta:42,ep:5,changed:[["actual196_ten_thirteen_zero_arm_selector","b = c","hneq",2,"public"]]},
  {short:"ZeroArmHighSecondChainObstruction",old:"52b3f378f8e5dbf507dbbb3ea7f7a0ece4ad601f",declarations:40,frames:8,bytes:29532,delta:414,ep:5,changed:[["incoming_ten_thirteen_five_eleven","carry p L = 0","hnot",4,"hng"],["incoming_five_six_twelve_fifteen","carry p L = 0","hnot",4,"hng"],["incoming_two_thirteen_five_seventeen","carry p L = 0","hnot",4,"hng"],["incoming_ten_thirteen_fourteen_bound","carry p L = 0","hnot",4,"hng"],["incoming_five_six_seventeen_bound","carry p L = 0","hnot",4,"hng"],["incoming_two_thirteen_eight_bound","carry p L = 0","hnot",4,"hng"],["actual196_ten_thirteen_j_one_selector","c ≤ b","hnot",2,"public"],["actual196_ten_thirteen_correlated_bits_zero","b = 0","hnot",4,"hb0"]]},
  {short:"OneFiveTwelveNineIncoming",old:"34b1fd2a7adeca7856b012feb4fecd854cef9a63",declarations:14,frames:1,bytes:11364,delta:46,ep:1,changed:[["one_five_twelve_nine_width_eight","8 ≤ W","hsmall",2,"public"]]}
 ];
 for(const r of input.references){const h=hashText(r.text);for(const k of ["bytes","sha256","git_blob"])check("shared","whole_reference:"+r.id+":"+k,h[k]===r.pin[k]);check("shared","ordinary_reference:"+r.id,typeof r.text==="string"&&typeof r.url==="string"&&(!r.commit||/^[0-9a-f]{40}$/.test(r.commit)));}
 check("shared","unique_reference_ids",refs.size===input.references.length);
 const actual=J("binding/binding/ACTUAL_SOURCE_BINDING.json"),delta=J("core/REPAIR_DELTA.json"),inventory=J("core/PUBLIC_API_INVENTORY.json"),original=J("core/ORIGINAL_AUTHORITY.json");
 const coreMeta=J("actual/coreCommit"),bindingMeta=J("actual/bindingCommit"),authorMeta=J("actual/authorCommit"),finalMeta=J("actual/finalCommit");
 check("shared","core_actual_identity",coreMeta.sha===core&&coreMeta.tree.sha==="cf7490191b71a6a216772398a83123c8359fca76"&&coreMeta.parents.length===1&&coreMeta.parents[0].sha==="b737e64436bb49a1fc829f98173b4a6eb65cc30b");
 check("shared","binding_actual_parent",bindingMeta.sha===binding&&bindingMeta.parents.length===1&&bindingMeta.parents[0].sha===core);
 check("shared","author_actual_parent",authorMeta.sha===author&&authorMeta.parents.length===1&&authorMeta.parents[0].sha===binding);
 check("shared","receipt_actual_parent",finalMeta.sha===final&&finalMeta.parents.length===1&&finalMeta.parents[0].sha===author&&finalMeta.tree.sha==="5e78018108d8987592808f4b0f0df52fbfb000ca");
 check("shared","binding_core_identity",actual.source_commit===core&&actual.source_tree===coreMeta.tree.sha&&actual.source_prefix===prefix);
 let tree=coreMeta.tree.sha;
 actual.actual_path_chain.forEach((p,i)=>{const got=J("actual/core_path/"+i),entry=got.tree.find(e=>e.path===p.part);check("shared","actual_path:"+i,got.sha===tree&&p.tree===tree&&entry?.sha===p.entry.sha&&entry?.type==="tree");tree=entry.sha;});
 const coreTree=J("actual/core_subtree"),leaves=coreTree.tree.filter(e=>e.type==="blob");
 check("shared","actual_subtree_identity",coreTree.sha===tree&&tree===actual.source_subtree&&coreTree.truncated===false&&leaves.length===11);
 for(const leaf of leaves)check("shared","actual_core_leaf:"+leaf.path,hashText(T("core/"+leaf.path)).git_blob===leaf.sha&&hashText(T("core/"+leaf.path)).bytes===leaf.size);
 const manifest=J("core/CORE_MANIFEST.json");
 for(const entry of manifest.files)check("shared","core_manifest:"+entry.path,pin(hashText(T("core/"+entry.path)),entry));
 check("shared","ten_frames",delta.frame_count===10&&delta.frames.length===10&&delta.modules.length===3);
 check("shared","three_originals",original.originals.length===3);
 const summaries=[];
 for(const e of expected){
  const g=e.short,old=T("before/"+g+"/source"),src=T("core/sources/"+g+".lean.txt"),audit=T("before/"+g+"/audit"),copy=T("core/audits/"+g+".lean.txt"),oldApi=J("before/"+g+"/api"),api=J("binding/binding/"+g+"/API_BINDINGS.json"),genuine=J("before/"+g+"/genuine"),module="P196.Actual196NongrowthAdjacency."+g;
  const frames=delta.frames.filter(f=>f.short===g),dm=delta.modules.find(m=>m.module===module),b=actual.modules.find(m=>m.module===module),origin=original.originals.find(m=>m.module===module);
  const beforeDecls=helpers.declarations(old),afterDecls=helpers.declarations(src),publicDecls=afterDecls.filter(d=>!d.private&&d.kind==="theorem"),endpoints=publicDecls.map(d=>module+"."+d.name),examples=helpers.auditExamples(audit);
  check(g,"frame_count",frames.length===e.frames&&dm.frame_count===e.frames);
  check(g,"whole_before_pin",pin(hashText(old),dm.before)&&dm.before.commit===e.old);
  check(g,"whole_current_pin",pin(hashText(src),dm.after)&&hashText(src).bytes===e.bytes);
  check(g,"byte_delta",hashText(src).bytes-hashText(old).bytes===e.delta&&dm.byte_delta===e.delta);
  check(g,"original_audit_authority",origin.audit.commit===e.old&&dm.audit_origin.commit===e.old&&pin(hashText(audit),origin.audit));
  check(g,"literal_audit_copy",copy===audit&&b.audit_origin===e.old&&b.audit.path===R("before/"+g+"/audit").path);
  check(g,"current_source_binding",b.source_origin===core&&b.source.path===R("core/sources/"+g+".lean.txt").path&&pin(b.source,hashText(src)));
  check(g,"imports_literal",eq(imports(src),imports(old))&&eq(api.direct_imports,imports(src)));
  check(g,"namespace_literal",eq(src.match(/^namespace .+$/gm),old.match(/^namespace .+$/gm))&&src.includes("namespace "+module));
  check(g,"options_literal",eq(src.match(/^set_option .+$/gm),old.match(/^set_option .+$/gm)));
  check(g,"print_commands_literal",eq(src.match(/^#print axioms .+$/gm),old.match(/^#print axioms .+$/gm)));
  check(g,"no_by_contra_current",!/\bby_contra\b/.test(src));
  check(g,"no_new_execution_or_admission_commands",eq(src.match(/^#(?:eval|reduce|check|print).+$/gm),old.match(/^#(?:eval|reduce|check|print).+$/gm)));
  let forward=old;
  for(const f of [...frames].sort((a,b)=>b.start_utf16_before-a.start_utf16_before)){
   check(g,"frame_before_position:"+f.proof,old.slice(f.start_utf16_before,f.start_utf16_before+f.before.length)===f.before);
   forward=forward.slice(0,f.start_utf16_before)+f.after+forward.slice(f.start_utf16_before+f.before.length);
  }
  check(g,"whole_forward_exact",forward===src);
  let reverse=src;
  for(const f of [...frames].sort((a,b)=>b.start_utf16_after-a.start_utf16_after)){
   check(g,"frame_after_position:"+f.proof,src.slice(f.start_utf16_after,f.start_utf16_after+f.after.length)===f.after);
   reverse=reverse.slice(0,f.start_utf16_after)+f.before+reverse.slice(f.start_utf16_after+f.after.length);
  }
  check(g,"whole_inverse_exact",reverse===old);
  check(g,"declaration_count",beforeDecls.length===e.declarations&&afterDecls.length===e.declarations);
  check(g,"same_declaration_order",eq(beforeDecls.map(d=>[d.name,d.private,d.kind]),afterDecls.map(d=>[d.name,d.private,d.kind])));
  let unchanged=0,unchangedPublic=0;
  for(let i=0;i<beforeDecls.length;i++){
   const x=beforeDecls[i],y=afterDecls[i],changed=e.changed.some(c=>c[0]===x.name);
   check(g,"literal_header:"+x.name,x.header===y.header);
   if(!changed){check(g,"literal_other_declaration:"+x.name,x.text===y.text);unchanged++;if(!x.private)unchangedPublic++;}
  }
  for(const [proof,goal,hypothesis,indentN,scope] of e.changed){
   const f=frames.find(x=>x.proof===proof),indent=" ".repeat(indentN),expectedAfter=indent+"by_cases "+hypothesis+" : "+goal+"\n"+indent+"· exact "+hypothesis+"\n"+indent+"apply False.elim\n";
   const x=beforeDecls.find(x=>x.name===proof),y=afterDecls.find(x=>x.name===proof);
   check(g,"same_proposition_wrapper:"+proof,f.goal===goal&&f.hypothesis===hypothesis&&f.before===indent+"by_contra "+hypothesis+"\n"&&f.after===expectedAfter);
   check(g,"frame_pin_before:"+proof,pin(hashText(f.before),f.before_pin));
   check(g,"frame_pin_after:"+proof,pin(hashText(f.after),f.after_pin));
   check(g,"frame_inside_named_declaration:"+proof,f.start_utf16_before>x.assign&&f.start_utf16_before<x.end&&f.start_utf16_after>y.assign&&f.start_utf16_after<y.end);
   check(g,"literal_contradiction_tail:"+proof,old.slice(f.start_utf16_before+f.before.length,x.end)===src.slice(f.start_utf16_after+f.after.length,y.end));
   check(g,"literal_prior_body:"+proof,old.slice(x.assign+2,f.start_utf16_before)===src.slice(y.assign+2,f.start_utf16_after));
   check(g,"exact_original_line:"+proof,old.slice(0,f.start_utf16_before).split("\n").length===f.original_line);
   const goalMatches=scope==="public"?x.header.trim().endsWith(goal):old.slice(x.start,f.start_utf16_before).endsWith("  have "+scope+" : "+goal+" := by\n");
   check(g,"actual_goal_matches_wrapper:"+proof,goalMatches);
  }
  check(g,"unchanged_other_count",unchanged===e.declarations-e.frames);
  check(g,"all_public_endpoint_counts",endpoints.length===e.ep&&api.full_endpoint_count===e.ep&&api.explicit_imported_types===e.ep&&examples.length===e.ep);
  for(const field of ["source_origin","source_origin_commit","source_snapshot"])if(field in api)check(g,"current_api_origin:"+field,api[field]===core);
  for(const field of ["audit_origin","audit_origin_commit","audit_snapshot"])if(field in api)check(g,"current_audit_origin:"+field,api[field]===e.old);
  check(g,"current_api_file_pins",pin(api.source,hashText(src))&&pin(api.audit,hashText(audit))&&api.source.path===b.source.path&&api.audit.path===b.audit.path);
  for(const field of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"]){check(g,"current_full_map_unchanged:"+field,eq(api[field],oldApi[field]));check(g,"historical_genuine_full_map:"+field,eq(genuine[field],oldApi[field]));}
  check(g,"historical_genuine_not_replayed",genuine.status==="SOURCE_API_PASS_NATIVE_PENDING"&&genuine.native_acceptance!==true);
  for(let i=0;i<endpoints.length;i++){
   const ep=endpoints[i],d=publicDecls[i],a=examples[i],raw=d.raw_type,args=api.argument_order[ep];
   check(g,"raw_public_exact:"+ep,raw===api.raw_public_types[ep]);
   check(g,"raw_audit_exact:"+ep,a.raw===api.raw_expanded_types[ep]&&a.raw===raw);
   check(g,"full_public_trim:"+ep,raw.trim()===api.full_public_types[ep]);
   check(g,"full_audit_trim:"+ep,a.raw.trim()===api.full_expanded_types[ep]);
   const words=a.body.trim().replace(/^by\s+exact\s+/,"").split(/\s+/);
   check(g,"full_explicit_caller:"+ep,words[0]===ep&&eq(words.slice(1,args.length+1),args)&&api.explicit_argument_counts[ep]===args.length);
   check(g,"source_print:"+ep,src.split("\n").filter(l=>l==="#print axioms "+ep).length===1);
   check(g,"audit_print:"+ep,audit.split("\n").filter(l=>l==="#print axioms "+ep).length===1);
  }
  summaries.push({module,short:g,source_bytes:hashText(src).bytes,audit_bytes:hashText(audit).bytes,declarations:e.declarations,changed_proof_declarations:e.frames,unchanged_declarations:unchanged,unchanged_public_declarations:unchangedPublic,public_endpoints:e.ep,byte_delta:e.delta,imports:imports(src),endpoints,raw_type_bytes:endpoints.map(ep=>hashText(api.raw_public_types[ep]).bytes),caller_counts:endpoints.map(ep=>api.explicit_argument_counts[ep])});
 }
 check("shared","total_headers73",summaries.reduce((n,x)=>n+x.declarations,0)===73);
 check("shared","total_other_bodies63",summaries.reduce((n,x)=>n+x.unchanged_declarations,0)===63);
 check("shared","total_public11",summaries.reduce((n,x)=>n+x.public_endpoints,0)===11);
 check("shared","total_delta502",summaries.reduce((n,x)=>n+x.byte_delta,0)===502);
 const byModule=new Map(summaries.map(s=>[s.module,s]));
 check("shared","same_core_supplier_join",byModule.get("P196.Actual196NongrowthAdjacency.ZeroArmHighSecondChainObstruction").imports.includes("P196.Actual196NongrowthAdjacency.ZeroArmIncomingObstructions")&&actual.modules.every(m=>m.source_origin===core));
 const authorReport=J("author/author_checks/AUTHOR_REPORT.json"),receipt=J("author/author_checks/PUBLICATION_READBACK.json"),authorInputManifest=J("author/author_checks/INPUTS_MANIFEST.json");
 check("shared","author_not_independent",authorReport.status==="SOURCE_AUTHOR_PASS_GENUINE_NATIVE_PENDING"&&authorReport.author==="native117");
 check("shared","author_counts_attributed_only",authorReport.checks.fresh_source===475&&authorReport.checks.failed===0&&receipt.reproduction.checks===475&&receipt.reproduction.failed===0);
 const authorInputText=authorInputManifest.parts.map((p,i)=>{const body=T("author/author_checks/"+p.name);check("shared","author_fragment_pin:"+p.name,pin(hashText(body),p));const fragment=JSON.parse(body);check("shared","author_fragment_index:"+p.name,fragment.index===i+1);return fragment.text;}).join("");
 check("shared","complete_author_input_pin",pin(hashText(authorInputText),authorInputManifest.raw_input_pin));
 check("shared","originals_not_in_native_base_claim",input.native_acceptance===false&&input.old_proof_replays===0&&input.old_scalar_suites===0);
 const groups={};for(const c of checks){groups[c.group]??={checks_passed:0,checks_failed:0};groups[c.group][c.pass?"checks_passed":"checks_failed"]++;}
 return{schema:"p196-independent-three-supplier-compatibility-checks-v1",status:checks.every(c=>c.pass)?"PASS":"FAIL",checks_passed:checks.filter(c=>c.pass).length,checks_failed:checks.filter(c=>!c.pass).length,groups,summaries,checks,author_suite_executions:0,old_proof_suites:0,old_scalar_suites:0,native_acceptance:false};
};
