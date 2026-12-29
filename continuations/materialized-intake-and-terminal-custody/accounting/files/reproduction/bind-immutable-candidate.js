return function bind(H,E,I){
 const J=JSON.stringify,eq=(a,b)=>J(a)===J(b),ck=E.ck,pin=x=>H.pin(x);
 const C=JSON.parse(I.component),P=JSON.parse(I.plan),D=JSON.parse(I.DATA),X=JSON.parse(I.contexts),R=JSON.parse(I.selector),B=JSON.parse(I.baselineDATA),oldFit=JSON.parse(I.fit);
 ck("exact unbound component",pin(I.component).git_blob==="d7a73a1ca03d40103441201f8890c0862c45b762");
 ck("exact unbound plan and DATA",pin(I.plan).git_blob==="58f49b08049c63ccce1b5ba3427150dcef23a550"&&pin(I.DATA).git_blob==="084c902069e63cd530508b4e7f7670b5b8fbe88f");
 ck("exact candidate provider",R.candidate.commit==="b3abd19b1bfc7feceda2fcdf5bc63a598e6e3325"&&R.candidate.tree==="bbc008045d79104b3462f70537687f0f1758399d"&&R.provider.parsed.sha===R.candidate.commit&&R.provider.parsed.tree.sha===R.candidate.tree);
 ck("exact ordered actual parents",eq(R.ordered_parents,["4b98d64a776f183dc4d5737efcc03f1ccb3879ac","7f5b07e918a796f320152df49987aa22bf8cdeca"])&&eq(R.provider.parsed.parents.map(x=>x.sha),R.ordered_parents));
 ck("actual acceptance remains null",R.independent_actual_review===null&&R.Root_actual_adoption===null&&R.actual_map===null);
 ck("exact Root source join",pin(I.RootSource).git_blob==="0ed15090cdb0c1da6d21bcbdbff122da77abf2a9"&&(p=>["bytes","sha256","git_blob"].every(k=>R.Root_SOURCE[k]===p[k]))(pin(I.RootSource)));
 const status="INERT_C51_MAIN34_IMMUTABLE_CANDIDATE_SELECTED_ACTUAL_ADOPTION_PENDING";
 function literals(raw,role,replacements){
  const before=raw,forward=[];
  for(const [label,old,next]of replacements){
   ck(role+"/"+label+"/nontrivial",typeof old==="string"&&old!==next&&old.length>0);
   const at=raw.indexOf(old);ck(role+"/"+label+"/unique",at>=0&&raw.indexOf(old,at+old.length)<0);
   forward.push({path:label,offset_utf8:H.utf8(raw.slice(0,at)).length,before:old,after:next});
   raw=raw.slice(0,at)+next+raw.slice(at+old.length);
  }
  return E.verifyPair({role,unit:"UTF8 bytes; exact bounded metadata literal substitutions",before:{identity:pin(before),complete_utf8:before},after:{identity:pin(raw),complete_utf8:raw},forward,inverse:[...forward].reverse().map(h=>({...h,before:h.after,after:h.before}))});
 }
 const formatted=x=>J(x,null,2).replace(/\n/g,"\n  ");
 const sc={...C.source_context,physical_Root_SOURCE:pin(I.RootSource),observed_candidate:R.candidate,candidate_selector_observation:pin(I.selector)};
 const component=literals(I.component,"C51-immutable-candidate-component",[["status",J(C.status),J(status)],["source_context",formatted(C.source_context),formatted(sc)]]);
 const contextStatus="INERT_C51_IMMUTABLE_CANDIDATE_SELECTED_COMPLETE_MAP_HISTORY_UNBOUND";
 const contexts=literals(I.contexts,"C51-immutable-candidate-contexts",[["status",J(X.status),J(contextStatus)],["bootstrap_candidate",'"bootstrap_candidate": null','"bootstrap_candidate": '+formatted(R.candidate)]]);
 const xa=JSON.parse(contexts.after.complete_utf8);
 ck("exact context union bound",!xa.current_bootstrap_fixed_commits.includes(R.candidate.commit)&&xa.current_bootstrap_fixed_commits.length===24&&new Set([...xa.current_bootstrap_fixed_commits,R.candidate.commit]).size===25);
 const append={...P.current_main34_append,component:component.after.identity,context_domains:contexts.after.identity,candidate:R.candidate,physical_Root_SOURCE:pin(I.RootSource),actual_selector_observation:pin(I.selector),physical_ACTUAL:null,physical_independent_ACTUAL:null,physical_Root_adoption:null};
 const pe=E.edit(I.plan,"C51-immutable-candidate-plan");pe.replace(["status"],status);pe.replace(["candidate"],R.candidate);pe.replace(["parts"],[...P.parts.slice(0,-1),component.after.identity]);pe.replace(["current_main34_append"],append);const plan=pe.finish();
 const aliases=E.clone(B.request_template.inputs);
 for(const z of[plan.after.identity,component.after.identity,P.current_main34_append.physical_overlay]){ck("selected new alias "+z.git_blob,!Object.hasOwn(aliases,z.git_blob));aliases[z.git_blob]={file:"objects/"+z.git_blob+".json",identity:z};}
 const de=E.edit(I.DATA,"C51-immutable-candidate-DATA");de.replace(["status"],status);de.replace(["candidate"],R.candidate);de.replace(["source_plan"],plan.after.identity);de.replace(["request_template","candidate"],R.candidate);de.replace(["request_template","plan"],plan.after.identity);de.replace(["request_template","inputs"],aliases);de.replace(["main34_accounting_append"],{...append,current_plan:plan.after.identity});const data=de.finish();
 const ca=JSON.parse(component.after.complete_utf8),pa=JSON.parse(plan.after.complete_utf8),da=JSON.parse(data.after.complete_utf8);
 ck("all611 entries remain literal",eq(ca.components,C.components));
 ck("all47 baseline parts remain literal",eq(pa.parts.slice(0,47),P.parts.slice(0,47))&&pa.parts.length===48);
 for(const [key,value]of Object.entries(B.request_template.inputs))ck("baseline alias literal "+key,eq(da.request_template.inputs[key],value));
 ck("no own unbound draft aliases remain selected",!Object.hasOwn(aliases,pin(I.component).git_blob)&&!Object.hasOwn(aliases,pin(I.plan).git_blob));
 ck("current reader unchanged",eq(pa.current_reader_selection,P.current_reader_selection)&&eq(da.current_reader_selection,D.current_reader_selection)&&eq(pa.required_runtime_source_contexts,P.required_runtime_source_contexts)&&eq(da.worker_source_manifest,D.worker_source_manifest));
 ck("counts unchanged",eq(pa.counts,P.counts));
 ck("all final and actual controls stay null",append.physical_Root_adoption===null&&append.physical_independent_ACTUAL===null&&append.physical_ACTUAL===null&&append.final_candidate===null&&append.final_INPUT===null&&append.authority===null&&append.actual_map===null&&append.actual_runtime===null&&da.request_template.execution_authority===null);
 const sizes=Object.values(aliases).map(x=>x.identity.bytes),sum=sizes.reduce((a,b)=>a+b,0),maximum=Math.max(...sizes);
 const fit={...oldFit,status:"INERT_SELECTED_INPUTS_WITH_IMMUTABLE_CANDIDATE_ACTUAL_ADOPTION_PENDING",total_declared_bytes:sum,maximum_declared_input_bytes:maximum,incremental_declared_bytes:sum-Object.values(B.request_template.inputs).reduce((n,x)=>n+x.identity.bytes,0),bootstrap_candidate:R.candidate,context_domains:contexts.after.identity,actual_selector_observation:pin(I.selector),physical_Root_SOURCE:pin(I.RootSource),physical_ACTUAL:null,physical_independent_ACTUAL:null,physical_Root_adoption:null,current_component:component.after.identity,current_plan:plan.after.identity,current_DATA:data.after.identity};
 ck("177 aliases and exact selected input bounds",Object.keys(aliases).length===177&&sum<=335544320&&maximum<=33554432);
 return{component,contexts,plan,data,fit,checks:E.checks,correspondence:{schema:"p196.accounting.C51.immutable-candidate-binding-correspondence.v1",pairs:[component,contexts,plan,data],forward_spans:[component,contexts,plan,data].reduce((n,p)=>n+p.forward.length,0),inverse_spans:[component,contexts,plan,data].reduce((n,p)=>n+p.inverse.length,0)}};
};