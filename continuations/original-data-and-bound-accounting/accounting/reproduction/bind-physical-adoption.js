return function bindC51PhysicalAdoption(H,E,I){
 const J=JSON.stringify,eq=(a,b)=>J(a)===J(b),clone=x=>JSON.parse(J(x)),ck=E.ck;
 const canon=p=>({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256}),samePin=(a,b)=>eq(canon(a),canon(b));
 const expect={
 component:["0cbd3b70ba0eb6d31e562c2e4ab13a12368a231c",727418,"1422dc19e245169f991c571205d06780b920dcdce07a8ece26546da6d79b37ba"],
 plan:["69e6a961d114858f9b354cbfa37b154fa7814e5b",497057,"1df42f91551203dc53dfccf270864a5246497f9bf4f57786b806c2adb8782fed"],
 DATA:["342f5f547b0921d2e16cf4c05925fa2f80c11d4d",328985,"521edf09ea16f1472c9b3d248cd9fc30a084b1ad94640ab42c83624dced46e04"],
 fit:["b22f7ffca66038ebfbd79efbe4fe8c5533f28897",3132,"675158643240c041de86fdfd951d6189eba09a911f896bb1024ab777857185c2"],
 contexts:["2bbe70a80fced6d7092605aedc27b36ca26d121e",105523,"f59df9df0a9c75ed71180c6c13aeae2338af67e83496863bc30f9847fbe0721d"],
 baselinePlan:["5c8b783d00ceaec7d96107c7e7aa773577cf8956",491592,"b6ece221d76b97423c2b5cf07cf43ae70c9de6addd64a3f4ada89592d22ef059"],
 baselineDATA:["314e15ff76c580ca41fc5dc40b615c8d17bc245e",322703,"2cfecc0c5750fa7e3d01d7db8beb7fcfad9372c148380a83940b814c3a751912"],
 guidance:["3f2bcd0e04c4723be201737a4ad4c73285c9c4c8",5220,"d27652566ec9fbf1ac0bf3cb969dd80fa8bb58fc8ef23e5e82621ff463b7586d"],
 RootApproval:["51dbd13f0792ab7c0cd2c1de3e1d526c09fa93e3",10805,"940ad477bc92b05ddabe9ec719f6fb397a6974c80ac0806fe043528835c3ac0d"],
 physicalActual:["5af6eb201e445bb5e30bf9522295279c5d93cb66",190866,"0c14a852bd604949025c82ea07439a840cb29e3acff1df91cad22eafb8d466bd"],
 physicalPeer:["d75389a4b8e56d95d21355c609cdd8e6a85bb469",7970,"9fbda28b519ae9bbaae1ac58eb16c181b8e779a01ae9912efa58c4c98d6671fb"],
 physicalAdoption:["447fd8901f2bd02c70001f6813c5e048bec2ed23",4971,"bc650d24d9731dd0203ee07bee742b4b4db1a73790dd864d2d4c625f1d71f4b0"]
 };
 for(const[k,t]of Object.entries(expect))ck("exact complete input/"+k,typeof I[k]==="string"&&samePin(H.pin(I[k]),{git_blob:t[0],bytes:t[1],sha256:t[2]}));
 const C=JSON.parse(I.component),P=JSON.parse(I.plan),D=JSON.parse(I.DATA),F=JSON.parse(I.fit),X=JSON.parse(I.contexts),BP=JSON.parse(I.baselinePlan),BD=JSON.parse(I.baselineDATA),G=JSON.parse(I.guidance),Q=JSON.parse(I.RootApproval),A=JSON.parse(I.physicalActual),R=JSON.parse(I.physicalPeer),T=JSON.parse(I.physicalAdoption);
 const candidate={commit:"b3abd19b1bfc7feceda2fcdf5bc63a598e6e3325",tree:"bbc008045d79104b3462f70537687f0f1758399d"},parents=["4b98d64a776f183dc4d5737efcc03f1ccb3879ac","7f5b07e918a796f320152df49987aa22bf8cdeca"];
 const evidence={physical_ACTUAL:H.pin(I.physicalActual),physical_independent_ACTUAL:H.pin(I.physicalPeer),physical_Root_adoption:H.pin(I.physicalAdoption)};
 ck("exact existing C51 source approval",Q.status==="ACCEPT_INERT_SOURCE_PENDING_PHYSICAL_BINDING_AND_RUNTIME"&&Q.SOURCE.git_blob==="960a0560ddf348e8da9451fe829bf1be6c109c54"&&samePin(Q.binding_guidance,H.pin(I.guidance)));
 ck("existing accepted guidance pins",samePin(G.current_inputs.component,H.pin(I.component))&&samePin(G.current_inputs.plan,H.pin(I.plan))&&samePin(G.current_inputs.DATA,H.pin(I.DATA)));
 ck("exact evidence identity joins",samePin(T.Root_actual_evidence,evidence.physical_ACTUAL)&&samePin(T.independent_actual_review,evidence.physical_independent_ACTUAL)&&samePin(G.genuine_evidence.Root_adoption,evidence.physical_Root_adoption)&&samePin(Q.physical_join.candidate.root_adoption,evidence.physical_Root_adoption));
 for(const[name,o]of [["Root ACTUAL",A],["independent ACTUAL",R.actual],["Root adoption",T]])ck(name+"/exact candidate and parents",o.commit===candidate.commit&&o.tree===candidate.tree&&eq(o.ordered_parents,parents));
 for(const[name,o]of [["Root ACTUAL",A],["independent ACTUAL",R],["Root adoption",T]])ck(name+"/exact source",samePin(o.SOURCE,C.source_context.SOURCE));
 ck("exact Root SOURCE joins",samePin(A.Root_SOURCE,C.source_context.physical_Root_SOURCE)&&samePin(R.Root_independent_SOURCE,A.Root_SOURCE)&&samePin(T.Root_independent_SOURCE,A.Root_SOURCE));
 ck("independent actual PASS only",R.decision==="PASS_EXACT_ACTUAL_PHYSICAL_COMPOSITION_ONLY"&&R.verification.failed===0&&R.boundaries.native_acceptance===false&&R.boundaries.Root_adoption===null);
 ck("genuine Root physical adoption only",T.issuer==="/root"&&T.organizer_id===301&&T.decision==="ADOPT_EXACT_PHYSICAL_CANDIDATE_PENDING_FINAL_ACCOUNTING_NATIVE_AND_REPOSITORY_GATES"&&T.actual_accounting===null&&T.native_acceptance===false&&T.main_updated===false);
 ck("exact actual physical delta",A.operations===611&&A.new_leaves===610&&A.derived_total_files===41164&&R.verification.all_selected_actual_leaf_operations===611&&R.physical_scope.ADD===610&&R.physical_scope.MODIFY===1&&R.physical_scope.DELETE===0&&T.verification.operations===611&&T.verification.ADD===610&&T.verification.MODIFY===1&&T.verification.DELETE===0&&T.derived_files===41164);
 ck("exact existing candidate selected",eq(C.source_context.observed_candidate,candidate)&&eq(P.candidate,candidate)&&eq(D.candidate,candidate)&&eq(D.request_template.candidate,candidate)&&eq(G.selected_candidate,candidate));
 for(const k of Object.keys(evidence))ck("author-time evidence null/"+k,C.source_context[k]===null&&P.current_main34_append[k]===null&&D.main34_accounting_append[k]===null&&F[k]===null);
 ck("no new executable binding",D.request_template.action==="account-and-render"&&D.request_template.execution_authority===null&&Q.actual_binding===null&&Q.actual_runtime===null);
 const status="INERT_C51_MAIN34_PHYSICAL_ADOPTION_BOUND_ACCOUNTING_RUNTIME_PENDING";
 function literals(raw,role,ops){
  const before=raw,forward=[];
  for(const[label,old,next]of ops){
   const at=raw.indexOf(old);ck(role+"/"+label+"/unique exact preimage",old.length>0&&old!==next&&at>=0&&raw.indexOf(old,at+old.length)<0);
   forward.push({path:label,offset_utf8:H.utf8(raw.slice(0,at)).length,before:old,after:next});
   raw=raw.slice(0,at)+next+raw.slice(at+old.length);
  }
  return E.verifyPair({role,unit:"UTF8 bytes; sequential exact literal substitutions",before:{identity:H.pin(before),complete_utf8:before},after:{identity:H.pin(raw),complete_utf8:raw},forward,inverse:[...forward].reverse().map(h=>({...h,before:h.after,after:h.before}))});
 }
 const indent=(x,n)=>J(x,null,2).replace(/\n/g,"\n"+" ".repeat(n));
 const componentOps=[["/status",J(C.status),J(status)],...Object.entries(evidence).map(([k,p])=>["/source_context/"+k,J(k)+": null",J(k)+": "+indent(p,4)])];
 const oldTail="Actual candidate binding and complete map/history/runtime fit remain separate.",newTail="Physical adoption is bound to the exact Main34 candidate; complete map/history/runtime fit remains separate.";
 ck("exact qualification tail",C.qualification.endsWith(oldTail));
 componentOps.push(["/qualification",oldTail,newTail]);
 const component=literals(I.component,"C51-physical-adoption-component",componentOps);
 const append={...P.current_main34_append,component:component.after.identity,...evidence};
 const pe=E.edit(I.plan,"C51-physical-adoption-plan");
 pe.replace(["status"],status);pe.replace(["parts"],[...P.parts.slice(0,47),component.after.identity]);pe.replace(["current_main34_append"],append);const plan=pe.finish();
 const remap=new Map([[H.pin(I.plan).git_blob,plan.after.identity],[H.pin(I.component).git_blob,component.after.identity]]);
 const aliases={};
 for(const[key,value]of Object.entries(D.request_template.inputs)){
  const p=remap.get(key);const newKey=p?p.git_blob:key;
  ck("no alias collision/"+newKey,!Object.hasOwn(aliases,newKey));
  aliases[newKey]=p?{file:"objects/"+p.git_blob+".json",identity:p}:clone(value);
 }
 const de=E.edit(I.DATA,"C51-physical-adoption-DATA");
 de.replace(["status"],status);de.replace(["source_plan"],plan.after.identity);de.replace(["request_template","plan"],plan.after.identity);de.replace(["request_template","inputs"],aliases);de.replace(["main34_accounting_append"],{...append,current_plan:plan.after.identity});const data=de.finish();
 const CA=JSON.parse(component.after.complete_utf8),PA=JSON.parse(plan.after.complete_utf8),DA=JSON.parse(data.after.complete_utf8);
 ck("all611 complete rows literal",eq(CA.components,C.components)&&CA.components[0].entries.length===611);
 ck("all47 accepted predecessor part descriptors literal",P.parts.length===48&&PA.parts.length===48&&eq(PA.parts.slice(0,47),BP.parts)&&eq(PA.parts.slice(0,47),P.parts.slice(0,47)));
 ck("all174 baseline aliases retained",Object.keys(BD.request_template.inputs).length===174);
 for(const[key,value]of Object.entries(BD.request_template.inputs))ck("baseline alias exact/"+key,eq(aliases[key],value));
 const overlay=P.current_main34_append.physical_overlay;
 ck("overlay alias remains literal",eq(aliases[overlay.git_blob],D.request_template.inputs[overlay.git_blob]));
 ck("only two C51 aliases replaced",Object.keys(aliases).length===177&&!Object.hasOwn(aliases,H.pin(I.plan).git_blob)&&!Object.hasOwn(aliases,H.pin(I.component).git_blob)&&Object.keys(aliases).filter(k=>!Object.hasOwn(D.request_template.inputs,k)).length===2&&Object.keys(D.request_template.inputs).filter(k=>!Object.hasOwn(aliases,k)).length===2);
 for(const[k,v]of Object.entries(C))if(!["status","source_context","qualification"].includes(k))ck("unchanged component field/"+k,eq(CA[k],v));
 for(const[k,v]of Object.entries(C.source_context))if(!Object.hasOwn(evidence,k))ck("unchanged source_context/"+k,eq(CA.source_context[k],v));
 for(const[k,v]of Object.entries(P))if(!["status","parts","current_main34_append"].includes(k))ck("unchanged plan field/"+k,eq(PA[k],v));
 for(const[k,v]of Object.entries(P.current_main34_append))if(!["component",...Object.keys(evidence)].includes(k))ck("unchanged append field/"+k,eq(PA.current_main34_append[k],v));
 for(const[k,v]of Object.entries(D))if(!["status","source_plan","request_template","main34_accounting_append"].includes(k))ck("unchanged DATA field/"+k,eq(DA[k],v));
 for(const[k,v]of Object.entries(D.request_template))if(!["plan","inputs"].includes(k))ck("unchanged request field/"+k,eq(DA.request_template[k],v));
 const sizes=Object.values(aliases).map(v=>v.identity.bytes),sum=sizes.reduce((n,x)=>n+x,0),max=Math.max(...sizes),baseSum=Object.values(BD.request_template.inputs).reduce((n,x)=>n+x.identity.bytes,0),oldSum=Object.values(D.request_template.inputs).reduce((n,x)=>n+x.identity.bytes,0);
 ck("old fit sum remeasured",oldSum===F.total_declared_bytes&&oldSum===164492866);
 ck("only exact two input byte deltas",sum===oldSum+component.after.identity.bytes-component.before.identity.bytes+plan.after.identity.bytes-plan.before.identity.bytes);
 ck("retained descriptor gates",sum<=F.limits.aggregate_input_bytes&&max<=F.limits.per_input_bytes&&Object.keys(aliases).length<=F.limits.aliases&&F.components<=F.limits.components&&PA.counts.candidate_files<=F.limits.tracked&&PA.counts.change_records<=F.limits.logical_operations);
 ck("bootstrap domain unchanged",X.current_bootstrap_fixed_commits.length===24&&!X.current_bootstrap_fixed_commits.includes(candidate.commit)&&new Set([...X.current_bootstrap_fixed_commits,candidate.commit]).size===25&&F.bootstrap_context_limit===40);
 const fitUpdates={status:"INERT_SELECTED_INPUTS_WITH_PHYSICAL_ADOPTION_ACCOUNTING_RUNTIME_PENDING",total_declared_bytes:sum,maximum_declared_input_bytes:max,incremental_declared_bytes:sum-baseSum,...evidence,current_component:component.after.identity,current_plan:plan.after.identity,current_DATA:data.after.identity};
 const fitOps=[];for(const[k,v]of Object.entries(fitUpdates))if(!eq(F[k],v))fitOps.push(["/"+k,J(k)+": "+indent(F[k],2),J(k)+": "+indent(v,2)]);
 const fit=literals(I.fit,"C51-physical-adoption-fit",fitOps);
 const FA=JSON.parse(fit.after.complete_utf8);
 for(const[k,v]of Object.entries(F))if(!Object.hasOwn(fitUpdates,k))ck("unchanged fit field/"+k,eq(FA[k],v));
 const nulls=["native31","docs32","final_candidate","final_INPUT","authority","actual_map","complete_final_fit","actual_runtime"];
 for(const k of nulls)ck("append remains null/"+k,PA.current_main34_append[k]===null&&DA.main34_accounting_append[k]===null);
 for(const k of ["checkpoint_history_complete_domain","complete_map_bytes","complete_output_fit","complete_custody_fit","complete_final_context_fit","native31","docs32","final_candidate","final_INPUT","authority","actual_runtime"])ck("fit remains null/"+k,FA[k]===null);
 const pairs=[component,plan,data,fit];
 return{status,evidence,candidate,ordered_parents:parents,component,plan,data,fit,counts:PA.counts,measurement:{parts:48,components:49,aliases:177,declared_input_bytes:sum,previous_declared_input_bytes:oldSum,binding_byte_delta:sum-oldSum,maximum_input_bytes:max,baseline_declared_input_bytes:baseSum,increment_from_C50:sum-baseSum,aggregate_headroom:F.limits.aggregate_input_bytes-sum,per_input_headroom:F.limits.per_input_bytes-max,serialized_component_bytes:component.after.identity.bytes,serialized_plan_bytes:plan.after.identity.bytes,serialized_DATA_bytes:data.after.identity.bytes,bootstrap_fixed_contexts:24,bootstrap_with_candidate:25,bootstrap_limit:40,implicit_tuples:222,new_implicit_tuples:0,Main34_origin_contexts:12,checkpoint_history_complete_domain:null,map_bytes:null,output_fit:null,custody_fit:null,runtime_fit:null},pairs,correspondence:{schema:"p196.accounting.C51.physical-adoption-binding-correspondence.v1",pairs,forward_spans:pairs.reduce((n,p)=>n+p.forward.length,0),inverse_spans:pairs.reduce((n,p)=>n+p.inverse.length,0)},checks:E.checks,actual_worker_execution:false,authority:null};
};