function reviewCodeOneCoreSplit(input,H) {
 const {core,wrapper,original,inverse,own,called,refs,priorReview,priorAPI}=input;
 const checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const ck=(id,pass,evidence)=>checks.push({id,pass:!!pass,evidence});
 const subjects=[core,wrapper],allSources=[core,wrapper,original,...refs];
 for(const d of allSources){ck("pin:"+d.path,eq(H.pin(d.text),d.pin),d.pin);ck("readback:"+d.path,d.remote_full_readback===true,d.pin.git_blob);}
 ck("inverse_pin",eq(H.pin(inverse.text),inverse.pin),inverse.pin);
 const iv=JSON.parse(inverse.text);
 ck("inverse_original_full",iv.before_text===original.text,original.pin);
 ck("inverse_core_full",iv.core_text===core.text,core.pin);
 ck("inverse_wrapper_full",iv.successor_text===wrapper.text,wrapper.pin);
 ck("inverse_original_pin",eq(iv.original,original.pin),iv.original);
 ck("inverse_core_pin",eq(iv.current.core,core.pin),iv.current.core);
 ck("inverse_wrapper_pin",eq(iv.current.successor,wrapper.pin),iv.current.successor);
 ck("inverse_op_count",iv.operations.length===7,iv.operations.length);
 let current=original.text;
 for(let i=0;i<iv.operations.length;i++){const op=iv.operations[i];ck("forward_op:"+i,current.slice(op.at_utf16,op.at_utf16+op.old.length)===op.old,op);current=current.slice(0,op.at_utf16)+op.new+current.slice(op.at_utf16+op.old.length);}
 ck("whole_forward",current===wrapper.text,H.pin(current));
 for(let i=iv.operations.length-1;i>=0;i--){const op=iv.operations[i];ck("inverse_op:"+i,current.slice(op.at_utf16,op.at_utf16+op.new.length)===op.new,{at_utf16:op.at_utf16,name:op.name});current=current.slice(0,op.at_utf16)+op.old+current.slice(op.at_utf16+op.new.length);}
 ck("whole_inverse",current===original.text,H.pin(current));
 const moved=["codeOneHead","codeOneNext","head_gate_forces_one","head_forward","caps_code_one_head_excluded"],kept=["two_one_rows_common_head","caps_code_one_filtered_two_excluded","caps_code_one_pending_two_excluded","caps_gate_filtered_code_one"];
 const declNames=d=>[...d.text.matchAll(/^(?:def|theorem) ([A-Za-z0-9_]+)/gm)].map(m=>m[1]);
 ck("core_own_exact",eq(declNames(core),moved),declNames(core));
 ck("wrapper_own_exact",eq(declNames(wrapper),kept),declNames(wrapper));
 ck("own_names_disjoint_union",new Set(own.map(r=>r.name)).size===9&&own.length===9&&eq(own.map(r=>r.name).sort(),declNames(original).sort()),own.map(r=>r.name));
 ck("author_moved_names",eq(iv.moved_declarations.map(x=>x.name),moved),iv.moved_declarations.map(x=>x.name));
 for(const a of iv.moved_declarations){
  ck("author_moved_full_old:"+a.name,original.text.includes(a.full),a);
  ck("author_moved_full_core:"+a.name,core.text.includes(a.full),H.pin(a.full));
  ck("author_moved_whole_reconstruct:"+a.name,a.type+a.separator+a.body===a.full,H.pin(a.full));
  ck("author_moved_byte_interval:"+a.name,eq(Array.from(H.utf8(original.text).slice(a.start_byte,a.end_byte)),Array.from(H.utf8(a.full))),{start:a.start_byte,end:a.end_byte});
 }
 const prior=priorAPI.value.own;
 for(const r of own){
  const old=prior.find(q=>q.name===r.name);
  ck("own_prior_exists:"+r.name,!!old,old?.source);
  ck("own_full_unchanged:"+r.name,old&&r.full===old.full,r.full_pin);
  ck("own_type_unchanged:"+r.name,old&&r.type===old.type,r.type_pin);
  ck("own_separator_unchanged:"+r.name,old&&r.separator===old.separator,r.separator);
  ck("own_body_unchanged:"+r.name,old&&r.body===old.body,r.body_pin);
  ck("kernel_name_unchanged:"+r.name,old&&r.qualified_name===old.qualified_name,r.qualified_name);
 }
 for(const r of own.concat(called)){
  const d=allSources.find(x=>x.pin.git_blob===r.source.git_blob);
  ck("API_full_reconstruct:"+r.qualified_name,r.type+r.separator+r.body===r.full,r.full_pin);
  ck("API_full_pin:"+r.qualified_name,eq(H.pin(r.full),r.full_pin),r.full_pin);
  ck("API_type_pin:"+r.qualified_name,eq(H.pin(r.type),r.type_pin),r.type_pin);
  ck("API_body_pin:"+r.qualified_name,eq(H.pin(r.body),r.body_pin),r.body_pin);
  ck("API_interval:"+r.qualified_name,d&&d.text.slice(r.char_start,r.char_end)===r.full,{start:r.char_start,end:r.char_end});
  ck("API_byte_interval:"+r.qualified_name,d&&H.utf8(d.text.slice(0,r.char_start)).length===r.start_byte&&H.utf8(d.text.slice(0,r.char_end)).length===r.end_byte,{start:r.start_byte,end:r.end_byte});
  ck("API_full_source:"+r.qualified_name,d&&eq(d.pin,r.source)&&d.module===r.module,r.source);
 }
 for(const r of called){const old=priorAPI.value.called.find(q=>q.qualified_name===r.qualified_name);if(old)ck("called_prior_full:"+r.qualified_name,r.full===old.full.trimEnd(),r.full_pin);}
 const prints=d=>[...d.text.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]);
 ck("wrapper_prints_exact_old",eq(prints(wrapper),prints(original)),prints(wrapper));
 ck("core_prints_exact",eq(prints(core),["head_gate_forces_one","head_forward","caps_code_one_head_excluded"]),prints(core));
 const imports=d=>[...d.text.matchAll(/^import (\S+)$/gm)].map(m=>m[1]);
 ck("core_imports_exact",eq(imports(core),["P196.W20ScalarT240.ActualPackedCarryGates","P196.W20ScalarT240.ActualPrefixForward"]),imports(core));
 ck("wrapper_imports_exact",eq(imports(wrapper),[core.module,...imports(original)]),imports(wrapper));
 const ns="W20ScalarT240.Terminal22Selected16CodeOnePendingTwoExclusion";
 for(const d of subjects){
  ck("namespace:"+d.module,d.text.includes("namespace "+ns+"\n")&&d.text.endsWith("end "+ns+"\n"),ns);
  ck("options_unchanged:"+d.module,eq([...d.text.matchAll(/^set_option .*$/gm)].map(m=>m[0]),[...original.text.matchAll(/^set_option .*$/gm)].map(m=>m[0])),[...d.text.matchAll(/^set_option .*$/gm)].map(m=>m[0]));
  ck("no_unsafe_or_new_axiom:"+d.module,!/\b(?:sorry|admit|native_decide|axiom|unsafe)\b/.test(d.text.replace(/^#print axioms .*$/gm,"")),d.pin);
 }
 ck("core_no_heavy_unresolved_namespace",!core.text.includes("PrefixTreeMembership")&&!core.text.includes("Terminal22Selected16GateCompatibleRows")&&!core.text.includes("InitialGateFiltered"),core.text.split("\n").slice(0,12));
 ck("core_open_namespaces",eq([...core.text.matchAll(/^open (.+)$/gm)].map(m=>m[1]),["ExceptionalPrefix JointChargeSupport ActualPrefixForward","Terminal22Preimage171Earlier"]),core.pin);
 const reference=m=>refs.find(d=>d.module===m);
 ck("actual_packed_direct_import",eq(imports(reference("P196.W20ScalarT240.ActualPackedCarryGates")),["P196.W20ScalarT240.PersistentThirdColumnSupport"]),reference("P196.W20ScalarT240.ActualPackedCarryGates").pin);
 ck("persistent_support_imports",eq(imports(reference("P196.W20ScalarT240.PersistentThirdColumnSupport")),["P196.W20ScalarT240.Terminal20ThreeFiveFourteenLowCoreSupport","P196.W20ScalarT240.ActualPrefixForward"]),reference("P196.W20ScalarT240.PersistentThirdColumnSupport").pin);
 ck("prior_source_peer",priorReview.value.status==="SOURCE_MATH_API_PEER_CLOSED_NATIVE_PENDING"&&priorReview.value.source.git_blob===original.pin.git_blob,priorReview.pin);
 ck("prior_source_peer_pin",eq(H.pin(priorReview.text),priorReview.pin),priorReview.pin);
 ck("prior_API_pin",eq(H.pin(priorAPI.text),priorAPI.pin),priorAPI.pin);
 const failures=checks.filter(c=>!c.pass);
 return{schema:"p196-code1-core-split-independent-comparison-v1",status:failures.length?"FAIL":"PASS",counts:{checks:checks.length,failed:failures.length,moved:5,wrapper_own:4,own:own.length,called:called.length,operations:7,core_prints:3,wrapper_prints:7,full_Lean_source_texts:allSources.length},subjects:subjects.map(d=>({module:d.module,path:d.path,...d.pin})),original:original.pin,author_inverse:inverse.pin,own,called,checks,failures,activity:{subject_invocations:0,finite_evaluations:0,transition_or_model_replays:0,host_probes:0,native_calls:0}};
}