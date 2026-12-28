
function buildWitnessInterface(F,H) {
 const j=n=>JSON.parse(F[n]), C=j('PUBLIC_COMPOSITION.json'), T=j('PUBLIC_TYPES.json'),
 AP=j('ACTUAL51_APPLICATIONS.json'), I=j('reference/CAP_PUBLIC_INTERFACES.json'),
 S=j('SOURCE_TEMPLATES.json'), out={}, records=[];
 function norm(s){return s.replace(/\s+/g,' ').trim();}
 function outer(s){s=s.trim();while(s[0]==='('&&s.at(-1)===')'){let d=0,whole=true;for(let i=0;i<s.length;i++){d+=(s[i]==='(')-(s[i]===')');if(d===0&&i<s.length-1){whole=false;break;}}if(!whole)break;s=s.slice(1,-1).trim();}return s;}
 function split(s,sep){let d=0,start=0,a=[];for(let i=0;i<s.length;i++){const c=s[i];d+='([{'.includes(c)-')]}'.includes(c);if(d===0&&c===sep){a.push(s.slice(start,i).trim());start=i+1;}}a.push(s.slice(start).trim());return a;}
 function binders(h){let pos=0,a=[];while(pos<h.length){while(/\s/.test(h[pos]||'')&&pos<h.length)pos++;if(h[pos]!=='(')break;let start=pos,d=0;do{d+=(h[pos]==='(')-(h[pos]===')');pos++;}while(d&&pos<h.length);const v=h.slice(start+1,pos-1), k=v.indexOf(':');for(const n of v.slice(0,k).trim().split(/\s+/))a.push([n,v.slice(k+1).trim()]);}return{args:a,telescope:h.slice(0,pos),body:h.slice(pos).trim()};}
 function subst(s){return s.replace(/\b(A|P|U)\b/g,x=>({A:'(columnSum a V)',P:'(columnSum p W)',U:'(columnSum d L)'})[x]);}
 function count(s,t){return s.split(t).length-1;}
 function ck(n,a,b=true){records.push({name:n,passed:H.canon(a)===H.canon(b),actual:a,expected:b});}
 function eq(n,a,b){records.push({name:n,passed:a===b,actual:H.fingerprint(a),expected:H.fingerprint(b)});}
 const old=F[T.source.file], oldName=T.endpoint.split('.').at(-1),
 parentModule=j('reference/ParentPublicTypes.json').module,
 ci=I.actual.literal_header, parsed=binders(ci.slice(ci.indexOf('\n'))),
 args=parsed.args, cap=parsed.body.slice(1).trim(),
 nine=AP.suppliers[0].literal_result, fourteen=AP.suppliers[1].literal_result;
 const names=args.slice(0,49).map(x=>x[0]),
 commonTel='\n'+args.slice(0,49).map(([n,t])=>'    ('+n+' : '+t+')\n').join(''),
 commonCall=names.join(' '), parentBody=C.old_same_witness_body;
 let forward=parentBody;for(let i=0;i<4;i++)forward=split(outer(forward),'∧')[0];
 const tail=split(outer(C.new_guarded_appendix),'→').at(-1),
 ex=tail.slice(tail.indexOf('∃')), complete=ex.slice(ex.indexOf(',')+1).trim();
 const privateCopies=old.slice(old.indexOf('private theorem row_bit'),old.indexOf('theorem '+oldName)),
 opens=old.slice(old.indexOf('open DecimalDigits'),old.indexOf('private theorem row_bit')),
 module='Original17CheckedExitWitnessPorts', namespace='P196.Research.'+module;
 let source='import '+parentModule+'\nimport NormalSixteenUpperFourSixteenExclusion\nimport UpperTenLowerReturnInterior\n\n';
 source+='/-! SOURCE_ONLY_UNCOMPILED. Exact witness-level packaging from checked full151\nand two checked actual51 suppliers. Failed 3629 is a statement specification only.\nNo original17 wrapper or native acceptance is asserted by this module. -/\n\n';
 source+='namespace '+namespace+'\n'+opens+privateCopies;
 for(const [name,body] of [['LegacyNineResult',nine],['FullNineResult',cap],['FullFourteenResult',fourteen]])
 source+='abbrev '+name+' (A P U : Nat → Nat) (V W L : Nat) : Prop :=\n'+body+'\n\n';
 for(const [name,body] of [['ParentWitness',parentBody],['Forward26Witness',forward]])
 source+='abbrev '+name+' (t : Nat) (d a p : Nat → Nat) (L V W : Nat) : Prop :=\n'+body+'\n\n';
 source+=S.ports+S.retention;
 source+='theorem same_checked_actual49_exit_ports\n'+commonTel+'    : StrongPorts A P U V W L := by\n  intro hOne\n  constructor\n  · intro hNine\n    exact P196.Research.NormalSixteenUpperFourSixteenExclusion.same_u26_nine_one_nine_upper_four_excludes_sixteen\n      '+commonCall+' hOne hNine\n  · intro hFourteen\n    exact P196.Research.UpperTenLowerReturnInterior.same_u26_nine_one_fourteen_upper_ten_lower_return_interior\n      '+commonCall+' hOne hFourteen\n\n';
 source+='theorem same_original_witness_exit_ports'+S.localTelescope+'    (hBody : Forward26Witness t d a p L V W)\n    : Q (columnSum d L) L 23 = 1 → Q (columnSum d L) L 24 = 9 →\n      Q (columnSum d L) L 25 = 9 → columnSum d L 26 = 9 →\n      StrongPorts (columnSum a V) (columnSum p W) (columnSum d L) V W L := by\n  intro hQ23one hQ24nine hQ25nine hU26nine\n'+C.exact_49_derivation_span+'\n  exact same_checked_actual49_exit_ports\n    '+AP.complete_common49.map(x=>x.actual).join(' ')+'\n\n';
 source+='theorem same_parent_witness_extension'+S.localTelescope+'    (hParent : ParentWitness t d a p L V W)\n    : ExtendedWitness t d a p L V W := by\n  have hAll := same_original_witness_exit_ports\n    '+S.localCall+' hParent.1.1.1.1\n  refine ⟨⟨hParent, ?_⟩, ?_⟩\n  · intro hQ23one hQ24nine hQ25nine hU26nine hU28one\n    exact strong_ports_retain_legacy\n      (columnSum a V) (columnSum p W) (columnSum d L) V W L\n      (hAll hQ23one hQ24nine hQ25nine hU26nine) hU28one\n  · intro hQ23one hQ24nine hQ25nine hU26nine hU28one hU29nine\n    exact ((hAll hQ23one hQ24nine hQ25nine hU26nine) hU28one).1 hU29nine\n\n';
 for(const name of ['same_checked_actual49_exit_ports','same_original_witness_exit_ports','same_parent_witness_extension'])source+='#print axioms '+name+'\n';
 source+='end '+namespace+'\n';
 const capGuard='(Q (columnSum d L) L 23 = 1 → Q (columnSum d L) L 24 = 9 →\n  Q (columnSum d L) L 25 = 9 → columnSum d L 26 = 9 →\n  columnSum d L 28 = 1 → columnSum d L 29 = 9 →\n  ('+subst(cap)+'))';
 let bridge='import '+module+'\n\nopen '+namespace+'\n'+opens+'\nnamespace '+namespace+'LiteralBridge\n\n';
 bridge+='theorem packed_witness_exact_iff\n    (t : Nat) (d a p : Nat → Nat) (L V W : Nat)\n    : PackedWitness t d a p L V W ↔\n      ('+complete+') := Iff.rfl\n\n';
 bridge+='theorem extended_witness_exact_iff\n    (t : Nat) (d a p : Nat → Nat) (L V W : Nat)\n    : ExtendedWitness t d a p L V W ↔\n      (('+complete+') ∧\n       '+capGuard+') := Iff.rfl\n\n';
 bridge+='theorem same_parent_witness_extension_literal'+S.localTelescope+'    (hParent : '+parentBody+')\n    : (('+complete+') ∧\n       '+capGuard+') :=\n  (extended_witness_exact_iff t d a p L V W).mp\n    (same_parent_witness_extension '+S.localCall+' hParent)\n\n';
 for(const name of ['packed_witness_exact_iff','extended_witness_exact_iff','same_parent_witness_extension_literal'])bridge+='#print axioms '+name+'\n';
 bridge+='end '+namespace+'LiteralBridge\n';
 out['draft/'+module+'.lean']=source;out['draft/'+module+'LiteralBridge.lean']=bridge;

 const parentNative=j('reference/FULL151_NATIVE_RUN.json'), capNative=j('reference/CAP_NATIVE_RUN.json');
 ck('source.no_failed3629_import',!source.includes('import '+T.module));
 ck('source.checked151_import',source.startsWith('import '+parentModule+'\n'));
 ck('source.checked151_native_source_binding',H.fingerprint(F['reference/ParentSevenRows49Source.lean.txt']),parentNative.source);
 ck('source.checked151_native_audit_binding',H.fingerprint(F['reference/ParentSevenRows49Audit.lean.txt']),parentNative.audit);
 ck('source.checked151_native_status',parentNative.status,'PASS_FULL_LOCAL_COMPILE_REPLAY_LITERAL_AUDIT');
 ck('cap.native_status',capNative.status,'PASS_COMPILE_OFFICIAL_REPLAY_EXPANDED_LITERAL_AUDIT');
 ck('cap.whole_source_binding',H.fingerprint(F['reference/CAP_SOURCE.lean']),capNative.source);
 ck('cap.whole_audit_binding',H.fingerprint(F['reference/CAP_LITERAL_AUDIT.lean']),capNative.audit);
 ck('copy.three_private_names',[...source.matchAll(/^private theorem (\w+)/gm)].map(x=>x[1]),['row_bit','seven_index','actual_growing_data']);
 ck('copy.private_body_once',count(source,privateCopies),1);
 ck('copy.derivation_once',count(source,C.exact_49_derivation_span),1);
 ck('common49.count',names.length,49);ck('cap.actual51_count',args.length,51);
 ck('common49.formal_names',names,AP.complete_common49.map(x=>x.formal));
 const capFirst=split(outer(cap),'∧')[0];
 eq('cap.keeps_legacy_after_two_projections',norm(outer(split(outer(capFirst),'∧')[0])),norm(outer(nine)));
 ck('parent.projected_length',forward.length,8148);
 ck('parent.whole_body_definition_once',count(source,parentBody),1);
 ck('parent.exact_projection',source.includes(S.localCall+' hParent.1.1.1.1'));
 ck('source.cap_complete_body_once',count(source,cap),1);
 ck('source.fourteen_complete_body_once',count(source,fourteen),1);
 ck('source.cap51_call_once',count(source,commonCall+' hOne hNine'),1);
 ck('source.fourteen51_call_once',count(source,commonCall+' hOne hFourteen'),1);
 ck('bridge.two_literal_iff_proofs',count(bridge,':= Iff.rfl'),2);
 ck('bridge.entire_old_witness_three_times',count(bridge,complete),3);
 ck('bridge.new_complete_guarded_result_twice',count(bridge,capGuard),2);
 ck('bridge.parent_antecedent_expanded',bridge.includes('(hParent : '+parentBody+')'));
 ck('source.no_new_original17_wrapper',!source.includes('theorem actual196_'));
 function th(text,name){let start=text.indexOf('theorem '+name)+('theorem '+name).length;return text.slice(start,text.indexOf(' :=',start));}
 for(const [name,n] of [['same_checked_actual49_exit_ports',49],['same_original_witness_exit_ports',20],['same_parent_witness_extension',20]])ck('interface.argument_count.'+name,binders(th(source,name)).args.length,n);
 ck('bridge.literal_argument_count',binders(th(bridge,'same_parent_witness_extension_literal')).args.length,20);
 const cp=split(outer(complete),'∧');ck('spec.entire_parent_plus_branch',cp.length,2);
 eq('spec.parent_exact',norm(outer(cp[0])),norm(outer(parentBody)));
 eq('spec.old_conditional_exact',norm(outer(cp[1])),norm(outer(C.new_conditional_branch)));
 for(const [n,text]of [['source',source],['literal_bridge',bridge]]){
  for(const token of ['sorry','admit','axiom'])ck(n+'.no_unchecked_'+token,new RegExp('\\b'+token+'\\b').test(text.replaceAll('#print axioms','')),false);
  ck(n+'.balanced_parentheses',Array.from(text).reduce((v,c)=>v+(c==='(')-(c===')'),0),0);
 }
 const oldBranch=split(outer(C.new_conditional_branch),'→'), exits=split(outer(oldBranch.at(-1)),'∧');
 ck('legacy.guard_count',oldBranch.length-1,5);
 ck('legacy.guards',oldBranch.slice(0,-1).map(norm),['Q (columnSum d L) L 23 = 1','Q (columnSum d L) L 24 = 9','Q (columnSum d L) L 25 = 9','columnSum d L 26 = 9','columnSum d L 28 = 1']);
 ck('legacy.two_exit_guards',exits.map(x=>norm(split(outer(x),'→')[0])),['columnSum d L 29 = 9','columnSum d L 29 = 14']);
 for(let k=0;k<2;k++){const body=split(outer(exits[k]),'→').at(-1);eq('legacy.substituted_complete_result.'+k,norm(outer(body)),norm(outer(subst([nine,fourteen][k]))));}
 const oldTel=binders(T.full_type);ck('specified_original17.binders',oldTel.args.length,17);
 ck('specified_original17.premises',oldTel.args.filter(x=>!['t','d','L'].includes(x[0])).length,14);
 ck('specified_original17.five_implications',split(oldTel.body.slice(1).trim(),'→').length-1,5);
 ck('cap.no_new_actual_premise',I.additional_actual_premises,0);
 const failed=records.filter(x=>!x.passed).map(x=>x.name);
 const meta={schema:1,status:'SOURCE_ONLY_UNCOMPILED',module,namespace,source:H.fingerprint(source),literal_bridge:H.fingerprint(bridge),
 failed_specification:{commit:'3629bea6544b29515a2b8036f68a59fbde30c65d',module:T.module,role:'STATEMENT_SPECIFICATION_ONLY_NOT_IMPORTED'},
 checked_parent:{commit:'e1ea9bbf6fcddac563b8033528b53dd92394d3ea',module:parentModule,source:parentNative.source,object:parentNative.object},
 checked_six_row:{commit:'c03db0f53e78171be48e0fc12d2c6c5fe12f286f',readback:'c2e008b29edfaebb06d749fc1015265052602de1',source:capNative.source,audit:capNative.audit,object:capNative.object},
 original17_wrapper_created:false,new_original17_caller_premises:0,same_witnesses:['a','p','V','W'],
 inherited_boundary:{binders:17,premises:14,conclusion_implications:5},current_helper_argument_counts:[49,20,20],
 original_witness_specification:complete,whole_parent_witness:parentBody,projected_forward_witness:forward,
 parent_projection:'.1.1.1.1',complete_spec_projection:'.1.1.1.1.1',legacy_nine_projection_from_six_row:'.1.1',
 new_full_guarded_result:capGuard,exact_private_copies:privateCopies,exact_49_derivation:C.exact_49_derivation_span,
 exact_common49:AP.complete_common49,source_claim:{taskId:'p196-f86-original17-upper-four-sixrows-attachment',agentNumber:468,owner:'bowen',fence:1,scope_event:13547,kind:'PARENT_HANDOFF',updatedAt:null,expiresAt:null},
 source_execution:{Lean:0,official_replay:0,literal_audit:0,original_provider:0,native_controller:0,historical_checker:0},
 preparation_environment:'Cloud V8 after shared executor went offline; no local save success is asserted',
 equivalence_status:'EXACT_LEAN_IFF_RFL_SOURCE_TERMS_PRESENT_UNCOMPILED',
 no_proof_hotspot_or_failure_cause_inferred:true,original153_cost:{prior_and_diagnostic:'657.473090396997596',remaining:'542.526909603002404',ceiling:'1200',reset:false},
 source_authorship:'uniform_gluing; prior exact private proofs and supplier authorship/review involvement are disclosed',
 global_admission:false,P196:'UNDECIDED'};
 out['EXACT_WITNESS_INTERFACE.json']=JSON.stringify(meta,null,2)+'\n';
 out['FULL_EXPANDED_ACTUAL51_APPLICATION.json']=JSON.stringify({schema:1,formal_source_header:I.actual.source_header,complete_literal_header:I.actual.literal_header,
 complete_actual49:AP.complete_common49,last_arguments:[{formal:'hOne',actual:'hU28one'},{formal:'hNine',actual:'hU29nine'}],
 full_application:'P196.Research.NormalSixteenUpperFourSixteenExclusion.same_u26_nine_one_nine_upper_four_excludes_sixteen\n  '+AP.complete_common49.map(x=>x.actual).join(' ')+' hU28one hU29nine',
 fully_substituted_result:subst(cap),argument_count:51,six_rows:[[9,9,9,9,1,0,0],[11,2,5,11,0,0,0],[11,2,6,14,0,1,1],[11,3,7,15,1,0,0],[12,4,9,9,0,0,0],[14,9,9,9,1,0,0]],source_only:true},null,2)+'\n';
 out['AUTHOR_CURRENT_SOURCE_DATA.json']=JSON.stringify({schema:1,status:failed.length?'FAIL_CURRENT_SOURCE_DATA':'PASS_CURRENT_SOURCE_DATA',checks:records.length,passed:records.length-failed.length,failed:failed.length,failed_names:failed,records,execution:{Cloud_DATA:1,Lean:0,historical_checker:0}},null,2)+'\n';
 return {files:out,metadata:meta,records,failed};
}
