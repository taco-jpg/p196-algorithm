function inspect290Current(input){
 const R=new Function(input.reader+";return makeTypeReader();")(),s=R.strip(input.source),a=R.strip(input.audit),checks=[];
 const eq=(x,y)=>JSON.stringify(x)===JSON.stringify(y),add=(name,pass,evidence)=>checks.push({name,pass:!!pass,evidence});
 const names=["same_growing_head_ten_initial_constraints","concrete_original22_first_palindrome","original22_representation_is_not_a_lychrel_certificate","concrete_seed_not_reverse_add_image","concrete_seed_outside_actual196_orbit"];
 const query=(t,re)=>[...t.matchAll(re)].map(x=>x[1]);
 add("sole_accepted242_import",eq(query(s,/^import (\S+)/gm),["OneEightLow111FourLowerFiniteExit"]));
 add("literal_current_import",eq(query(a,/^import (\S+)/gm),["OneEightLow111Original22GlobalLiftGapCore"]));
 add("same_source_literal_namespace",eq(query(s,/^namespace (\S+)/gm),["P196.Research.OneEightLow111Original22GlobalLiftGap"])&&eq(query(s,/^namespace (\S+)/gm),query(a,/^namespace (\S+)/gm)));
 add("five_source_endpoints",eq(query(s,/^theorem (\S+)/gm),names));
 add("five_literal_endpoints",eq(query(a,/^theorem (\S+)/gm),names.map(x=>x+"_literal")));
 add("source_check_queries",eq(query(s,/^#check (\S+)/gm),names));
 add("source_axiom_queries",eq(query(s,/^#print axioms (\S+)/gm),names));
 add("audit_check_queries",eq(query(a,/^#check (\S+)/gm),names.map(x=>x+"_literal")));
 add("audit_axiom_queries",eq(query(a,/^#print axioms (\S+)/gm),names.map(x=>x+"_literal")));
 add("no_proof_escape",!(/\b(?:sorry|admit|axiom|native_decide|unsafe|partial|implemented_by|run_tac|run_elab)\b/.test(s+"\n"+a)));
 const opts=["autoImplicit false","Elab.async false","maxRecDepth 2048","maxHeartbeats 8000000"];
 add("source_options_exact",eq(query(s,/^set_option (.+)$/gm),opts));
 add("literal_options_exact",eq(query(a,/^set_option (.+)$/gm),opts));
 const arities=[7,0,0,1,1];
 names.forEach((n,i)=>{const d=R.declaration(s,n),l=R.declaration(a,n+"_literal");add("arity_"+n,d.groups.length===arities[i]&&l.groups.length===arities[i],{source:d.groups.length,literal:l.groups.length});const args=d.groups.map(x=>x.name).join(" ");add("literal_application_"+n,l.body==="by\n  exact "+n+(args?" "+args:""),l.body);});
 const facts=[
 ["single_actual_phase_call",(R.declaration(s,names[0]).body.match(/same_matched_ancestor_phase_step/g)||[]).length===1&&s.includes("same_matched_ancestor_phase_step A P V 1 (P 1+1)\n      hA wide hGrowA hAP baseBound matched")],
 ["actual_outer_equation",s.includes("next_column_overflow_outer A V hA.1 hGrowA")&&s.includes("rw [hAP 0 (by omega),hP0] at outer")],
 ["actual_reflected_and_low_carry",s.includes("have highOne : carry A (V-1)=1")&&s.includes("have lowRow : carry A 2=A 1/10")],
 ["small_width_cases_internal",s.includes("have small : V=1 ∨ V=2")&&s.includes("lowZero.symm.trans highOne")],
 ["finite_tables_kernel_decide",s.includes("∀ i : Fin 10,nextColumns WitnessP 9 i=WitnessU i := by decide")&&s.includes("∀ i : Fin 11,nextColumns WitnessC 11 i=WitnessD i := by decide")],
 ["full_coupled_table_transport",s.includes("transport_table_step Q WitnessQ WitnessB 10 11")&&s.includes("transport_table_step B WitnessB WitnessC 11 11")&&s.includes("transport_table_step C WitnessC WitnessD 11 11")],
 ["original22_all_fields_constructed",s.includes("exact ⟨hP,hU,hT,hR,hQ,rfl,by decide,pu,by decide,\n    by decide,hcT,hcR,hcQ,hcB,hcC,small,exit⟩")],
 ["same_selected_exit",s.includes("have exit : LowerFourMatchedExit WitnessP WitnessU 9 10 5")&&s.includes("refine ⟨by decide,1,?_⟩")],
 ["exact_counterexample_to_universal_claim",R.declaration(s,names[2]).body.includes("claimed 100089169 WitnessDigits WitnessP WitnessU 9 10 5")],
 ["all_predecessors_zero_positive_split",s.includes("by_cases zero : n=0")&&s.includes("canonical_exists n positive")],
 ["normalization_APIs_qualified",s.includes("NormalizationBridge.canonical_admissible n d V canonical")&&s.includes("NormalizationBridge.admissible_congr 10")],
 ["overflow_cases_exhaustive",s.includes("rcases actual_overflow_cases d V canonical.2.1 with nongrowing | growing")],
 ["nongrowing_actual_head_order",s.includes("canonical_next_no_overflow n d V canonical nongrowing")&&s.includes("nongrowing_output_head_order A V hA zeroCarry")],
 ["growing_actual_ancestor_transport",s.includes("canonical_next_overflow n d V canonical growing")&&s.includes("witness_no_growing_ancestor ⟨A,V,hA,width.symm,oneCarry,represented⟩")],
 ["canonical_width_and_digit_identity",s.includes("DecimalQuantitativeMass.decimalLength_of_canonical")&&(s.match(/value_injective/g)||[]).length===2],
 ["actual196_nonmembership_image_argument",R.declaration(s,names[4]).body.includes("concrete_seed_not_reverse_add_image (orbit 196 t) valueEq")],
 ["no_global_conjecture_endpoint",!(/^theorem\s+(?:Decimal196Conjecture|decimal196_is_lychrel|isLychrel196)\b/m.test(s))]
 ];facts.forEach(([n,p])=>add(n,p));
 add("seven_expanded_proposition_definitions",eq(Object.keys(input.definitions).sort(),["Admissible","Canonical","GrowingAncestor","LowerFourMatchedExit","Matched","Original22Data","Palindrome"].sort()));
 add("whole_original22_join",input.original22.definition_equal&&input.original22.exact_original22_group_count===22&&input.original22.assumption_count===17,input.original22);
 for(const ob of input.literal_observations){for(const g of ob.groups)add("literal_binder_"+ob.name+"_"+g.name,g.equal&&g.name===g.literal_name,g);add("literal_full_result_"+ob.name,ob.result_equal,{source:ob.source_normal,audit:ob.audit_normal});}
 for(const g of input.global_prefix)add("existing31_prefix_"+g.name,g.present&&g.exact_type,g);
 const ns={next_column_overflow_outer:"FoldedDecimal",folded_carry_transition:"FoldedDecimal",folded_delay_update:"FoldedDecimal",folded_emission_overflow:"FoldedDecimal",carry_bounded:"DecimalDigits",carry_congr_upto:"FoldedDecimal",output_congr_upto:"FoldedDecimal",extended_congr_upto:"FoldedDecimal",admissible_congr:"NormalizationBridge",canonical_exists:"DecimalDigits",canonical_admissible:"NormalizationBridge",decimalLength_of_canonical:"DecimalQuantitativeMass",actual_overflow_cases:"FoldedDecimal",canonical_next_no_overflow:"FoldedDecimal",canonical_next_overflow:"FoldedDecimal",value_injective:"DecimalDigits",column_equation:"DecimalDigits"};
 for(const [n,v]of Object.entries(ns)){const x=input.api_namespaces.find(z=>z.name===n);add("public_API_"+n,!!x&&!x.private&&x.namespace===v,x);}
 for(const n of ["row_high","row_grow"]){const x=input.copy_observations.find(z=>z.helper===n&&z.reference==="Source287");add("zero_credit_copy_"+n,!!x&&x.same_header&&x.same_body,x);}
 return{schema:"p196-source290-independent-current-structure-types-api-v1",checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass)};
}

function bind290Metadata(input){
 const checks=[],add=(name,pass,evidence)=>checks.push({name,pass:!!pass,evidence}),eq=(x,y)=>JSON.stringify(x)===JSON.stringify(y);
 const d=input.descriptor,i=input.index,r=input.readback,m=input.main,t=input.types,rows=input.members;
 add("descriptor_current_source",eq(d.source,input.source_pin));
 add("descriptor_current_audit",eq(d.full_literal_audit,input.audit_pin));
 add("descriptor_author_main",eq(d.author_report,input.author_main_pin));
 add("descriptor_carrier",eq(d.current_carrier,input.carrier_pin));
 add("descriptor_index",eq(d.origin_index,input.index_pin));
 add("descriptor_readback",eq(d.whole_readback,input.readback_pin));
 add("bounded_index_counts",i.member_count===29&&i.current_count===11&&i.external_count===18&&i.entries.length===29);
 add("bounded_index_unique_paths",new Set(i.entries.map(x=>x.path)).size===29);
 add("index_current_carrier",eq(i.current_carrier,input.carrier_pin));
 add("readback_current_carrier",eq(r.carrier.pin,input.carrier_pin)&&r.carrier.whole_standalone_git_equality===true);
 add("readback_current_index",eq(r.origin_index.pin,input.index_pin)&&r.origin_index.whole_standalone_git_equality===true);
 for(const x of rows){const y=r.current_bodies.find(z=>z.path===x.path);add("current_member_"+x.path,x.carrier_and_index_match&&!!y&&eq(y.pin,x.pin)&&y.whole_standalone_git_equality===true,x.pin);}
 for(const x of input.type_map)add("independent_definition_"+x.name,x.params_exact&&x.ast_exact);
 add("author_current_source_unchanged",eq(m.source,input.source_pin));
 add("author_current_audit_unchanged",eq(m.full_literal_audit,input.audit_pin));
 add("author_current_pending_scope",m.status==="SOURCE_ONLY_PENDING_INDEPENDENT_REVIEW_AND_NATIVE"&&m.validation_limits.native_admission===false&&m.validation_limits.lean_execution===false);
 add("author_comparisons_retained_not_executed",m.author_comparisons.count===108&&m.author_comparisons.passed===108&&eq(m.author_comparisons.origin,input.author_comparisons_pin));
 add("source_only_fresh_authority",d.authority.serotine_task===null&&d.authority.native===false&&d.authority.activation===null&&d.authority.ref_write===false);
 add("actual242_module_and_source",input.admission.module==="OneEightLow111FourLowerFiniteExit"&&input.admission.exact_source===input.actual242_pin.git_blob_sha1);
 add("actual242_prior_acceptance",input.admission.component_status==="ROOT_ADMITTED_ACTUAL_COMPILE_DEFAULT_SAME_OBJECT_REPLAY_FULL_LITERAL_AUDIT"&&input.admission.native.job_conclusion==="success");
 add("actual242_descriptor_identity",eq(m.dependencies.actual242_source,input.actual242_pin)&&eq(m.dependencies.actual242_admission,input.admission_pin));
 add("actual_foundation_dependency",eq(m.dependencies.foundation_source,input.foundation_pin));
 add("actual_phase_dependency",eq(m.dependencies.phase_source,input.phase_pin));
 add("reader_text_and_pin",t.reader.text===input.reader&&eq(t.reader.pin,input.reader_pin));
 const rd=t.renderer.delta,old=rd.preimage.text,now=t.renderer.text;
 add("renderer_one_span_forward_inverse",old.split(rd.before).length===2&&now.split(rd.after).length===2&&old.replace(rd.before,rd.after)===now&&now.replace(rd.after,rd.before)===old);
 add("renderer_current_whole_pin",eq(input.renderer_computed,t.renderer.pin));
 add("prefreeze_history_preserved",input.history.observations.length===5&&Array.isArray(input.history.native_failures)&&input.history.native_failures.length===0&&typeof input.history.initial_checker_source==="string");
 add("current_witness_screen_is_not_global_claim",m.data.absence_inference===false&&m.data.actual196_membership===false&&m.data.repeated_screen===false);
 add("current_actual31_reference_not_required_import",m.dependencies.sole_import==="OneEightLow111FourLowerFiniteExit"&&eq(m.dependencies.original31_source,input.headten_pin));
 for(const x of input.phase_copies)add("actual_phase_helper_copy_"+x.name,x.exact_header&&x.exact_body);
 return{schema:"p196-source290-independent-final-metadata-custody-v1",checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),qualification:"Only current carrier bodies and necessary held mathematical inputs are reviewer whole-bound. The author's other historical dedup origins remain direct author references; no historical proof suite or screen was executed."};
}

function verifyCurrentWitness(source){
 const checks=[],tables={};const record=(name,pass,evidence)=>checks.push({name,pass:!!pass,evidence});
 for(const key of ["P","U","T","R","Q","B","C","D","Digits"]){
  const re=new RegExp("def Witness"+key+" \\(i : Nat\\) : Nat :=\\s*\\(\\[([^\\]]+)\\] : List Nat\\)\\.getD i 0");
  const hit=source.match(re);if(!hit)throw Error("missing exact fixed table "+key);
  tables[key]=hit[1].split(",").map(x=>Number(x.trim()));
 }
 const at=(a,i)=>a[i]||0;
 const carries=a=>{const c=[0];for(let i=0;i<a.length;i++)c.push(Math.floor((a[i]+c[i])/10));return c;};
 const car=(a,i)=>carries(a.slice(0,i).concat(Array(Math.max(0,i-a.length)).fill(0)))[i];
 const next=a=>{const c=carries(a),d=a.map((x,i)=>(x+c[i])%10);if(c[a.length]!==0)d.push(c[a.length]);return d.map((x,i)=>x+d[d.length-1-i]);};
 const admissible=a=>a.length>0&&a[0]>0&&a.every((x,i)=>x<=18&&x===a[a.length-1-i]&&(i!==a.length-1-i||x%2===0));
 const digits=tables.Digits;
 record("canonical_digits_bounded",digits.every(x=>0<=x&&x<=9),digits);
 const seed=digits.reduceRight((a,x)=>a*10n+BigInt(x),0n);
 record("canonical_value",seed===100089169n,String(seed));
 record("canonical_nonzero_head",digits[8]>0,digits[8]);
 record("canonical_columns",JSON.stringify(digits.map((x,i)=>x+digits[8-i]))===JSON.stringify(tables.P),tables.P);
 for(const key of ["P","U","T","R","Q"])record("admissible_"+key,admissible(tables[key]),{width:tables[key].length,carry:carries(tables[key])});
 for(const [from,to] of [["P","U"],["U","T"],["T","R"],["R","Q"],["Q","B"],["B","C"],["C","D"]]){
  const actual=next(tables[from]);record("exact_next_"+from+"_"+to,JSON.stringify(actual)===JSON.stringify(tables[to]),{actual,expected:tables[to]});
 }
 const P=tables.P,U=tables.U,T=tables.T,R=tables.R,Q=tables.Q,B=tables.B,C=tables.C,D=tables.D;
 const W=9,L=10,finish=5,j=finish+1,base=1,a=car(U,L-(j+1)),b=car(T,L-(j+1)),c=car(R,L-(j+1));
 const fields=[
 ["width",L===W+1,[W,L]],["P_grow",car(P,W)===1,car(P,W)],["P_head_ten",P[0]===10,P[0]],
 ["U_no_grow",car(U,L)===0,car(U,L)],["T_no_grow",car(T,L)===0,car(T,L)],["R_no_grow",car(R,L)===0,car(R,L)],
 ["Q_grow",car(Q,L)===1,car(Q,L)],["B_no_grow",car(B,L+1)===0,car(B,L+1)],["C_no_grow",car(C,L+1)===0,car(C,L+1)],
 ["global_D_small",D.length===L+1&&D.every(x=>x<=9),D],
 ["exit_room",j+1<W,[j,W]],["exit_base_allowed",[0,1,2,4].includes(base),base],
 ["matched_value",P[j]===base+9*car(P,W-j),[P[j],base,car(P,W-j)]],
 ["matched_carry",car(P,j+1)===car(P,W-j),[car(P,j+1),car(P,W-j)]],
 ["P_at_exit",P[j]===base,P[j]],["P_next_carry_zero",car(P,j+1)===0,car(P,j+1)],["P_reflected_zero",car(P,W-j)===0,car(P,W-j)],
 ["U_at_exit",U[j]===base+10,U[j]],["incoming_low",car(U,j)===0&&car(T,j)===1&&car(R,j)===0,[car(U,j),car(T,j),car(R,j)]],
 ["reflected_before",car(U,L-j)===1&&car(T,L-j)===0&&car(R,L-j)===0,[car(U,L-j),car(T,L-j),car(R,L-j)]],
 ["actual_after_bits",a<=1&&b<=1&&c<=1,[a,b,c]],
 ["T_actual_row",T[j]===U[j]%10+(U[j]+a)%10,[T[j],U[j],a]],
 ["R_actual_row",R[j]===(T[j]+1)%10+(T[j]+b)%10,[R[j],T[j],b]],
 ["Q_actual_row",Q[j]===R[j]%10+(R[j]+c)%10,[Q[j],R[j],c]],
 ["reflected_row_quotients",Math.floor((U[j]+a)/10)===1&&Math.floor((T[j]+b)/10)===0&&Math.floor((R[j]+c)/10)===0,[U[j],T[j],R[j],a,b,c]],
 ["outgoing_U_R",car(U,j+1)===1&&car(R,j+1)===0,[car(U,j+1),car(R,j+1)]],
 ["small_base_selected",base===0||base===1,base],
 ["small_T_balance",T[j]+20===2*U[j]+a,[T[j],U[j],a]],
 ["small_R_balance",R[j]===2*T[j]+1+b,[R[j],T[j],b]],
 ["small_Q_balance",Q[j]+78===8*U[j]+4*a+2*b+c,[Q[j],U[j],a,b,c]],
 ["small_T_outgoing",car(T,j+1)===0,car(T,j+1)],
 ["not_Q11_guard",Q[j]===13&&Q[j]!==11,Q[j]],["not_previous_Q18",Q[finish]===14&&Q[finish]!==18,Q[finish]],
 ["growing_ancestor_constraint_violated",P[1]!==9&&P[1]>P[2],[P[1],P[2]]],
 ["nongrowing_head_order_violated",digits[0]>digits[8],[digits[0],digits[8]]]
 ];
 fields.forEach(([name,pass,evidence])=>record(name,pass,evidence));
 const reverse=n=>{let acc=0n;while(n>0n){acc=10n*acc+n%10n;n/=10n;}return acc;};
 const orbit=[seed];for(let k=0;k<8;k++)orbit.push(orbit[k]+reverse(orbit[k]));
 orbit.forEach((n,k)=>record("orbit_palindrome_status_"+k,(reverse(n)===n)===(k===8),{value:String(n),reverse:String(reverse(n)),palindrome:reverse(n)===n}));
 record("exact_first_palindrome_value",orbit[8]===86989298968n,String(orbit[8]));
 return {schema:"p196-source290-independent-closed-witness-data-v1",checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),tables,orbit:orbit.map(String),scope:"One exact current closed model. No predecessor enumeration, full-orbit conjecture, accepted-provider verification, or native execution is claimed."};
}
