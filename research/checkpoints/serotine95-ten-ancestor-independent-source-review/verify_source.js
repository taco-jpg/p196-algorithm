function tenContext(input,pin){
 const c=input.config,s=input.source.content,a=input.audit.content,b=input.accepted_eight_source.content,n=input.nine_source.content,f=input.foundation.content,checks=[];
 const eq=(x,y)=>JSON.stringify(x)===JSON.stringify(y),add=(name,ok,detail=null)=>checks.push({name,status:ok?"PASS":"FAIL",detail});
 const equalPin=(x,y)=>x.bytes===y.bytes&&x.sha256===y.sha256&&x.git_blob===(y.git_blob||y.git_blob_sha1);
 function allDecl(text){return [...text.matchAll(/^(private )?(def|theorem|abbrev) ([A-Za-z0-9_]+)\b/gm)].map(m=>({name:m[3],kind:m[2],private:!!m[1],start:m.index}));}
 function decl(text,name){const ds=allDecl(text),i=ds.findIndex(x=>x.name===name);if(i<0)throw Error("missing declaration "+name);return text.slice(ds[i].start,i+1<ds.length?ds[i+1].start:text.length);}
 const block=(text,start,end)=>{const i=text.indexOf(start),j=text.indexOf(end,i);if(i<0||j<=i)throw Error("source boundary absent");return text.slice(i,j);};
 return {c,s,a,b,n,f,checks,eq,add,equalPin,allDecl,decl,block};
}
function checkTenEnvelope(input,pin){
 const {c,s,a,b,n,f,checks,eq,add,equalPin,allDecl}=tenContext(input,pin);
 add("Ten_source_three_pins_and_returned_Git",equalPin(pin(s),c.expected_source)&&input.source.sha===c.expected_source.git_blob);
 add("Ten_audit_three_pins_and_returned_Git",equalPin(pin(a),c.expected_audit)&&input.audit.sha===c.expected_audit.git_blob);
 const expectedEight={bytes:22166,git_blob:"9e1107097002502deb26cd9f80245261690b7e39",sha256:"bc1c3f4fd12d5d5a7d0bf0b09cfe882ea5b37b203cb5afa3b78a5dd423c28df0"};
 add("accepted_Eight_pattern_three_pins",equalPin(pin(b),expectedEight)&&input.accepted_eight_source.sha===expectedEight.git_blob);
 const expectedFoundation={bytes:218799,git_blob:"8a865176625283648a8a20dd2411ed77670eb0a2",sha256:"ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57"};
 add("accepted_Foundation_three_pins",equalPin(pin(f),expectedFoundation)&&input.foundation.sha===expectedFoundation.git_blob);
 const nr=JSON.parse(input.nine_review.content),nv=JSON.parse(input.nine_verification.content);
 add("genuine_Nine_report_exact_pin",equalPin(pin(input.nine_review.content),{bytes:63085,git_blob:"5abf5f8dedc137132f8f4eb791948a58ea73951b",sha256:"3332273e1806a65b45f83c1d45b001a28e3d74696991ba11d9f41619d0b69fed"}));
 add("genuine_Nine_verification_exact_pin",equalPin(pin(input.nine_verification.content),{bytes:119592,git_blob:"2bf6a9413c96d325a371fe516d5b4cbe3a654e72",sha256:"6899733f9ba291ef8e2e311f757c7480c0e65879762ccba078d19f8ef769e499"}));
 add("Nine_source_and_audit_current_genuine_review_bindings",nr.reviewed_commit===c.nine_commit&&nr.source.path===c.nine_source_path&&nr.audit.path===c.nine_audit_path&&equalPin(pin(n),nr.source)&&equalPin(pin(input.nine_audit.content),nr.audit));
 add("Nine_review_honest_native_pending",nr.schema==="p196-independent-source-api-review-v1"&&nr.status==="SOURCE_API_PASS_NATIVE_PENDING"&&nr.native_acceptance===false&&nr.checks_failed===0&&nr.checks_passed===272&&nv.checks_failed===0&&nv.checks_passed===252);
 const imports=x=>[...x.matchAll(/^import (\S+)\s*$/gm)].map(m=>m[1]);
 const nineModule="P196.Actual196NongrowthAdjacency.NineAncestorNineteenResidueZeroWitness";
 add("sole_direct_Nine_source_import",eq(imports(s),[nineModule]));
 add("sole_current_Ten_audit_import",eq(imports(a),[c.module]));
 const options=x=>[...x.matchAll(/^set_option ([^\n]+)$/gm)].map(m=>m[1]),want=["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"];
 add("exact_accepted_resource_options",eq(options(s),want)&&eq(options(a),want)&&eq(options(b),want));
 add("exact_namespace",s.includes("\nnamespace "+c.module+"\n")&&s.endsWith("end "+c.module+"\n"));
 add("four_public_endpoints_only",eq(allDecl(s).filter(x=>x.kind==="theorem"&&!x.private).map(x=>c.module+"."+x.name),c.endpoints));
 add("only_two_public_definitions",eq(allDecl(s).filter(x=>x.kind!=="theorem"&&!x.private).map(x=>x.name),["initialColumns","initialDigits"]));
 add("no_holes_new_axioms_or_unsafe_execution",![s,a].some(x=>/\b(sorry|admit|axiom|unsafe|native_decide|sorryAx)\b/.test(x)));
 add("no_new_trust_or_command_channels",![s,a].some(x=>/^\s*(?:opaque|constant|axioms|partial|noncomputable|macro|elab|run_cmd|#eval|#reduce|#check)\b/m.test(x)));
 add("no_disabled_linter_or_unbounded_resource_option",![s,a].some(x=>/set_option\s+(?:linter|debug|trace)|maxHeartbeats\s+0\b|maxRecDepth\s+0\b/.test(x)));
 const axioms=x=>[...x.matchAll(/^#print axioms (\S+)\s*$/gm)].map(m=>m[1]);
 add("both_full_four_axiom_print_lists",eq(axioms(s),c.endpoints)&&eq(axioms(a),c.endpoints));
 const names=[...new Set([...s.matchAll(/NineAncestorNineteenResidueZeroWitness\.([A-Za-z0-9_]+)/g)].map(m=>m[1]))],publicNames=allDecl(n).filter(x=>!x.private).map(x=>x.name);
 add("only_five_public_Nine_symbols_used",eq(names,["initialColumns","residue_zero_ancestor_numeral_realizes_columns","initialDigits","nine_predecessor_nine_step_window","numeric_first_palindrome_at_nineteen"])&&names.every(name=>publicNames.includes(name)));
 add("no_original196_attachment_in_formal_statements",![s,a].some(x=>/\borbit\s+196\b/.test(x)));
 const coreNames=[...new Set([...s.matchAll(/\bNat\.[A-Za-z0-9_]+/g)].map(m=>m[0]))];
 add("qualified_Nat_APIs_exist_in_accepted_Eight_pattern",coreNames.every(name=>b.includes(name)));
 return {checks,source_pin:pin(s),audit_pin:pin(a),source_axiom_commands:axioms(s),audit_axiom_commands:axioms(a),referenced_Nine_public_symbols:names};
}
function checkTenTypesAndReuse(input,pin){
 const {c,s,a,b,n,checks,eq,add,decl,block}=tenContext(input,pin),types={},raw={},expanded={};
 for(const m of s.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm)){const st=m.index+m[0].length,name=c.module+"."+m[1];raw[name]=s.slice(st,s.indexOf(":=",st));types[name]=raw[name].trim();}
 const ex=[...a.matchAll(/^example\b/gm)];
 for(const [j,m]of ex.entries()){const st=m.index+m[0].length;expanded[c.endpoints[j]]=a.slice(st,a.indexOf(":=",st)).trim();}
 add("all_four_complete_imported_types_equal",ex.length===4&&eq(types,expanded));
 add("all_four_zero_argument_colons_retained",Object.values(types).every(x=>x.startsWith(":\n")));
 add("exact_raw_type_lengths",eq(Object.values(raw).map(x=>pin(x).bytes),[245,1330,301,1023]));
 add("exact_trimmed_type_lengths",eq(Object.values(types).map(x=>pin(x).bytes),[243,1328,299,1021]));
 add("four_exact_FQN_audit_applications",c.endpoints.every(x=>a.includes("  exact "+x+"\n\n#print axioms "+x)));
 const old=JSON.parse(input.nine_review.content).full_public_types,oe=Object.keys(old),seedOld="6493499143999954074010003600300",seedNew="3261976291051922070000800030000";
 const listOld="([0, 1, 0, 0, 1, 0, 0, 1, 0] : List Nat)",listNew="([0, 0, 1, 0, 0, 1, 0, 0, 1, 0] : List Nat)";
 const window=old[oe[1]].replace("(∀ k : Fin 9,","(∀ k : Fin 10,").replace(listOld,listNew).replaceAll("iterPairs initialColumns 31 9","iterPairs initialColumns 31 10").replaceAll("iterPairs initialColumns 31 (9 +","iterPairs initialColumns 31 (10 +").replaceAll("iterPairs initialColumns 31 18","iterPairs initialColumns 31 19");
 const counter=old[oe[3]].replace("n % 9 = 4","n % 9 = 2").replace("(∀ k : Fin 9,","(∀ k : Fin 10,").replace(listOld,listNew).replaceAll("iterPairs f L 9","iterPairs f L 10").replaceAll("iterPairs f L (9 +","iterPairs f L (10 +").replaceAll("iterPairs f L 18","iterPairs f L 19");
 add("canonical_public_type_exact_seed_and_residue_delta",types[c.endpoints[0]]===old[oe[0]].replaceAll(seedOld,seedNew).replace("% 9 = 4","% 9 = 2"));
 add("window_public_type_exact_Nine_clock_and_index_delta",types[c.endpoints[1]]===window);
 add("counter_public_type_exact_Nine_clock_residue_index_delta",types[c.endpoints[3]]===counter);
 const pal=old[oe[2]].replaceAll(seedOld,seedNew).replaceAll(seedNew+" 19",seedNew+" 20").replace("Fin 19","Fin 20");
 add("first_palindrome_public_type_exact_shift_modulo_formatting",types[c.endpoints[2]].replace(/\s+/g," ")===pal.replace(/\s+/g," "));
 const ap=block(s,"private def asColumns","private def row0"),hp=block(s,"private theorem next_state_congr","private theorem initial_admissible"),cp=block(s,"private theorem canonical_folded_unique","private theorem state_join");
 add("asColumns_byte_identical_accepted_Eight",ap===block(b,"private def asColumns","private def row0"));
 add("three_generic_helpers_byte_identical_accepted_Eight",hp===block(b,"private theorem next_state_congr","private theorem initial_admissible"));
 add("canonical_uniqueness_byte_identical_accepted_Eight",cp===block(b,"private theorem canonical_folded_unique","private theorem state_join"));
 const forwardMap={"1932799399290870008604100010":seedNew,"3049191999135602001740806000":seedOld,"SevenAncestorSeventeenResidueZeroWitness":"NineAncestorNineteenResidueZeroWitness","numeric_orbit5":"numeric_orbit4","28":"31","5":"4","4":"3"};
 const forward=t=>t.replace(/1932799399290870008604100010|3049191999135602001740806000|SevenAncestorSeventeenResidueZeroWitness|numeric_orbit5|\b(?:28|5|4)\b/g,x=>forwardMap[x]);
 const inverseMap=Object.fromEntries(Object.entries(forwardMap).map(([x,y])=>[y,x])),inverse=t=>t.replace(/3261976291051922070000800030000|6493499143999954074010003600300|NineAncestorNineteenResidueZeroWitness|numeric_orbit4|\b(?:31|4|3)\b/g,x=>inverseMap[x]);
 const transport=[];
 for(const name of ["numeric_tail","state_join","tail_state","tail_carry"]){const before=decl(b,name),after=decl(s,name);add("accepted_transport_forward_inverse_"+name,forward(before)===after&&inverse(after)===before);transport.push({name,before:pin(before),after:pin(after),forward_exact:forward(before)===after,inverse_exact:inverse(after)===before});}
 const wb=decl(b,"width_at_least_twenty_seven"),wa=decl(s,"width_at_least_thirty");
 add("width_helper_exact_scalar_specialization",wa===wb.replaceAll("width_at_least_twenty_seven","width_at_least_thirty").replace(/\b(?:28|27)\b/g,x=>x==="28"?"31":"30"));
 add("no_private_rows_in_public_types",!Object.values(types).some(x=>/\b(?:row\d+|oldColumns|tail_state|numeric_tail)\b/.test(x)));
 return {checks,full_public_types:types,full_expanded_types:expanded,raw_public_types:raw,type_pins:c.endpoints.map(endpoint=>({endpoint,raw:pin(raw[endpoint]),trimmed:pin(types[endpoint])})),reused_asColumns:{...pin(ap),body:ap},reused_helpers:{...pin(hp),body:hp},reused_canonical_uniqueness:{...pin(cp),body:cp},transport_reuse:{forward_map:forwardMap,inverse_map:inverseMap,theorems:transport},width_helper_pin:pin(wa)};
}
function checkTenPrefixAndTransport(input,pin){
 const {c,s,n,checks,eq,add,decl,allDecl}=tenContext(input,pin),spec=JSON.parse(input.root_spec.content),orbit=JSON.parse(input.root_orbit.content),prior=JSON.parse(input.nine_orbit.content),priorSpec=JSON.parse(input.nine_spec.content),priorVerification=JSON.parse(input.nine_verification.content);
 const oldNumeric=priorVerification.numeric,actual=orbit.actual,seed=spec.seed,oldSeed=prior.seed,join="33527179258192699728196187282423";
 const digits=n=>Array.from(n.toString()).reverse().map(Number),fold=d=>d.map((v,i)=>v+d[d.length-1-i]),rev=n=>BigInt(Array.from(n.toString()).reverse().join(""));
 const next=q=>{const carries=[0],out=[];for(let i=0;i<q.length;i++){out.push((q[i]+carries[i])%10);carries.push(Math.floor((q[i]+carries[i])/10));}const growth=carries[q.length],output=growth===0?out:out.concat(growth);return {carries,output,growth,width:output.length,columns:fold(output)};};
 const literal=text=>JSON.parse(text.match(/\[[0-9,\s]+\]/)[0]);
 const initial=literal(decl(s,"initialDigits")),rows=Array.from({length:4},(_,i)=>literal(decl(s,"row"+i)));
 add("root_Ten_seed_literal",seed==="3261976291051922070000800030000"&&orbit.seed===seed);
 add("root_Ten_exact_twenty_one_entries",actual.length===21&&actual.every((a,i)=>a.step===i));
 add("root_Nine_immutable_current_pair",spec.nine_source_pair===c.nine_commit&&spec.nine_computational_commit==="347a9e9e9fc7a8a8782b02a8e09aadc0b88f194b");
 add("four_private_prefix_rows_only",eq(allDecl(s).filter(x=>/^row\d+$/.test(x.name)).map(x=>x.name),["row0","row1","row2","row3"]));
 add("four_new_numeric_steps_only",eq(allDecl(s).filter(x=>/^numeric_step\d+$/.test(x.name)).map(x=>x.name),["numeric_step0","numeric_step1","numeric_step2","numeric_step3"]));
 add("three_new_folded_steps_only",eq(allDecl(s).filter(x=>/^step\d+$/.test(x.name)).map(x=>x.name),["step0","step1","step2"]));
 add("initial_word_literal_canonical",eq(initial,digits(BigInt(seed)))&&initial.length===31&&initial[30]===3&&initial.every(x=>x<=9&&x>=0)&&initial.reduce((v,x,i)=>v+BigInt(x)*10n**BigInt(i),0n)===BigInt(seed));
 add("initial_fold_realization_and_admissibility",eq(fold(initial),rows[0])&&rows[0][0]>0&&rows[0].every((x,i)=>x<=18&&x===rows[0][30-i]&&(i!==30-i||x%2===0)));
 add("initial_residue_phase_actual",BigInt(seed)%11n===0n&&BigInt(seed)%9n===2n&&spec.mod11===0&&spec.mod9===2);
 const certificates=[];
 for(let t=0;t<4;t++){
  const a=actual[t],d=digits(BigInt(a.n)),q=fold(d),z=next(q),m=decl(s,"numeric_step"+t).match(/Lychrel196\.step (\d+) = (\d+) := by decide/);
  add("new_prefix_numeric_step_"+t,BigInt(a.n)+rev(BigInt(a.n))===BigInt(actual[t+1].n)&&a.next===actual[t+1].n);
  add("new_prefix_source_numeric_step_"+t,!!m&&m[1]===a.n&&m[2]===actual[t+1].n);
  add("new_prefix_source_row_"+t,eq(q,rows[t])&&eq(q,a.columns)&&d.length===a.width);
  add("new_prefix_carry_and_output_"+t,eq(z.carries,a.carries)&&z.growth===a.growth&&z.width===actual[t+1].width&&eq(z.output,digits(BigInt(actual[t+1].n)))&&eq(z.columns,actual[t+1].columns));
  add("new_prefix_nonpalindrome_"+t,BigInt(a.n)!==rev(BigInt(a.n))&&a.palindrome===false);
  certificates.push({time:t,value:a.n,reversed:rev(BigInt(a.n)).toString(),next:a.next,width:a.width,columns:q,carries:z.carries,growth:z.growth});
 }
 for(let t=0;t<3;t++){
  const expected="private theorem step"+t+" :\n    nextWidth (asColumns row"+t+") row"+t+".length = row"+(t+1)+".length ∧\n      (∀ i : Fin row"+(t+1)+".length,\n        nextColumns (asColumns row"+t+") row"+t+".length i.val =\n          asColumns row"+(t+1)+" i.val) := by decide";
  add("closed_folded_step_exact_"+t,decl(s,"step"+t).trim()===expected);
 }
 for(let t=0;t<5;t++){
  const body=decl(s,"numeric_orbit"+t).trim(),m=body.match(/Lychrel196\.orbit (\d+) (\d+) = (\d+) :=/);
  const ending=t===0?":= rfl":":= by\n  change Lychrel196.step (Lychrel196.orbit "+seed+" "+(t-1)+") = "+actual[t].n+"\n  rw [numeric_orbit"+(t-1)+"]\n  exact numeric_step"+(t-1);
  add("five_prefix_orbit_bindings_"+t,!!m&&m[1]===seed&&Number(m[2])===t&&m[3]===actual[t].n&&body.endsWith(ending));
 }
 const oldJoin=decl(s,"old_numeric_join").trim(),oldOrbit3=decl(n,"numeric_orbit3");
 add("closed_old_join_exact_literal_current_Nine",oldJoin==="private theorem old_numeric_join :\n    Lychrel196.orbit "+oldSeed+" 3 = "+join+" := by decide"&&oldOrbit3.includes("Lychrel196.orbit "+oldSeed+" 3 = "+join+" := by"));
 add("actual_join_new4_equals_old3",actual[4].n===join&&prior.orbit[3]===join&&spec.earliest_numeric_join_to_nine.new_step===4&&spec.earliest_numeric_join_to_nine.old_step===3&&spec.earliest_numeric_join_to_nine.value===join);
 add("prior_review_evidence_reused_without_recomputation",oldNumeric.source_numeric_transitions===19&&oldNumeric.source_orbit_bindings===20&&priorVerification.checks_failed===0&&oldNumeric.checks.every(x=>x.status==="PASS"));
 const tailBindings=[];
 for(let t=4;t<=20;t++){
  const k=t-1,a=actual[t],same=a.n===prior.orbit[k]&&eq(a.columns,prior.rows[k])&&a.width===prior.rows[k].length&&a.growth===prior.growth[k]&&a.palindrome===(k===19);
  add("literal_tail_matches_previously_reviewed_Nine_"+t,same);
  if(t<20)add("literal_tail_carry_vector_reuses_Nine_certificate_"+t,eq(a.carries,oldNumeric.certificates[k].carry)&&a.next===prior.orbit[k+1]);
  tailBindings.push({new_time:t,old_time:k,value:a.n,exact_literal_match:same});
 }
 add("full_Q_exact_current_Nine_at_shifted_time",spec.incoming_steps===10&&spec.Q_width===34&&eq(spec.full_Q,priorSpec.distinguished_row)&&eq(actual[10].columns,spec.full_Q)&&actual[10].n===spec.Q_numeric_value&&actual[10].width===34);
 add("incoming_ten_clocks_exact",eq(spec.incoming_growth_bits,[0,0,1,0,0,1,0,0,1,0])&&eq(actual.slice(0,10).map(x=>x.growth),spec.incoming_growth_bits));
 add("future_nine_clocks_exact",eq(spec.future_growth_bits,priorSpec.future_growth)&&eq(actual.slice(10,19).map(x=>x.growth),spec.future_growth_bits));
 add("same_upper_sixth_cut_from_joined_Q",actual[10].carries[34-6]===1&&eq(actual[10].carries,oldNumeric.certificates[9].carry));
 add("same_seven_head_pairs",eq(actual.slice(10,17).map(x=>x.columns[0]),priorSpec.head0)&&eq(actual.slice(10,17).map(x=>x.columns[1]),priorSpec.head1));
 add("terminal_low_exact_shift",spec.first_terminal_low_step===19&&actual[19].width===37&&actual[19].columns.every(x=>x<=9)&&eq(actual[19].columns,prior.rows[18]));
 add("first_palindrome_exact_shift",spec.first_palindrome_step===20&&spec.first_palindrome===oldNumeric.first_palindrome&&actual[20].n===oldNumeric.first_palindrome&&actual.slice(0,20).every(x=>x.palindrome===false)&&actual[20].palindrome===true);
 const w=decl(s,"ten_predecessor_nine_step_window"),pal=decl(s,"numeric_first_palindrome_at_twenty"),state=decl(s,"state_join");
 add("both_canonical_join_representations_from_public_sources",state.includes("iterPairs_representation "+seed)&&state.includes("iterPairs_representation "+oldSeed)&&state.includes("canonical_folded_unique")&&state.includes("(hdf i hiNew).symm.trans ((hcol i hi).trans (hef i hi))"));
 add("incoming_prefix_four_direct_carries",Array.from({length:4},(_,t)=>"(carry_of_state initialColumns 31 "+t+" row"+t+" h"+t+").trans (by decide)").every(x=>w.includes(x)));
 add("incoming_later_six_exact_old_indices",Array.from({length:6},(_,j)=>"(tail_carry "+j+").trans (holdIncoming ⟨"+(3+j)+", by decide⟩)").every(x=>w.includes(x)));
 add("time10_and_time19_shift_bindings",w.includes("have h10 := tail_state 6")&&w.includes("have h19 := tail_state 15")&&w.includes("h10.1.trans holdWidth9")&&w.includes("h19.1.trans holdWidth18"));
 add("full_row_and_prefix_use_same_bounded_tail_state",w.includes("(h10.2 i.val hfit).trans (holdFullRow i)")&&w.includes("(h10.2 i.val hfit).trans (holdPrefix i)"));
 add("upper_cut_uses_same_Q_congruence",w.includes("(iterPairs oldColumns 31 9).1 h10.2")&&w.includes("(Nat.sub_le (iterPairs oldColumns 31 9).1 6)).trans holdUpper"));
 add("future_shifts_use_normalized_six_plus_k",w.includes("using tail_carry (6 + k.val)")&&w.includes("using tail_state (6 + k.val)")&&w.includes("simpa only [← Nat.add_assoc, Nat.reduceAdd]"));
 add("head_indices_proven_with_accepted_width_bound",w.includes("width_at_least_thirty oldColumns (9 + k.val) holdAdmissible")&&w.includes("(by decide : 0 < 30) hw")&&w.includes("(by decide : 1 < 30) hw"));
 add("terminal_low_transfers_all_in_range_columns",w.includes("h19.2 i hfit")&&w.includes("_ ≤ 9 := holdTerminal i hfit"));
 add("palindrome_exact_three_conjunct_projection",pal.includes("numeric_tail 16")&&pal.includes("refine ⟨hj.trans hold.1, ?_, ?_⟩")&&pal.includes("exact hold.2.1")&&pal.includes("exact hold.2.2 ⟨k.val - 1, hfit⟩"));
 add("palindrome_early_four_closed_cases",Array.from({length:4},(_,i)=>"rw [hk"+i+", numeric_orbit"+i+"]\n        decide").every(x=>pal.includes(x)));
 add("palindrome_later_old_index_range_exact",pal.includes("numeric_tail (k.val - 4)")&&pal.includes("rw [ht.1, ht.2] at htail")&&pal.includes("old_index_fit k"));
 const indexCases=Array.from({length:20},(_,k)=>({k,early:k<4,old:k>=4?k-1:null,offset:k>=4?k-4:null}));
 add("all_twenty_indices_covered_exactly",indexCases.every(x=>x.early?(x.k>=0&&x.k<=3):(4+x.offset===x.k&&3+x.offset===x.old&&x.old<19)));
 const counter=decl(s,"ten_predecessors_and_residues_do_not_exclude_forward_terminal");
 add("counterproof_supplies_current_canonical_same_history",counter.includes("⟨ha, hincoming, _hwidth10, _hfullrow10, hprefix, hupper, hclock, hheads, _hwidth19, hterminal⟩")&&counter.includes("exact hall "+seed+" initialDigits initialColumns 31\n    hcanonical hfold hmod11 hmod9 ha hincoming hprefix hupper hclock hheads hterminal"));
 return {checks,new_prefix_certificates:certificates,tail_literal_bindings:tailBindings,index_cases:indexCases,source_new_numeric_steps:4,source_new_folded_steps:3,one_closed_prior_join_value:join,prior_tail_arithmetic_recomputed:false,accepted_proof_reexecutions:0,search_executions:0,native_executions:0,unused_post_palindrome_transition:"The extra next value at new20 is not required by the Lean claims and is not reexecuted here."};
}
function checkTenDocumentation(input,pin,types){
 const {c,s,a,b,n,checks,eq,add,equalPin,block}=tenContext(input,pin),docs=input.docs,J=name=>JSON.parse(docs[name].content);
 const api=J("API_BINDINGS.json"),reuse=J("REUSE_AND_TRANSPORT_DELTA.json"),prov=J("PROVENANCE.json"),dep=J("DEPENDENCY_STATUS.json"),gen=J("GENERATOR_INPUT_MANIFEST.json"),receipt=J("PUBLICATION_READBACK.json"),author=J("AUTHOR_CHECKS.json"),numeric=J("NUMERICAL_BINDINGS.json");
 for(const [name,r]of Object.entries(docs))add("full_document_Git_authentication_"+name,pin(r.content).git_blob===r.sha);
 add("paired_source_actual_parent",input.pair_git.sha===c.pair&&eq(input.pair_git.parents.map(p=>p.sha),[c.root_commit]));
 const pd=input.pair_delta.files,df=input.author_delta.files;
 add("pair_exact_two_source_additions",input.pair_delta.ahead_by===1&&input.pair_delta.behind_by===0&&pd.length===2&&eq(pd.map(f=>f.filename).sort(),[c.source_path,c.audit_path].sort())&&pd.every(f=>f.status==="added"&&f.sha===(f.filename===c.source_path?pin(s).git_blob:pin(a).git_blob)));
 add("final_docs_exact_ten_additions_no_source_edits",input.author_delta.ahead_by===2&&input.author_delta.behind_by===0&&df.length===10&&eq(df.map(f=>f.filename).sort(),Object.keys(docs).map(n=>c.author_prefix+"/"+n).sort())&&df.every(f=>f.status==="added"&&f.sha===docs[f.filename.slice(c.author_prefix.length+1)].sha));
 add("final_author_receipt_only_one_added_path",input.author_receipt_delta.ahead_by===1&&input.author_receipt_delta.files.length===1&&input.author_receipt_delta.files[0].filename===c.author_prefix+"/PUBLICATION_READBACK.json"&&input.author_receipt_delta.files[0].status==="added"&&input.author_receipt_delta.files[0].sha===docs["PUBLICATION_READBACK.json"].sha);
 add("author_API_current_source_audit_origins",api.paired_commit===c.pair&&api.source.commit===c.pair&&api.audit.commit===c.pair&&api.source.path===c.source_path&&api.audit.path===c.audit_path&&equalPin(pin(s),api.source)&&equalPin(pin(a),api.audit));
 add("author_API_module_import_endpoints_exact",api.module===c.module&&eq(api.imports,["P196.Actual196NongrowthAdjacency.NineAncestorNineteenResidueZeroWitness"])&&eq(api.endpoints,c.endpoints));
 add("author_API_all_trimmed_maps_actual",eq(api.full_public_types,types.full_public_types)&&eq(api.full_expanded_types,types.full_expanded_types)&&eq(api.full_expanded_audit_types,types.full_expanded_types));
 add("author_raw_type_delimiter_convention_exact",c.endpoints.every(n=>api.raw_public_types[n]+" "===types.raw_public_types[n]));
 add("author_full_audit_and_axiom_commands_exact",api.whole_imported_audit===a&&eq(api.source_axiom_commands,c.endpoints)&&eq(api.audit_axiom_commands,c.endpoints)&&api.full_expanded_audit_matches_public_type_byte_for_byte===true);
 add("author_zero_arguments_and_native_pending",eq(api.public_argument_counts,Object.fromEntries(c.endpoints.map(n=>[n,0])))&&api.native_acceptance===false&&api.status==="SOURCE_ONLY_NATIVE_PENDING");
 add("reused_helper_source_pins_and_actual_bodies",reuse.source.commit===c.pair&&equalPin(pin(s),reuse.source)&&reuse.baseline.commit===c.eight_commit&&equalPin(pin(b),reuse.baseline)&&reuse.reused_asColumns.body===types.reused_asColumns.body&&reuse.reused_generic_helpers.body===types.reused_helpers.body&&reuse.exact_canonical_uniqueness.body===types.reused_canonical_uniqueness.body);
 add("reused_helper_fragment_pins",equalPin(types.reused_asColumns,reuse.reused_asColumns)&&equalPin(types.reused_helpers,reuse.reused_generic_helpers)&&equalPin(types.reused_canonical_uniqueness,reuse.exact_canonical_uniqueness));
 const tr=reuse.transport_specialization,oldBlock=block(b,"private theorem old_numeric_join","private theorem incoming_index_cases"),newBlock=block(s,"private theorem old_numeric_join","private theorem incoming_index_cases");
 add("whole_transport_before_after_are_actual_source_intervals",tr.old===oldBlock&&tr.new===newBlock);
 const fm={...types.transport_reuse.forward_map,"35092086520047364102468920043":"33527179258192699728196187282423","width_at_least_twenty_seven":"width_at_least_thirty","27":"30"};
 const im=Object.fromEntries(Object.entries(fm).map(([x,y])=>[y,x]));
 const apply=(text,map)=>{if(!Object.keys(map).every(x=>/^\w+$/.test(x)))throw Error("unsupported replacement token");const rx=Object.keys(map).sort((x,y)=>y.length-x.length).map(x=>/^\d+$/.test(x)?"\\b"+x+"\\b":x).join("|");return text.replace(new RegExp(rx,"g"),m=>map[m]);};
 add("whole_transport_independent_forward_and_inverse",apply(oldBlock,fm)===newBlock&&apply(newBlock,im)===oldBlock);
 add("declared_transport_maps_current_exact",eq(tr.number_token_map,{"4":"3","5":"4","27":"30","28":"31"})&&tr.whole_forward_executed===true&&tr.whole_inverse_executed===true);
 add("public_dependency_consumption_exact",equalPin(pin(n),reuse.exact_endpoint_consumption.prior_source)&&reuse.exact_endpoint_consumption.canonical==="residue_zero_ancestor_numeral_realizes_columns"&&reuse.exact_endpoint_consumption.window==="nine_predecessor_nine_step_window"&&reuse.exact_endpoint_consumption.first_palindrome==="numeric_first_palindrome_at_nineteen"&&reuse.no_Seven_or_Eight_import===true);
 add("Nine_dependency_source_and_audit_pins",dep.prior_source.commit===c.nine_commit&&dep.prior_audit.commit===c.nine_commit&&equalPin(pin(n),dep.prior_source)&&equalPin(pin(input.nine_audit.content),dep.prior_audit));
 add("Nine_dependency_genuine_report_pin",dep.prior_independent_review.commit===c.nine_review_commit&&dep.prior_independent_review.path===c.nine_review_path&&equalPin(pin(input.nine_review.content),dep.prior_independent_review)&&dep.prior_independent_review.status==="SOURCE_API_PASS_NATIVE_PENDING");
 add("Nine_dependency_native_pending_order_honest",dep.prior_native_acceptance===false&&dep.no_native_claim===true&&dep.old_Seven_or_Eight_objects_required===false&&dep.required_order==="Compile/replay/audit Nine first, then use its actual accepted object for Ten");
 add("root_Ten_inputs_actual_three_pins",equalPin(pin(input.root_spec.content),prov.computational_inputs.specification)&&equalPin(pin(input.root_orbit.content),prov.computational_inputs.exact_orbit)&&prov.computational_inputs.specification.commit===c.root_commit&&prov.computational_inputs.exact_orbit.commit===c.root_commit);
 add("provenance_all_source_dependency_bindings_actual",equalPin(pin(s),prov.source)&&equalPin(pin(a),prov.audit)&&equalPin(pin(b),prov.template_source)&&equalPin(pin(n),prov.imported_new_source)&&equalPin(pin(input.nine_review.content),prov.same_cohort_supplier_independent_review));
 add("provenance_scope_native_pending_no_attachment",prov.status==="SOURCE_ONLY_NATIVE_PENDING"&&prov.native_calls===0&&prov.original_endpoint_requests===0&&prov.search_repetitions===0&&prov.original196_attachment===false&&prov.minimality_claim===false);
 add("author_counts_are_prior_author_checks_only",author.checks.length===44&&author.checks_passed===44&&author.checks_failed===0&&author.checks.every(x=>x.pass===true)&&author.native_calls===0&&author.native_acceptance===false);
 add("author_fixed_data_counts_and_reuse_honest",numeric.checks.length===54&&numeric.checks_passed===54&&numeric.checks_failed===0&&numeric.checks.every(x=>x.pass===true)&&numeric.new_numeric_steps_recomputed===4&&numeric.accepted_tail_arithmetic_recomputed===0&&numeric.search_repetitions===0&&numeric.native_calls===0);
 add("generator_raw_input_and_output_identity",equalPin(pin(input.root_spec.content),gen.raw_inputs.ten_spec)&&equalPin(pin(input.root_orbit.content),gen.raw_inputs.ten_orbit)&&equalPin(pin(input.nine_spec.content),gen.raw_inputs.nine_spec)&&equalPin(pin(b),gen.raw_inputs.eight_source)&&equalPin(pin(s),gen.outputs.source)&&equalPin(pin(a),gen.outputs.audit)&&equalPin(pin(docs["generate_ten_witness.js"].content),gen.generator_identity));
 const rs=JSON.parse(input.root_spec.content),ns=JSON.parse(input.nine_spec.content),normalized={...rs,incoming_growth:rs.incoming_growth_bits,future_growth:rs.future_growth_bits,distinguished_row:rs.full_Q,distinguished_prefix:rs.full_Q.slice(0,11),head0:ns.head0,head1:ns.head1};
 add("generator_normalized_spec_exact_no_invented_data",eq(gen.normalized_spec,normalized));
 add("generator_type_objects_match_current_types_and_digests",eq(Object.keys(gen.public_types),c.endpoints)&&c.endpoints.every(n=>gen.public_types[n].type===types.full_public_types[n]&&equalPin(pin(types.full_public_types[n]),gen.public_types[n])));
 const records=new Map([[c.source_path,input.source],[c.audit_path,input.audit],...Object.entries(docs).map(([n,r])=>[c.author_prefix+"/"+n,r])]);
 add("all_eleven_pre_receipt_file_readbacks_actual",receipt.complete_file_readbacks===11&&receipt.readbacks.length===11&&new Set(receipt.readbacks.map(r=>r.path)).size===11&&receipt.readbacks.every(r=>records.has(r.path)&&equalPin(pin(records.get(r.path).content),r)&&records.get(r.path).sha===r.returned_git_blob&&r.full_readback===true));
 add("receipt_source_and_doc_commits_exact",receipt.paired_source_commit===c.pair&&receipt.documentary_commit==="8520f1d15dee4bff65a0855193ccbf7826568a2c"&&receipt.source_unchanged_since_pair===true&&receipt.readbacks.every(r=>r.commit===([c.source_path,c.audit_path].includes(r.path)?c.pair:receipt.documentary_commit)));
 const actualPaths=[...pd,...df.filter(f=>!f.filename.endsWith("/PUBLICATION_READBACK.json"))].map(f=>f.filename).sort();
 add("receipt_Git_added_paths_match_actual_union",receipt.exact_compare.base===c.root_commit&&receipt.exact_compare.head===receipt.documentary_commit&&eq(receipt.exact_compare.exact_added_paths.slice().sort(),actualPaths));
 add("receipt_dependency_peer_and_pending_boundary_actual",equalPin(pin(input.nine_review.content),receipt.same_cohort_Nine_review)&&receipt.same_cohort_Nine_review.commit===c.nine_review_commit&&receipt.native_acceptance===false&&receipt.native_calls===0&&receipt.original_endpoint_requests===0&&receipt.original_payload_reads===0);
 return {checks,whole_transport:{before:pin(oldBlock),after:pin(newBlock),forward_map:fm,inverse_map:im,forward_exact:apply(oldBlock,fm)===newBlock,inverse_exact:apply(newBlock,im)===oldBlock},document_pins:Object.fromEntries(Object.entries(docs).map(([n,r])=>[n,pin(r.content)])),author_generator_executed_by_reviewer:false,native_executions:0};
}
function verifyTenReview(input,pin){
 const envelope=checkTenEnvelope(input,pin),types=checkTenTypesAndReuse(input,pin),numeric=checkTenPrefixAndTransport(input,pin),documentation=checkTenDocumentation(input,pin,types);
 const checks=[...envelope.checks,...types.checks,...numeric.checks,...documentation.checks];
 return {schema:"p196-ten-ancestor-independent-executed-checks-v1",status:checks.every(x=>x.status==="PASS")?"EXECUTED_SOURCE_PREFIX_TRANSPORT_AND_DOCUMENT_CHECKS_PASS_NATIVE_PENDING":"FAIL",checks_passed:checks.filter(x=>x.status==="PASS").length,checks_failed:checks.filter(x=>x.status!=="PASS").length,checks,envelope,types,numeric,documentation,native_executions:0,original_terminal_requests:0,original_artifact_requests:0,accepted_proof_reexecutions:0,old_tail_arithmetic_recomputed:false,author_generator_executions:0,inverse_search_executions:0};
}
