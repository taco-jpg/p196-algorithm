function shortReviewContext(input,pin){
 const checks=[],add=(name,ok,detail=null)=>checks.push({name,status:ok?"PASS":"FAIL",detail});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),c=input.config,s=input.source.content,a=input.audit.content,b=input.accepted_source.content,f=input.foundation.content;
 const equalPin=(p,q)=>p.bytes===q.bytes&&p.sha256===q.sha256&&p.git_blob===(q.git_blob||q.git_blob_sha1);
 return {checks,add,eq,c,s,a,b,f,equalPin};
}

function checkShortSourceEnvelope(input,pin,context){
 const {checks,add,eq,c,s,a,b,f,equalPin}=context(input,pin);
 for(const [name,file,expected]of [["source",input.source,c.expected_source],["audit",input.audit,c.expected_audit],["foundation",input.foundation,{bytes:218799,git_blob:"8a865176625283648a8a20dd2411ed77670eb0a2",sha256:"ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57"}],["accepted_canonical_pattern",input.accepted_source,{bytes:10805,git_blob:"d0eb603e1e2baaf4dc6c4af3d25093a396ac4854",sha256:"454e5c044e2c48b6700f6c5eff2753c55aa0eddcd1a15dc287cd87884c611df6"}]])add(name+"_actual_full_hash",equalPin(pin(file.content),expected)&&file.sha===expected.git_blob,pin(file.content));
 add("paired_actual_commit_and_parent",input.pair_git.sha===c.pair&&eq(input.pair_git.parents.map(x=>x.sha),["43fa0e763df9c2c80e7a53af1fe27ae60370f10f"]));
 add("paired_exact_two_added_source_files",input.pair_delta.ahead_by===1&&input.pair_delta.behind_by===0&&input.pair_delta.files.length===2&&input.pair_delta.files.every(x=>x.status==="added")&&eq(input.pair_delta.files.map(x=>x.filename).sort(),[c.source_path,c.audit_path].sort()));
 const imports=x=>[...x.matchAll(/^import (.+)$/gm)].map(m=>m[1]),options=x=>[...x.matchAll(/^set_option (.+)$/gm)].map(m=>m[1]),prints=x=>[...x.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);
 add("foundation_only_source_import",eq(imports(s),["P196.Foundations.LychrelDigitSums"]));
 add("audit_only_current_module_import",eq(imports(a),[c.module]));
 add("exact_source_namespace",eq([...s.matchAll(/^namespace (.+)$/gm)].map(x=>x[1]),[c.module])&&eq([...s.matchAll(/^end (.+)$/gm)].map(x=>x[1]),[c.module]));
 add("same_accepted_source_options",eq(options(s),options(b))&&eq(options(a),options(s))&&eq(options(s),["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"]));
 add("exact_open_namespaces",s.includes("open DecimalDigits FoldedDecimal Lychrel196\n")&&a.includes("open DecimalDigits FoldedDecimal Lychrel196\n")&&a.includes("open "+c.module+"\n"));
 const clean=s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
 add("no_unproved_or_unsafe_terms",!/\b(sorry|admit|axiom|unsafe|native_decide|implemented_by)\b/.test(clean)&&!/^#(eval|run|exec|reduce)\b/m.test(clean));
 add("only_requested_print_commands",eq(prints(s),c.endpoints)&&eq(prints(a),c.endpoints)&&[...s.matchAll(/^#/gm)].length===2&&[...a.matchAll(/^#/gm)].length===2);
 add("exact_two_public_theorems",eq([...s.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm)].map(x=>c.module+"."+x[1]),c.endpoints));
 add("exact_seven_private_helpers",eq([...s.matchAll(/^private theorem ([A-Za-z0-9_]+)\b/gm)].map(x=>x[1]),["nongrowing_outer_scalar","growing_outer_one_scalar","growing_second_scalar","eighteen_emission_scalar","nongrowing_impossible","growing_impossible","same_canonical_columns"]));
 add("exact_single_public_prefix_definition",eq([...s.matchAll(/^def ([A-Za-z0-9_]+)\b/gm)].map(x=>x[1]),["forbiddenPrefix"])&&s.includes("def forbiddenPrefix : Nat → Nat\n  | 0 => 1\n  | 1 => 10\n  | 2 => 3\n  | _ => 0\n"));
 return {checks};
}

function checkShortTypesAndReuse(input,pin,context){
 const {checks,add,eq,c,s,a,b,f,equalPin}=context(input,pin),types={},rawTypes={},auditTypes={};
 const declarations=[...s.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm)],examples=[...a.matchAll(/^example\b/gm)];
 for(const m of declarations){const start=m.index+m[0].length,end=s.indexOf(":=",start),name=c.module+"."+m[1];rawTypes[name]=s.slice(start,end);types[name]=rawTypes[name].trim();}
 for(let j=0;j<examples.length;j++){const start=examples[j].index+examples[j][0].length;auditTypes[c.endpoints[j]]=a.slice(start,a.indexOf(":=",start)).trim();}
 add("two_full_expanded_audits",examples.length===2&&eq(types,auditTypes));
 add("exact_trimmed_type_lengths",eq(Object.values(types).map(x=>pin(x).bytes),[148,169]));
 add("exact_raw_type_lengths",eq(Object.values(rawTypes).map(x=>pin(x).bytes),[154,175]));
 add("generic_exact_width_and_prefix",types[c.endpoints[0]]==="(p : Nat → Nat) (L : Nat) (ha : Admissible L p)\n    (hL : 3 ≤ L)\n    (hp : ∀ i : Nat, i < 3 → nextColumns p L i = forbiddenPrefix i) : False");
 add("actual196_exact_same_row_type",types[c.endpoints[1]]==="(k : Nat) (d : Nat → Nat) (W : Nat)\n    (hc : Canonical (orbit 196 k) d W) (hW : 4 ≤ W)\n    (hp : ∀ i : Nat, i < 3 → columnSum d W i = forbiddenPrefix i) : False");
 add("audit_explicit_five_and_six_arguments",a.includes("exact "+c.endpoints[0]+" p L ha hL hp\n")&&a.includes("exact "+c.endpoints[1]+" k d W hc hW hp\n"));
 function helper(text){const start=text.indexOf("private theorem same_canonical_columns"),end=text.indexOf("/--",start);return text.slice(start,end);}
 add("accepted_same_canonical_helper_byte_identical",helper(s)===helper(b));
 function transport(text,endpoint){const start=text.indexOf("theorem "+endpoint),proof=text.indexOf(":= by",start)+5,end=text.indexOf("\n#print axioms",proof);return text.slice(proof,end);}
 const oldBody=transport(b,"actual196_row_cannot_have_oldest_prefix"),body=transport(s,"actual196_row_cannot_have_one_ten_three_prefix"),expected=oldBody.replaceAll("forbidden_oldest_prefix_no_predecessor","one_ten_three_prefix_no_predecessor").replaceAll("27","3");
 add("accepted_actual196_transport_only_intended_substitutions",body===expected);
 add("initial_case_accepted_width_bound_reused",body.includes("DecimalWidthGrowth.numeric196_width_bounds 0")&&body.includes("DecimalQuantitativeMass.decimalLength_of_canonical 196 e L he")&&!body.includes("decimalLength 196 = 3 := by decide"));
 add("successor_same_predecessor_binding",body.includes("canonical_exists (orbit 196 k) hpos")&&body.includes("let p : Nat → Nat := columnSum e L")&&body.includes("representation_next (orbit 196 k) e p L hprev (fun _ _ => rfl)")&&body.includes("Canonical (step (orbit 196 k)) d W := hc"));
 add("successor_same_canonical_width_transport",body.includes("have hwidth : W = nextWidth p L")&&body.includes("same_canonical_columns (step (orbit 196 k)) d f")&&body.includes("(hcols i hfit).symm.trans (heq.symm.trans (hp i hi))"));
 add("successor_predecessor_width_minimum",body.includes("have hmax : nextWidth p L ≤ L + 1")&&body.includes("have hL : 3 ≤ L := by omega"));
 return {checks,full_public_types:types,full_expanded_types:auditTypes,type_pins:Object.keys(types).map(name=>({endpoint:name,raw:pin(rawTypes[name]),trimmed:pin(types[name])})),reused_helper_pin:pin(helper(s)),reused_transport_pin:pin(body)};
}

function checkShortApisAndScalars(input,pin,context){
 const {checks,add,eq,c,s,a,b,f,equalPin}=context(input,pin);
 for(const name of ["carry_bounded","folded_carry_transition","folded_emission_no_overflow","next_column_overflow_outer","folded_emission_overflow","value_injective","orbit_positive","canonical_exists","canonical_admissible","representation_next","decimalLength_of_canonical","numeric196_width_bounds"])add("foundation_public_api_"+name,new RegExp("^theorem "+name+"\\b","m").test(f));
 add("both_actual_carry_clocks_covered",s.includes("by_cases hng : carry p L = 0")&&s.includes("have hg : carry p L = 1 := by omega")&&s.includes("carry_bounded p L ha.2.2.1 L (Nat.le_refl L)"));
 add("exact_nongrowing_scalar_application",s.includes("nongrowing_outer_scalar (p 0) (carry p (L - 1)) ha.2.1 hback' hout"));
 add("exact_growing_outer_scalar_application",s.includes("growing_outer_one_scalar (p 0) (carry p 1) ha.2.1 hfirst houter"));
 add("exact_growing_second_scalar_application",s.includes("growing_second_scalar (p 1) (carry p (L - 1)) (carry p (L - 2))")&&s.includes("(ha.2.2.1 1 (by omega)) hb hc hback' heone.symm"));
 add("exact_third_output_scalar_application",s.includes("eighteen_emission_scalar ((p 2 + carry p 2) % 10)")&&s.includes("(carry p (L - 2)) hc hetwo.symm"));
 const results={nongrowing:{assignments:0,violations:[]},outer:{assignments:0,survivors:[]},second:{assignments:0,survivors:[]},third:{assignments:0,remainders:[]}};
 for(let x=1;x<=9;x++)for(let y=0;y<=9-x;y++){results.nongrowing.assignments++;if(x%10+(x+y)%10===1)results.nongrowing.violations.push([x,y]);}
 for(let x=1;x<=10;x++)for(let a=0;a<=1;a++){results.outer.assignments++;if(1+10*a===x+1)results.outer.survivors.push([x,a]);}
 for(let x=0;x<=18;x++)for(let b=0;b<=1;b++)for(let c=0;c<=1;c++){results.second.assignments++;if(Math.floor((x+c)/10)===b&&(x+1)%10+(10+b)%10===10)results.second.survivors.push([x,b,c]);}
 for(let c=0;c<=1;c++){results.third.assignments++;results.third.remainders.push((18+c)%10);}
 add("scalar_nongrowing_finite_reduction",results.nongrowing.assignments===45&&results.nongrowing.violations.length===0,{reduction:"The premise (x+y)/10=0 和 x>0 forces 1<=x<=9 和 0<=y<=9-x.",...results.nongrowing});
 add("scalar_outer_finite_reduction",results.outer.assignments===20&&eq(results.outer.survivors,[[10,1]]),{reduction:"The equation gives x=10*a; a<=1 forces x<=10.",...results.outer});
 add("scalar_second_all_bounded_assignments",results.second.assignments===76&&eq(results.second.survivors,[[18,1,0],[18,1,1]]),results.second);
 add("scalar_third_remainder_lower_bound",eq(results.third.remainders,[8,9]),{reduction:"For every natural z, adding z cannot lower either remainder to3.",...results.third});
 return {checks,scalar_assignments:143,scalar_results:results};
}

function verifyThreePrefixSource(input,pin){
 const pieces=[checkShortSourceEnvelope(input,pin,shortReviewContext),checkShortTypesAndReuse(input,pin,shortReviewContext),checkShortApisAndScalars(input,pin,shortReviewContext)],checks=pieces.flatMap(x=>x.checks),bad=checks.filter(x=>x.status!=="PASS");
 return {schema:"p196-one-ten-three-independent-source-verification-v1",status:bad.length?"FAIL":"PASS",checks_passed:checks.length-bad.length,checks_failed:bad.length,checks,full_public_types:pieces[1].full_public_types,full_expanded_types:pieces[1].full_expanded_types,type_pins:pieces[1].type_pins,reused_helper_pin:pieces[1].reused_helper_pin,reused_transport_pin:pieces[1].reused_transport_pin,scalar_assignments:pieces[2].scalar_assignments,scalar_results:pieces[2].scalar_results,limitations:["Static source/API review only; no Lean compiler or checker invocation.","No orbit or inverse-witness search was run."]};
}

function checkShortDocumentation(input,pin){
 const checks=[],add=(name,ok,detail=null)=>checks.push({name,status:ok?"PASS":"FAIL",detail}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),c=input.config,docs=input.docs,parse=n=>JSON.parse(docs[n].content),same=(p,q)=>p.bytes===q.bytes&&p.sha256===q.sha256&&p.git_blob===(q.git_blob||q.git_blob_sha1),result=input.source_result;
 for(const [name,file]of Object.entries(docs)){const delta=input.author_delta.files.find(x=>x.filename===c.author_prefix+"/"+name);add("author_doc_actual_blob_"+name,!!delta&&delta.status==="added"&&delta.sha===file.sha&&pin(file.content).git_blob===file.sha);}
 add("author_final_source_pair_unchanged",input.author_delta.files.length===9&&input.author_delta.files.every(x=>x.status==="added"&&!x.filename.includes("/sources/")));
 add("author_final_receipt_sole_addition",input.author_receipt_delta.files.length===1&&input.author_receipt_delta.files[0].filename===c.author_prefix+"/PUBLICATION_READBACK.json"&&input.author_receipt_delta.files[0].status==="added");
 const api=parse("API_BINDINGS.json"),reuse=parse("REUSE_AND_CONSTRUCTION.json"),foundation=parse("FOUNDATION_APIS.json"),receipt=parse("PUBLICATION_READBACK.json"),provenance=parse("PROVENANCE.json");
 add("author_api_actual_pair",api.paired_commit===c.pair&&api.module===c.module&&eq(api.endpoints,c.endpoints));
 add("author_full_types_actual",eq(api.full_public_types,result.full_public_types)&&eq(api.full_expanded_types,result.full_expanded_types)&&api.full_expanded_audit_matches_public_type_byte_for_byte===true);
 for(const role of ["source","audit"])add("author_"+role+"_origin_exact",api[role].commit===c.pair&&api[role].path===c[role+"_path"]&&same(pin(input[role].content),api[role])&&eq(api[role],provenance[role]));
 add("author_native_status_honest",api.native_acceptance===false&&provenance.status==="SOURCE_ONLY_NATIVE_PENDING"&&receipt.native_acceptance===false&&provenance.central_state_criterion.includes("not imported or claimed Lean-established"));
 add("actual_foundation_pin",same(pin(input.foundation.content),foundation.source)&&foundation.source.commit==="57f92f54cea7b533ec6e1656e6be9165a8e10431");
 for(const declaration of foundation.declarations){const name=declaration.name.split(".").at(-1),start=input.foundation.content.indexOf("theorem "+name),end=input.foundation.content.indexOf(":=",start);add("author_api_signature_actual_"+declaration.name,start>=0&&input.foundation.content.slice(start,end).trim()===declaration.signature);}
 add("author_reused_helper_complete_actual",input.source.content.includes(reuse.exact_reused_helper.body)&&input.accepted_source.content.includes(reuse.exact_reused_helper.body)&&same(pin(reuse.exact_reused_helper.body),reuse.exact_reused_helper));
 const w=reuse.actual_wrapper;let forward=w.old;add("wrapper_old_and_new_actual",input.accepted_source.content.includes(w.old)&&input.source.content.includes(w.new));
 for(const p of w.patches){const n=forward.split(p.before).length-1;add("wrapper_unique_forward_"+p.before,n===p.count&&p.count===1);forward=forward.replace(p.before,p.after);}add("wrapper_whole_forward",forward===w.new);
 for(const p of w.patches.slice().reverse()){const n=forward.split(p.after).length-1;add("wrapper_unique_inverse_"+p.after,n===p.count);forward=forward.replace(p.after,p.before);}add("wrapper_whole_inverse",forward===w.old);
 add("ten_prior_author_readbacks",receipt.full_readbacks.length===10&&receipt.paired_commit===c.pair);
 for(const row of receipt.full_readbacks){let file;if(row.path===c.source_path)file=input.source;else if(row.path===c.audit_path)file=input.audit;else file=docs[row.path.slice(c.author_prefix.length+1)];add("author_readback_actual_"+row.path.split("/").at(-1),!!file&&same(pin(file.content),row)&&row.returned_git_blob===file.sha&&row.full_readback===true&&(row.commit===c.pair||row.commit===receipt.documentary_commit));}
 add("genuine_prior_pattern_source_review_actual",same(pin(input.prior_peer.content),reuse.genuine_baseline_source_review)&&JSON.parse(input.prior_peer.content).reviewed_commit==="43fa0e763df9c2c80e7a53af1fe27ae60370f10f"&&JSON.parse(input.prior_peer.content).checks_failed===0);
 return {checks,status:checks.every(x=>x.status==="PASS")?"PASS":"FAIL",checks_passed:checks.filter(x=>x.status==="PASS").length,checks_failed:checks.filter(x=>x.status==="FAIL").length};
}

export function verifyShortReview(input,pin){const source=verifyThreePrefixSource(input,pin),documentation=checkShortDocumentation({...input,source_result:source},pin),checks=[...source.checks,...documentation.checks];return {schema:"p196-one-ten-three-independent-executed-verification-v1",status:checks.every(x=>x.status==="PASS")?"PASS":"FAIL",checks_passed:checks.filter(x=>x.status==="PASS").length,checks_failed:checks.filter(x=>x.status!=="PASS").length,checks,source_checks:source.checks_passed,documentation_checks:documentation.checks_passed,full_public_types:source.full_public_types,full_expanded_types:source.full_expanded_types,type_pins:source.type_pins,reused_helper_pin:source.reused_helper_pin,reused_transport_pin:source.reused_transport_pin,scalar_assignments:source.scalar_assignments,scalar_results:source.scalar_results,manual_review_not_executed_by_this_script:true,native_executions:0};}
