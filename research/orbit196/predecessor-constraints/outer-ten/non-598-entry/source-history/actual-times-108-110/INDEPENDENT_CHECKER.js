function review294(I) {
 const checks=[], data=[], failures=[];
 function check(name,ok,detail){checks.push({name,pass:!!ok,...(detail===undefined?{}:{detail})});if(!ok)failures.push(name);}
 const R=new Function(I.reader+";return makeTypeReader();")();
 const lists=new Function(I.listAdapter+";return expandListLiterals;")();
 const raw=R.strip(I.source), full=R.strip(I.audit), foundation=R.strip(I.foundation);
 const publicNames=["actual_fourteen_five_ten_entry_outside_598","actual_five_to_ten_does_not_imply_598_prefix"];
 check("current_source_triple_identity",JSON.stringify(I.H.fingerprint(I.source))===JSON.stringify(I.sourcePin));
 check("full_literal_triple_identity",JSON.stringify(I.H.fingerprint(I.audit))===JSON.stringify(I.auditPin));
 check("sole_exact_project_import",JSON.stringify(raw.match(/^import .+$/gm))===JSON.stringify(["import P196.Agent124ForwardInvariant.Agent124Forward"]));
 check("audit_import_exact_current_module",JSON.stringify(full.match(/^import .+$/gm))===JSON.stringify(["import Actual196OuterTenNon598EntryCore"]));
 check("source_namespace_and_opens",raw.includes("namespace P196.Research.Actual196OuterTenNon598Entry\nopen Lychrel196 DecimalDigits SevenColumnProjection"));
 check("literal_namespace_and_source_open",full.includes("namespace P196.Research.Actual196OuterTenNon598EntryLiteralAudit")&&full.includes("open P196.Research.Actual196OuterTenNon598Entry"));
 for(const [s,label] of [[raw,"source"],[full,"audit"]]){
  check(label+"_strict_local_options",JSON.stringify(s.match(/^set_option .+$/gm))===JSON.stringify(["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 4096","set_option maxHeartbeats 8000000"]));
  check(label+"_no_proof_escape",!/\b(sorry|admit|unsafe|native_decide)\b|^axiom\b|^opaque\b/m.test(s));
 }
 const srcNames=[...raw.matchAll(/^(private )?(theorem|def)\s+([A-Za-z0-9_]+)/gm)].map(x=>({private:!!x[1],kind:x[2],name:x[3]}));
 check("source_inventory_6_definitions_10_private_2_public",srcNames.length===18&&srcNames.filter(x=>x.kind==="def").length===6&&srcNames.filter(x=>x.private).length===10&&JSON.stringify(srcNames.filter(x=>x.kind==="theorem"&&!x.private).map(x=>x.name))===JSON.stringify(publicNames));
 check("audit_exactly_two_literal_theorems",JSON.stringify([...full.matchAll(/^theorem\s+([A-Za-z0-9_]+)/gm)].map(x=>x[1]))===JSON.stringify(publicNames.map(x=>x+"_literal")));
 check("source_exact_two_print_axioms_and_no_check",JSON.stringify(raw.match(/^#.+$/gm))===JSON.stringify(publicNames.map(n=>"#print axioms "+n)));
 check("audit_exact_two_print_axioms_and_no_check",JSON.stringify(full.match(/^#.+$/gm))===JSON.stringify(publicNames.map(n=>"#print axioms "+n+"_literal")));
 const defs={Canonical:R.defFrom(I.foundation,"Canonical")};
 check("Canonical_definition_actual_Foundation",defs.Canonical.params.join(",")==="n,d,L"&&defs.Canonical.raw.body.replace(/\s+/g," ").trim()==="0 < L ∧ (∀ i, i < L → d i ≤ 9) ∧ 0 < d (L - 1) ∧ value d L = n");
 const normalizedTypes=[];
 for(let k=0;k<2;k++){
  const a=R.declaration(lists(I.source),publicNames[k]),b=R.declaration(I.audit,publicNames[k]+"_literal");
  let aa=a.resultAst,bb=b.resultAst;
  for(const g of [...a.groups].reverse())aa=["bind","∀",g.name,g.ast,aa];
  for(const g of [...b.groups].reverse())bb=["bind","∀",g.name,g.ast,bb];
  const na=R.normalizer(defs)(aa),nb=R.normalizer(defs)(bb);
  check("complete_public_"+k+"_arity_"+k,a.groups.length===k&&b.groups.length===k);
  check("complete_public_"+k+"_literal_alpha_equivalence",JSON.stringify(na)===JSON.stringify(nb));
  check("literal_"+k+"_direct_original_proof",b.body==="by\n  exact "+publicNames[k]+(k===1?" bridge":""));
  normalizedTypes.push({name:a.name,arity:a.groups.length,source_type:a.header,literal_type:b.header,normalized:na});
 }
 check("actual100_supplier_source_exact",I.H.fingerprint(I.supplier).git_blob_sha1==="81b4aa1677282a13aea40acec8a3209b0664ba31");
 const N100match=I.supplier.match(/def N100 : Nat := (\d+)/), accepted100=R.declaration(I.supplier,"orbit196_100");
 check("accepted_time100_exact_equality",!!N100match&&accepted100.groups.length===0&&accepted100.result==="orbit 196 100 = N100"&&I.supplier.includes("namespace Agent124.Forward"));
 check("actual108_reuses_accepted100_once_and_orbit_add",raw.split("Agent124.Forward.orbit196_100").length-1===1&&/LychrelCertificates\.orbit_add 196 100 8/.test(raw)&&/orbit Agent124\.Forward\.N100 8/.test(raw));
 check("orbit_add_actual_Foundation_signature",foundation.includes("theorem orbit_add (n a b : Nat) :")&&foundation.includes("orbit n (a + b) = orbit (orbit n a) b"));
 check("actual_next_steps_link_same_orbit",raw.includes("change step (orbit 196 108) = N109")&&raw.includes("(congrArg step actual108).trans edge108")&&raw.includes("change step (orbit 196 109) = N110")&&raw.includes("(congrArg step actual109).trans edge109"));
 check("wordPrefix_actual_definition_and_order",I.prefix.includes("namespace SevenColumnProjection")&&I.prefix.includes("| n + 1 => q start :: segment q (start + 1) n")&&I.prefix.includes("def wordPrefix (q : Nat → Nat) (k : Nat) : List Nat := segment q 0 k"));
 check("actual_digit_sum_and_carry_definitions",foundation.includes("def columnSum")&&foundation.includes("d i + reflected d L i")&&foundation.includes("(q i + carry q i) / 10"));
 check("reverse_and_step_original_definitions",foundation.includes("reverseFuel n n 0")&&foundation.includes("n + reverse10 n")&&foundation.includes("10 * acc + n % 10"));
 const values={100:BigInt(N100match[1])};
 function reverse(n){let r=0n;while(n>0n){r=10n*r+n%10n;n/=10n;}return r;}
 for(let t=100;t<110;t++){
   const n=values[t],r=reverse(n),next=n+r;values[t+1]=next;
   data.push({kind:"new_suffix_edge",from:t,to:t+1,n:n.toString(),reverse:r.toString(),next:next.toString()});
 }
 check("only_ten_new_edges_no_original100_reexecution",data.length===10&&data[0].from===100&&data[9].to===110);
 const expectedWidths={108:50,109:51,110:51},expectedPrefix={108:[14,3,5,6,1,4],109:[5,8,8,11,7,5],110:[10,16,17,2,15,10]},expectedCarry={108:1,109:0,110:1};
 const digits={},columns={},carries={};
 for(const t of [108,109,110]){
   const n=values[t],literal=I.source.match(new RegExp("def N"+t+" : Nat := (\\d+)"))[1];
   check("actual_"+t+"_suffix_equals_exact_literal",n.toString()===literal);
   const ds=[];let rest=n;while(rest>0n){ds.push(Number(rest%10n));rest/=10n;}
   const L=ds.length;digits[t]=ds;const qs=ds.map((d,i)=>d+ds[L-1-i]);columns[t]=qs;
   const cs=[0];for(const q of qs)cs.push(Math.floor((q+cs[cs.length-1])/10));carries[t]=cs;
   const reconstructed=ds.reduce((v,d,i)=>v+BigInt(d)*10n**BigInt(i),0n);
   check("canonical_"+t+"_width_digits_leading_value",L===expectedWidths[t]&&L>0&&ds.every(d=>0<=d&&d<=9)&&ds[L-1]>0&&reconstructed===n);
   check("D"+t+"_exact_definition",raw.includes("def D"+t+" (i : Nat) : Nat := (N"+t+" / 10 ^ i) % 10"));
   check("actual_"+t+"_complete_carry_endpoint",cs[L]===expectedCarry[t]);
   check("actual_"+t+"_six_column_prefix",JSON.stringify(qs.slice(0,6))===JSON.stringify(expectedPrefix[t]));
   data.push({kind:"fixed_witness_geometry",time:t,width:L,digits_low_to_high:ds,columns_low_to_high:qs,carry_scan:cs,prefix:qs.slice(0,6)});
 }
 check("bridge_exact_109_51_same_pair_premises",109>0&&51>=7&&digits[109].length===51&&digits[110].length===51&&columns[109][0]===5&&carries[109][51]===0&&columns[110][0]===10);
 check("bridge_specialization_exact",raw.includes("bridge 109 51 D109 D110")&&raw.includes("canonical109 canonical110")&&raw.includes("exact outside598 a z hp"));
 check("universal598_second_coefficient_refuted",columns[109][1]===8&&8!==9&&raw.includes("congrArg (fun xs : List Nat => xs.getD 1 0) h")&&raw.includes("(8 : Nat) ≠ 9"));
 const outside=R.declaration(lists(I.source),"outside598");
 check("outside598_all_nat_parameters_no_bit_premise",outside.groups.length===2&&outside.groups.every(g=>g.type==="Nat")&&!outside.header.includes("≤"));
 check("canonical_bounds_generic_all_indices",["108","109","110"].every(t=>raw.includes("Nat.mod_lt (N"+t+" / 10 ^ i) (by decide)")));
 const row=I.manifest.providers.find(x=>x.module==="P196.Agent124ForwardInvariant.Agent124Forward");
 const old=I.authority["P196.Agent124ForwardInvariant.Agent124Forward"];
 check("supplier_selected_raw_source_matches",row.raw_source.git_blob===I.H.fingerprint(I.supplier).git_blob_sha1&&row.raw_source.sha256===I.H.fingerprint(I.supplier).sha256&&row.raw_source.bytes===I.H.fingerprint(I.supplier).bytes);
 check("supplier_original_accepted_source_object_binding",old.acceptance_source==="original_history_native_ledger"&&old.source_sha256===row.raw_source.sha256&&old.object_sha256===row.raw_object.sha256&&old.new_compilation===false&&old.new_replay===false);
 check("actual598_admission_restored125_without_provider_execution",I.admission.status==="ADMITTED_COMPILE_DEFAULT_SAME_OBJECT_REPLAY_IMPORTED_AXIOMS_FULL_LITERAL_AUDIT"&&I.admission.accepted_providers.count===125&&I.admission.accepted_providers.compile===0&&I.admission.accepted_providers.replay===0);
 check("actual598_not_source_dependency",!raw.includes("import P196.Direct196Nongrowth.Earlier000FiveNineEightFlatPredecessor"));
 check("actual598_retains_full_prefix_premise",I.compared598.includes("wordPrefix (columnSum d L) 6 = [5,9,8,9+5*a,14-a,10*a+5*z]"));
 check("high_eleven_scope_not_claimed_refuted",columns[108][0]===14&&I.source.includes("not the narrower high-eleven route"));
 check("no_palindrome_or_all_time_invariant_added",!/\bpalindrome\b|Palindrom|∀ t.*invariant/.test(raw));
 return {schema:"p196-source294-independent-current-evidence-v1",checks,passed:checks.filter(x=>x.pass).length,failed:failures.length,failures,normalized_types:normalizedTypes,new_data_records:data,ten_new_steps_only:true,first100_reexecuted:false,source_unchanged:true,source_native:false,author_suites_reexecuted:0,old_suites_reexecuted:0,provider_execution:0};
}