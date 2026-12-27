function reviewForwardFourths(input,H) {
 const checks=[],same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const add=(id,pass,evidence)=>checks.push({id,pass:!!pass,evidence});
 const c=input.candidate,r=input.records,s=r["author/"+c.source_file].content,a=r["author/"+c.audit_file].content,p=r.parent.content,f=r.foundation.content;
 const B=JSON.parse(r["author/INPUT_BINDINGS.json"].content),E=JSON.parse(r["author/TYPE_EXTENSION.json"].content);
 const P=JSON.parse(r.parent_review.content),U=JSON.parse(r.provider_union94.content),Receipt=JSON.parse(r["author/PUBLICATION_READBACK.json"].content);
 const codeStart=s.indexOf("private theorem same_growing_bit_zero_fourths"),publicStart=s.indexOf("theorem "+c.endpoint),publicBody=s.indexOf(":= by",publicStart);
 const privateBody=s.slice(codeStart,publicStart),wrapper=s.slice(publicBody);
 const rawType=(body,name)=>{const tag="theorem "+name,at=body.indexOf(tag),end=body.indexOf(":=",at);if(at<0||end<0||body.indexOf(tag,at+tag.length)>=0)throw Error("Nonunique theorem "+name);return body.slice(at+tag.length,end);};
 const cur=rawType(s,c.endpoint),old=rawType(p,c.parent_endpoint);
 const ex=a.indexOf("example"),ae=a.indexOf(":=",ex),ar=a.slice(ex+"example".length,ae);
 const pinOK=(body,pin)=>same(H(body),pin);
 const bindingOK=(body,b)=>{
  const m=input.commit_records[b.commit],parts=b.path.split("/");
  if(!m||m.sha!==b.commit||!b.parents.length||b.parents.length!==parts.length||b.parents[0].tree!==m.tree.sha)return false;
  for(let i=0;i<b.parents.length;i++){
   const x=b.parents[i];if(x.entry.path!==parts[i])return false;
   if(i+1<b.parents.length&&(x.entry.type!=="tree"||x.entry.sha!==b.parents[i+1].tree))return false;
  }
  const z=b.parents.at(-1).entry,hash=H(body);
  return same(z,b.entry)&&z.type==="blob"&&z.mode==="100644"&&z.sha===hash.git_blob&&z.size===hash.bytes;
 };
 add("complete_current_author_file_count",Object.keys(r).filter(k=>k.startsWith("author/")).length===12,"12 complete files at the actual author final.");
 for(const [key,row]of Object.entries(r)){
  add("whole_pin:"+key,pinOK(row.content,row.pin),row.pin);
  add("actual_path:"+key,bindingOK(row.content,row.binding),{commit:row.binding.commit,path:row.binding.path,git_blob:row.binding.entry.sha});
 }
 for(const [id,m]of Object.entries(input.commit_records))add("actual_commit:"+id,m.sha===id&&/^[0-9a-f]{40}$/.test(m.tree.sha)&&m.parents.every(x=>/^[0-9a-f]{40}$/.test(x.sha)),{tree:m.tree.sha,parents:m.parents.map(x=>x.sha)});
 const edges=[[c.source_commit,c.parent_final,c.source_tree],[c.documents_commit,c.source_commit,c.documents_tree],[c.final_commit,c.documents_commit,c.final_tree],[c.parent_final,c.parent_report,null]];
 for(const [id,parent,tree]of edges){const m=input.commit_records[id];add("sole_parent:"+id,same(m.parents.map(x=>x.sha),[parent])&&(!tree||m.tree.sha===tree),{parent,tree:m.tree.sha});}
 const names=Object.keys(r).filter(k=>k.startsWith("author/")).map(k=>k.slice(7));
 const expected={
  source:[c.source_file,c.audit_file],
  documents:names.filter(k=>![c.source_file,c.audit_file,"PUBLICATION_READBACK.json"].includes(k)),
  final:["PUBLICATION_READBACK.json"]
 };
 for(const [stage,wanted]of Object.entries(expected)){
  const d=input.actual_tree_deltas[stage];
  add("exact_tree_delta:"+stage,d.length===wanted.length&&d.every(x=>x.status==="added"&&x.before===null)&&same(d.map(x=>x.path).sort(),wanted.map(x=>c.prefix+"/"+x).sort()),{count:d.length,paths:d.map(x=>x.path)});
  add("delta_objects:"+stage,d.every(x=>{const row=r["author/"+x.path.slice(c.prefix.length+1)];return row&&x.after.sha===row.pin.git_blob&&x.after.size===row.pin.bytes;}),"Every actual addition matches its complete returned body.");
 }
 add("source_exact_expected_pin",pinOK(s,c.source_pin),c.source_pin);
 add("audit_exact_expected_pin",pinOK(a,c.audit_pin),c.audit_pin);
 add("source_origin_actual_path",bindingOK(s,input.source_origin_bindings.source)&&input.source_origin_bindings.source.commit===c.source_commit,input.source_origin_bindings.source);
 add("audit_origin_actual_path",bindingOK(a,input.source_origin_bindings.audit)&&input.source_origin_bindings.audit.commit===c.source_commit,input.source_origin_bindings.audit);
 add("source_audit_unchanged_to_final",r["author/"+c.source_file].binding.commit===c.final_commit&&r["author/"+c.audit_file].binding.commit===c.final_commit,"Both current final bodies match the two exact source-origin blobs.");
 for(const b of input.parent_present_bindings)add("same_parent_source_at:"+b.commit,bindingOK(p,b)&&b.entry.sha===r.parent.pin.git_blob,{commit:b.commit,path:b.path,git_blob:b.entry.sha});
 for(const key of ["source","audit","parent","foundation"]){
  const body=key==="source"?s:key==="audit"?a:key==="parent"?p:f;
  const binding=key==="source"?input.source_origin_bindings.source:key==="audit"?input.source_origin_bindings.audit:r[key].binding;
  add("author_input_binding:"+key,pinOK(body,B.files[key].pin)&&binding.commit===B.files[key].commit&&binding.path===B.files[key].path,B.files[key]);
 }
 add("author_input_public_identity",B.module===c.module&&B.public_name===c.endpoint&&B.source_pair_commit===c.source_commit&&B.full_caller_count===9,"Exact module, endpoint, source origin 和 nine callers.");
 add("only_one_public_endpoint",same([...s.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]),[c.endpoint]),"One public theorem.");
 add("only_one_new_private_helper",same([...s.matchAll(/^private theorem (\w+)/gm)].map(x=>x[1]),["same_growing_bit_zero_fourths"]),"One private helper.");
 add("exact_direct_imports",same([...s.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.Foundations.LychrelDigitSums",c.parent_module]),"Accepted Foundation plus the exact source-reviewed parent.");
 add("full_public_type_expected_pin",pinOK(cur,E.new_type)&&pinOK(cur,B.full_public_type_pin)&&H(cur).bytes===16422,H(cur));
 add("full_parent_type_expected_pin",pinOK(old,E.old_type)&&pinOK(old,B.parent_full_public_type_pin)&&H(old).bytes===16230,H(old));
 add("full_literal_audit_equal",cur===ar,"The complete 16422-byte raw type equals the expanded imported example byte-for-byte.");
 add("single_exact_type_extension",cur.split(E.added).length===2&&E.added.includes("h7 = 0 ∧")&&E.added.includes("5 ≤ columnSum s14 (M-1) 3 ∧ columnSum s14 (M-1) 3 ≤ 9"),E);
 add("literal_parent_inverse",cur.replace(E.added,E.needle)===old&&H(cur).bytes-H(old).bytes===192,"Deleting the one recorded conclusion insertion recovers every byte of the old full type.");
 const premise="\n    \n    (k W a : Nat) (d : Nat → Nat)\n    (ha : a ≤ 1)\n    (hcanon : Canonical (orbit 196 k) d W)\n    (h0 : columnSum d W 0 = 3)\n    (h1 : columnSum d W 1 = 10)\n    (h2 : columnSum d W 2 = 14+2*a) :\n";
 add("exact_nine_public_inputs",cur.startsWith(premise)&&old.startsWith(premise),{callers:c.callers,extra_caller_premises:0});
 add("one_expanded_audit_call",a.includes("  exact "+c.module+"."+c.endpoint+" "+c.callers.join(" "))&&[...a.matchAll(/^example\b/gm)].length===1,"The expanded example applies all nine callers in order.");
 add("exact_audit_import",same([...a.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[c.module]),c.module);
 add("one_source_axiom_print",same([...s.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),[c.endpoint]),c.endpoint);
 add("one_audit_axiom_print",same([...a.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),[c.module+"."+c.endpoint]),c.module+"."+c.endpoint);
 const opts=["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"];
 add("source_and_audit_options_exact",same([...s.matchAll(/^set_option .+$/gm)].map(x=>x[0]),opts)&&same([...a.matchAll(/^set_option .+$/gm)].map(x=>x[0]),opts),opts);
 add("source_namespace_and_audit_context",s.includes("namespace "+c.module)&&s.includes("end "+c.module)&&s.includes("open DecimalDigits FoldedDecimal Lychrel196")&&a.includes("open DecimalDigits FoldedDecimal Lychrel196"),"Explicit namespace, imports 和 open declarations.");
 add("no_admitted_or_native_proof_escape",!/\b(?:sorry|admit|sorryAx|native_decide|unsafe)\b/.test(s+"\n"+a)&&!/^axiom /m.test(s+"\n"+a)&&!/\bby_contra\b/.test(s),"No admitted proof, added axiom, native_decide, unsafe declaration or unsupported by_contra.");
 for(const [name,header]of Object.entries(B.foundation_apis))add("accepted_api_literal:"+name,f.includes(header)&&privateBody.includes(name),{name,header});
 add("admissible_shape",f.includes("def Admissible (L : Nat) (q : Nat → Nat) : Prop :=\n  0 < L ∧ 0 < q 0 ∧ (∀ i, i < L → q i ≤ 18) ∧\n  (∀ i, i < L → q i = q (L - 1 - i))"),"The helper's projections are the actual coefficient bound 和 reflection symmetry.");
 const helperFrames={
  widths:"(hN : 6 ≤ N) (hNS : N+1 = S)",
  same_admissible_rows:"(haQ : Admissible (N-1) q) (haP : Admissible N p)\n    (haR : Admissible N r) (haS : Admissible S s)",
  exact_modes:"(hgQ : carry q (N-1) = 1) (hngP : carry p N = 0)\n    (hgR : carry r N = 1)",
  q_delayed_index:"have hindexQ : (N-1)-1-2 = (N-1)-3 := by omega",
  p_reflected_index:"have hindexP : N-1-3 = N-4 := by omega",
  r_delayed_index:"have hindexR : N-1-2 = N-3 := by omega",
  q_emission:"have hemitQ := folded_emission_overflow q (N-1) 3 (by omega) hgQ\n  rw [hdelayQ, hql3, hQP] at hemitQ",
  q_modulus_bound:"have hqmod := Nat.mod_lt (q 3) (by decide : 0 < 10)\n  have hpUpper : p 3 ≤ 12 := by omega",
  p_high_bound:"have hph4 := carry_bounded p N haP.2.2.1 (N-4) (Nat.sub_le N 4)",
  p_low_high_transition:"folded_carry_transition p N 3 (by omega) haP.2.2.2.1",
  p_lower_and_low4:"have hpLower : 9 ≤ p 3 := by omega\n  have hpl4one : carry p 4 = 1 := by omega",
  p_nongrowth:"have hemitP := next_column_no_overflow p N 3 (by omega) haP.2.2.2.1 hngP",
  r_upper_bound:"have hrUpper : r 3 ≤ 6 := by omega",
  r_high_bound:"have hrh4 := carry_bounded r N haR.2.2.1 (N-4) (Nat.sub_le N 4)",
  r_high_zero:"have hrh := (folded_carry_transition r N 3 (by omega) haR.2.2.2.1).2\n  simp only [hindexP, hrh3] at hrh\n  have hzero : h = 0 := by omega",
  r_delay_and_growth:"have hemitR := folded_emission_overflow r N 3 (by omega) hgR\n  rw [hdelayR, hrl3, hRS] at hemitR",
  r_modulus_reduction:"have hrmod : r 3 % 10 = r 3 := Nat.mod_eq_of_lt (by omega)\n  rw [hrmod] at hemitR",
  s_retained_high_zero:"have hsh := (folded_carry_transition s S 3 (by omega) haS.2.2.2.1).2\n  rw [hsh3] at hsh\n  have hsUpper : s 3 ≤ 9 := by omega",
  conclusion:"refine ⟨hzero,hpLower,?_,?_,?_,hsUpper⟩ <;> omega"
 };
 for(const [id,frame]of Object.entries(helperFrames))add("private_proof_frame:"+id,privateBody.includes(frame),frame);
 const wrapperFrames={
  parent_call:"ThreeTenFourteenFiveNineGrowthRefinement."+c.parent_endpoint+"\n      k W a d ha hcanon h0 h1 h2",
  unchanged_outer_fields:"hngS,hML,he,hue,hprefixS,hlowS,hhighS,hcases,hbranch9,?_,hbranch8",
  conditional_arm_only:"intro hu0 he1",
  exact_parent_arm:"hselected ha1",
  same_s14_return:"hcanS14,hadmS14,hngS14,hnextS14,hjoinS14,hpreS14,hlowS14,hhighS14,?_",
  same_tail_witness:"refine ⟨r7,N7,hcanR7,hadmR7,hN4,hnextR7,hjoinR7,?_⟩",
  unchanged_ng_arm:"· exact Or.inl hng7",
  retained_b7_zero:"hpre7,hlow7,hhigh7,hb0,hrest7",
  exact_new_ports:"N7 (M-1) (columnSum q7 (N7-1)) (columnSum p7 N7)\n      (columnSum r7 N7) (columnSum s14 (M-1)) j7 h7 hN6 hNW",
  actual_admissibility_modes:"hadmQ7 hadmP7 hadmR7 hadmS14 hgQ7 hngP7 hgR7 hj7",
  exact_cut_components:"hqvals.2.2 hrvals.2.2 hqlo.2.2.2 hqhi.2.2.2\n      hplo.2.2.2 hphi.2.2.2 hrlo.2.2.2 hrhi.2.2.2 hshi.2.2.2",
  three_full_map_instances:"(hjoinQ7 3 (by omega)) (hjoinP7 3 (by omega))\n      (hjoinR7 3 (by omega))",
  same_witness_construction:"hcanQ7,hadmQ7,hgQ7,hnextQ7,hjoinQ7,hpreQ7,hlowQ7,hhighQ7,hfourths"
 };
 for(const [id,frame]of Object.entries(wrapperFrames))add("public_proof_frame:"+id,wrapper.includes(frame),frame);
 add("q_width_and_clock_retained",cur.includes("Canonical (orbit 196 (k-9)) q7 (N7-1)")&&cur.includes("Admissible (N7-1) (columnSum q7 (N7-1))"),"SAME q7@(k-9,N7-1).");
 add("p_width_and_clock_retained",cur.includes("Canonical (orbit 196 (k-8)) p7 N7")&&cur.includes("Admissible N7 (columnSum p7 N7)"),"SAME p7@(k-8,N7).");
 add("r_width_and_clock_retained",cur.includes("Canonical (orbit 196 (k-7)) r7 N7")&&cur.includes("Admissible N7 (columnSum r7 N7)"),"SAME r7@(k-7,N7).");
 add("s_width_and_clock_retained",cur.includes("Canonical (orbit 196 (k-6)) s14 (M-1)")&&cur.includes("Admissible (M-1) (columnSum s14 (M-1))"),"SAME s14@(k-6,M-1).");
 add("exact_q_prefix_and_low_cuts",cur.includes("= [16,9,2+5*b7]")&&cur.includes("= [0,1,1,0]"),"Existing b7=0 specializes the same q7 third coefficient to2.");
 add("exact_p_reflected_cut",cur.includes("= [0,0,1,1-b7]"),"The p7 reflected carry3 is1 after the existing b7=0, retaining the correct subtraction.");
 add("exact_r_prefix_and_low_cuts",cur.includes("= [14,4+9*a7,5+9*b7]")&&cur.includes("= [0,1,a7,b7]"),"The same r7 third coefficient is5 和 its low carry3 is0.");
 add("same_s14_reflected_zero",cur.includes("carry (columnSum s14 (M-1)) ((M-1)-3)] = [0,0,0,0]"),"The bound uses the retained fourth reflected entry of the same s14.");
 add("foundation_source_matches_accepted_record",same(H(f),{bytes:input.foundation_accepted.source.bytes,sha256:input.foundation_accepted.source.sha256,git_blob:input.foundation_accepted.source.git_blob}),input.foundation_accepted.source);
 const providers=Array.isArray(U.providers)?U.providers:Object.values(U.providers);
 const found=providers.find(x=>x.module==="P196.Foundations.LychrelDigitSums");
 add("foundation_acceptance_projection_exact",same(found,input.foundation_accepted)&&same(found,B.accepted_foundation_provider),{record:r.provider_union94.binding,accepted_key:found?.accepted_key});
 add("foundation_no_new_object_or_acceptance",found?.acceptance_kind==="EXISTING_ACCEPTED_KERNEL_KEY"&&found.object.body_read_in_this_task===false&&found.accepted_key==="24c10ae43ccc9c0a2d3ef3462ba96227cb7ffeff3b78bf0d09cd9cbf9d7289b7","Existing accepted source/object identity is retained; no opaque body was acquired.");
 add("parent_review_exact_pin",r.parent_review.pin.git_blob==="3c03cf0f6d4d7b4ede0e2a895e65160d551f8114"&&r.parent_review.pin.sha256==="8e77f1673a716adaaec420459cacc88eba2ae60f4915bea143ffa958ba2957de"&&r.parent_review.pin.bytes===86309,r.parent_review.pin);
 add("parent_review_current_source_and_status",P.source_origin_commit===c.parent_source&&P.source.git_blob===r.parent.pin.git_blob&&P.status==="SOURCE_API_PASS_NATIVE_PENDING"&&P.native_acceptance===false,{source:P.source_origin_commit,status:P.status});
 add("parent_genuine_count_kept_separate",P.reviewer==="Root95"&&P.source_author==="R126"&&P.checks_passed===58&&P.checks_failed===0,"The 58 inherited checks are attributed; they are not counted as fresh current checks.");
 add("parent_review_full_type_exact",P.raw_public_types[c.parent_module+"."+c.parent_endpoint]===old&&same(P.raw_type_pins[c.parent_module+"."+c.parent_endpoint],H(old)),H(old));
 add("prior_authorship_disclosed",input.independence.reviewer==="R126"&&input.independence.current_source_author==="Root95"&&input.independence.inherited_parent_source_author==="R126"&&input.independence.inherited_parent_reproved===false,input.independence);
 add("whole_author_runner_reproduced",input.author_reproduction.mode==="COMPLETE_RETURNED_MJS_READ_ONLY_IMPORT_ADAPTER"&&input.author_reproduction.result.checks_passed===32&&input.author_reproduction.result.checks_failed===0&&same(input.author_reproduction.result,JSON.parse(r["author/AUTHOR_CHECKS.json"].content)),"32 author checks are reproduced separately through the complete saved MJS body.");
 add("author_runner_exact_body",same(input.author_reproduction.runner_pin,H(r["author/reproduce.mjs"].content))&&input.author_reproduction.gitCalls.length===4,"Only the four already-bound source texts satisfy the read-only git-show adapter.");
 add("author_receipt_actual_metadata",Receipt.source_pair.sha===c.source_commit&&Receipt.source_pair.tree.sha===c.source_tree&&Receipt.author_documentation.sha===c.documents_commit&&Receipt.author_documentation.tree.sha===c.documents_tree,"The complete author receipt names the actual pair 和 actual documentary child.");
 add("author_receipt_readbacks_exact",Receipt.complete_readbacks.length===11&&Receipt.complete_readbacks.every(x=>{const row=r["author/"+x.path.slice(c.prefix.length+1)];return row&&x.bytes===row.pin.bytes&&x.sha256===row.pin.sha256&&x.git_blob===row.pin.git_blob;}),"All eleven pre-receipt bodies match; the final receipt is separately read.");
 add("author_receipt_deltas_exact",same(Receipt.source_delta,input.actual_tree_deltas.source.map(({status,...row})=>row))&&same(Receipt.author_delta,input.actual_tree_deltas.documents.map(({status,...row})=>row)),"Both saved complete deltas equal the independently derived actual deltas.");
 add("current_native_pending_qualification",s.includes("SOURCE_ONLY_UNCOMPILED")&&s.includes("source-reviewed but native pending")&&JSON.parse(r["author/CHECKPOINT.json"].content).lean_executions===0,"Current source 和 pending parent remain uncompiled in this review.");
 add("zero_prohibited_actions",Object.values(input.actions).every(x=>x===0),input.actions);
 return {schema:"p196-growing-zero-fourths-independent-checks-v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,qualification:"Static source/API/custody checks with a separately recorded mathematical inspection. These checks do not execute Lean or establish native acceptance."};
}
