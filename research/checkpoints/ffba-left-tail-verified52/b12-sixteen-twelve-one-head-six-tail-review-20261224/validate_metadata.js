
function validateHeadSixReview(input,H) {
  const checks=[];
  const canonical=x=>Array.isArray(x)?x.map(canonical):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canonical(x[k])])):x;
  const same=(a,b)=>JSON.stringify(canonical(a))===JSON.stringify(canonical(b));
  const check=(id,ok,evidence)=>{checks.push({id,pass:!!ok,evidence});if(!ok)throw new Error(id);};
  const d=input.docs, leaves=input.leaves;
  const m=JSON.parse(d["manifest.json"]), reg=JSON.parse(d["registry.json"]), dep=JSON.parse(d["dependency_bindings.json"]), hdr=JSON.parse(d["complete_headers.json"]), core=JSON.parse(d["evidence/accepted514_core.json"]);
  const subject=m.source,s=d[subject],ins=H.inspectLeanSource(s);
  check("actual_commit",input.candidate.sha==="f9cce54a8585b4c906dd026758805757f02240ac",input.candidate.sha);
  check("actual_tree",input.candidate.tree.sha==="d18dfa3ed97a51518abb0f1531e2da514ef66443",input.candidate.tree.sha);
  check("actual_sole_parent",same(input.candidate.parents.map(r=>r.sha),["e7169d18c4636cbc8b08e2781ff095b3293adf0c"]),input.candidate.parents.map(r=>r.sha));
  check("actual_parent_tree",input.parent.tree.sha==="3e3a22c0cc8df9719cd65137e37aa9e732b7abec",input.parent.tree.sha);
  check("actual_source_subtree",input.subtree_sha==="7f7ba951f4922145712af98b8de35f343d13d810",input.subtree_sha);
  check("ancestor_delta_count",input.ancestor_checks.length===4,input.ancestor_checks.length);
  for(const r of input.ancestor_checks)check("ancestor_siblings:"+r.segment,r.other_siblings_exact===true,r);
  check("actual_leaf_count",leaves.length===49,leaves.length);
  check("distinct_actual_paths",new Set(leaves.map(r=>r.path)).size===49,leaves.length);
  check("readback_path_set",same(Object.keys(d).sort(),leaves.map(r=>r.path).sort()),Object.keys(d).length);
  check("manifest_path_set",same(m.files_excluding_manifest.map(r=>r.path).concat(["manifest.json"]).sort(),Object.keys(d).sort()),m.file_count_including_manifest);
  const manifestRows=new Map(m.files_excluding_manifest.map(r=>[r.path,r]));
  for(const r of leaves){
    const t=d[r.path],bytes=H.utf8(t).length,hash=H.sha256(t),blob=H.gitBlobOfText(t,H.utf8);
    check("actual_mode:"+r.path,r.mode==="100644"&&r.type==="blob",{mode:r.mode,type:r.type});
    check("exact_git_blob:"+r.path,blob===r.sha,blob);
    check("exact_utf8_bytes:"+r.path,bytes===r.size,bytes);
    if(r.path!=="manifest.json"){const e=manifestRows.get(r.path);check("manifest_pin:"+r.path,!!e&&e.sha256===hash&&e.utf8_bytes===bytes,{sha256:hash,utf8_bytes:bytes});}
  }
  check("author_binding_commit",input.author_binding.commit===input.candidate.sha,input.author_binding.commit);
  check("author_binding_tree",input.author_binding.tree===input.candidate.tree.sha,input.author_binding.tree);
  check("author_binding_subtree",input.author_binding.source_subtree===input.subtree_sha,input.author_binding.source_subtree);
  check("author_binding_count_and_bytes",input.author_binding.file_count===49&&input.author_binding.utf8_bytes===leaves.reduce((n,r)=>n+r.size,0),{files:input.author_binding.file_count,bytes:input.author_binding.utf8_bytes});
  check("source_sha256",H.sha256(s)==="d209bfd12d727069cb5efb900fda5fca5250ebac17b2bae013dbfd24bcb732f5",H.sha256(s));
  check("source_git_blob",H.gitBlobOfText(s,H.utf8)==="c69dbe681b957acb5dbebeeb457c39c9efc3d37d",H.gitBlobOfText(s,H.utf8));
  check("source_size",H.utf8(s).length===29910,H.utf8(s).length);
  check("source_initial_readback",s===input.initial_source,H.sha256(input.initial_source));
  check("single_direct_import",same(ins.imports,["P196.UniformCapLeftTailDynamics.RootEightThirteenTwelveSixteenTwelveOneThird"]),ins.imports);
  check("registry_imports",same(ins.imports,reg.imports),reg.imports);
  check("registry_source",m.source_sha256===reg.source_sha256&&reg.source_path===subject&&m.module===reg.module&&reg.source_utf8_bytes===29910,reg.module);
  check("registry_audits",same(ins.audits,reg.endpoints),reg.endpoints);
  check("manifest_audits",same(ins.audits,m.endpoints)&&ins.audits.length===3,ins.audits);
  check("complete_six_headers",Object.keys(ins.declarations).length===6&&same(ins.declarations,hdr.source_headers),Object.keys(ins.declarations));
  check("header_audit_list",same(hdr.audit_names,ins.audits),hdr.audit_names);
  check("no_admitted_proof",!/\b(?:sorry|admit|native_decide)\b/.test(s)&&!/^\s*(?:axiom|opaque)\s/m.test(s),true);
  check("no_known_tactic_pattern",!/\bby_contra\b/.test(s)&&!/\b(?:rw|rewrite)\s*\[[^\]]*\bNat\.reduce(?:Mod|Div|Add)\b/.test(s),true);
  check("accepted_core_count",core.pairs.length===514,core.pairs.length);
  check("accepted_core_pin",H.sha256(d["evidence/accepted514_core.json"])==="236f495760932041cca56ded7dfa1f475aa963470c937578cbaa5646d8ef485a",H.sha256(d["evidence/accepted514_core.json"]));
  check("target_absent_from_historical_core",!core.pairs.some(r=>r.module===m.module),m.module);
  check("seventeen_accepted_tuples",dep.exact_accepted_api_tuples.length===17,dep.exact_accepted_api_tuples.length);
  check("twenty_four_support_sources",dep.source_snapshots.length===24,dep.source_snapshots.length);
  for(const r of dep.source_snapshots){
    const t=d[r.path],a=H.inspectLeanSource(t);
    check("support_pin:"+r.module,H.sha256(t)===r.source_sha256&&H.utf8(t).length===r.utf8_bytes,r.source_sha256);
    check("support_headers:"+r.module,same(a.declarations,hdr.source_api_headers[r.path]),Object.keys(a.declarations).length);
    if(r.accepted_tuple){const c=core.pairs.find(x=>x.module===r.module);check("support_accepted_tuple:"+r.module,same(c,r.accepted_tuple),r.accepted_tuple);check("accepted_source_imports:"+r.module,c.source_sha256===H.sha256(t)&&same(c.imports,a.imports),a.imports);}
  }
  for(const r of dep.exact_accepted_api_tuples)check("declared_accepted_tuple:"+r.module,same(core.pairs.find(x=>x.module===r.module),r),r);
  const ps=d["support/RootEightThirteenTwelveSixteenTwelveOneThird.lean"],p=H.inspectLeanSource(ps);
  check("current_parent_22e4",H.sha256(ps)==="22e4e5d90bbb7bb2b8397eb46f99db9251ae634eb1d7601d8aa35e4a3f8fffa3",H.sha256(ps));
  check("exact_parent_headers",same(p.declarations,hdr.parent_headers),Object.keys(p.declarations));
  const pn="UniformCapLeftTailDynamics.returning_phase10_twelve_one_sixteen_twelve_one_third",nn="UniformCapLeftTailDynamics.returning_phase10_twelve_one_sixteen_twelve_one_head_six";
  const oldHeader=p.declarations[pn].header,newHeader=ins.declarations[nn].header;
  const oldTail=oldHeader.slice(oldHeader.indexOf("\n")).replace(/\s*:=\s*$/,""),newTail=newHeader.slice(newHeader.indexOf("\n")).replace(/\s*:=\s*$/,"");
  check("complete_parent_type_literal_prefix",newTail.startsWith(oldTail+" ∧"),{parent_entries:77,current_entries:78});
  const body=s.slice(ins.declarations[nn].start),pbody=ps.slice(p.declarations[pn].start);
  const tuple=x=>{const ms=[...x.matchAll(/exact ⟨([^⟨⟩]+)⟩/g)];return ms.at(-1)[1].split(",").map(v=>v.trim());};
  const oldNames=tuple(pbody),newNames=tuple(body),obtained=body.match(/obtain ⟨([^⟨⟩]+)⟩ :=/)[1].split(",").map(v=>v.trim());
  check("parent_constructor_count",oldNames.length===77,oldNames.length);
  check("new_constructor_count",newNames.length===78,newNames.length);
  check("retained_constructor_prefix",same(newNames.slice(0,-1),oldNames)&&newNames.at(-1)==="hhead6",newNames);
  check("same_parent_witnesses",same(obtained,oldNames),obtained);
  check("author_constructor_lists",same(oldNames,hdr.parent_constructor_names)&&same(newNames,hdr.current_constructor_names),{old:oldNames.length,current:newNames.length});
  check("unchanged_options",same([...s.matchAll(/^set_option .+$/gm)].map(x=>x[0]),[...ps.matchAll(/^set_option .+$/gm)].map(x=>x[0])),[...s.matchAll(/^set_option .+$/gm)].map(x=>x[0]));
  for(const term of dep.inherited_private_terms){
    const ms=d[term.macro_source],target=H.inspectLeanSource(d[term.target_source]),tick=String.fromCharCode(96);
    check("private_macro_target:"+term.macro,ms.includes('macro "'+term.macro+'" : term =>')&&ms.includes(tick+term.target_module)&&ms.includes(tick+term.target_declaration),{module:term.target_module,declaration:term.target_declaration});
    check("private_target_header:"+term.macro,target.declarations[term.target_declaration].header===term.complete_header,term.complete_header);
  }
  check("three_residual_definitions",(s.match(/^def phase(?:16|18|20)AfterThird\b/gm)||[]).length===3,3);
  check("two_relation_abbreviations",(s.match(/^abbrev (?:Phase21SmallThirdWords|TwelveOneHeadSixWords)\b/gm)||[]).length===2,2);
  const fragments={
    phase18_low_one:"List.zipWith (·+·) (digits H 1++[2+exitCarry H 1])",
    phase20_actual_quotient:"digits K ((w+1)/10)++[8+exitCarry K ((w+1)/10)]",
    explicit_e_division_zero:"have hed0 : e/10=0 := Nat.div_eq_of_lt (by omega)",
    normalized_aligned_tail:"[aligned_cons,h7r,her,hem,hed0,hegm,headd,",
    terminal_four:"phase18AfterThird H (4*b+4+2*c+g)=Y++[4]",
    terminal_sixteen:"phase20AfterThird K w=Z++[16]",
    terminal_fourteen:"Q 16=(6::1::(2*b+1+c)::K)++[14]",
    actual_c:"c=exitCarry J.reverse 1",
    actual_g:"g=exitCarry G.reverse 1",
    actual_Q19_outlet:"simpa only [hAword,List.tail_cons] using h19one",
    original_phase15_trace:"have ht15 := htrace.2.2.2.1",
    original_phase16_trace:"have ht16 := ht15.2.1",
    original_phase18_trace:"have ht18 := ht15.2.2.1.1",
    original_phase20_trace:"have ht20 := ht15.2.2.1.2.1",
    same_B_conditional:"Q V B hold hB10 (hthird23 hF16 hd12 hone) h17zero h19one hstates23",
    head7_restriction:"((Q 23).headD 0=7 → b=3 ∧ c=0)",
    empty_Z_allowed:"have hZr : exitCarry Z.reverse 1≤1 := exit_bound Z.reverse 1 (by decide)",
    dependent_cons_witness:"exact ⟨Y,rfl,htail⟩"
  };
  for(const [id,text] of Object.entries(fragments))check("reviewed_source_boundary:"+id,s.includes(text),text);
  const reviewPins={
    "third_original_full_tail_review.json":"7b88001d4b6bc24a04d0735458adf13a3ae62e7ca4db29c709776463d36ef09e",
    "third_quotient_tail_review.json":"9c287df289acf4edc3b18b63cf5f50c3a5b179f251e0e9d4d4a5d1c017b39d42",
    "current_carry_successors_root_review.json":"4a169c16e593513d0ba5e90ba6dd3cf63c9c21df8222f273f84698ee7cbc1e8d",
    "twelve_one_later_tail_review.json":"6797faa425d701be52c1c246bdeab739cb90f9461dd866d6f4e138ff9344c1fc",
    "twelve_one_tail_review.json":"0c4c907f6a681bd7f06cb48668ed16c01d4ea271d3f0fee62b81d3289af76f14",
    "late_correlations_environment_review.json":"7ff817f8eeb58b5dbc915cfb2fc68dab10c62eb6725223132df946a0bc45f7db"
  };
  for(const [name,hash]of Object.entries(reviewPins)){const t=d["adopted_reviews/"+name],r=JSON.parse(t);check("adopted_review:"+name,H.sha256(t)===hash&&r.status.startsWith("PASS"),{sha256:hash,status:r.status});}
  check("7412_history_retained",H.sha256(d["history/parent_quotient/history/source_7412.lean.txt"])==="7412fd1c0c4a1e0cef8b925ee54543d15b4898b37c0e11fa1bbdc2b37df80bc3",true);
  return {schema:"p196-head-six-independent-text-data-validation/v1",status:"PASS",execution_context:"CLOUD_V8_TEXT_HASH_AND_SCHEMA_ONLY",passed:checks.length,failed:0,checks,source_sha256:H.sha256(s),actual_file_count:leaves.length,actual_utf8_bytes:leaves.reduce((n,r)=>n+r.size,0),source_correction_requested:false,proof_calls:0,compiler_calls:0,replay_calls:0,intake_calls:0,object_reads:0,archive_reads:0,native_calls:0};
}
return validateHeadSixReview(input,H);
