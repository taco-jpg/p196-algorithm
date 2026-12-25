function reviewNineNineSixthBindings(I,U,gitBlob) {
  const checks=[],check=(id,pass,detail={})=>checks.push({id,status:pass?"PASS":"FAIL",...detail});
  const pin=t=>{const b=U.utf8encode(t);return {bytes:b.length,sha256:U.sha256(b),git_blob_sha1:gitBlob(b)};};
  const samePin=(p,q)=>p.bytes===q.bytes&&p.sha256===q.sha256&&p.git_blob_sha1===(q.git_blob_sha1||q.git_blob);
  const take=(t,offset,bytes)=>U.utf8decode(U.utf8encode(t.slice(offset)).slice(0,bytes));
  const F=I.files,s=F.source.content,a=F.audit.content,r=F.reuse.data;
  check("immutable_pair",F.source.commit==="556b06a1debb3fb2fe1357d0b31ca6e9113f5736"&&F.audit.commit===F.source.commit);
  check("source_expected_pin",samePin(pin(s),{bytes:52807,sha256:"ec158752f9f05cb1a3c10f005980b4e0d9ef15b3215c03ff09630d7afd617429",git_blob_sha1:"6abab71252156efa0b59f7ae61d1dfc6c4cefea1"}));
  check("audit_expected_pin",samePin(pin(a),{bytes:1354,sha256:"61be1d7f24e684ac12ed3bb3a89af8e1a90165b1fce287af3676f49d44c8e905",git_blob_sha1:"fe2aa444ce53cd0948bf138664ba1036cef4a7f6"}));
  for(const [name,f]of Object.entries(F))check("retained_identity_"+name,samePin(pin(f.content),f)&&(!f.api_git_blob||f.api_git_blob===pin(f.content).git_blob_sha1),{commit:f.commit,path:f.path,actual:pin(f.content)});
  function verifyDelta(id,before,after,d){
    check(id+"_before_pin",samePin(pin(before),d.before),{actual:pin(before),expected:d.before});
    check(id+"_after_pin",samePin(pin(after),d.after),{actual:pin(after),expected:d.after});
    check(id+"_offset_unit",d.offset_unit==="JavaScript UTF-16 code units");
    let x=before,ok=true;
    for(const p of d.patches){if(x.slice(p.offset,p.offset+p.before.length)!==p.before){ok=false;break;}x=x.slice(0,p.offset)+p.after+x.slice(p.offset+p.before.length);}
    check(id+"_full_forward",ok&&x===after,{patch_count:d.patches.length});
    x=after;ok=true;
    for(const p of [...d.patches].reverse()){if(x.slice(p.offset,p.offset+p.after.length)!==p.after){ok=false;break;}x=x.slice(0,p.offset)+p.before+x.slice(p.offset+p.after.length);}
    check(id+"_full_inverse",ok&&x===before,{patch_count:d.patches.length});
  }
  verifyDelta("whole_source",F.baseline_nine8_source.content,s,r.complete_source_delta);
  verifyDelta("whole_audit",F.baseline_nine8_audit.content,a,r.complete_audit_delta);
  check("distinct_new_module",r.comparison_kind==="NEW_DISTINCT_MODULE_COMPARISON_NOT_A_REPAIR_OR_REPLACEMENT_OF_OLDER_MODULE");
  const old=[F.reuse_nine7_source,F.reuse_profile_source,F.reuse_fourth2_source,F.baseline_nine8_source],exact=[],changed=[],newBlocks=[];
  for(const d of r.exact_copied_blocks){
    const body=take(s,d.new_source_offset,d.pin.bytes),o=old.find(f=>f.commit===d.origin.commit&&f.path===d.origin.path);
    check("copied_"+d.name,!!o&&samePin(pin(body),d.pin)&&o.content.includes(body)&&new RegExp("^private theorem "+d.name+"(?:\\s|\\()").test(body),{origin:d.origin,new_offset:d.new_source_offset,pin:pin(body)});
    exact.push({name:d.name,origin:d.origin,pin:pin(body),complete_body_equal:!!o&&o.content.includes(body)});
  }
  check("copied_16_5_1_partition",r.exact_copied_blocks.length===22&&r.exact_copied_blocks.filter(x=>x.origin.commit===F.reuse_nine7_source.commit).length===16&&r.exact_copied_blocks.filter(x=>x.origin.commit===F.reuse_profile_source.commit).length===5&&r.exact_copied_blocks.filter(x=>x.origin.commit===F.reuse_fourth2_source.commit).length===1);
  for(const d of r.other_exact_reuse){
    const body=take(s,d.new_source_offset,d.pin.bytes),o=old.find(f=>f.commit===d.origin_commit);
    check("copied_extra_"+d.role,!!o&&samePin(pin(body),d.pin)&&o.content.includes(body),{origin_commit:d.origin_commit,new_offset:d.new_source_offset,pin:pin(body)});
    exact.push({name:d.role,origin:{commit:o?.commit,path:o?.path},pin:pin(body),complete_body_equal:!!o&&o.content.includes(body)});
  }
  for(const d of r.changed_reuse_blocks){
    if(d.patches.length!==1)throw Error("Unexpected block patch count");
    const p=d.patches[0],c=[];
    for(let from=0;;){const at=s.indexOf(p.after,from);if(at<0)break;const start=at-p.offset;if(start>=0){const text=take(s,start,d.after.bytes);if(samePin(pin(text),d.after))c.push({start,text});}from=at+1;}
    check("changed_"+d.role+"_unique_new_block",c.length===1,{offsets:c.map(x=>x.start)});
    if(c.length!==1)continue;
    const after=c[0].text,before=after.slice(0,p.offset)+p.before+after.slice(p.offset+p.after.length),origins=old.filter(o=>o.content.includes(before)).map(o=>({commit:o.commit,path:o.path}));
    check("changed_"+d.role+"_original_membership",origins.length>0,{origins});
    verifyDelta("changed_"+d.role,before,after,d);
    changed.push({role:d.role,origin_matches:origins,new_offset:c[0].start,before:pin(before),after:pin(after),patches:d.patches});
  }
  check("six_changed_constructions",changed.length===6);
  for(const d of r.new_blocks){const body=take(s,d.new_source_offset,d.pin.bytes);check("new_"+d.role,samePin(pin(body),d.pin),{pin:pin(body),offset:d.new_source_offset});newBlocks.push({role:d.role,pin:pin(body),offset:d.new_source_offset,declarations:[...body.matchAll(/^private theorem (\w+)/gm)].map(m=>m[1])});}
  check("thirteen_new_scalar_helpers",newBlocks.find(x=>x.role==="thirteen_scalar_helpers")?.declarations.length===13);
  const decls=[...s.matchAll(/^(private )?theorem ([A-Za-z0-9_]+)\b/gm)].map(m=>({private:!!m[1],name:m[2],offset:m.index})),pub=decls.filter(x=>!x.private);
  check("declaration_inventory",decls.length===44&&decls.filter(x=>x.private).length===42&&pub.length===2,{total:decls.length,private:decls.filter(x=>x.private).length,public:pub.length});
  check("unique_names",new Set(decls.map(x=>x.name)).size===decls.length);
  const module="P196.Actual196NongrowthAdjacency.OuterSevenFourNineNineNineSixthProfile",names=["six_step_head749_nine_nine_sixth_support","actual196_head749_nine_nine_sixth_support"];
  check("public_names",JSON.stringify(pub.map(x=>x.name))===JSON.stringify(names));
  function type(text,name){const marker="theorem "+name+"\n",at=text.indexOf(marker);if(at<0)throw Error("Missing theorem "+name);const start=at+marker.length,end=text.indexOf(" := by",start);if(end<0)throw Error("Missing body");return {raw:text.slice(start,end),start,bodyStart:end+7};}
  function premises(raw){const end=raw.indexOf(") :\n");if(end<0)throw Error("Missing terminal binder");return raw.slice(0,end+3);}
  const examples=[...a.matchAll(/^example\n([\s\S]*?) := by\n  exact (\w+) ([^\n]+)\n/gm)],types={},rawTypes={},auditTypes={},args={},typePins={};
  check("two_expanded_audits",examples.length===2);
  for(let i=0;i<names.length;i++){
    const n=names[i],t=type(s,n),fqn=module+"."+n,api=F.api.data.endpoints[i],ex=examples[i];
    check(n+"_documented_raw_type",t.raw===api.full_public_type&&pin(t.raw).bytes===api.type_bytes,{pin:pin(t.raw)});
    check(n+"_audit_type",!!ex&&ex[1]===t.raw&&ex[2]===n,{pin:pin(ex?.[1]||"")});
    const expect=i===0?["f","L","ha","h0","h1","h2"]:["t","q","W","ht","hq","h0","h1","h2"],actual=(ex?.[3]||"").split(/\s+/);
    check(n+"_argument_order",JSON.stringify(actual)===JSON.stringify(expect)&&JSON.stringify(api.explicit_arguments)===JSON.stringify(expect),{actual,expected:expect});
    const prior=type(F.baseline_nine8_source.content,i===0?"six_step_head749_fourth_nine_fifth_ne_eight":"actual196_head749_fourth_nine_fifth_ne_eight");
    check(n+"_original_caller_block",premises(prior.raw)===premises(t.raw),{pin:pin(premises(t.raw))});
    const next=decls.find(d=>d.offset>t.start),end=next?.offset??s.indexOf("#print axioms",t.bodyStart),body=s.slice(t.bodyStart,end);
    check(n+"_public_no_omega",!/\bomega\b/.test(body));
    check(n+"_no_callback_or_membership_premise",!/\bhback\b|\bList\b|\bFinset\b|∈/.test(t.raw));
    types[fqn]=t.raw.trim();rawTypes[fqn]=t.raw;auditTypes[fqn]=(ex?.[1]||"").trim();args[fqn]=actual;typePins[fqn]={raw:pin(t.raw),canonical:pin(t.raw.trim())};
  }
  const imports=t=>[...t.matchAll(/^import ([^\n]+)$/gm)].map(m=>m[1]),options=t=>[...t.matchAll(/^set_option ([^\n]+)$/gm)].map(m=>m[1]),queries=t=>[...t.matchAll(/^#print axioms ([^\n]+)$/gm)].map(m=>m[1]);
  const expectedImports=["P196.Actual196NongrowthAdjacency.OuterSevenFourNinePredecessorThirds","P196.Actual196NongrowthAdjacency.OuterSevenFourNineFifthPredecessorArithmetic","P196.Actual196NongrowthAdjacency.OuterSevenFourNineTwoStepHead34LowerBound"];
  check("direct_imports",JSON.stringify(imports(s))===JSON.stringify(expectedImports),{actual:imports(s)});
  check("audit_import",JSON.stringify(imports(a))===JSON.stringify([module]));
  check("namespace_end",s.includes("namespace "+module+"\n")&&s.trimEnd().endsWith("end "+module));
  check("source_options_unchanged",JSON.stringify(options(s))===JSON.stringify(options(F.baseline_nine8_source.content)),{options:options(s)});
  check("audit_options_unchanged",JSON.stringify(options(a))===JSON.stringify(options(F.baseline_nine8_audit.content)));
  check("source_axiom_queries",JSON.stringify(queries(s))===JSON.stringify(names.map(n=>module+"."+n)));
  check("audit_axiom_queries",JSON.stringify(queries(a))===JSON.stringify(names.map(n=>module+"."+n)));
  check("no_admission_or_axiom_declarations",!/\b(sorry|admit|sorryAx|native_decide|unsafe)\b|^\s*(axiom|opaque)\s/m.test(s));
  check("no_executable_enumerator",!/\b(List\.range|Finset|enumerate|native_decide|run_meta)\b|^#eval/m.test(s));
  const lower=F.lower34_review.data;
  check("genuine_extension_review_pin",samePin(pin(F.lower34_review.content),{bytes:12396,sha256:"7aa5d36947c79f8d3ecffc975a08f4454136534c1a195d75a0143f0045043369",git_blob_sha1:"b5377e478b334d59009725fc46adfc9da9cf2117"}));
  check("extension_review_source_pass_native_pending",lower.schema==="p196-independent-source-api-review-v1"&&lower.status==="SOURCE_API_PASS_NATIVE_PENDING"&&lower.reviewed_commit==="111191d327a1122da7b80185722bca3daba48ed9"&&lower.checks_failed===0&&lower.blockers.length===0&&lower.native_acceptance===false);
  check("both_extension_public_apis",["two_step_head34_coefficient_bounds","two_step_head34_nine_one_sixth_le_eleven"].every(n=>typeof lower.full_public_types[expectedImports[2]+"."+n]==="string"));
  check("same_first_two_rows_callback",s.includes("have hb := two_step_head34_coefficient_bounds f L ha hPW hP0 hP1\n")&&s.includes("have hs := two_step_head34_nine_one_sixth_le_eleven f L ha hPW hP0 hP1\n")&&s.includes("exact ⟨hb.1, hb.2, hs⟩"));
  check("head749_consumed_api",I.head749_review.reviewed_commit==="4434d626fe683c43651d20af60118d776e4345ca"&&typeof I.head749_review.full_public_types[expectedImports[0]+".three_step_head749_predecessor_thirds"]==="string"&&s.includes("three_step_head749_predecessor_thirds S.2 S.1 haS hs0 hs1 hs2"));
  check("accepted_scalar_origin",I.scalar.expected.source_origin_commit==="9c4fd23ad0d188e88d04f79f9be2c8e136efe066"&&I.scalar.expected.run_id===51816130362&&I.scalar.original_cohort_status==="FAILED",{expected:I.scalar.expected,whole_cohort_status:I.scalar.original_cohort_status});
  check("accepted_scalar_exact_public_type",F.dependencies.data.direct_imports[1].public_endpoint_type.replace(/^theorem growing_adjacent_column_bounds\n\s*/,"").trim()===I.scalar.full_public_types[expectedImports[1]+".growing_adjacent_column_bounds"]);
  check("scalar_same_arguments_and_cut",s.includes("growing_adjacent_column_bounds\n      (V.2 3) (V.2 4) (carry V.2 (V.1 - 4)) (V.2 2) (R.2 3) (R.2 4)\n      (haV.2.2.1 3 hVi3) hVcut4bound ht hVgrow3 hVgrow4 hzsmall"));
  check("six_step_same_shift",s.includes("let P := iterPairs f L 2")&&s.includes("have hshift : iterPairs P.2 P.1 4 = iterPairs f L 6 :=")&&s.includes("P.2 P.1 haP hp0 hp1 hp2 hp3 hp4 hback"));
  check("actual_room_derived",s.includes("actual_head749_fifth_nine_room t q W ht hq h0 h1 h2 hfifth")&&s.includes("DecimalWidthGrowth.numeric196_width_bounds t")&&s.includes("six_ancestor_time_from_width W t hW7 hu"));
  check("actual_six_ancestor_transport",s.includes("canonical_exists (orbit 196 (t - 6))")&&s.includes("Nat.sub_add_cancel ht6")&&s.includes("iterPairs_representation (orbit 196 (t - 6)) p s L 6 hp"));
  check("actual_sixth_index_room",s.includes("hagree 5 (Nat.lt_of_lt_of_le (by decide : 5 < 7) hW7)")&&s.includes("exact hf hthird hfifth"));
  check("terminal_actual_cut_equation",s.includes("change Q.2 5 = 1 + carry R.2 (R.1 - 6) % 10 at hRout5")&&s.includes("one_plus_bit_support (Q.2 5) (carry R.2 (R.1 - 6)) hRcut6bound hRout5"));
  const failures=checks.filter(x=>x.status==="FAIL");
  return {schema:"p196-nine-nine-sixth-source-static-checks-v1",scope:"Static source/API/body identities only; no Lean execution or proof replay",checks_passed:checks.length-failures.length,checks_failed:failures.length,checks,full_public_types:types,full_raw_public_types:rawTypes,full_expanded_types:auditTypes,type_pins:typePins,audit_arguments:args,declarations:decls,source_imports:imports(s),audit_imports:imports(a),source_axiom_queries:queries(s),audit_axiom_queries:queries(a),exact_reuse:exact,changed_constructions:changed,new_blocks:newBlocks,lean_native_invocations:0,original_payload_reads:0,accepted_proof_replays:0,new_state_or_orbit_enumerations:0};
}
