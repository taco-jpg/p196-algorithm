const reviewTask26 = function reviewTask26(B,I,H){
 const checks=[],ck=(name,pass)=>checks.push({name,pass:!!pass}),norm=x=>Array.isArray(x)?x.map(norm):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,norm(x[k])])):x,eq=(a,b)=>JSON.stringify(norm(a))===JSON.stringify(norm(b)),pin=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob}),J=n=>JSON.parse(B[n]),M=n=>JSON.parse(I.metadata["$"+n].body);
 for(const[n,r]of Object.entries(I.references))ck("whole_input_"+n,eq(H(B[n]),pin(r)));
 for(const[n,r]of Object.entries(I.metadata))ck("whole_metadata_"+n,eq(H(r.body),pin(r)));
 const s=B.source,o=B.old_source,a=B.audit,d=J("REPAIR_DELTA.json"),api=J("API_BINDINGS.json"),binding=J("CURRENT_BINDING.json"),prior=J("historical_review"),author=J("AUTHOR_REPORT.json"),receipt=J("PUBLICATION_READBACK.json");
 ck("actual_source_identity",M("core").sha===I.core&&binding.source_core===I.core&&binding.source_tree===M("core").tree.sha);
 ck("actual_author_chain",M("author").sha===I.doc&&eq(M("author").parents.map(x=>x.sha),[I.core])&&M("final").sha===I.final&&eq(M("final").parents.map(x=>x.sha),[I.doc]));
 ck("core7_add_only",M("core_diff").files.length===7&&M("core_diff").files.every(x=>x.status==="added"&&x.filename.startsWith(I.prefix+"/")));
 ck("author8_add_only",M("author_diff").files.length===8&&M("author_diff").files.every(x=>x.status==="added"&&x.filename.startsWith(I.prefix+"/")));
 ck("final_receipt_only",M("final_diff").files.length===1&&M("final_diff").files[0].status==="added"&&M("final_diff").files[0].filename===I.prefix+"/PUBLICATION_READBACK.json"&&M("final_diff").files[0].sha===H(B["PUBLICATION_READBACK.json"]).git_blob);
 ck("current_source_actual_leaf",M("core_diff").files.some(x=>x.filename===binding.source_origin.path&&x.sha===H(s).git_blob));
 ck("current_audit_copy_actual_leaf",M("core_diff").files.some(x=>x.filename===I.prefix+"/sources/ImportedAudit.lean.txt"&&x.sha===H(a).git_blob));
 ck("old_source_actual_leaf",M("original").sha===I.old&&M("original_diff").files.some(x=>x.filename===d.original_source.path&&x.sha===H(o).git_blob));
 ck("original_audit_actual_leaf",M("original_diff").files.some(x=>x.filename===d.audit_authority.path&&x.sha===H(a).git_blob));
 ck("current_source_origin",binding.source_origin.commit===I.core&&eq(pin(binding.source_origin),H(s)));
 ck("original_audit_origin",binding.audit_origin.commit===I.old&&binding.audit_origin.path===d.audit_authority.path&&eq(pin(binding.audit_origin),H(a))&&B.audit_copy===a&&d.audit_copy_documentary_only===true);
 ck("source_pair_pins",eq(H(s),d.current_source_pin)&&eq(H(o),pin(d.original_source))&&H(s).bytes===17712&&H(o).bytes===17616);
 ck("two_frames96",d.frames.length===2&&d.byte_delta===96&&H(s).bytes-H(o).bytes===96);
 const changed=["five_two_forces_nongrowing","two_eleven_small_third_forces_nongrowing"];
 ck("exact_two_named_wrappers",eq(d.frames.map(x=>x.id),changed));
 let forward=o,back=s;
 for(const f of d.frames){ck("unique_before_"+f.id,forward.split(f.before).length===2);forward=forward.replace(f.before,f.after);}
 for(const f of [...d.frames].reverse()){ck("unique_after_"+f.id,back.split(f.after).length===2);back=back.replace(f.after,f.before);}
 ck("whole_forward",forward===s);ck("whole_inverse",back===o);
 const decls=t=>{const ms=[...t.matchAll(/^(private )?(def|theorem) ([A-Za-z_][A-Za-z_0-9]*)/gm)];return Object.fromEntries(ms.map((m,i)=>[m[3],{private:!!m[1],header:t.slice(m.index,t.indexOf(":=",m.index)),body:t.slice(m.index,ms[i+1]?.index??t.length)}]));},n=decls(s),old=decls(o);
 ck("all22_names",Object.keys(n).length===22&&eq(Object.keys(n),Object.keys(old)));
 ck("only_two_bodies_changed",eq(Object.keys(n).filter(k=>n[k].body!==old[k].body),changed));
 for(const k of Object.keys(n))ck("header_"+k,n[k].header===old[k].header&&n[k].private===old[k].private);
 for(const k of d.literal_declarations)ck("literal_body_"+k,n[k].body===old[k].body);
 ck("other20_literal",d.literal_declarations.length===20&&eq([...d.literal_declarations].sort(),Object.keys(n).filter(k=>!changed.includes(k)).sort()));
 const tails={};for(const f of d.frames){
  ck("same_decidable_goal_"+f.id,f.after===f.before.replace("  by_contra hn\n","  by_cases hn : carry p L = 0\n  · exact hn\n  apply False.elim\n"));
  ck("positive_branch_returns_same_hypothesis_"+f.id,f.after.includes("  · exact hn\n  apply False.elim\n"));
  const tail=n[f.id].body.slice(f.after.length),original=old[f.id].body.slice(f.before.length);tails[f.id]=H(tail.trimEnd());
  ck("whole_negative_tail_"+f.id,tail===original);ck("tail_pin_"+f.id,eq(tails[f.id],f.unchanged_negative_tail_pin));
 }
 const ep=I.endpoint,name=ep.split(".").at(-1),st=s.indexOf("theorem "+name)+("theorem "+name).length,raw=s.slice(st,s.indexOf(":= by",st)),ast=a.indexOf("example")+7,rawAudit=a.slice(ast,a.indexOf(":= by",ast));
 const maps={full_public_types:{[ep]:raw.trim()},full_expanded_types:{[ep]:rawAudit.trim()},raw_public_types:{[ep]:raw},raw_expanded_types:{[ep]:rawAudit}};
 ck("one_public_endpoint",Object.entries(n).filter(([k,v])=>!v.private).length===1&&!n[name].private);
 ck("whole_public_proof_literal",n[name].body===old[name].body);
 ck("raw1906_trim1900",H(raw).bytes===1906&&H(raw.trim()).bytes===1900&&raw===rawAudit);
 for(const [k,v]of Object.entries(maps)){ck("API_"+k,eq(api[k],v));ck("binding_"+k,eq(binding[k],v));ck("historical_"+k,eq(prior[k],v));}
 const args=[];let p=0;while(p<raw.length){while(/\s/.test(raw[p]||""))p++;if(raw[p]!=="(")break;let z=1,e=p+1;for(;e<raw.length&&z;e++){if(raw[e]==="(")z++;else if(raw[e]===")")z--;}const group=raw.slice(p+1,e-1);args.push(...group.slice(0,group.indexOf(":")).trim().split(/\s+/));p=e;}
 const expected=["k","W","v","d","hcanon","hW","hv","h0","h1","h2","h3"];
 ck("explicit11_header_callers",eq(args,expected));
 const call=a.split("\n").find(x=>x.startsWith("  exact "+ep+" "));
 ck("exact_imported_call",call==="  exact "+ep+" "+expected.join(" "));
 for(const [x,label]of [[api,"api"],[binding,"binding"],[prior,"historical"]]){
  ck(label+"_caller_map",x.explicit_argument_counts[ep]===11&&eq(x.argument_order[ep],expected));
  ck(label+"_numeric_imported1",x.explicit_imported_types===1&&typeof x.explicit_imported_types==="number");
 }
 ck("api_body_pins",eq(pin(api.source),H(s))&&eq(pin(api.audit),H(a)));
 const lines=(x,re)=>x.split("\n").filter(y=>re.test(y)),imports=lines(s,/^import /),options=lines(s,/^set_option /);
 ck("imports_literal",eq(imports,lines(o,/^import /))&&imports.length===3&&imports.at(-1)==="import P196.Actual196NongrowthAdjacency.NongrowingReturnObstructions");
 ck("options_literal",eq(options,lines(o,/^set_option /))&&eq(options,lines(a,/^set_option /))&&options.length===4);
 ck("source_print_literal",eq(lines(s,/^#print axioms /),lines(o,/^#print axioms /))&&eq(lines(s,/^#print axioms /),["#print axioms "+ep]));
 ck("audit_print_literal",eq(lines(a,/^#print axioms /),["#print axioms "+ep]));
 ck("no_remaining_by_contra",!/\bby_contra\b/.test(s));
 ck("no_standalone_decide",!/^\s+decide\s*$/m.test(s));
 ck("no_proof_escape",!/\b(?:sorry|admit|unsafe|native_decide)\b|^(?:axiom|opaque|partial)\s/m.test(s));
 ck("complete_first_same_witness",raw.includes("Canonical (orbit 196 (k-1)) p W")&&raw.includes("nextColumns (columnSum p W) W i = columnSum d W i"));
 ck("both_first_wraps_preserved",raw.includes("[2,11,4+5*s,2+7*v-s]")&&raw.includes("(s = 1 ∧")&&raw.includes("(s = 0 ∧ v = 1 ∧"));
 ck("complete_second_same_witness",raw.includes("Canonical (orbit 196 ((k-1)-1)) q W")&&raw.includes("nextColumns (columnSum q W) W i = columnSum p W i"));
 ck("all_carry_vectors_preserved",["[0,0,1,s,0]","[0,1,0,0,s]","[0,0,0,1,1]","[0,0,1,0,0]"].every(x=>raw.includes(x)));
 ck("Task19_same_q_call_literal",n[name].body.includes("NongrowingReturnObstructions.actual196_one_five_twelve_fourth_ge_seven\n      ((k-1)-1) W q hcanQ hW hq0 hq1 hq2"));
 ck("positive_clocks_before_predecessors",n[name].body.includes("have hk := actual_positive_clock k W d hcanon hW")&&n[name].body.includes("have hkP := actual_positive_clock (k-1) W p hcanP hW"));
 ck("failed_universal_claims_excluded",api.dependencies.failed_draft_reuse.imported===false&&eq(api.dependencies.failed_draft_reuse.forbidden_claims_not_reused,["profileB unique source third14","profileG unique source third4","universal NG-F contradiction"]));
 ck("dependency_bindings_literal",eq(api.dependencies,prior.dependencies));
 ck("historical65_attributed",prior.source_origin_commit===I.old&&prior.checks_passed===65&&prior.checks_failed===0&&prior.native_acceptance===false&&eq(H(B.historical_review),pin(d.historical_genuine)));
 ck("author98_returned112_attributed",author.source_core===I.core&&author.checks_passed===98&&author.checks_failed===0&&receipt.returned_reproduction.checks_passed===112&&receipt.returned_reproduction.checks_failed===0);
 ck("current_author_origins_exact",receipt.current_source_origin.commit===I.core&&receipt.original_audit_origin.commit===I.old&&binding.current_genuine===null&&binding.native_acceptance===false);
 ck("no_runtime_or_old_suite_actions",Object.values(I.operations).every(x=>x===0));
 return{schema:"p196-r134-task26-recovered-current-checks-v1",source_commit:I.core,checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,complete_maps:maps,raw_type_pin:H(raw),explicit_callers:expected,negative_tail_pins:tails,qualification:"Fresh recovered current review. The lost unpublished145 counter is historical only. Root65, author98/112 and all old arithmetic/donor suites are separately attributed and were not rerun."};
};

