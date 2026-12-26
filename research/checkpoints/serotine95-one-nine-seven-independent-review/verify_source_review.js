function declarations(src){
 const marks=[...src.matchAll(/^(?:(private)\s+)?(theorem|def|lemma|abbrev)\s+([A-Za-z_][A-Za-z0-9_']*)/gm)];
 return marks.map((m,i)=>{const end=i+1<marks.length?marks[i+1].index:src.search(/^#print /m);let text=src.slice(m.index,end<0?src.length:end).trimEnd();text=text.replace(/\n\s*\/--[\s\S]*$/,"").trimEnd();const at=text.indexOf(":=");return{name:m[3],private:!!m[1],kind:m[2],raw_type:text.slice(m[0].length,at),text};});
}

function binderNames(type){
 let depth=0,start=-1,names=[];
 for(let i=0;i<type.length;i++){
  const c=type[i];
  if(depth===0&&c===":")break;
  if(c==="("||c==="{"||c==="["){if(depth===0)start=i;depth++;}
  else if(c===")"||c==="}"||c==="]"){depth--;if(depth===0&&start>=0){const body=type.slice(start+1,i);const colon=body.indexOf(":");if(colon>=0)names.push(...body.slice(0,colon).trim().split(/\s+/).filter(Boolean));start=-1;}}
 }
 return names;
}


function verifyOneNineSevenSource(I,U,G){
 const checks=[],need=(id,v)=>{checks.push({id,status:v===true?"PASS":"FAIL"});if(v!==true)throw Error(id);};
 const stable=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(stable).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+stable(x[k])).join(",")+"}";
 const eq=(a,b)=>stable(a)===stable(b);
 const pin=t=>{const b=U.utf8encode(t),h=G.gitCreate(b.length);G.update(h,b);return{bytes:b.length,sha256:U.sha256(b),git_blob:G.finish(h)};};
 const F=I.files,pins={};for(const[n,f]of Object.entries(F)){need(n+"_complete_text",typeof f.content==="string");pins[n]=pin(f.content);need(n+"_actual_git_identity",pins[n].git_blob===f.sha);}
 const role=(f,p)=>({commit:f.commit,path:f.path,...p,git_blob_sha1:p.git_blob});
 const source=F.source.content,audit=F.audit.content,api=JSON.parse(F.api.content),reuse=JSON.parse(F.reuse.content),assembly=JSON.parse(F.assembly.content),history=JSON.parse(F.history.content),author=JSON.parse(F.author_inputs.content),checkpoint=JSON.parse(F.checkpoint.content);
 const module="P196.Actual196NongrowthAdjacency.OneNineSevenIncomingProfile",endpoint=module+".actual196_one_nine_seven_incoming_profile";
 need("paired_current_origins",F.source.commit===I.config.pair&&F.audit.commit===I.config.pair);
 need("source_exact_supplied_identity",pins.source.bytes===9153&&pins.source.sha256==="cfeadbcf4237b527073226d21afc7c6a903f590c5532e4aa6c40d03f0c30d8ac");
 need("audit_exact_supplied_identity",pins.audit.bytes===1429&&pins.audit.sha256==="0e7be1ad0299a2c036dcf2a2a451667d91f727830d9fea1ba5424dadc760d6b6");
 const imports=[...source.matchAll(/^import (.+)$/gm)].map(m=>m[1].trim()),auditImports=[...audit.matchAll(/^import (.+)$/gm)].map(m=>m[1].trim());
 need("Foundation_only",eq(imports,["P196.Foundations.LychrelDigitSums"]));need("audit_current_import",eq(auditImports,[module]));
 const ds=declarations(source),dm=new Map(ds.map(x=>[x.name,x])),pub=ds.filter(x=>!x.private);
 need("ten_declarations",ds.length===10);need("nine_private_declarations",ds.filter(x=>x.private).length===9);need("one_full_public_endpoint",pub.length===1&&module+"."+pub[0].name===endpoint);
 const ex=[...audit.matchAll(/^example([\s\S]*?):=/gm)];need("one_expanded_example",ex.length===1);
 const raw=pub[0].raw_type,araw=ex[0][1],trim=raw.trim(),atrim=araw.trim(),args=binderNames(raw);
 need("complete_raw_type_equality",raw===araw);need("complete_trim_type_equality",trim===atrim);need("raw928_trim922",pin(raw).bytes===928&&pin(trim).bytes===922);
 need("nine_argument_order",eq(args,["k","W","d","hk","hc","hW","h0","h1","h2"]));
 need("audit_exact_public_application",audit.includes("exact "+endpoint+" "+args.join(" ")));
 need("api_current_pair_module_endpoint",api.paired_source_commit===I.config.pair&&api.module===module&&eq(api.endpoints,[endpoint]));
 for(const n of["source","audit"]){const p=api[n];need("api_"+n+"_origin",p.commit===F[n].commit&&p.path===F[n].path);need("api_"+n+"_pins",p.bytes===pins[n].bytes&&p.sha256===pins[n].sha256&&p.git_blob_sha1===pins[n].git_blob);}
 need("api_full_public_map",eq(api.full_public_types,{[endpoint]:trim}));need("api_full_expanded_map",eq(api.full_expanded_types,{[endpoint]:atrim}));
 need("api_raw_public_map",eq(api.raw_public_types,{[endpoint]:raw}));need("api_raw_expanded_map",eq(api.raw_expanded_types,{[endpoint]:araw}));
 need("api_expanded_flag",api.full_expanded_audit_matches_public_type_byte_for_byte===true&&api.raw_public_audit_equality===true);
 need("api_nine_callers",api.explicit_argument_counts[endpoint]===9&&eq(api.argument_order[endpoint],args));

 const prints=[...source.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),aprints=[...audit.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);
 need("source_axiom_command",eq(prints,[endpoint]));need("audit_axiom_command",eq(aprints,[endpoint]));
 need("source_print_inside_namespace",source.indexOf("#print axioms")<source.indexOf("\nend "+module)&&source.includes("namespace "+module));
 const options=[...source.matchAll(/^set_option (.+)$/gm)].map(m=>m[1]),aoptions=[...audit.matchAll(/^set_option (.+)$/gm)].map(m=>m[1]);
 need("four_exact_options",eq(options,["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"]));need("audit_same_options",eq(options,aoptions));
 need("no_placeholder_or_trusted_escape",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(source.replace(/^#print axioms.*$/gm,""))&&!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(audit.replace(/^#print axioms.*$/gm,"")));
 need("no_resource_or_warning_override",!/(maxRecDepth 0|maxHeartbeats 0|linter\.\w+ false|warningAsError false)/.test(source+audit));
 const sourceGuards=["(hk : 0 < k)","(hc : Canonical (orbit 196 k) d W)","(hW : 4 ≤ W)","(h0 : columnSum d W 0 = 1)","(h1 : columnSum d W 1 = 9)","(h2 : columnSum d W 2 = 7)"];
 for(const [i,g]of sourceGuards.entries())need("public_guard_"+i,raw.includes(g));
 for(const [i,g]of["6 ≤ W ∧ ∃ a : Nat → Nat","Canonical (orbit 196 (k-1)) a (W-1)","Admissible (W-1) (columnSum a (W-1))","nextWidth (columnSum a (W-1)) (W-1) = W","∀ i : Nat, i < W","nextColumns (columnSum a (W-1)) (W-1) i = columnSum d W i","carry (columnSum a (W-1)) (W-1) = 1","= [10,17,9]","= [0,1,1,1]","= [1,1,0,0]"].entries())need("public_same_history_component_"+i,raw.includes(g));
 const donorNames=["nongrowing_outer_scalar","growing_outer_one_scalar","nongrowing_impossible","growing_emission","same_canonical_columns","actual_predecessor"];
 need("six_exact_ordered_donors",eq(reuse.literal_helpers.map(x=>x.name),donorNames));
 const donorFiles={outer:F.outer_donor,eleven:F.eleven_donor};const donorMaps=Object.fromEntries(Object.entries(donorFiles).map(([k,f])=>[k,new Map(declarations(f.content).map(d=>[d.name,d]))]));
 const reuseBindings=[];
 for(let i=0;i<donorNames.length;i++){
  const n=donorNames[i],record=reuse.literal_helpers[i],key=i<3?"outer":"eleven",f=donorFiles[key],d=donorMaps[key].get(n),now=dm.get(n),p=pin(record.full_declaration),originPin=pin(f.content);
  need(n+"_origin",record.origin.commit===f.commit&&record.origin.path===f.path);
  need(n+"_donor_source_pin",record.origin.bytes===originPin.bytes&&record.origin.sha256===originPin.sha256&&record.origin.git_blob_sha1===originPin.git_blob);
  need(n+"_complete_declaration_identity",now.text===d.text&&now.text===record.full_declaration.trimEnd()&&now.private&&d.private);
  need(n+"_full_layout_hash",p.bytes===record.bytes&&p.sha256===record.sha256&&p.git_blob===record.git_blob_sha1);
  reuseBindings.push({name:n,origin:role(f,originPin),declaration:p,private:true,exact:true});
 }
 need("author_input_donors_match_actual_reads",author.donor_sources.length===2&&author.donor_sources.every(d=>Object.values(donorFiles).some(f=>d.commit===f.commit&&d.path===f.path&&d.content===f.content)));
 need("assembly_reconstructs_complete_source",assembly.parts.map(x=>x.text).join("")===source);
 let cursor=0;for(const [i,p]of assembly.parts.entries()){const h=pin(p.text);need("assembly_piece_"+i+"_hash",h.bytes===p.bytes&&h.sha256===p.sha256&&h.git_blob===p.git_blob_sha1);need("assembly_piece_"+i+"_inverse",source.slice(cursor,cursor+p.text.length)===p.text);cursor+=p.text.length;}
 need("assembly_exhausts_source",cursor===source.length);
 need("assembly_declares_no_donor_module_edit",assembly.protected_donor_modules_edited===false);

 const proof=pub[0].text.slice(pub[0].text.indexOf(":= by")+5),local=dm.get("admissible_one_nine_seven_predecessor").text,scalar2=dm.get("nine_second_cases").text,scalar3=dm.get("seven_third_after_seventeen").text;
 need("two_new_scalar_names",eq(reuse.new_scalar_proofs,["nine_second_cases","seven_third_after_seventeen"]));
 need("second_case_preserves_both_wrap_arms",scalar2.includes("(x = 8 ∧ b = 0) ∨ (x = 17 ∧ b = 1)")&&scalar2.includes("rcases hbit with hzero | hone"));
 need("second_case_explicit_conjunctions",(scalar2.match(/exact ⟨by omega,by omega⟩/g)||[]).length===2);
 need("third_case_all_three_outputs",scalar3.includes("y = 9 ∧ c = 0 ∧ d = 0")&&scalar3.includes("exact ⟨by omega,by omega,by omega⟩"));
 need("new_scalar_bounds_and_correlated_quotients",scalar2.includes("_hback : b = (x+c)/10")&&scalar3.includes("_hback : c = (y+d)/10")&&scalar2.includes("_hx : x ≤ 18")&&scalar3.includes("_hy : y ≤ 18"));
 need("actual_growing_clock_selected",local.includes("False.elim (nongrowing_impossible p L ha hng h0)")&&local.includes("carry_bounded p L ha.2.2.1 L (Nat.le_refl L)"));
 need("accepted_outer_emission_link",local.includes("next_column_overflow_outer p L ha.1 hg")&&local.includes("growing_outer_one_scalar (p 0) (carry p 1)"));
 need("both_reflected_quotients_retained",local.includes("(folded_carry_transition p L 1 (by omega) ha.2.2.2.1).2")&&local.includes("(folded_carry_transition p L 2 (by omega) ha.2.2.2.1).2"));
 need("reflected_indices_explicitly_normalized",local.includes("L-1-1 = L-2")&&local.includes("L-1-2 = L-3")&&local.includes("rw [hindex1] at hback1")&&local.includes("rw [hindex2] at hback2"));
 need("second8_eliminated_by_actual_third_equation",local.includes("rcases hsecond with hsmall | hlarge")&&local.includes("obtain ⟨hp8,_hhzero⟩ := hsmall")&&local.includes("simp only [Nat.reduceSub,hp8] at he2"));
 need("low_carries_explicitly_constructed",local.includes("change (p 1+carry p 1)/10 = 1")&&local.includes("change (p 2+carry p 2)/10 = 1"));
 need("all_ten_local_outputs_returned",local.includes("exact ⟨hg,hp0,hp1,hp2,hl1,hl2,hl3,hh1,hh2,hh3⟩"));
 need("target_width4_reflection",proof.includes("columnSum_symmetric d W 1")&&proof.includes("rw [hi,h1,h2] at hs"));
 need("one_same_actual_predecessor",(proof.match(/actual_predecessor k W d hk hc hW5/g)||[]).length===1);
 need("all_three_target_columns_bound_to_same_join",[0,1,2].every(i=>proof.includes("((haCols "+i+" (by omega)).trans h"+i+")")));
 need("growing_width_preserves_exact_same_witness",proof.includes("L+1 = W")&&proof.includes("simpa only [nextWidth,if_neg hne] using haW")&&proof.includes("L = W-1")&&proof.includes("subst L"));
 need("predecessor_width4_reflection",proof.includes("columnSum_symmetric a L 1")&&proof.includes("rw [hi,ha1,ha2] at hs"));
 need("full_canonical_join_and_cuts_returned",proof.includes("⟨hW6,a,hac,haa,haW,haCols,hg,?_,?_,?_⟩")&&proof.includes("[hal0,hal1,hal2,hal3]")&&proof.includes("[hg,hah1,hah2,hah3]"));

 const outer=JSON.parse(F.outer_intake.content),outerModule=outer.modules.find(m=>m.module==="P196.Actual196NongrowthAdjacency.OuterOneThreeColumnImage");
 need("saved_outer_intake_authentic_pin",pins.outer_intake.bytes===81486&&pins.outer_intake.sha256==="01bef9a6a7d4e222549f84fda1df929af0fecb8a39a7042b38eabbb4d3b25e84");
 need("saved_outer_intake_accepted",outer.status==="ORIGINAL_BYTES_AND_SIX_NATIVE_RECEIPTS_VERIFIED"&&outer.checks_failed===0&&outer.blockers.length===0);
 need("outer_donor_exact_accepted_source",outerModule.source.bytes===pins.outer_donor.bytes&&outerModule.source.sha256===pins.outer_donor.sha256&&outerModule.source.git_blob===pins.outer_donor.git_blob);
 need("outer_donor_three_saved_stage_receipts",outerModule.stage_receipts.length===3&&outerModule.accepted_endpoint_count===4);
 const accepted=JSON.parse(F.eleven_acceptance.content),eleven=accepted.accepted.find(m=>m.module==="P196.Actual196NongrowthAdjacency.ElevenFourteenOneIncomingObstruction");
 need("saved_eleven_acceptance_authentic_pin",pins.eleven_acceptance.bytes===64399&&pins.eleven_acceptance.sha256==="dc04d8b3361b6031a389a6547f49b02189083a33ca959d30542409b23029df52");
 need("partial_cohort_status_preserved",accepted.status==="TRANSCRIPT_VALID_PARTIAL_NATIVE_RESULT"&&accepted.full_cohort_native_acceptance===false&&accepted.partial_acceptance_verified===true);
 need("eleven_donor_exact_accepted_source",eleven.status==="STANDALONE_ACCEPTED_MODULE"&&eleven.source_sha256===pins.eleven_donor.sha256&&eleven.source_bytes===pins.eleven_donor.bytes);
 need("eleven_donor_three_pass_stages",eq(eleven.stage_receipts.map(x=>[x.name,x.status]),[["02-compile","PASS"],["02-replay","PASS"],["02-audit","PASS"]]));
 need("eleven_author_receipt_binding",eq(reuse.accepted_eleven_one_native_status.stage_receipts,eleven.stage_receipts)&&eq(reuse.accepted_eleven_one_native_status.object,eleven.object));
 need("accepted_modules_not_direct_imports",!imports.includes("P196.Actual196NongrowthAdjacency.OuterOneThreeColumnImage")&&!imports.includes(eleven.module));
 need("no_invented_public_predecessor_supplier",reuse.public_api_boundary.includes("private")&&reuse.public_api_boundary.includes("not misidentified as public suppliers"));
 need("exact_author_source_inputs",author.source===source&&author.audit===audit&&eq(author.api,api));
 need("history_guards",eq(history.guards,["0<k","4≤W","Canonical (orbit 196 k) d W"]));
 need("history_exact_target",eq(history.target,[1,9,7]));
 need("history_same_predecessor",history.actual_predecessor.time==="k-1"&&history.actual_predecessor.width==="W-1"&&eq(history.actual_predecessor.prefix,[10,17,9]));
 need("history_exact_cuts",eq(history.actual_predecessor.low,[0,1,1,1])&&eq(history.actual_predecessor.high,[1,1,0,0])&&history.actual_predecessor.clock==="growing");
 need("history_full_join",history.actual_predecessor.full_nextColumns_join===true&&history.actual_predecessor.canonical_and_admissible===true);
 need("later_caller_time_guard_explicit",F.argument.content.includes("original time at least4")&&reuse.continuation_context.new_guard.includes("originalk≥4"));
 const ac=JSON.parse(F.author_checks.content),diagnostic=author.new_scalar_result;
 need("author_checks_record_only",ac.checks_passed===38&&ac.checks_failed===0&&ac.checks.length===38&&ac.checks.every(x=>x.pass===true)&&ac.new_scalar_diagnostic_reexecuted===false);
 need("saved_new_diagnostic_only",diagnostic.assignments===152&&diagnostic.antecedents===5&&diagnostic.failures===0&&eq(diagnostic.records.map(x=>x.name),["nine_second_cases","seven_third_after_seventeen"]));
 need("saved_scalar_solutions_preserved",eq(diagnostic.records.map(x=>x.solutions),[[[8,0,0],[8,0,1],[17,1,0],[17,1,1]],[[9,0,0]]]));
 need("current_pair_native_pending",api.native_acceptance===false&&checkpoint.native_acceptance===false&&checkpoint.current_fixed_six_changed===false);
 const receipt=JSON.parse(F.author_receipt.content);
 need("author_final_receipt_identity",receipt.paired_source_commit===I.config.pair&&receipt.documentation_commit===I.config.docs&&receipt.source_pair_unchanged===true);
 need("author19_prior_readbacks_plus_receipt",receipt.readbacks.length===19&&receipt.complete_text_readbacks_before_receipt===19);
 need("author_selected_source_docs_readbacks",["source","audit","api","reuse","assembly","history","author_inputs","author_checks","argument","checkpoint"].every(n=>receipt.readbacks.some(x=>x.path===F[n].path&&x.git_blob_sha1===pins[n].git_blob&&x.bytes===pins[n].bytes&&x.sha256===pins[n].sha256&&x.complete_text_equal===true)));
 return{checks,pins,module,endpoint,source:role(F.source,pins.source),audit:role(F.audit,pins.audit),imports,options,publicTypes:{[endpoint]:trim},expandedTypes:{[endpoint]:atrim},rawPublic:{[endpoint]:raw},rawExpanded:{[endpoint]:araw},args,prints,aprints,declarations:ds.map(d=>({name:d.name,private:d.private,kind:d.kind,type:pin(d.raw_type),complete_declaration:pin(d.text)})),reuseBindings,outerModule,eleven,history,diagnostic,acceptedIdentity:accepted.identity};
}

