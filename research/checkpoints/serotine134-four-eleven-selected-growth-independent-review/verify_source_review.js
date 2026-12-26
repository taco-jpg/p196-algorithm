// Immutable source/API review only. Supply the pinned hashText helper; no native or original-byte operation.
function verifySelectedCaller(I,H){
 const checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),add=(id,ok,evidence)=>checks.push({id,status:ok?"PASS":"FAIL",evidence}),R=I.records;
 for(const[k,r]of Object.entries(R)){const p=H(r.content);add("hash_"+k,["bytes","sha256","git_blob"].every(x=>p[x]===r.pin[x]),{commit:r.commit,path:r.path,pin:p});}
 const S=R.source.content,A=R.audit.content,OS=R.original_source.content,OA=R.original_audit.content,API=JSON.parse(R.api.content),T=JSON.parse(R.delta.content),C=JSON.parse(R.correction.content);
 const module="P196.Actual196NongrowthAdjacency.FourElevenThirteenSelectedGrowth",short="actual196_four_eleven_thirteen_selected_growth_profile",fqn=module+"."+short;
 const imports=t=>[...t.matchAll(/^import (.+)$/gm)].map(m=>m[1]),cmds=t=>[...t.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),opts=t=>[...t.matchAll(/^set_option .+$/gm)].map(m=>m[0]);
 function type(t,name){const m=[...t.matchAll(/^theorem (\S+)/gm)].find(m=>m[1]===name);if(!m)throw Error("missing "+name);return t.slice(m.index+m[0].length,t.indexOf(":=",m.index));}
 const audits=t=>[...t.matchAll(/^example\b/gm)].map(m=>t.slice(m.index+7,t.indexOf(":=",m.index)));
 const raw=type(S,short),araw=audits(A)[0],full=raw.trim();
 add("current_pair",I.identity.pair==="c0e488662a0142ff8495004eacdfc2c9aa309335"&&["source","audit"].every(k=>R[k].commit===I.identity.pair),I.identity.pair);
 add("current_source_expected",R.source.pin.bytes===4839&&R.source.pin.git_blob==="1e0c552e7a7a74f616d3e515f944e1c49fce625b"&&R.source.pin.sha256==="6d942205aee44a7b7aa52ea8327f7b18d1ab88387fc99cf305c6de9926fcd554",R.source.pin);
 add("current_audit_expected",R.audit.pin.bytes===2299&&R.audit.pin.git_blob==="cfd3e650a9bf96757ecda4b6dfbd8ab8c835e5a6",R.audit.pin);
 add("unique_compatibility_patch",OS.split(C.before).length===2&&S.split(C.after).length===2,C);
 add("compatibility_forward",OS.replace(C.before,C.after)===S,{delta_bytes:H(S).bytes-H(OS).bytes});
 add("compatibility_inverse",S.replace(C.after,C.before)===OS,H(OS));
 add("compatibility_exact_36_bytes",H(S).bytes-H(OS).bytes===36,36);
 add("compatibility_type_audit_unchanged",type(OS,short)===raw&&A===OA,"public type and complete audit exact");
 add("explicit_Core_API",S.includes("apply Decidable.byContradiction\n        intro hbad")&&!/\bby_contra\b/.test(S),"Core Decidable.byContradiction");
 add("historical_finding_not_native",C.prior_pair===R.original_source.commit&&C.native_failure_observed===false&&C.native_acceptance===false,C.prior_pair);
 add("one_public_no_private", [...S.matchAll(/^theorem\b/gm)].length===1&&!/^private (def|theorem)\b/m.test(S)&&audits(A).length===1,[fqn]);
 add("complete_trim_type_equal",full===araw.trim()&&H(full).bytes===1742,H(full));
 add("raw_layout_truthful",raw!==araw&&raw.trimStart()===araw.trimStart(),{source:H(raw),audit:H(araw)});
 add("author_API_scope",API.module===module&&eq(API.endpoints,[fqn])&&API.full_public_types[fqn]===full&&API.full_expanded_types[fqn]===full,API.endpoints);
 for(const k of ["source","audit"])add("author_pin_"+k,["bytes","sha256","git_blob"].every(x=>API[k][x]===R[k].pin[x]),API[k]);
 const priorShort="actual196_four_eleven_thirteen_positive_time_growth_profile",priorType=type(R.prior_source.content,priorShort).trim();
 add("actual_prior_type",T.prior_pair===R.prior_source.commit&&T.prior_type===priorType&&audits(R.prior_audit.content)[0].trim()===priorType,H(priorType));
 add("two_exact_type_changes",eq(T.changes,[{before:"(hW : 5 ≤ W)",after:"(hW : 6 ≤ W)"},{before:"h ≤ 1 ∧ g ≤ e+f ∧",after:"h ≤ 1 ∧ g ≤ e+f ∧ 1 ≤ z+e+f ∧"}]),T.changes);
 let f=T.prior_type;for(let i=0;i<T.changes.length;i++){const d=T.changes[i];add("unique_type_patch_"+i,f.split(d.before).length===2,d);f=f.replace(d.before,d.after);}
 add("full_type_forward",f===T.new_type&&f===full,H(f));let b=full;for(const d of [...T.changes].reverse())b=b.replace(d.after,d.before);add("full_type_inverse",b===priorType,H(b));
 const expectedImports=["P196.Actual196NongrowthAdjacency.FourElevenThirteenAffineIncomingProfile","P196.Actual196NongrowthAdjacency.ThirteenEighteenIncomingObstruction","P196.Actual196NongrowthAdjacency.ThirteenSevenOneZeroObstruction"];
 add("direct_imports_exact",eq(imports(S),expectedImports),imports(S));
 add("no_intermediate_import",!imports(S).some(x=>x.endsWith("FourElevenThirteenGrowthReduction")),imports(S));
 add("audit_module_import",eq(imports(A),[module]),imports(A));
 const specs=[
 ["affine_provider",expectedImports[0],"actual196_four_eleven_thirteen_affine_incoming_profile","fd0423f079c68345f2f5a3d033c7629923e41b77"],
 ["thirteen_eighteen",expectedImports[1],"actual196_thirteen_eighteen_prefix_impossible","adadd6ea2b8129b10f66bf98624153839cfc2726"],
 ["thirteen_seven",expectedImports[2],"actual196_thirteen_seven_one_zero_prefix_impossible","3e29472ec70c8d138bf1f1dfdef428dcf85761df"],
 ["prior","P196.Actual196NongrowthAdjacency.FourElevenThirteenGrowthReduction",priorShort,"6c82b5383e9e043326ab2b717db921bca84fbe61"]
 ],providers=[];
 for(const[key,mod,ep,rev]of specs){
  const sr=R[key+"_source"],au=R[key+"_audit"],rr=R[key+"_review"],p=JSON.parse(rr.content),fn=mod+"."+ep,st=type(sr.content,ep).trim(),ix=p.endpoints.indexOf(fn),at=audits(au.content)[ix]?.trim();
  add("genuine_review_"+key,rr.commit===rev&&p.schema==="p196-independent-source-api-review-v1"&&p.status==="SOURCE_API_PASS_NATIVE_PENDING"&&p.reviewed_commit===sr.commit&&p.checks_failed===0&&eq(p.blockers,[]),{commit:rev,reviewed_commit:p.reviewed_commit});
  for(const[role,r]of[["source",sr],["audit",au]])add("peer_binding_"+key+"_"+role,p[role].commit===r.commit&&p[role].path===r.path&&p[role].bytes===r.pin.bytes&&p[role].sha256===r.pin.sha256&&(p[role].git_blob??p[role].git_blob_sha1)===r.pin.git_blob,p[role]);
  add("exact_provider_type_"+key,ix>=0&&st===at&&p.full_public_types[fn]===st&&p.full_expanded_types[fn]===at,{endpoint:fn,pin:H(st)});
  if(key!=="prior")add("actual_called_endpoint_"+key,S.includes(fn),fn);
  providers.push({role:key,module:mod,endpoint:fn,full_type:st,source:{commit:sr.commit,path:sr.path,...sr.pin},audit:{commit:au.commit,path:au.path,...au.pin},review:{commit:rr.commit,path:rr.path,...rr.pin}});
 }
 const args=[];let pos=0;while(pos<raw.length){while(/\s/.test(raw[pos]||"")&&pos<raw.length)pos++;if(raw[pos]===":")break;if(raw[pos]!=="(")throw Error("caller parser");let dep=1,end=pos+1;while(dep&&end<raw.length){if(raw[end]==="(")dep++;if(raw[end]===")")dep--;end++;}const g=raw.slice(pos+1,end-1);args.push(...g.slice(0,g.indexOf(":")).trim().split(/\s+/));pos=end;}
 add("sixteen_callers",eq(args,["k","W","b","c","e","d","hk","hcanon","hW","hb","hc","he","h0","h1","h2","h3"])&&eq(API.caller_arguments[fqn],args),args);
 add("full_audit_application",A.slice(A.indexOf(":=")+2,A.indexOf("#print")).trim()===[fqn,...args].join(" "),args);
 add("exact_FQN_prints",eq(cmds(S),[fqn])&&eq(cmds(A),[fqn]),{source:cmds(S),audit:cmds(A)});
 add("print_inside_namespace",S.indexOf("namespace "+module)<S.indexOf("#print")&&S.indexOf("#print")<S.indexOf("\nend "+module),module);
 add("same_witness_and_full_join",S.includes("refine ⟨a,L,hprev,ha,hL,hwidth,hcols,?_⟩")&&S.includes("(k-1) L a (by omega) hprev (by omega) hp0 hp1 hp2 hp3"),"one a,L,hprev retained");
 add("positive_time_guard",full.includes("(hk : 2 ≤ k)")&&providers[2].full_type.includes("(hk : 0 < k)"),"k>=2 gives k-1>0");
 add("growing_width_guard",full.includes("(hW : 6 ≤ W)")&&full.includes("L+1 = W")&&providers[2].full_type.includes("(hW : 5 ≤ W)"),"L+1=W>=6 gives L>=5");
 add("old_obstruction_width_guard",full.includes("4 ≤ L")&&providers[1].full_type.includes("(hW : 3 ≤ W)"),"L>=4 implies L>=3");
 add("whole_NG_direct_return",S.includes("· exact Or.inl hng"),"nongrowing conjunction unchanged");
 add("zero_bits_then_zero_g",["have hz0 : z = 0 := by omega","have he0 : e = 0 := by omega","have hf0 : f = 0 := by omega","have hg0 : g = 0 := by omega"].every(x=>S.includes(x)),"negated Nat bound plus g<=e+f");
 add("exact_prefix_reduction",S.includes("[13,7,1,0] := by")&&S.includes("simpa only [hz0,he0,hf0,hg0,Nat.mul_zero,Nat.add_zero,Nat.zero_add] using hprefix"),"existing SAME prefix");
 add("all_surviving_growth_facts",S.includes("Or.inr ⟨hcarry,hgrow,hc1,hb0,z,f,g,h,hz,hf,hgb,hh,hgef,hselect,himp,hprefix,hlow,hhigh⟩"),"all cuts, joins and bounded witnesses returned");
 const oldB1=R.prior_source.content.slice(R.prior_source.content.indexOf("    · rcases hb1"),R.prior_source.content.indexOf("\n#print")).trimEnd(),newB1=S.slice(S.indexOf("    · rcases hb1"),S.indexOf("\n#print")).trimEnd();
 add("b1_exclusion_body_exact",oldB1===newB1,H(newB1));
 add("no_false_f_le_z",!full.includes("f ≤ z")&&!full.includes("f<=z"),"no removed false correlation reintroduced");
 add("no_holes_or_new_axioms",!/\b(sorry|admit|axiom|unsafe|native_decide|run_tac|by_contra)\b/.test(S)&&!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(A),"ordinary checked proof construction only");
 add("unchanged_source_audit_options",eq(opts(S),opts(OS))&&eq(opts(A),opts(OA)),{source:opts(S),audit:opts(A)});
 add("native_pending",API.native_acceptance===false&&C.native_acceptance===false,"no execution inferred");
 return{checks,checks_passed:checks.filter(x=>x.status==="PASS").length,checks_failed:checks.filter(x=>x.status==="FAIL").length,module,endpoints:[fqn],imports:imports(S),providers,
 full_public_types:{[fqn]:full},full_expanded_types:{[fqn]:araw.trim()},raw_public_types:{[fqn]:raw},raw_expanded_types:{[fqn]:araw},raw_equal:raw===araw,
 argument_order:{[fqn]:args},audit_applications:{[fqn]:args},explicit_argument_counts:{[fqn]:args.length},public_argument_counts:[args.length],
 source_axiom_commands:cmds(S),audit_axiom_commands:cmds(A),type_pins:{[fqn]:{trimmed:H(full),raw_public:H(raw),raw_audit:H(araw)}}};
}

function verifySourceReport(report,result,I){
 const checks=[],add=(id,ok)=>checks.push({id,status:ok?"PASS":"FAIL"});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 add("schema",report.schema==="p196-independent-source-api-review-v1");
 add("status",report.status==="SOURCE_API_PASS_NATIVE_PENDING");
 add("reviewed_pair",report.reviewed_commit===I.identity.pair);
 add("module",report.module===result.module);
 add("endpoints",eq(report.endpoints,result.endpoints));
 for(const role of ["source","audit"])add(role+"_pin_alias_origin",report[role].commit===I.identity.pair&&report[role].path===I.records[role].path&&["bytes","sha256","git_blob"].every(k=>report[role][k]===I.records[role].pin[k])&&report[role].git_blob_sha1===report[role].git_blob);
 add("imports",eq(report.imports,result.imports));
 add("full_public_types",eq(report.full_public_types,result.full_public_types));
 add("full_expanded_types",eq(report.full_expanded_types,result.full_expanded_types));
 add("raw_public_types",eq(report.raw_public_types,result.raw_public_types));
 add("raw_expanded_types",eq(report.raw_expanded_types,result.raw_expanded_types));
 add("expanded_flag",report.full_expanded_audit_matches_public_type_byte_for_byte===true);
 add("full_audit",report.full_audit===true);
 add("native_pending",report.native_acceptance===false);
 add("blockers",eq(report.blockers,[])&&report.checks_failed===0);
 add("source_commands",eq(report.source_axiom_commands,result.source_axiom_commands)&&report.source_axiom_commands_inside_namespace===true);
 add("audit_commands",eq(report.audit_axiom_commands,result.audit_axiom_commands));
 return{checks,checks_passed:checks.filter(x=>x.status==="PASS").length,checks_failed:checks.filter(x=>x.status==="FAIL").length};
}
