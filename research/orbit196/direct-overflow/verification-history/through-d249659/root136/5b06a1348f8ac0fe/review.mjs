export function reviewNineNineTen(B,pin,enumerateLocal){
 const checks=[],need=(id,ok,detail)=>checks.push({id,ok:!!ok,...(detail===undefined?{}:{detail})});
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const eqPin=(body,p)=>{const q=pin(body);return q.bytes===p.bytes&&q.sha256===p.sha256&&q.blob===(p.blob||p.git_blob);};
 const clean=s=>s.replace(/\/\-[\s\S]*?\-\//g,"").replace(/--[^\n]*/g,"").replace(/\s+/g,"");
 const imports=s=>[...s.matchAll(/^import\s+(\S+)/gm)].map(x=>x[1]);
 const M=JSON.parse(B.packet_map),F=B.files,S=F["BNineNineTenGrowingExclusion.lean"],A=F["BNineNineTenGrowingExclusion.full4.audit.lean"],O=F["original/full4.audit.lean"],P=JSON.parse(F["closure-plan.json"]),OP=JSON.parse(F["original/closure-plan.json"]),I=JSON.parse(F["complete-inputs.json"]),OI=JSON.parse(F["original/complete-inputs.json"]),Q=JSON.parse(I.literal_original_plan_text),D=JSON.parse(F["audit-correction.json"]),T=P.targets[0],ns="Direct196Overflow.BNineNineTenGrowingExclusion.";
 need("packet_exact_identity",pin(B.packet_map).blob==="7814e2ee69f2afc786372ebb2c7d1a4df1cc9933");
 need("all13_payloads",M.files.length===13&&Object.keys(F).length===13);
 for(const f of M.files)need("packet."+f.relative_path,eqPin(F[f.relative_path],f));
 need("source_selected",pin(S).blob==="e94b3f47289d191dc2553c0f517b9005dd48edae");
 need("audit_selected",pin(A).blob==="f879ac192d806756e2b63838b40838b925210133");
 need("source_complete_binding",I.source.body===S&&I.source.sha===pin(S).blob&&OI.source.body===S&&OI.source.sha===pin(S).blob);
 need("audit_complete_binding",I.audit.body===A&&I.audit.sha===pin(A).blob&&OI.audit.body===O&&OI.audit.sha===pin(O).blob);
 need("plan_complete_binding",I.plan_text===F["closure-plan.json"]&&OI.plan_text===F["original/closure-plan.json"]);
 need("original_baseline_plan_pin",pin(I.literal_original_plan_text).blob===P.literal_parent_plan&&P.literal_parent_plan==="037ca823193a0df4955fdc07ab7e3139ed0d4760");
 need("argument_complete_binding",I.argument.body===F["ARGUMENT.md"]&&I.argument.sha===pin(F["ARGUMENT.md"]).blob);
 need("original_profiles_literal",same(I.original_local_profiles,OI.original_local_profiles));
 need("original_inputs_locator",I.original_inputs===pin(F["original/complete-inputs.json"]).blob);
 need("correction_metadata_binding",same(I.audit_correction,D));
 need("audit_exact_forward",O.replace(D.old_block,D.new_block)===A);
 need("audit_exact_inverse",A.replace(D.new_block,D.old_block)===O);
 need("audit_one_block",O.split(D.old_block).length===2&&A.split(D.new_block).length===2);
 const projected=JSON.parse(JSON.stringify(P));delete projected.audit_revision;projected.targets[0].audit=OP.targets[0].audit;
 need("plan_only_audit_and_revision_delta",same(projected,OP));
 const names=["actual_four_ten_one_eighteen_impossible","actual_nine_zero_four_sixteen_impossible","actual_eighteen_zero_nine_thirteen_impossible","actual_nine_nine_ten_three_twelve_nongrowing_history"],heads=["[4,10,1,18]","[9,0,4,16]","[18,0,9,13]","[9,9,10,3+9*b]"],contracts=[];
 const checkBlocks=a=>a.split("#check ").slice(1).map(x=>x.split(/\n(?:#check|example|#print)/)[0].trim());
 const auditChecks=checkBlocks(A),oldChecks=checkBlocks(O);
 for(let k=0;k<names.length;k++){
  const name=names[k],binders=(k===3?"(t n b : Nat) (d : Nat → Nat) (bbit : b<2)":"(t n : Nat) (d : Nat → Nat)")+" (can : Canonical (orbit 196 t) d n) (head : wordPrefix (columnSum d n) 4="+heads[k]+")",result=k===3?"NineNineTenEarlierAt t n b d":"False",start=S.indexOf("\ntheorem "+name)+1,end=S.indexOf(":= by",start),header=S.slice(start,end),type="∀ "+binders+", "+result;
  need("source_full_type."+name,clean(header)===clean("theorem "+name+" "+binders+" : "+result));
  need("audit_full_type."+name,auditChecks.some(x=>clean(x)===clean("(@"+ns+name+" : "+type+")")));
  const oldMatches=oldChecks.some(x=>clean(x)===clean("(@"+ns+name+" : "+type+")"));
  need("original_annotation_qualification."+name,k===3?!oldMatches:oldMatches);
  contracts.push({name:ns+name,type});
 }
 const defName="NineNineTenEarlierAt",dstart=S.indexOf("\ndef "+defName)+1,body=S.slice(S.indexOf(":=",dstart)+2,S.indexOf("\ntheorem "+names[3])).trim();
 const example=A.slice(A.indexOf("\nexample ")+1).split(/^#print/m)[0],expanded=example.match(/=\s*\(([\s\S]*)\)\s*:=\s*rfl\s*$/)?.[1];
 need("complete_predicate_body",expanded!==undefined&&clean(body)===clean(expanded)&&clean(body)===clean(I.predicate_body));
 need("predicate_signature",auditChecks.some(x=>clean(x)===clean("(@"+ns+defName+" : Nat → Nat → Nat → (Nat → Nat) → Prop)")));
 need("full_declaration_counts",[...S.matchAll(/^theorem /gm)].length===4&&[...S.matchAll(/^private theorem /gm)].length===7&&[...S.matchAll(/^def /gm)].length===1&&auditChecks.length===5);
 const endpoints=names.map(x=>ns+x).concat(ns+defName);
 for(const [label,text] of [["source",S],["audit",A]])need("all_axiom_endpoints."+label,same([...text.matchAll(/^#print axioms (\S+)/gm)].map(x=>x[1]),endpoints));
 need("target_all_contracts",same(T.theorem_endpoints,endpoints.slice(0,4))&&same(T.definition_endpoints,endpoints.slice(4))&&T.full_theorem_count===4&&T.definition_count===1);
 need("source_no_holes",!/(?:\bsorry\b|\badmit\b|\baxiom\b|\bnative_decide\b|\bunsafe\b)/.test(S.replace(/\/\-[\s\S]*?\-\//g,"").replace(/--[^\n]*/g,"")));
 need("exact_target_imports",same(imports(S),T.imports)&&same(T.imports,["Lean","P196.Direct196Overflow.BTenEighteenZeroNineReturn"]));
 need("target_source_audit_pins",eqPin(S,T.source)&&eqPin(A,T.audit));
 need("private_macro_ten",S.includes("let supplier := `P196.Direct196Overflow.BTenEighteenZeroNineReturn")&&S.includes("let space := `Direct196Overflow.BTenEighteenZeroNineReturn"));
 need("private_macro_eighteen",S.includes("let supplier := `P196.Actual196FourteenSourceEighteenBranch")&&S.includes("let space := `Actual196FourteenSourceEighteenBranch"));
 const providers=Object.keys(P.providers),nodes=Object.keys(P.graph),order=P.topological_order,pos=Object.fromEntries(order.map((x,i)=>[x,i]));
 need("counts124125",providers.length===124&&Object.keys(P.pending_providers).length===0&&P.accepted_provider_count===124&&P.pending_provider_count===0&&P.targets.length===1&&nodes.length===125&&P.node_count===125&&P.project_import_edges===193);
 for(const n of providers)need("literal_provider."+n,same(P.providers[n],Q.providers[n]));
 need("topological_node_set",order.length===125&&new Set(order).size===125&&same(order.slice().sort(),nodes.slice().sort()));
 const rows={...P.providers,[T.module]:T};let edges=0;
 for(const n of nodes){need("graph_imports."+n,same(P.graph[n],rows[n].imports));for(const d of P.graph[n]){if(d.startsWith("P196.")){edges++;need("topological_edge."+n+"<-"+d,pos[d]!==undefined&&pos[d]<pos[n]);}else need("standard_root."+n+"<-"+d,["Lean","Std"].includes(d));}}
 need("edge_count193",edges===193);
 const seen=new Set();function visit(n){if(seen.has(n))return;seen.add(n);for(const d of P.graph[n]||[])if(d.startsWith("P196."))visit(d);}visit(T.module);need("minimal_closure125",seen.size===125);
 const accepted={...I.accepted_sources,...B.extra_api_sources};
 for(const [module,source] of Object.entries(accepted)){need("accepted_source_pin."+module,eqPin(source,P.providers[module].source));need("accepted_source_imports."+module,same(imports(source),P.providers[module].imports));}
 for(const a of B.api_headers)need("called_API."+a.module+"."+a.name,accepted[a.module].includes(a.type||a.declaration));
 const anchors=[
 ["g4101_balance","growing_source_balance 4 6 1 a z r"],
 ["g4101_tail_actual_reverse","obtain ⟨r,hr,back⟩ := tail.outer_carry"],
 ["g4101_second_low","rw [low] at tail"],
 ["g4101_third_lower_bound","growing_output_bounds 6 z 1 c w hz hw hy2 hv2"],
 ["ng4101_final_upper1","exact nongrowing_eighteen_upper_one_impossible (q 3) (carry q (R-4))"],
 ["ng4101_final_low0","rw [y3,low3,show R-1-3=R-4 by omega] at emission"],
 ["g904_second_lower_bound","growing_output_bounds 9 1 0 a z"],
 ["ng904_neutral0","accepted9910Ten[ng_zero_zero_nine_bit]"],
 ["ng904_zero_cell","accepted9910Ten[ng_zero_one_zero]"],
 ["actual904_same_predecessor","actual_four_ten_one_eighteen_impossible (t-1) R r canR source"],
 ["ng1809_original18","accepted9910Eighteen[nongrowing_eighteen_source]"],
 ["ng1809_zero_cell","accepted9910Ten[ng_zero_zero_zero]"],
 ["actual1809_same_predecessor","actual_nine_zero_four_sixteen_impossible (t-1) R r canR source"],
 ["actual1809_mode","forward_head_gt_ten_nongrowing q R ad"],
 ["g9910_allthree_emissions","simp only [Nat.reduceAdd,Nat.reduceSub,first,low1] at e1 e2 e3"],
 ["g9910_three_reverse_steps","simp only [Nat.sub_sub,Nat.reduceAdd,low1] at step1 back1 step2 back2 step3 back3"],
 ["g9910_final_far_not_fixed","have h4 := carry_bounded q R ad.2.2.1 (R-4)"],
 ["g9910_finish","have finish : b=0 ∧ q 3=13 := by omega"],
 ["ng9910_both_neutral_arms","rcases sourceCases with hh | hh <;> omega"],
 ["ng9910_source1","have source1 : q 1=9+5*e"],
 ["ng9910_source2","have source2 : q 2=15-e"],
 ["ng9910_source3","have source3 : q 3=1+4*b+10*e"],
 ["ng9910_lows","[carry q 1,carry q 2,carry q 3,carry q 4]=[0,e,1,e]"],
 ["ng9910_fars","[carry q (R-1),carry q (R-2),carry q (R-3),carry q (R-4)]=[1,1,e,b]"],
 ["final_clock","Actual196FourteenSourceNineReturnSlice.actual_width_five_three"],
 ["final_same_actual_previous","ZeroGapASecondActual.previous_columns t n d"],
 ["final_growing_contradiction","actual_eighteen_zero_nine_thirteen_impossible (t-1) R r canR source"],
 ["final_width_substitution","have width : R=n := by simpa [nextWidth,zero] using next"],
 ["final_complete_constructor","exact ⟨bbit,can,head,room,clock,r,e,canR,ad,next,maps,zero,raw,ebit,source,lows,fars⟩"]
 ];
 for(const [id,s] of anchors)need("proof_alignment."+id,S.includes(s));
 for(const triple of [[4,10,1],[9,0,4],[18,0,9],[9,9,10]])need("derived_ownwidth5."+triple.join("_"),triple[0]!==triple[2]&&triple[1]!==triple[2]&&S.includes("actual_room_five_of_three] t n "+triple.join(" ")+" d can"));
 const targets=[[9,9,10,3],[9,9,10,12],[18,0,9,13],[9,0,4,16],[4,10,1,18]],local=targets.map(target=>({target,rows:enumerateLocal(target)}));
 for(let b=0;b<2;b++){
  const r=local[b].rows,expected=[];
  for(let e=0;e<2;e++)expected.push({mode:"NG",source:[4,9+5*e,15-e,1+4*b+10*e],low:[0,0,e,1,e],upper:[0,1,1,e,b]});
  need("complete_remaining_NG_profiles.b"+b,same(r.filter(x=>x.mode==="NG"),expected));
  const old=I.original_local_profiles.results.find(x=>same(x.target,targets[b]));
  need("retained_W_profiles.b"+b,!!old&&same(r,old.rows));
 }
 const gr=local[0].rows.filter(x=>x.mode==="G");
 need("G99103_two_far4_arms",gr.length===2&&gr.every(x=>same(x.source,[18,0,9,13])&&same(x.low,[0,1,0,0,1]))&&same(gr.map(x=>x.upper),[[1,0,1,1,0],[1,0,1,1,1]]));
 need("G991012_empty",local[1].rows.every(x=>x.mode!=="G"));
 need("NG180913_unique",same(local[2].rows,[{mode:"NG",source:[9,0,4,16],low:[0,0,0,0,1],upper:[0,0,0,1,1]}]));
 need("NG90416_unique",same(local[3].rows,[{mode:"NG",source:[4,10,1,18],low:[0,0,1,0,1],upper:[0,1,0,1,0]}]));
 need("410118_no_local_predecessor",local[4].rows.length===0);
 need("no_new_proof_execution",P.native_actions===0&&P.accepted_provider_rebuilds===0&&P.accepted_provider_replays===0&&P.object_acquisitions===0);
 return {schema:"p196.w9910.ng-only.independent-checks.v1",passed:checks.filter(x=>x.ok).length,failed:checks.filter(x=>!x.ok).length,checks,local_profiles:local,full_theorem_contracts:contracts,predicate:{name:ns+defName,body},axiom_endpoints:endpoints,macro_private_declarations:["ng_cell","ng_old_inverse","ng_zero_zero_nine_bit","ng_zero_one_nine","ng_zero_zero_zero","ng_zero_one_zero","actual_room_five_of_three","growing_emission","nongrowing_eighteen_source"],native_actions:0,accepted_provider_rebuilds:0,accepted_provider_replays:0,raw_object_reads:0};
}
