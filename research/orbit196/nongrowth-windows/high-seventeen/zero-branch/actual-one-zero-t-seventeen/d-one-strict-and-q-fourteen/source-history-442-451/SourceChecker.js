function checkActualD1Q14Source433(I,U){
 const checks=[],check=(name,ok,details=null)=>checks.push({name,pass:!!ok,details});
 const rec=s=>U.rawIdentity(U.utf8Encode(s,33554432));
 const sameRecord=(a,b)=>a.bytes===b.bytes&&a.computed_git_blob===b.computed_git_blob&&a.sha256===b.sha256;
 const get=role=>{const k=I.roles[role];if(!k||!I.pool[k])throw Error("missing role "+role);return I.pool[k].body;};
 for(const [k,v] of Object.entries(I.pool)){const r=rec(v.body);check("whole_body:"+k,r.computed_git_blob===k&&sameRecord(r,v.record),{bytes:r.bytes});}
 const parse=Function(get("declaration_parser")+";return declaration;")();
 const raw=Function(get("raw_parser")+";return parseDH16Declaration;")();
 const L=Function(get("lexical")+";return q14ThreeLexical437;")()();
 const eq=(name,a,b)=>check(name,a===b,{left:rec(a),right:rec(b)});
 const normEq=(name,a,b)=>eq(name,L.norm(a),L.norm(b));
 const C=I.config,S=get("source"),A=get("audit"),D=get("actual_parent_source");
 const p=parse(S,C.endpoint),donor=parse(D,C.parent_endpoint);
 const ds=raw(get("d1_strict_source"),C.d1_endpoint),q14=raw(get("q14_source"),C.q14_endpoint);
 const marker="    v 11=9 → q 14=9 →\n    ";
 const partition=s=>{const at=s.indexOf(marker);if(at<0||s.indexOf(marker,at+1)>=0)throw Error("actual prefix marker");return {prefix:s.slice(0,at+marker.length),body:s.slice(at+marker.length)};};
 const pt=partition(p.result),dt=partition(donor.result),top=L.split(pt.body,"∧");
 check("original_named_frame_count",p.args.length===7&&donor.args.length===7);
 eq("original_named_header_literal",p.header,donor.header);
 eq("original13_and_row_let_prefix_literal",pt.prefix,dt.prefix);
 check("two_public_result_components",top.length===2);
 eq("whole_previous_actual_result_retained",L.strip(top[0]),L.strip(dt.body));
 normEq("two_raw63_headers_equal",ds.header,q14.header);
 check("two_original63_arities",ds.args.length===63&&q14.args.length===63);
 check("same_raw_argument_order",JSON.stringify(ds.args)===JSON.stringify(q14.args));
 const profileRaw=(s,path)=>{let x=s;for(const step of path)x=L.split(x,step.token)[step.index];return x;};
 const dprof=profileRaw(ds.result,[{token:"∧",index:0},{token:"∧",index:1},{token:"→",index:4}]);
 const qprof=profileRaw(q14.result,[{token:"∧",index:1},{token:"→",index:4}]);
 const q17prof=profileRaw(q14.result,[{token:"∧",index:0},{token:"∧",index:1},{token:"→",index:4}]);
 const trans=s=>s.replace(/\(L\s*\+\s*4\)/g,"(N+1)").replace(/\(L\s*\+\s*3\)/g,"N").replace(/\bf\b/g,"ff").replace(/\bL\b/g,"W").replace(/\(i\s*\+\s*(\d+)\)/g,(_,n)=>String(10+Number(n))).replace(/\bi\s*\+\s*(\d+)/g,(_,n)=>String(10+Number(n))).replace(/\bi\b/g,"10");
 const returned=L.split(top[1],"→");
 check("returned_conditions_count",returned.length===5);
 for(let i=0;i<4;i++)normEq("returned_condition_"+i,returned[i],["s 14=1","s 15=0","d 17=17","r 17=8"][i]);
 const bundle=L.split(returned[4],"∧");
 check("five_new_bundle_components",bundle.length===5);
 const guard="_root_.Direct196Nongrowth.DoubleLowGuard (s 19) (carry s 19+backCarry s (N+1) 20) (carry v 19+backCarry v (N+1) 20)";
 normEq("actual_guard19_type",L.strip(bundle[0]),guard);
 const qa=L.split(bundle[1],"→");check("q17_arrow_count",qa.length===2);normEq("q17_inlet",qa[0],"q 18=17");normEq("whole_q17_profile",qa[1],trans(q17prof));
 normEq("actual_q18_not17",bundle[2],"q 18≠17");
 const da=L.split(bundle[3],"→"),dr=L.split(da[1],"∧");
 check("d1_arrow_count",da.length===2);normEq("d1_inlet",da[0],"d 18=1");
 check("strict_plus_whole_d1",dr.length===2);normEq("strict19",dr[0],"19<W");normEq("whole_d1_profile",dr[1],trans(dprof));
 const q4=L.split(bundle[4],"→");check("q14_arrow_count",q4.length===2);normEq("q14_inlet",q4[0],"q 18=14");normEq("whole_q14_profile",q4[1],trans(qprof));
 eq("literal_actual_frame",p.proof.slice(0,p.proof.indexOf("  have hWholeActual :=")),donor.proof.slice(0,donor.proof.indexOf("  have hWholeActual :=")));
 const copies=C.copied_helpers;
 check("seven_helper_copies",copies.length===7);
 for(const n of copies)eq("literal_helper:"+n,raw(S,n).declaration,raw(D,n).declaration);
 const helper=raw(S,"scalar_actual_guard_nineteen");
 check("new_helper_one_nat",helper.args.join(",")==="W,hRoom"&&helper.header.includes("(W : Nat)")&&helper.header.includes("(hRoom : 18<W)"));
 normEq("new_helper_conclusion",helper.result,"19<W+4 ∧ W+4-1-19=W+4-20");
 normEq("new_helper_proof",helper.proof,"by omega");
 check("exact_private_helper_count",(S.match(/^private theorem /gm)||[]).length===8);

 const expected=I.operand_map.raw_operands;
 const dcall=L.call(p.proof,C.d1_module+"."+C.d1_endpoint,"\n  have hQFourteen :=");
 const qcall=L.call(p.proof,C.q14_module+"."+C.q14_endpoint,"\n  intro hDT");
 check("d1_call63",dcall.length===63);check("q14_call63",qcall.length===63);
 for(let i=0;i<63;i++){normEq("d1_operand_"+(i+1),dcall[i]||"",expected[i].term);normEq("q14_operand_"+(i+1),qcall[i]||"",expected[i].term);}
 const originalCall=L.call(donor.proof,C.donor_rx9_module+"."+C.donor_rx9_endpoint,"\n  have hEAF :=");
 check("original_call63",originalCall.length===63);
 for(let i=0;i<63;i++)normEq("same_donor_operand_"+(i+1),expected[i].term,originalCall[i]||"");
 const parentCall=L.call(p.proof,C.parent_module+"."+C.parent_endpoint,"\n  refine");
 check("actual_parent_call15",parentCall.length===15&&L.norm(parentCall.join(" "))==="t W f ht hf hRoom hPrefix hPal hF7 hF8 hF9 hF10 hF11 hVNine hQExceptional");
 check("q17_no_separate_supplier_call",!p.proof.includes(C.q17_module+"."+C.q17_endpoint));
 check("q17_projected_from_q14",p.proof.includes("have hQSeventeen := hQFourteen.1.2 hDT hRT hGuardT"));
 check("q17_negated_guard_component",L.split(trans(q17prof),"∧").length===6&&p.proof.includes("(hQSeventeen hQX).2.2.2.2.2 hGuardY"));
 const positions=["have hParentBranch := hWholeActual.2 hSHOne hSKZero","have hRoom18 : 18<W := (hParentBranch.1.1.2 hDT).1","have hGuardT := hGuards 17 hGuardRoom17","have hGuardY := hGuards 19 hGuardRoom19","have hQNotSeventeen : q 18≠17"];
 let last=-1;for(const s of positions){const at=p.proof.indexOf(s);check("proof_order:"+s,at>last);last=at;}
 check("guard19_helper_call",p.proof.includes("scalar_actual_guard_nineteen W hRoom18"));
 check("guard19_mirror_before_change",p.proof.includes("rw [hMirror19] at hGuardY\n  change"));
 check("d1_strict_and_baseline_projections",p.proof.includes("hDOne.2 hDT hRT hGuardT hDX")&&p.proof.includes("hDOne.1.2 hDT hRT hGuardT hDX"));
 check("q14_projection",p.proof.includes("exact hQFourteen.2 hDT hRT hGuardT hQX"));
 check("public_solver_zero",!/\b(?:omega|unfold|native_decide)\b/.test(p.proof));
 const imports=Array.from(S.matchAll(/^import (.+)$/gm),m=>m[1]);check("exact_three_imports",JSON.stringify(imports)===JSON.stringify([C.parent_module,C.d1_module,C.q14_module]));
 check("single_selected_public",(S.match(/^theorem /gm)||[]).length===1);
 check("source_has_no_axiom_query",!/^#print/gm.test(S));
 check("frozen_pending_annotation",S.includes("Q14 independent review is pending\nat creation."));
 const guardSource=get("actual_guard_source");
 check("exact_actual_exporter_present",guardSource.includes("theorem actual_seven_step_guards_public"));
 check("actual_exporter_full_width",guardSource.includes("∀ i, i<W+4")&&guardSource.includes("carry v (W+4-1-i)")&&guardSource.includes("carry (nextColumns v (W+4)) (W+4-1-i)"));
 check("same_exporter_call_retained",p.proof.includes("t W f s ht hf hSameActual hSNG hVNG hNextVNG hPal"));
 const starts=Array.from(A.matchAll(/^example\b/gm),m=>m.index);
 check("seven_audit_examples",starts.length===7);
 const auditResults=[p.result,p.result,pt.prefix+L.strip(top[1]),pt.prefix+returned.slice(0,4).join(" → ")+" → "+returned[4],pt.prefix+returned.slice(0,4).join(" → ")+" → d 18=1 → 19<W ∧ ("+trans(dprof)+")",pt.prefix+returned.slice(0,4).join(" → ")+" → q 18=14 → "+trans(qprof),pt.prefix+returned.slice(0,4).join(" → ")+" → q 18=17 → "+trans(q17prof)];
 const tailProjections=[null,null,"exact hActual.2 hSHOne hSKZero","exact hActual.2 hSHOne hSKZero hDT hRT","exact (hActual.2 hSHOne hSKZero hDT hRT).2.2.2.1 hDX","exact (hActual.2 hSHOne hSKZero hDT hRT).2.2.2.2 hQX","exact (hActual.2 hSHOne hSKZero hDT hRT).2.1 hQX"];
 for(let i=0;i<starts.length;i++){
  let seg=A.slice(starts[i],i+1<starts.length?starts[i+1]:A.length);
  for(const m of ["\n/--","\n#print"]){const at=seg.indexOf(m);if(at>=0)seg=seg.slice(0,at);}
  const ap=parse(seg.replace(/^example\b/,"theorem audit_"+i),"audit_"+i);
  eq("audit_header_"+i,ap.header,p.header);normEq("audit_full_type_"+i,ap.result,auditResults[i]);
  const fq=C.module+"."+C.endpoint;const pos=ap.proof.indexOf(fq);
  check("audit_unique_call_"+i,pos>=0&&ap.proof.indexOf(fq,pos+fq.length)<0);
  let tail=ap.proof.slice(pos+fq.length);const end=tail.indexOf("\n  exact");if(end>=0)tail=tail.slice(0,end);
  const operands=L.atoms(tail.trim());check("audit_direct_call_arity_"+i,operands.length===(i===0?13:15));
  if(tailProjections[i])check("audit_projection_"+i,ap.proof.includes(tailProjections[i]));
 }
 check("single_qualified_axiom_query",(A.match(/^#print axioms /gm)||[]).length===1&&A.includes("#print axioms "+C.module+"."+C.endpoint));

 for(const role of ["creation","donor_inverse"]){
  const inv=JSON.parse(get(role));check(role+"_two_pairs",inv.pairs.length===2);
  for(const pair of inv.pairs){
   let b=inv.pooled_bodies[pair.before.computed_git_blob].body;
   for(const st of pair.stages){check(role+"_"+pair.name+"_removed",b.slice(st.offset,st.offset+st.removed.length)===st.removed);b=b.slice(0,st.offset)+st.inserted+b.slice(st.offset+st.removed.length);}
   eq(role+"_"+pair.name+"_forward",b,inv.pooled_bodies[pair.after.computed_git_blob].body);
   for(const st of pair.stages.slice().reverse()){check(role+"_"+pair.name+"_inserted",b.slice(st.offset,st.offset+st.inserted.length)===st.inserted);b=b.slice(0,st.offset)+st.removed+b.slice(st.offset+st.inserted.length);}
   eq(role+"_"+pair.name+"_inverse",b,inv.pooled_bodies[pair.before.computed_git_blob].body);
  }
 }
 const late=JSON.parse(get("q14_peer_review"));
 check("late_q14_selected_source",late.selected.source.computed_git_blob===I.roles.q14_source);
 check("late_q14_selected_audit",late.selected.audit.computed_git_blob===I.roles.q14_audit);
 check("late_q14_source_only_status",late.status==="PASS_INDEPENDENT_SOURCE_REVIEW_NO_SELECTED_CORRECTION_NATIVE_PENDING");
 check("manual_topics15",I.manual_topics.length===15);
 check("native_and_replay_zero",Object.values(I.operations).every(x=>x===0));
 const failed=checks.filter(x=>!x.pass);
 return {schema:"p196-actual13-d1-strict-q14-source-checks-v1",status:failed.length?"SOURCE_COMPARISON_FAILED":"PASS_NEW_SOURCE_COMPARISON_ONLY",selected:I.selected,checks,failed,operations:I.operations,manual_topics_count:I.manual_topics.length,check_count:checks.length};
}
