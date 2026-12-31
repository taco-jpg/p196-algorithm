function reviewEightRefinedJoins(input) {
 const {api,observation,batch,selection}=input;
 const checks=[];const chk=(topic,pass)=>checks.push({topic,pass:!!pass});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const decls=new Map([...api.retained_defining_contracts,...api.own_declarations].map(c=>[c.qualified_name,c]));
 const selected=api.current_boundary.nodes.filter(x=>x.status==="SELECTED_NATIVE64_OUTCOME_UNASSESSED");
 const original=new Map([...batch.results,...batch.blocked].map(x=>[x.module,x]));
 const observed=new Map(observation.dependency_rows.map(x=>[x.module,x]));
 const sMap=new Map(selection.subjects.map(x=>[x.module,x]));
 const counts={};
 chk("batch selected73",batch.selected_source_count===73);
 chk("complete raw batch classification",batch.results.length+batch.blocked.length===73);
 chk("all sixty selected dependency rows",selected.length===60&&observed.size===60);
 for(const n of selected){
  const raw=original.get(n.module),o=observed.get(n.module),s=sMap.get(n.module);
  chk("observed dependency exists "+n.module,!!o&&!!raw&&!!s);
  chk("exact observed source "+n.module,!!o&&eq(n.source,o.source));
  chk("exact original source "+n.module,!!raw&&n.source.git_blob===raw.source.git_blob&&n.source.bytes===raw.source.bytes&&n.source.sha256===raw.source.sha256);
  chk("exact selected position "+n.module,!!o&&!!s&&o.selection_index===s.index);
  chk("exact raw status "+n.module,!!raw&&!!o&&raw.status===o.raw_batch_status);
  chk("exact invocation count "+n.module,!!raw&&!!o&&raw.original_invocations===o.original_invocations);
  chk("no provider admission "+n.module,o?.provider_acceptance_claim===false);
  const status=raw?.status;counts[status]=(counts[status]??0)+1;
  if(raw?.original_invocations===0)chk("uninvoked source in exact array "+n.module,batch.uninvoked.includes(n.source.git_blob));
 }
 chk("dependency result count PASS7",counts.PASS===7);
 chk("dependency result count rejected6",counts.REJECTED===6);
 chk("dependency result count explicit uninvoked47",counts.UNINVOKED_MISSING_ACCEPTED_SUPPLIER===47);
 const pure=original.get("P196.W20ScalarT240.Terminal5TenThreeNineFutureAlgebra"),actual=original.get("P196.W20ScalarT240.Terminal5TenThreeNineFutureActual");
 chk("generic algebra rejection not promoted",pure?.status==="REJECTED"&&pure.exit_code===0&&pure.audit_error==="Exact ordered audits required");
 chk("generic actual uninvoked",actual?.original_invocations===0&&actual.status==="UNINVOKED_MISSING_ACCEPTED_SUPPLIER");
 let c=decls.get("W20ScalarT240.Terminal69SixSeventhEightLateReturn.OriginalProfile");
 const chain=[];
 for(let k=0;k<15;k++){
  const raw=c?.full_declaration.match(/^  prior\s*:\s*([A-Za-z0-9_.]+)/m)?.[1];
  const target=raw?.startsWith("W20ScalarT240.")?raw:"W20ScalarT240."+raw;
  chk("prior link "+k+" explicit",!!raw&&decls.has(target));
  chain.push({index:k,from:c?.qualified_name,to:target});
  c=decls.get(target);
 }
 chk("fifteenth prior is wrapped Fifteen profile",c?.qualified_name==="W20ScalarT240.Terminal65SeventeenElevenTwelveNineNextFifteen.OriginalProfile");
 chk("incoming has exact wrapped base",c?.full_declaration.includes("incoming : Terminal2FifteenPorts.ReturnProfile width rows (nextBase base) p2"));
 const own=decls.get("W20ScalarT240.Terminal69SixSeventhEightLateReturnRefined.caps_phase57_five_seventeen_four69two_seventh69_six_seven_eight_return_refined_profile");
 const parent=decls.get("W20ScalarT240.Terminal69SixSeventhEightLateReturn.caps_phase57_five_seventeen_four69two_seventh69_six_seven_eight_return_profile");
 chk("public original caller exact parent header",own.full_type.replace("eight_return_refined_profile","eight_return_profile")===parent.full_type);
 return {schema:"P196_EIGHT_REFINED_ADDITIVE_BATCH_AND_PRIOR_JOIN_CHECKS_V1",count:checks.length,checks,findings:checks.filter(x=>!x.pass),counts,chain,qualification:"Raw BATCH source/result joins only. No original receipt qualification or canonical acceptance. The historical author API remains unchanged."};
}
