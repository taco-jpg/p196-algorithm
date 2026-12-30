function checkFivePrefixConsequences(i,H,parseDefs){
 const rows=[],ck=(id,pass,evidence)=>rows.push({id,pass:!!pass,evidence});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const maps=Object.fromEntries(i.sources.map(s=>[s.path,s]));
 for(const s of i.sources)ck("whole_source_"+s.path,eq(H.pin(s.text),s.pin),s.pin);
 const records=[...i.api.own,...i.api.called,...i.api.literal_support];
 for(const [n,r] of records.entries()){
  const s=maps[r.source_file];ck("record_source_"+n,!!s&&eq(r.source,s.pin),r.qualified_name);
  ck("record_split_"+n,r.type+r.separator+r.body===r.full,r.qualified_name);
  ck("record_full_pin_"+n,eq(H.pin(r.full),r.full_pin),r.qualified_name);
  ck("record_type_pin_"+n,eq(H.pin(r.type),r.type_pin),r.qualified_name);
  ck("record_body_pin_"+n,eq(H.pin(r.body),r.body_pin),r.qualified_name);
  const start=s.text.indexOf(r.full);
  ck("record_unique_full_"+n,start>=0&&s.text.indexOf(r.full,start+1)<0,r.qualified_name);
  ck("record_byte_span_"+n,start>=0&&H.utf8(s.text.slice(0,start)).length===r.span.start_byte&&H.utf8(s.text.slice(0,start+r.full.length)).length===r.span.end_byte,r.span);
 }
 const own=i.api.own,called=i.api.called,ownBy=Object.fromEntries(own.map(x=>[x.name,x]));
 ck("eight_own_declarations",own.length===8,own.map(x=>x.name));
 ck("seven_called_declarations",called.length===7,called.map(x=>x.qualified_name));
 ck("eighty_literal_support",i.api.literal_support.length===80&&i.api.literal_support.filter(x=>x.name.startsWith("liveSourcePart")).length===27&&i.api.literal_support.filter(x=>x.name.startsWith("sourceRow")).length===53,80);
 const source=maps[i.subject_path].text;
 const prints=[...source.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);
 ck("seven_exact_prints",eq(prints,own.filter(x=>x.full.startsWith("theorem")).map(x=>x.name)),prints);
 ck("exact_import",eq([...source.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.W20ScalarT240.Terminal22Selected16Remaining7Depth6Canonical"]),"one direct import");
 ck("no_proof_holes_or_native_decide",!/\bsorry\b|\badmit\b|\baxiom\s|\bnative_decide\b/.test(source),"source text only");
 ck("source_unchanged_from_pending_boundary",eq(H.pin(source),i.pending_source_pin),i.pending_source_pin);
 const concrete=parseDefs(maps[i.concrete_path].text),old=parseDefs(maps[i.old_seven_path].text),data=parseDefs(maps[i.retained_path].text),ours=parseDefs(source);
 const alive=concrete.resolve("surviving53"),families=ours.resolve("remainingFive53"),seven=old.resolve("surviving53"),retained=data.resolve("retained53"),bad=[12,10,7,8,10];
 ck("literal_alive_exact_saved_projection",eq(alive,i.projection.surviving53),{count:alive.length});
 ck("literal_alive53_unique",alive.length===53&&new Set(alive.map(JSON.stringify)).size===53,53);
 const expected=[[12,10,7,6,3],[12,10,7,6,4],[12,10,7,6,8],[12,10,7,6,9],[12,10,7,8,11],[12,10,7,8,12]];
 ck("six_families_exact",eq(families,expected),families);
 ck("six_old_families_only",eq(seven.filter(q=>!eq(q,bad)),families),seven);
 ck("bad_canonical_membership",retained.some(q=>eq(q,bad)),{canonical_rows:retained.length,prefix:bad});
 ck("bad_absent_remaining",!families.some(q=>eq(q,bad)),bad);
 const projected=[];
 for(let n=0;n<alive.length;n++){
  const q=alive[n],p=q.slice(0,5),family=families.findIndex(x=>eq(x,p));
  ck("surviving_"+n+"_six_coefficients",q.length===6,{ordinal:n,q});
  ck("surviving_"+n+"_five_family",family>=0,{ordinal:n,p,family});
  ck("surviving_"+n+"_old_canonical",retained.some(x=>eq(x,p)),p);
  projected.push({ordinal:n,q,take5:p,family});
 }
 ck("six_families_all_represented",eq([...new Set(projected.map(x=>x.family))].sort((a,b)=>a-b),[0,1,2,3,4,5]),projected.reduce((a,x)=>(a[x.family]=(a[x.family]??0)+1,a),{}));
 const provider=called.find(x=>x.name==="caps_retained_surviving53_cover");
 const expectedType=provider.type.replace("theorem caps_retained_surviving53_cover","theorem caps_retained_five_cover").replace("(rows.getD (b+53) []).take 6 ∈ surviving53","(rows.getD (b+53) []).take 5 ∈ remainingFive53");
 ck("same_complete_canonical_type",ownBy.caps_retained_five_cover.type===expectedType,{own:ownBy.caps_retained_five_cover.type,provider:provider.type});
 ck("same_caps_provider_call",ownBy.caps_retained_five_cover.body.includes("Terminal22Selected16Remaining7Depth6Concrete.caps_retained_surviving53_cover\n      width rows hc b hb hw6 hentry"),"all original binders forwarded");
 ck("same_actual_take6_projection",ownBy.caps_retained_five_cover.body.includes("surviving53_take5_mem ((rows.getD (b+53) []).take 6) hs"),"same rows/base");
 ck("take_take_rewrite_only",ownBy.caps_retained_five_cover.body.endsWith("simpa only [List.take_take] using hp"),"min 5 6 definitionally5");
 ck("all_membership_kernel_statement",ownBy.surviving53_five_projection_checked.type.includes("surviving53.all\n      (fun q => decide (q.take 5 ∈ remainingFive53)) = true")&&ownBy.surviving53_five_projection_checked.body==="by\n  decide +kernel","no physical predicate");
 ck("generic_membership_uses_full_all",ownBy.surviving53_take5_mem.body.includes("List.all_eq_true.mp surviving53_five_projection_checked q hq"),"arbitrary member");
 ck("canonical_exclusion_uses_exact_head",ownBy.caps_retained_five_7810_excluded.body.includes("simpa only [hhead] using caps_retained_five_cover width rows hc b hb hw6 hentry"),"no entry inference");
 ck("standalone_head_derives_canonical_membership",ownBy.caps_five_7810_excluded.body.includes("simpa only [hhead] using eliminated_five_retained")&&ownBy.caps_five_7810_excluded.body.endsWith("exact caps_retained_five_7810_excluded width rows hc b hb hw6 hentry hhead"),"canonical entry proven from exact literal");
 ck("standalone_preserves_width_caps_base",ownBy.caps_five_7810_excluded.type.includes("(hc : capsB width rows = true)")&&ownBy.caps_five_7810_excluded.type.includes("(hb : b = 0 ∨ b = 80 ∨ b = 160) (hw6 : 6 ≤ width)"),ownBy.caps_five_7810_excluded.type);
 ck("capsB_namespace",called.find(x=>x.name==="capsB").qualified_name==="W20ScalarT240.capsB","exact retained Spec namespace");
 ck("official_take_take_type",called.find(x=>x.name==="take_take").type==="theorem take_take : ∀ {i j} {l : List α}, take i (take j l) = take (min i j) l","Lean v4.19.0");
 return {schema:"p196-remaining7-depth6-five-prefix-author-comparison-v1",status:rows.every(x=>x.pass)?"PASS":"FAIL",checks:rows.length,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass),rows,projection:projected,operations:{physical_predicate:0,recurrence:0,original_query:0,Lean:0,native:0,host:0}};
}
