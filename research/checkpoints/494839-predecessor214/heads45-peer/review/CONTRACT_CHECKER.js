function contractAudit(api,root){
 const records=[],norm=s=>s.replace(/\s+/g," ").trim();
 const add=(id,flags)=>records.push({kind:"complete_contract",id,checks:flags});
 const rm=new Map(root.map(x=>[x.name,x]));
 const find=n=>api.called.find(x=>x.qualified_name===n)||api.own.find(x=>x.qualified_name===n);
 const prefix="W20ScalarT240.Terminal22Selected16Forced24HeadsThrough45.";
 add("seedRows_current",{abbreviation:norm(find(prefix+"seedRows").body)==="Terminal22Selected16Forced24HeadsPhase36.remaining36",entry_literal_exact:JSON.stringify(JSON.parse(api.own.find(x=>x.name==="entryRows36").body))===JSON.stringify(JSON.parse(find("W20ScalarT240.Terminal22Selected16Forced24HeadsPhase36.remaining36").body))});
 const c=find(prefix+"caps_certificate_endpoint"),widths=[10,9,9,9,9,8,8,8,8,7];
 for(let s=36;s<=44;s++)add("actual_step_"+s,{
 full_forward_call:c.body.includes("exact caps_forest_forward_mem width rows hc b hb\n      "+s+" (by decide) "+widths[s-36]+" (by decide) (by omega)"),
 actual_guard:c.body.includes("rw [← oneGuard_late_eq "+(s+1)+" (by decide) (by decide)]"),
 exact_target:c.body.includes("have at"+(s+1)+" : (rows.getD (b+"+(s+1)+") []).take "+widths[s+1-36]+"∈forestMembers (cert.forest "+(s+1)+")"),
 certificate_call:c.body.includes("at"+s+" hg"+(s+1)+" (cert.steps "+s+" (by decide) (by decide))")});
 const claim=find("W20ScalarT240.PrefixTreeForest.forestStepClaim");
 add("full_unforced_statement",{both_inlets:claim.body.includes("∀ c : Fin 2"),whole_edge:claim.body.includes("partialEdgeB s q ((partialRaw s q c.val).drop (advance s)) c.val = true →"),whole_guard:claim.body.includes("guard ((partialRaw s q c.val).drop (advance s)) = true →"),boolean_target:claim.body.includes("forestContains ((partialRaw s q c.val).drop (advance s)) dst = true")});
 const expected={
 matched_mem:"by exact of_decide_eq_true (List.all_eq_true.mp matched_checked q hq)",
 remaining_not_provider:"by exact of_decide_eq_true (List.all_eq_true.mp remaining_checked q hq)",
 mem_partition:"by constructor · intro hq exact of_decide_eq_true (List.all_eq_true.mp cover_partition q hq) · intro hq have hp : q∈matched45++remaining45 := List.mem_append.mpr hq exact of_decide_eq_true (List.all_eq_true.mp partition_subset q hp)",
 caps_matched45_excluded:"by exact Terminal22Selected16Phase45ProviderUnion.caps_provider_rows_excluded width rows hc b hb hw15 h27 h36 (matched_mem _ hentry)",
 caps_cover_remaining45:"by rcases (mem_partition _).mp hentry with hm | hr · exact False.elim (caps_matched45_excluded width rows hc b hb hw15 h27 h36 hm) · exact hr",
 caps_entry36_remaining45:"by have hs : (rows.getD (b+36) []).take 10∈ Terminal22Selected16Forced24HeadsThrough45.seedRows := by change (rows.getD (b+36) []).take 10∈ Terminal22Selected16Forced24HeadsPhase36.remaining36 exact hentry exact caps_cover_remaining45 width rows hc b hb hw15 h27 h36 (Terminal22Selected16Forced24HeadsThrough45.caps_endpoint45 width rows hc b hb hw15 h27 h36 hs)",
 caps_twelve_heads_remaining45:"by exact caps_entry36_remaining45 width rows hc b hb hw15 h27 h36 (Terminal22Selected16Forced24HeadsPhase36.caps_twelve_heads_remaining36 width rows hc b hb hw15 h27 h36 hentry)",
 caps_forced24_code0_remaining45:"by exact caps_entry36_remaining45 width rows hc b hb hw15 h27 h36 (Terminal22Selected16Forced24HeadsPhase36.caps_forced24_code0_remaining36 width rows hc b hb hw15 h27 h36 code hcode hremaining hsrc)",
 caps_code3_remaining45:"by exact caps_entry36_remaining45 width rows hc b hb hw15 h27 h36 (Terminal22Selected16Forced24HeadsPhase36.caps_code3_remaining36 width rows hc b hb hw15 h27 h36 code hcode hthree hsrc)"};
 for(const[n,b]of Object.entries(expected))add(n,{whole_proof:norm(rm.get(n).body)===b});
 for(const n of ["partition_counts","partition_disjoint","cover_partition","partition_subset","matched_checked","remaining_checked"])add(n,{closed_literal_goal:norm(rm.get(n).body)==="by decide +kernel"});
 for(const[n,up]of [["caps_forced24_code0_remaining45","caps_forced24_code0_remaining36"],["caps_code3_remaining45","caps_code3_remaining36"]]){
 const r=rm.get(n),u=find("W20ScalarT240.Terminal22Selected16Forced24HeadsPhase36."+up);
 add(n+"_packed_context",{full_code_source_parameters:r.type.slice(r.type.indexOf("(code : Fin 8)"),r.type.lastIndexOf(" :"))===u.type.slice(u.type.indexOf("(code : Fin 8)"),u.type.lastIndexOf(" :")),same_packed_equation:r.type.includes("code.val=highCarry (b+22)")&&r.type.includes("2*highCarry (b+23)")&&r.type.includes("4*highCarry (b+24)")})}
 return {records,failed:records.flatMap(r=>Object.entries(r.checks).filter(([k,v])=>!v).map(([check])=>({id:r.id,check}))),expectedRootBodies:expected};
}