function reviewFourthComposition(input,H){
 const checks=[],ok=(id,pass)=>checks.push({id,pass:!!pass}),T=k=>input.inputs[k].content,P=k=>JSON.parse(T(k)),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const pinned=(text,p)=>{const h=H(text);return h.bytes===p.bytes&&h.sha256===p.sha256&&h.git_blob===(p.git_blob??p.git_blob_sha1);};
 const declaration=(text,name)=>{const start=text.indexOf("theorem "+name),mark=start+8+name.length,end=text.indexOf(":= by",mark),stop=text.indexOf("\n#print",end);if(start<0||end<0||stop<0)throw Error("declaration missing");return{raw:text.slice(mark,end),body:text.slice(end+6,stop),whole:text.slice(start,stop)};};
 const module=input.identity.module,name="actual196_eleven_fourteen_nine_fourth_predecessor_profile",fqn=module+"."+name,src=T("source"),audit=T("audit"),api=P("API_BINDINGS.json"),ext=P("PUBLIC_INTERFACE_EXTENSION.json");
 const decl=declaration(src,name),ast=audit.indexOf("\nexample\n")+8,at=audit.slice(ast,audit.indexOf(":= by",ast)),names=["k","W","d","hk","hc","hW","h0","h1","h2"];
 for(const [k,f] of Object.entries(input.inputs)){ok("pin."+k,pinned(f.content,f.pin));ok("readback."+k,f.reported_git===f.pin.git_blob);}
 ok("pair",input.inputs.source.commit===input.identity.pair&&input.inputs.audit.commit===input.identity.pair&&input.identity.pair==="204bf3bc14548d4a4d652bebe465bf65d7221861");
 ok("single_public",(src.match(/^theorem /gm)||[]).length===1&&(audit.match(/^example$/gm)||[]).length===1);
 ok("no_private_or_added_axiom",!/^private /m.test(src)&&!/\b(?:sorry|admit|axiom|native_decide|unsafe)\b/.test(src.replace(/#print axioms/g,"")));
 ok("imports",eq(src.split("\n").filter(l=>l.startsWith("import ")),["import P196.Actual196NongrowthAdjacency.ElevenFourteenNineIncomingProfile","import P196.Actual196NongrowthAdjacency.OneNineSevenIncomingProfile"]));
 ok("audit_import",audit.startsWith("import "+module+"\n"));
 ok("options",eq(src.match(/^set_option .+$/gm),["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"])&&eq(src.match(/^set_option .+$/gm),audit.match(/^set_option .+$/gm)));
 ok("api_pins",pinned(src,api.source)&&pinned(audit,api.audit)&&api.paired_source_commit===input.identity.pair);
 ok("api_full1",api.full_type_count===1&&eq(api.endpoints,[fqn]));
 ok("api_raw_public",api.raw_public_types[fqn]===decl.raw);
 ok("api_raw_audit",api.raw_expanded_types[fqn]===at);
 ok("api_literal_equality",decl.raw===at);
 ok("api_trim_maps",api.full_public_types[fqn]===decl.raw.trim()&&api.full_expanded_types[fqn]===at.trim());
 ok("nine_callers",api.explicit_argument_counts[fqn]===9&&eq(api.argument_order[fqn],names));
 ok("exact_caller_frame",decl.raw.slice(0,decl.raw.indexOf("\n    6 ≤ W")).trim()==="(k W : Nat) (d : Nat → Nat)\n    (hk : 4 ≤ k) (hc : Canonical (orbit 196 k) d W) (hW : 4 ≤ W)\n    (h0 : columnSum d W 0 = 11)\n    (h1 : columnSum d W 1 = 14)\n    (h2 : columnSum d W 2 = 9) :");
 ok("axiom_commands",eq(src.match(/^#print axioms .+$/gm),["#print axioms "+fqn])&&eq(audit.match(/^#print axioms .+$/gm),["#print axioms "+fqn]));
 ok("print_inside_namespace",src.indexOf("#print axioms")<src.indexOf("\nend "+module)&&audit.indexOf("#print axioms")<audit.indexOf("\nend "+module+".ImportedAudit"));
 ok("audit_exact_application",audit.includes("exact "+fqn+" "+names.join(" ")));
 const oldName="actual196_eleven_fourteen_nine_three_predecessor_profile",oneName="actual196_one_nine_seven_incoming_profile",old=declaration(T("eleven_nine_source"),oldName),one=declaration(T("one_nine_seven_source"),oneName),repaired=declaration(T("repaired_one_source"),oneName);
 for(const [pk,sk,ak,d] of [["eleven_nine_peer","eleven_nine_source","eleven_nine_audit",old],["one_nine_seven_peer","one_nine_seven_source","one_nine_seven_audit",one],["repaired_one_peer","repaired_one_source","repaired_one_audit",repaired]]){
  const p=P(pk);ok("provider_status."+pk,p.schema==="p196-independent-source-api-review-v1"&&p.status==="SOURCE_API_PASS_NATIVE_PENDING"&&p.checks_failed===0&&p.blockers.length===0);
  ok("provider_pins."+pk,pinned(T(sk),p.source)&&pinned(T(ak),p.audit));
  ok("provider_api."+pk,p.full_public_types[p.endpoints[0]]===d.raw.trim());
 }
 ok("repair_entire_public_unchanged",one.whole===repaired.whole&&T("one_nine_seven_audit")===T("repaired_one_audit"));
 ok("extension_actual_types",ext.base_complete_type===old.raw&&ext.complete_new_type===decl.raw);
 let forward=old.raw;
 for(let i=0;i<ext.header_substitutions.length;i++){const f=ext.header_substitutions[i];ok("extension_occurrence."+i,forward.split(f.before).length-1===1);forward=forward.replace(f.before,f.after);}
 ok("extension_whole_forward",forward+ext.appended_correlated_fourth_fields===decl.raw);
 let reverse=decl.raw.slice(0,-ext.appended_correlated_fourth_fields.length);for(const f of ext.header_substitutions.slice().reverse())reverse=reverse.replace(f.after,f.before);
 ok("extension_whole_inverse",decl.raw.endsWith(ext.appended_correlated_fourth_fields)&&reverse===old.raw);
 ok("retains24_adds8",ext.base_conclusion_fields_preserved===24&&ext.added_same_fourth_fields===8);
 ok("exactly_two_public_calls",(decl.body.match(/IncomingProfile\.actual196_/g)||[]).length===2&&!/actual_predecessor|Canonical\.choose|Classical\.choose/.test(decl.body));
 ok("first_same_row_application",decl.body.includes("ElevenFourteenNineIncomingProfile."+oldName+"\n      k W d (by omega) hc hW h0 h1 h2"));
 ok("prefix_projection",decl.body.includes("have hc0 := (List.cons.inj hcPrefix).1")&&decl.body.includes("have hc1 := (List.cons.inj hctail).1")&&decl.body.includes("have hc2 := (List.cons.inj (List.cons.inj hctail).2).1"));
 ok("second_same_row_application",decl.body.includes("OneNineSevenIncomingProfile."+oneName+"\n      (k-3) W c (by omega) hcc hW hc0 hc1 hc2"));
 ok("time_transport",decl.body.includes("have htime : (k-3)-1 = k-4 := by omega\n  rw [htime] at hrc"));
 ok("all_same_witness_fields",decl.body.includes("exact ⟨hW6,a,b,c,r,hac,hbc,hcc,haa,hba,hca,haW,hbW,hcW,\n    haCols,hbCols,hcCols,hag,hbg,hcg,haPrefix,hbPrefix,hcPrefix,\n    haLow,hbLow,hcLow,haHigh,hbHigh,hcHigh,\n    hrc,hra,hrW,hrCols,hrg,hrPrefix,hrLow,hrHigh⟩"));
 const rows=[["a","k-1","W","[5,17,9]"],["b","k-2","W","[2,18,14]"],["c","k-3","W","[1,9,7]"],["r","k-4","(W-1)","[10,17,9]"]];
 for(const [r,t,w,p] of rows){ok("canonical."+r,decl.raw.includes("Canonical (orbit 196 ("+t+")) "+r+" "+w));ok("admissible."+r,decl.raw.includes("Admissible "+w+" (columnSum "+r+" "+w+")"));ok("prefix."+r,decl.raw.includes("[columnSum "+r+" "+w+" 0, columnSum "+r+" "+w+" 1, columnSum "+r+" "+w+" 2] = "+p));}
 ok("four_whole_joins",(decl.raw.match(/nextColumns /g)||[]).length===4);
 ok("four_widths",(decl.raw.match(/nextWidth /g)||[]).length===4);
 ok("eight_cut_arrays",(decl.raw.match(/\[carry /g)||[]).length===8);
 const saved=P("current_saved_acceptance");
 ok("saved_native_partition",saved.partition.accepted.includes("P196.Actual196NongrowthAdjacency.ElevenFourteenNineIncomingProfile")&&saved.partition.failed.includes("P196.Actual196NongrowthAdjacency.OneNineSevenIncomingProfile"));
 ok("repair_and_composition_pending",input.current_dependency_observation.one_nine_current_pair==="657b1fe2877071ee69c2fa4065c19f9c649c3280"&&input.current_dependency_observation.composition_native==="PENDING");
 ok("zero_restricted_operations",Object.values(input.operations).every(v=>v===0));
 return{schema:"p196-r134-fourth-composition-static-review-v1",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,blockers:checks.filter(x=>!x.pass),module,endpoints:[fqn],raw_public_types:{[fqn]:decl.raw},raw_expanded_types:{[fqn]:at},full_public_types:{[fqn]:decl.raw.trim()},full_expanded_types:{[fqn]:at.trim()},argument_order:{[fqn]:names},rows};
}
