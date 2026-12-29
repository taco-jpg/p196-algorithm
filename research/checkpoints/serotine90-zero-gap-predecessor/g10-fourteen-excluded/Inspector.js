function inspectFourteen(I,H){
 const B=I.bodies,checks=[];
 const add=(name,pass,evidence)=>checks.push({name,pass:!!pass,...(evidence===undefined?{}:{evidence})});
 const compact=s=>s.replace(/\s+/g," ").trim();
 function parts(s,needle){const st=s.indexOf(needle);if(st<0)throw Error("missing "+needle);let depth=0,colon=-1;for(let i=st+needle.length;i<s.length;i++){const c=s[i];if("([{".includes(c))depth++;else if(")]}".includes(c))depth--;else if(c===":"&&depth===0){colon=i;break;}}const end=s.indexOf(" := by",colon);if(colon<0||end<0)throw Error("bad declaration");return{header:s.slice(st+needle.length,colon),result:s.slice(colon+1,end),statement:s.slice(st+needle.length,end)};}
 function examples(s){return Array.from(s.matchAll(/^example\b/gm),m=>parts(s.slice(m.index),"example"));}
 function countBinders(s){let total=0;for(let i=0;i<s.length;i++){if(s[i]!=="(")continue;const st=i;let d=1;i++;for(;i<s.length&&d;i++){if(s[i]==="(")d++;if(s[i]===")")d--;}const body=s.slice(st+1,i-1);const c=body.indexOf(":");if(c<0)throw Error("binder colon");total+=body.slice(0,c).trim().split(/\s+/).length;i--;}return total;}
 const names=[
 ["raw","rawAudit","ten_fourteen_fifth_ports",13],
 ["raw","rawAudit","zero_zero_sixth_nines",14],
 ["raw","rawAudit","physical_ten_fourteen_fifth_ports",6],
 ["raw","rawAudit","physical_ten_fourteen_sixth_nines",9],
 ["terminal","terminalAudit","twelve_thirteen_low_fifth_ports",11],
 ["terminal","terminalAudit","low_one_zero_small_seventh_impossible",11],
 ["terminal","terminalAudit","physical_ten_fourteen_sixth_terminal_impossible",13],
 ["actual","actualAudit","actual196000_terminal100_ten_fourteen_excluded",23]
 ];
 const ra=examples(B.rawAudit),ta=examples(B.terminalAudit),aa=examples(B.actualAudit);
 add("all_frozen_body_identities_exact",Object.entries(I.pins).every(([k,p])=>{const a=H.identity(B[k]);return a.bytes===p.bytes&&a.computed_git_blob===p.computed_git_blob&&a.sha256===p.sha256;}));
 for(let j=0;j<4;j++){const [s,a,n,c]=names[j],p=parts(B[s],"theorem "+n);add("full_raw_type_"+n,compact(p.statement)===compact(ra[j].statement)&&countBinders(p.header)===c,{inputs:countBinders(p.header)});}
 for(let j=0;j<3;j++){const [s,a,n,c]=names[j+4],p=parts(B[s],"theorem "+n);add("full_terminal_type_"+n,compact(p.statement)===compact(ta[j].statement)&&countBinders(p.header)===c,{inputs:countBinders(p.header)});}
 const n="actual196000_terminal100_ten_fourteen_excluded",p=parts(B.actual,"theorem "+n),old=parts(B.parent,"theorem actual196000_terminal100_ten_bad_fifth_excluded"),oldA=examples(B.parentAudit)[0];
 const suffix="(columnSum g W 3 = 10 → columnSum g W 4 ≠ 14)";
 add("original_twenty_three_source_header_literal",p.header===old.header&&countBinders(p.header)===23);
 add("original_twenty_three_expanded_audit_header_literal",aa[0].header===oldA.header&&compact(aa[0].header)===compact(p.header));
 add("entire_parent_source_result_first_conjunct_literal",compact(p.result)===compact("("+old.result+") ∧ "+suffix),{retained_characters:old.result.trim().length});
 add("entire_parent_expanded_audit_result_first_conjunct_literal",compact(aa[0].result)===compact("("+oldA.result+") ∧ "+suffix),{retained_characters:oldA.result.trim().length});
 const defStart=B.ranges.indexOf("def TenElevenFifthResult"),defEnd=B.ranges.indexOf("\nprivate ",defStart);
 const defBlock=B.ranges.slice(defStart,defEnd<0?undefined:defEnd),defIndex=defBlock.indexOf(": Prop :=");
 add("exact_ranges_definition_reused",defIndex>=0&&defBlock.slice(defIndex+": Prop :=".length).trim()===B.fifthDefinition.trim());
 const lambda="((fun (u : Nat → Nat) (L g3 g4 : Nat) =>\n"+B.fifthDefinition+") u L 10 14)";
 for(let j=2;j<4;j++){const name=names[j][2],st=parts(B.raw,"theorem "+name).statement.replaceAll("TenElevenFifthResult u L 10 14",lambda);add("full_lambda_expanded_raw_"+name,compact(st)===compact(ra[j+2].statement));}
 add("all_ten_complete_imported_examples_present",ra.length===6&&ta.length===3&&aa.length===1);
 const printNames=s=>Array.from(s.matchAll(/^#print axioms ([^\n]+)$/gm),m=>m[1].split(".").at(-1));
 add("all_eight_source_and_audit_axiom_endpoints",["raw","terminal","actual"].every(k=>JSON.stringify(printNames(B[k]))===JSON.stringify(printNames(B[k+"Audit"])))&&["raw","terminal","actual"].reduce((n,k)=>n+printNames(B[k]).length,0)===8);
 add("no_admissions_or_unjustified_axioms",["raw","terminal","actual","rawAudit","terminalAudit","actualAudit"].every(k=>!/\b(sorry|admit|axiom|native_decide)\b/.test(B[k])));
 add("public_symbolic_proofs_use_named_helpers",["raw","terminal","actual"].every(k=>{const s=B[k];return Array.from(s.matchAll(/^theorem ([^\s]+)/gm),m=>{const next=s.slice(m.index+1).search(/^(?:private theorem|theorem|def|#print|end)\b/m);const body=s.slice(m.index,next<0?undefined:m.index+1+next);return !/\bomega\b/.test(body);}).every(Boolean);}));
 add("same_prior_parent_call_and_five_level_projection",B.actual.includes("have hOld := actual196000_terminal100_ten_bad_fifth_excluded\n    T L W Z p g d hT hp hg hd hL hu0 hcU hcV hcR hG hG1 hcG hlater hD2 hD3 hpal")&&B.actual.includes("have hBase := hOld.1.1.1.1.1")&&B.actual.includes("refine ⟨hOld, ?_⟩"));
 add("same_six_witnesses_history_and_existing_lower_api",B.actual.includes("obtain ⟨a, K, e, J, ancestorB, H, hSame, hGrow⟩ := hStrong.2")&&B.actual.includes("physical_eleven_ancestor_sixth_lower")&&B.actual.includes("(canonical_admissible _ _ _ ha) hHistory hSelected.2.1 hK6 hFifth.2.1")&&B.lower.includes("theorem physical_eleven_ancestor_sixth_lower"));
 add("old_physical_result_retained_at_both_sites",(B.raw.match(/exact ⟨hSaved,/g)||[]).length===2&&B.raw.includes("TenElevenFifthResult u L 10 14 ∧"));
 add("ordinary_fourth_supplier_consumed_without_reproof",B.terminal.includes("have hOrd := physical_ten_ordinary_fourth")&&B.ordinary.includes("theorem physical_ten_ordinary_fourth")&&!B.terminal.includes("theorem physical_ten_ordinary_fourth"));
 add("original_modes_and_width_aliases_preserved",B.terminal.includes("have hEFlat : carry e (N + 1) = 0 := hcE")&&B.terminal.includes("have hBFlat : carry b (N + 1) = 0 := hcB")&&B.terminal.includes("simpa only [nextWidth, hEFlat, if_true] using admissible_next e (N + 1) he")&&B.terminal.includes("obtain ⟨h3N, h4N, h5N, h6N, h4E, h5E, h6E⟩ := indices N hN"));
 add("same_sixth_inner_carries_in_terminal_scalar_calls",B.terminal.includes("(carry e ((N + 1) - 6)) (carry b ((N + 1) - 6))")&&B.terminal.includes("(carry e ((N + 1) - 7)) (carry b ((N + 1) - 7))")&&B.terminal.includes("hE6Lower hE6Back hB6Back hB6Emit hD6Emit hD6"));
 add("active_five_six_from_inherited_widths",B.actual.includes("have hL7 : 7 ≤ L := Nat.le_trans (by decide : 7 ≤ 10) hWidths.2.2.2")&&B.actual.includes("have h5W : 5 < W")&&B.actual.includes("have h6W : 6 < W")&&B.actual.includes("have hZW : Z = W + 1 := hPrevious.2.1.2.1"));
 add("canonical_g5_and_both_d_coordinates_use_whole_maps",B.actual.includes("hPrevious.1.1.1.2.1 5 h5W")&&B.actual.includes("hPrevious.2.1.2.2.1 5 h5Z")&&B.actual.includes("hPrevious.2.1.2.2.1 6 h6Z")&&B.actual.includes("exact hAllLow 5 h5Z")&&B.actual.includes("exact hAllLow 6 h6Z"));
 add("no_new_actual_low_or_palindrome_assumption",!p.header.includes("hD5")&&!p.header.includes("hD6")&&p.header===old.header&&B.actual.includes("have hAllLow : ∀ i, i < Z → columnSum d Z i ≤ 9 := hBase.2.2.2.1"));
 add("both_upstream_g5_cases_retained_until_same_terminal_contradiction",B.raw.includes("(g 5 = 16 ∨ g 5 = 17)")&&B.actual.includes("have hG5Actual : columnSum g W 5 = 16 ∨ columnSum g W 5 = 17")&&B.terminal.includes("(hG5 : g 5 = 16 ∨ g 5 = 17)"));
 const imports=s=>Array.from(s.matchAll(/^import ([^\n]+)$/gm),m=>m[1]);
 add("three_selected_module_import_sets_exact",JSON.stringify(imports(B.raw))===JSON.stringify(["P196.Direct196Nongrowth.Earlier000TenFourthThirteenObstruction"])&&JSON.stringify(imports(B.terminal))===JSON.stringify(["P196.Direct196Nongrowth.TerminalTenBadFifth"])&&JSON.stringify(imports(B.actual))===JSON.stringify(["P196.Direct196Nongrowth.Earlier000Terminal100TenBadFifthExcluded","P196.Direct196Nongrowth.Earlier000TenFourthFourteenObstruction","P196.Direct196Nongrowth.TerminalTenFourteenSixthObstruction"]));
 return {schema:"p196.incoming-review.g10-g4-fourteen-author-first.v1",status:checks.every(c=>c.pass)?"PASS_SOURCE_INTERFACE_COMPARISONS":"COMPARISON_REQUIRES_REVIEW",passed:checks.filter(c=>c.pass).length,total:checks.length,checks,Lean_calls:0,Python_parser_calls:0,native_calls:0,enumeration_calls:0};
}
