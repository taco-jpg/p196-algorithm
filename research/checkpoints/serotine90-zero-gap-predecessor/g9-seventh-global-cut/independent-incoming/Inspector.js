function inspectG9GlobalMatched(I,H){
 const B=I.bodies,checks=[],add=(name,pass,evidence)=>checks.push({name,pass:!!pass,...(evidence===undefined?{}:{evidence})});
 const compact=s=>s.replace(/\s+/g," ").trim();
 function unparen(s){s=s.trim();while(s[0]==="("){let d=0,end=-1;for(let i=0;i<s.length;i++){if(s[i]==="(")d++;else if(s[i]===")")d--;if(!d){end=i;break;}}if(end!==s.length-1)break;s=s.slice(1,-1).trim();}return s;}
 function split(s,separator="∧"){s=unparen(s);let d=0;for(let i=0;i<s.length;i++){if("([{".includes(s[i]))d++;else if(")]}".includes(s[i]))d--;else if(s[i]===separator&&!d)return[unparen(s.slice(0,i)),unparen(s.slice(i+1))];}throw Error("missing top-level "+separator);}
 function all(s,sep){const result=[];for(;;){try{const p=split(s,sep);result.push(p[0]);s=p[1];}catch{return[...result,unparen(s)];}}}
 function parts(s,needle){const st=s.indexOf(needle);if(st<0)throw Error("missing "+needle);let d=0,c=-1;for(let i=st+needle.length;i<s.length;i++){if("([{".includes(s[i]))d++;else if(")]}".includes(s[i]))d--;else if(s[i]===":"&&!d){c=i;break;}}const e=s.indexOf(" := by",c);if(c<0||e<0)throw Error("declaration boundary");return{header:s.slice(st+needle.length,c),result:s.slice(c+1,e),statement:s.slice(st+needle.length,e)};}
 const examples=s=>Array.from(s.matchAll(/^example\b/gm),m=>parts(s.slice(m.index),"example"));
 function count(s){let n=0;for(let i=0;i<s.length;i++){if(s[i]!=="(")continue;const start=i;let d=1;for(i++;i<s.length&&d;i++){if(s[i]==="(")d++;else if(s[i]===")")d--;}const b=s.slice(start+1,i-1);n+=b.slice(0,b.indexOf(":")).trim().split(/\s+/).length;i--;}return n;}
 function def(s,name){const p=s.indexOf("def "+name),a=s.indexOf(":=",p)+2;if(p<0||a<2)throw Error("definition");const rest=s.slice(a),m=/\n(?:(?:private theorem|theorem|def|#print|end)\b|\/--)/.exec(rest);return rest.slice(0,m?m.index:undefined).trim();}
 function expand(s,name,params,body){const re=new RegExp("\\b"+name+"\\b","g");let out="",pos=0,m;while((m=re.exec(s))){out+=s.slice(pos,m.index);let q=m.index+name.length;const args=[];for(let j=0;j<params.length;j++){while(/\s/.test(s[q]))q++;const a=q;if(s[q]==="("){let d=0;do{if(s[q]==="(")d++;else if(s[q]===")")d--;q++;}while(d&&q<s.length);}else while(q<s.length&&!/\s|[()]/.test(s[q]))q++;if(a===q)throw Error("argument "+name);args.push(unparen(s.slice(a,q)));}const map=Object.fromEntries(params.map((p,i)=>[p,"("+args[i]+")"]));out+="("+body.replace(new RegExp("\\b("+params.join("|")+")\\b","g"),x=>map[x])+")";pos=q;re.lastIndex=q;}return out+s.slice(pos);}
 function project(s,path){for(const bit of path)s=split(s)[bit-1];return unparen(s);}
 const imports=s=>Array.from(s.matchAll(/^import ([^\n]+)$/gm),m=>m[1]);
 const prints=s=>Array.from(s.matchAll(/^#print axioms ([^\n]+)$/gm),m=>m[1].split(".").at(-1));
 add("fourteen_complete_body_identities",Object.entries(I.pins).every(([k,p])=>{const h=H.identity(B[k]);return h.bytes===p.bytes&&h.computed_git_blob===p.computed_git_blob&&h.sha256===p.sha256;}));
 add("raw_imports_only_selected_matched_provider",JSON.stringify(imports(B.raw))===JSON.stringify(["P196.Direct196Nongrowth.Earlier000NineThirteenFourSeventhProfiles"]));
 add("actual_three_exact_imports",JSON.stringify(imports(B.actual))===JSON.stringify(["P196.Direct196Nongrowth.Earlier000Terminal100NineThirteenFourSeventhProfiles","P196.Direct196Nongrowth.Earlier000Terminal100NineGlobalFifth","P196.Direct196Nongrowth.TerminalNineFourSeventhGlobal"]));
 const ports=def(B.terminalPorts,"NineFourSixthPorts"),oldCases=def(B.currentRaw,"NineThirteenSeventhCases"),lowCases=def(B.raw,"NineThirteenSeventhLowCases");
 const expandPorts=s=>expand(s,"NineFourSixthPorts",["g","N"],ports),expandOld=s=>expand(s,"NineThirteenSeventhCases",["a","b","c","g","x","y","z"],oldCases),expandLow=s=>expand(s,"NineThirteenSeventhLowCases",["a","b","c","g","x","y","z"],lowCases);
 const rawNames=[["two_flat_one_zero_seven_eight_high",10,0],["seventh_profiles_low_cut",10,1],["physical_terminal_nine_four_seventh_high_excluded",9,3]],ra=examples(B.rawAudit);
 for(const[name,n,j]of rawNames){const p=parts(B.raw,"theorem "+name);add("full_type_"+name,count(p.header)===n&&compact(p.statement)===compact(ra[j].statement),{inputs:count(p.header)});}
 add("expanded_full_low_cut_type",compact(expandLow(expandOld(parts(B.raw,"theorem seventh_profiles_low_cut").statement)))===compact(ra[2].statement));
 add("expanded_full_physical_ports_type",compact(expandPorts(parts(B.raw,"theorem physical_terminal_nine_four_seventh_high_excluded").statement))===compact(ra[4].statement));
 const oldArms=all(oldCases,"∨"),newArms=all(lowCases,"∨");
 add("exactly_high_seventeen_arm_removed",oldArms.length===5&&newArms.length===4&&[0,1,2,4].every((j,i)=>newArms[i]===oldArms[j]));
 add("both_neutral_nine_arms_literal",newArms[0]===oldArms[0]&&newArms[3]===oldArms[4]);
 add("fifteen_plus_actual_z_correlation_retained",lowCases.includes("g = 15 + z")&&lowCases.includes("z ≤ 1"));
 add("whole_twenty_field_physical_ports_retained",ports.split("∧").length===20&&B.raw.includes("have hSaved := hPorts")&&B.raw.includes("refine ⟨hSaved, ?_, ?_⟩"));
 add("original_g5_and_backG6_zero_delay",B.raw.includes("folded_delay_update g N 5 h5 hg.2.2.2.1")&&B.raw.includes("[Nat.sub_sub, Nat.reduceAdd, hG5, hBackG6,")&&B.raw.includes("have hGE : e 6 = g 6 % 10"));
 add("same_terminal_low_one_zero_state",B.raw.includes("have hLowE6Named : carry e 6 = 1 := hLowE6")&&B.raw.includes("have hLowB6Named : carry b 6 = 0 := hLowB6")&&ports.includes("carry g 6 = 0 ∧ carry e 6 = 1 ∧ carry b 6 = 0"));
 add("same_actual_terminal_inward_carries",B.raw.includes("(carry e (N - 6)) (carry b (N - 6)) hY hZ hE hEB hBD"));
 add("active_six_and_next_width_proved",B.raw.includes("have h6 : 6 < N := Nat.lt_of_lt_of_le (by decide : 6 < 7) hN")&&B.raw.includes("have h6Next : 6 < N + 1 := Nat.lt_trans h6 (Nat.lt_succ_self N)")&&B.raw.includes("have he : Admissible (N + 1) e")&&B.raw.includes("have hb : Admissible (N + 1) b"));
 const name="actual196000_terminal100_nine_thirteen_four_seventh_global",p=parts(B.actual,"theorem "+name),aa=examples(B.actualAudit);
 const current=parts(B.currentParent,"theorem actual196000_terminal100_nine_thirteen_four_seventh_profiles"),currentAudit=examples(B.currentParentAudit)[1];
 const global=parts(B.globalParent,"theorem actual196000_terminal100_nine_global_fifth"),globalAudit=examples(B.globalParentAudit)[1];
 add("exact_existing_global22_header",p.header===global.header&&count(p.header)===22);
 const added="\n    (hpal : Palindrome (orbit 196 (T + 1)))";
 add("only_literal_next_palindrome_added_to_original21",p.header.replace(added,"")===current.header&&count(current.header)===21);
 add("named_complete_actual_type_literal",compact(p.statement)===compact(aa[0].statement));
 add("expanded_complete_actual22_header_literal",p.header===aa[1].header);
 const [namedCurrent,namedRest]=split(p.result),[namedGlobal,namedNew]=split(namedRest);
 const [expandedCurrent,expandedRest]=split(aa[1].result),[expandedGlobal,expandedNew]=split(expandedRest);
 add("entire_current_original21_result_literal",namedCurrent===unparen(current.result),{characters:unparen(current.result).length});
 add("entire_existing_global22_result_literal",namedGlobal===unparen(global.result),{characters:unparen(global.result).length});
 add("entire_expanded_original21_parent_literal",expandedCurrent===unparen(currentAudit.result),{characters:unparen(currentAudit.result).length});
 add("entire_expanded_global22_parent_literal",expandedGlobal===unparen(globalAudit.result),{characters:unparen(globalAudit.result).length});
 add("entire_new_actual_four_case_expansion_literal",compact(expandLow(namedNew))===compact(expandedNew));
 add("same_canonical_D_global_bound",B.actual.includes("have hD6Actual : columnSum d Z 6 ≤ 9 := hGlobal.2.1 6 h6Z")&&B.actual.includes("hlater hD2 hpal")&&B.actual.includes("have hD6Raw : rawD 6 ≤ 9 := hMap6.symm ▸ hD6Actual"));
 add("same_original_three_step_map",B.actual.includes("have hIter : iterPairs q W 3 = (W + 1, rawD)")&&B.actual.includes("have hm := hContract.2.1.2.2.1 6 h6Z")&&B.actual.includes("change (iterPairs q W 3).2 6 = columnSum d Z 6 at hm"));
 const corePath=Array(18).fill(1),contractPath=[...corePath,1];
 add("core_projection_original_named_type_exact",project(current.result,corePath)==="TerminalFourthNineContract T L W Z p g d");
 add("original_expanded_width_port_exact",compact(project(currentAudit.result,[...contractPath,2,1,2,1]))==="Z = W + 1");
 add("original_expanded_whole_D_map_port_exact",compact(project(currentAudit.result,[...contractPath,2,1,2,2,1]))==="∀ i, i < Z → (iterPairs (columnSum g W) W 3).2 i = columnSum d Z i");
 add("same_rows_and_modes_from_original_flags",B.actual.includes("have hSelected := hOld.1.1")&&B.actual.includes("have hERaw : carry (nextColumns q W) (W + 1) = 0 := hFlags.1")&&B.actual.includes("hFlags.2.1")&&B.actual.includes("have hMatched := hOld.2 hG9 hU13 hG4"));
 add("no_added_D3_D6_or_earliest_input",!p.header.includes("hD3")&&!p.header.includes("hD6")&&!p.header.includes("hFirst"));
 add("four_endpoints_seven_complete_examples",ra.length===5&&aa.length===2&&prints(B.raw).length===3&&prints(B.actual).length===1&&JSON.stringify(prints(B.raw))===JSON.stringify(prints(B.rawAudit))&&JSON.stringify(prints(B.actual))===JSON.stringify(prints(B.actualAudit)));
 add("new_audit_predicate_namespaces_open",B.rawAudit.includes("open P196.Direct196Nongrowth.Earlier000NineThirteenFourSeventhProfiles")&&B.rawAudit.includes("open P196.Direct196Nongrowth.TerminalNineFourSeventhGlobal")&&B.actualAudit.includes("open P196.Direct196Nongrowth.TerminalNineFourSeventhGlobal")&&B.actualAudit.includes("open P196.Direct196Nongrowth.Earlier000NineFourthScalar")&&B.actualAudit.includes("open P196.Direct196Nongrowth.Earlier000SecondColumn"));
 add("no_admissions_new_axioms_or_native_decide",["raw","rawAudit","actual","actualAudit"].every(k=>!/\b(sorry|admit|axiom|native_decide)\b/.test(B[k])));
 return{schema:"p196.incoming-review.g9-global-matched-first.v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_API_COMPARISONS":"COMPARISON_REQUIRES_REVIEW",inputs:"f8a1465b15fb2811f4efadf23f4e8d27dabe310d",passed:checks.filter(x=>x.pass).length,total:checks.length,checks,native_calls:0,lean_parser_calls:0,enumeration_calls:0,candidate_edits:0};
}

