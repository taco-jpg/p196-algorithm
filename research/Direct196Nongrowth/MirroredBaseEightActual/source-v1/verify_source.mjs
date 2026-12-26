export function verify(files,pin,render) {
  const checks=[];
  const get=p=>typeof files[p]==="string"?files[p]:files[p].content;
  const chk=(id,ok,detail)=>{checks.push({id,pass:!!ok,...(detail===undefined?{}:{detail})});};
  const once=(s,a,b)=>{const k=s.indexOf(a);if(k<0||s.indexOf(a,k+a.length)>=0)throw Error("nonunique replacement: "+a.slice(0,80));return s.slice(0,k)+b+s.slice(k+a.length);};
  const c=JSON.parse(get("CONSTRUCTION.json")),m=JSON.parse(get("ENDPOINTS.json"));
  const old=JSON.parse(get("context/PARENT_ADDITION.json"));
  const core=JSON.parse(get("context/BaseEightReturn.CONSTRUCTION.json"));
  const cm=JSON.parse(get("context/BaseEightReturn.ENDPOINTS.json"));
  const source=get(c.source.path),audit=get("ImportedAudit.lean.txt");
  const parent=get("context/Parent.lean.txt"),parentAudit=get("context/ParentAudit.lean.txt");
  const args="t d L hd hL hp hcU hcT hcR hcQ hcS hcZ hpal";
  const equalPin=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
  const hashEq=(raw,p)=>equalPin(pin(raw),p);
  const typeOf=(s,mark)=>{const at=s.indexOf(mark);if(at<0)throw Error("type marker missing");const start=at+mark.length,end=s.indexOf(" := by\n",start);if(end<0)throw Error("proof marker missing");return s.slice(start,end);};
  const tokens=s=>{let level=0,start=-1,out=[];for(let i=0;i<s.length;i++){if(/\s/.test(s[i])&&level===0){if(start>=0){out.push(s.slice(start,i));start=-1;}}else {if(start<0)start=i;if(s[i]==="(")level++;if(s[i]===")")level--;}}if(start>=0)out.push(s.slice(start));return out;};
  const binders=s=>{const out=[];let level=0,start=0;for(let i=0;i<s.length;i++){if(s[i]==="("){if(level===0)start=i+1;level++;}else if(s[i]===")"){level--;if(level===0){const b=s.slice(start,i),q=b.indexOf(":");if(q>=0)out.push(...b.slice(0,q).trim().split(/\s+/));}}}return out;};
  const norm=s=>s.replace(/\s+/g," ").trim();
  const lex=s=>(s.match(/[\p{L}\p{N}_']+|[^\s]/gu)||[]).join("\u0000");
  chk("source_pin",hashEq(source,c.source));
  chk("audit_pin",hashEq(audit,c.audit));
  chk("metadata_source_pin",equalPin(m.source,c.source));
  chk("metadata_audit_pin",equalPin(m.audit,c.audit));
  chk("exact_parent_source",hashEq(parent,old.source));
  chk("exact_parent_audit",hashEq(parentAudit,old.audit));
  chk("exact_core_source",hashEq(get("context/BaseEightReturn.lean.txt"),core.source));
  chk("exact_core_audit",hashEq(get("context/BaseEightReturnAudit.lean.txt"),core.audit));
  chk("core_metadata_source",equalPin(cm.source,core.source));
  chk("core_metadata_audit",equalPin(cm.audit,core.audit));
  chk("original_13_arguments",c.original_public_arguments===old.original_public_arguments&&binders(c.original_public_arguments).join(" ")===args);
  chk("parent_module_and_name",c.parent_module===old.module&&c.parent_name===old.name);
  chk("literal_imports",source.split("\n").slice(0,2).join("\n")==="import "+old.module+"\nimport "+core.module);
  chk("source_only_metadata",m.status==="SOURCE_ONLY");
  chk("one_endpoint",m.endpoints.length===1&&m.endpoints[0]===c.module+"."+c.name);
  chk("original_opens",c.opens===old.opens);
  chk("literal_whole_parent_type",c.retained_parent_goal===typeOf(parent,"theorem "+old.name+"\n"+old.original_public_arguments+" :\n"));
  chk("literal_expanded_parent_type",c.retained_expanded_parent_goal===typeOf(parentAudit,"example\n"+old.original_public_arguments+" :\n"));
  chk("source_full_type",typeOf(source,"theorem "+c.name+"\n"+c.original_public_arguments+" :\n")==="    ("+c.retained_parent_goal+") ∧\n"+c.added_conclusion);
  chk("audit_full_type",typeOf(audit,"example\n"+c.original_public_arguments+" :\n")==="    ("+c.retained_expanded_parent_goal+") ∧\n"+c.expanded_added_conclusion);
  const rebuilt=render(c,m);
  chk("generator_source_exact",rebuilt.source===source);
  chk("generator_audit_exact",rebuilt.audit===audit);
  chk("native_audit_renderer",m.audit_header+m.type_examples.join("\n")+"\n#print axioms "+c.module+"."+c.name+"\n"===audit);
  chk("trimmed_audit_renderer",m.audit_header+m.type_examples.map(x=>x.trimEnd()).join("\n\n")+"\n\n#print axioms "+c.module+"."+c.name+"\n"===audit);
  chk("example_terminal_lf",m.type_examples.length===1&&m.type_examples[0].endsWith("\n")&&!m.type_examples[0].endsWith("\n\n"));
  chk("audit_direct_application",m.type_examples[0].endsWith("  exact "+c.module+"."+c.name+" "+args+"\n"));
  chk("no_placeholders",!/(?:\bsorry\b|\badmit\b|\bnative_decide\b|^\s*axiom\s)/m.test(source));
  chk("no_public_omega",!/\bomega\b/.test(c.public_proof));
  chk("new_helper_only_Nat_order",c.new_helpers===get("new/strict_of_le_ne.lean.txt")&&c.new_helpers==="private theorem strict_of_le_ne (a b : Nat)\n    (hLe : a≤b) (hNe : a≠b) : a<b := by\n  omega\n\n");
  const qualify=s=>s.replace(/(?<!\.)\bMirroredInletFourRows\b/g,"ElevenFiveFourMirroredNext.MirroredInletFourRows");
  const specV=s=>qualify(s.replace(/\b(a|e|v)\b/g,t=>({a:"(columnSum a A)",e:"(columnSum e E)",v:"(cNext+6)"}[t])));
  const specZ=s=>qualify(s.replace(/\b(a|e|z)\b/g,t=>({a:"(columnSum a A)",e:"(columnSum e E)",z:"(cNext+8)"}[t])));
  chk("core_complete_goal_specialization",c.specialized_core_goal===specV(core.endpoints[0].goal));
  chk("core_complete_expanded_specialization",c.expanded_specialized_core_goal===specV(core.endpoints[0].expanded_goal));
  chk("incoming_complete_goal_specialization",c.specialized_incoming_goal===specZ(core.specialized_incoming_goal));
  chk("incoming_complete_expanded_specialization",c.expanded_specialized_incoming_goal===specZ(core.expanded_specialized_incoming_goal));
  chk("pair_complete_goal_specialization",c.specialized_pair_goal===specZ(core.specialized_range_goal));
  chk("regular_frame_specialization",c.regular_frame===specZ(core.regular_frame));
  chk("exceptional_frame_specialization",c.exceptional_frame===specZ(core.exceptional_frame));
  const guard=(goal,incoming,pair,regular,exceptional)=>
    "(u (cNext+7)=9 → cNext+8<A ∧ cNext+9<A ∧ cNext+9≤selected ∧ ("+goal+") ∧ "+
    "((cNext+9=selected ∧ (Q (cNext+9)=10 ∨ Q (cNext+9)=11 ∨ Q (cNext+9)=14)) ∨ "+
    "(cNext+9<selected ∧ ((("+regular+") ∧ ("+incoming+") ∧ "+
    "(u (cNext+9)=9 → cNext+10<A ∧ cNext+10<selected ∧ ("+pair+"))) ∨ ("+exceptional+")))))";
  chk("complete_guard_contract",lex(c.base_eight_guard)===lex(guard(c.specialized_core_goal,c.specialized_incoming_goal,c.specialized_pair_goal,c.regular_frame,c.exceptional_frame)));
  chk("complete_expanded_guard_contract",lex(c.expanded_base_eight_guard)===lex(guard(c.expanded_specialized_core_goal,c.expanded_specialized_incoming_goal,c.specialized_pair_goal,c.regular_frame,c.exceptional_frame)));
  chk("prior_U12_guard_literal",c.prior_twelve_guard===old.twelve_guard);
  chk("prior_expanded_U12_guard_literal",c.expanded_prior_twelve_guard===old.expanded_twelve_guard);
  chk("guard_reversible_append",once(c.new_guard,"("+old.twelve_guard+") ∧\n       "+c.base_eight_guard,old.twelve_guard)===old.new_guard);
  chk("expanded_guard_reversible_append",once(c.expanded_new_guard,"("+old.expanded_twelve_guard+") ∧\n       "+c.expanded_base_eight_guard,old.expanded_twelve_guard)===old.expanded_new_guard);
  chk("conditional_profile_reversal",once(c.new_conditional_profile,c.new_guard,old.new_guard)===old.new_conditional_profile);
  chk("expanded_conditional_profile_reversal",once(c.expanded_new_conditional_profile,c.expanded_new_guard,old.expanded_new_guard)===old.expanded_new_conditional_profile);
  chk("consequence_reversal",once(c.new_consequence,c.new_conditional_profile,old.new_conditional_profile)===old.new_consequence);
  chk("expanded_consequence_reversal",once(c.expanded_new_consequence,c.expanded_new_conditional_profile,old.expanded_new_conditional_profile)===old.expanded_new_consequence);
  chk("run_field_append_reversal",once(c.new_piece,old.new_consequence+" ∧\n"+c.new_consequence,old.new_consequence)===old.new_piece);
  chk("expanded_run_field_append_reversal",once(c.expanded_new_piece,old.expanded_new_consequence+" ∧\n"+c.expanded_new_consequence,old.expanded_new_consequence)===old.expanded_new_piece);
  chk("added_conclusion_reversal",once(c.added_conclusion,c.new_piece,old.new_piece)===old.added_conclusion);
  chk("expanded_added_conclusion_reversal",once(c.expanded_added_conclusion,c.expanded_new_piece,old.expanded_new_piece)===old.expanded_added_conclusion);

  let expectedPrefix=old.public_proof.slice(0,old.public_proof.indexOf("  intro hFive\n"));
  expectedPrefix=once(expectedPrefix,old.parent_module.split(".").at(-1)+"."+old.parent_name,old.module.split(".").at(-1)+"."+old.name);
  expectedPrefix=once(expectedPrefix,"hEightOneNineFollowing⟩ :=","hEightOneNineFollowing,hEightOneTwelveExit⟩ :=");
  expectedPrefix=once(expectedPrefix,"hEightOneNineFollowing,?_⟩","hEightOneNineFollowing,hEightOneTwelveExit,?_⟩");
  chk("retained_existential_fields_and_parent_call",c.public_proof.startsWith(expectedPrefix));
  let expectedBranch=old.public_proof.slice(old.public_proof.indexOf("  intro hFive\n"),old.public_proof.indexOf("      rcases hCurrentBranch"));
  expectedBranch=once(expectedBranch,"hEightOneNineFollowing hFive","hEightOneTwelveExit hFive");
  chk("unchanged_nested_guards_and_equal_exits",c.public_proof.slice(expectedPrefix.length).startsWith(expectedBranch));
  const proof=c.public_proof;
  chk("same_selected_binding",proof.includes("intro hQFour hQNine selected hSelectedExit hBeforeSelected hUPThirteen"));
  chk("same_x_r_n_binding",proof.includes("let i := ((x+2)+n)")&&!proof.includes("Classical.choose"));
  chk("prior_U9_U12_fields_returned",proof.includes("refine Or.inr ⟨hCurrentBefore,hEightOne,hFollowingNine,hFollowingTwelve,?_⟩"));
  chk("current_equal_exit_returned",proof.includes("· exact Or.inl hAtCurrent"));
  chk("conditional_current_U9_only",proof.includes("intro hUNineAt"));
  chk("same_selected_prefix_copy",proof.includes("have hSelectedData := hSelectedExit"));
  const copiedNames=["reflected_carry","nongrowth_equation","initial_successor_low_two","returned_twelve_room","eight_not_seventeen","nine_not_other","nine_next_ports","selected_nine_is_before"];
  chk("copied_helper_names",JSON.stringify(c.copied_helper_names)===JSON.stringify(copiedNames));
  chk("copied_helper_join",c.copied_helpers===copiedNames.map(n=>get("copied/"+n+".lean.txt")).join(""));
  const hp=JSON.parse(get("context/HELPER_PROVENANCE.json"));
  for(const n of copiedNames) {
    const body=get("copied/"+n+".lean.txt"),entry=hp.entries.find(x=>x.name===n);
    chk("copied_pin_"+n,!!entry&&hashEq(body,entry));
    if(copiedNames.indexOf(n)<5)chk("copied_parent_"+n,parent.includes(body));
  }
  const ancestral=JSON.parse(get("context/ANCESTRAL_RECOVERY.json"));
  const selected=ancestral.file_pins.find(x=>x.path==="copied/selected_nine_is_before.lean.txt");
  chk("selected_helper_exact_prior_custody",ancestral.exact===true&&ancestral.git_blob==="2ca2a4a14ce9f51cd4bc9ee30a01ace63912aa13"&&hashEq(get("copied/selected_nine_is_before.lean.txt"),selected));
  chk("copied_next_ports_type",get("copied/nine_next_ports.lean.txt").includes("(hRows : ElevenFiveFourMirroredNext.MirroredInletFourRows u L p)"));
  chk("original_prefix_identity",proof.includes("[u 0,u 1,u 2,u 3,u 4,u 5]=[1,7,15,11,6,14] := hp"));
  chk("original_low_two_supplier",proof.includes("initial_successor_low_two u L huAdm hL hcU\n          hFirstPrefix.1 hSecondPrefix.1"));
  chk("parent_U9_first_next_allnine",proof.includes("have hNextDetails := hFollowing.2 hUNineAt\n        have hNextAllNine := hNextDetails.1.1"));
  chk("same_next_T_back_field",proof.includes("⟨_hUZ,_hTZ,_hRZ,_hQZ,_hNextUBack,hNextTBack,_hNextRBack,\n          _hNextULow,_hNextTLow,_hNextRLow⟩ := hNextAllNine"));
  chk("first_new_room_from_existing_boundary",proof.includes("returned_twelve_room T A E L (cNext+8)\n          hEA hLE hZRoom hTLowTwo hNextTBack"));
  chk("only_weak_selected_bound_initially",proof.includes("have hPLe : cNext+9≤selected := Nat.succ_le_of_lt hZBefore"));
  chk("canonical_A_admissibility",proof.includes("NormalizationBridge.canonical_admissible (orbit 196 (t-2)) a A ha"));
  chk("canonical_E_admissibility",proof.includes("NormalizationBridge.canonical_admissible (orbit 196 (t-1)) e E he"));
  chk("canonical_U_admissibility",proof.includes("NormalizationBridge.canonical_admissible (orbit 196 t) d L hd"));
  chk("existing_E8_A1_extraction",proof.includes("⟨hEight.2.1,hEight.2.2.1,hEight.2.2.2.1,\n              hEight.2.2.2.2.1⟩"));
  chk("E17_excluded_only_under_E8",proof.includes("(eight_not_seventeen ((columnSum e E) (cNext+6)) hEEight hSeventeen.1)"));
  chk("current_Q_from_same_prefix",proof.includes("hSelectedPrefix (cNext+7) hKToCurrent hCurrentBefore"));
  chk("selected_certificate_all11_fields",proof.includes("⟨_hKLe,_hSelectedWidth,hExitAt,_hExitPrevious,_hExitQLow,_hExitQBack,\n          _hExitSLow,_hExitSBack,_hExitZLow,_hExitZBack,hSelectedPrefix⟩ := hSelectedData"));

  const pointName=core.module.split(".").at(-1)+"."+core.names[0];
  const at=proof.indexOf(pointName+"\n"),end=proof.indexOf("\n        refine ⟨hZRoom",at);
  const supplied=tokens(proof.slice(at+pointName.length,end).trim());
  const wanted=["(columnSum a A)","(columnSum e E)","u","A","E","L","(cNext+6)","haAdm","heAdm","huAdm","hEA","hLE","hag","heg","hae","heu","hCurrentRoom","hEEight","hEBack","hELow","hABase","hALow","hcU","hcT","hcR","hULow","hUBack","hTLow","hTBack","hRLow","hRBack","hQCurrent","hZRoom"];
  chk("core_33_binders",binders(core.endpoints[0].arguments).length===33);
  chk("exact_33_actual_arguments",JSON.stringify(supplied)===JSON.stringify(wanted),supplied.length);
  chk("one_new_core_application",proof.indexOf(pointName,at+pointName.length)===-1);
  chk("whole_core_returned",proof.includes("refine ⟨hZRoom,hFollowingRoom.1,hPLe,hBaseCore,?_⟩"));
  chk("next_selected_equality_arm_explicit",proof.includes("by_cases hAt : cNext+9=selected")&&proof.includes("exact Or.inl ⟨hAt,hAtValues⟩"));
  chk("equal_exit_uses_original_values",proof.includes("rw [hAt]\n            exact hExitAt"));
  chk("strictness_only_after_inequality",proof.includes("have hPBefore := strict_of_le_ne (cNext+9) selected hPLe hAt"));
  chk("next_Q9_from_same_strict_prefix",proof.includes("hSelectedPrefix (cNext+9) hKToP hPBefore"));
  chk("whole_regular_or_exceptional_core",proof.includes("rcases hBaseBranches with ⟨hFrame,hIncomingAt,hPairAt⟩ | hExceptional"));
  chk("same_current_U9_guard_for_core",proof.includes("have hBaseBranches := hBaseCore.2 hUNineAt"));
  chk("incoming_guard_discharged_internally",proof.includes("have hIncomingProfile := hIncomingAt hFollowingRoom.1 hQNext"));
  chk("whole_frame_and_incoming_profile",proof.includes("refine Or.inl ⟨hFrame,hIncomingProfile,?_⟩"));
  chk("future_first_U9_stays_explicit",proof.includes("intro hUFirstNine")&&c.base_eight_guard.includes("(u (cNext+9)=9 → cNext+10<A"));
  chk("incoming_whole_rows_projection",proof.includes("have hFollowingRows := hIncomingProfile.1"));
  chk("actual_next_ports_derived",proof.includes("nine_next_ports u L (cNext+9) hFollowingRows hUFirstNine"));
  chk("second_room_from_existing_boundary",proof.includes("returned_twelve_room T A E L (cNext+9)\n              hEA hLE hFollowingRoom.1 hTLowTwo hTBSecond"));
  chk("pair_guard_exact",proof.includes("have hPair := hPairAt hSecondRoom.1 hUFirstNine"));
  chk("pair_second_allnine_projection",proof.includes("have hSecondAllNine := hPair.1.2.2.1"));
  chk("pair_second_Q_projection",proof.includes("have hQSecond : Q (cNext+10)=9 := hSecondAllNine.2.2.2.1"));
  chk("pair_only_weak_exit_bound_initially",proof.includes("have hSecondLe : cNext+10≤selected := Nat.succ_le_of_lt hPBefore"));
  chk("pair_strictness_from_same_exit",proof.includes("selected_nine_is_before Q (cNext+10) selected\n              hSecondLe hQSecond hExitAt"));
  chk("whole_pair_and_strict_room_returned",proof.includes("exact ⟨hSecondRoom.1,hSecondBefore,hPair⟩"));
  chk("exceptional_A9_branch_returned",proof.endsWith("          · exact Or.inr hExceptional\n"));
  const coord={i:0};
  for(const match of proof.matchAll(/^  let ([a-zA-Z]+) := ([^\n]+)$/gm)) {
    const name=match[1];if(name==="i")continue;
    const expr=match[2].replace(/\b[a-zA-Z]+\b/g,n=>Object.hasOwn(coord,n)?String(coord[n]):"UNKNOWN");
    if(/^[\d()+\s]+$/.test(expr))coord[name]=Function("return ("+expr+");")();
  }
  chk("exact_ancestral_coordinates",JSON.stringify(coord)===JSON.stringify({i:0,j:2,m:3,k:4,p:5,q:6,v:7,s:8,w:9,z:10,y:11,b:12,c:13,cNext:14}),coord);
  chk("first_prefix_offset_is_17",coord.cNext+7-coord.k===17&&proof.includes("have hKToCurrent : k≤cNext+7 := Nat.le_add_right k 17"));
  chk("second_prefix_offset_is_19",coord.cNext+9-coord.k===19&&proof.includes("have hKToP : k≤cNext+9 := Nat.le_add_right k 19"));
  const strip=s=>{
    s=s.trim();let again=true;
    while(again){again=false;if(s[0]==="("){let d=0,end=-1;for(let i=0;i<s.length;i++){if(s[i]==="(")d++;else if(s[i]===")"&&--d===0){end=i;break;}}if(end===s.length-1){s=s.slice(1,-1).trim();again=true;}}
      while(s.startsWith("let ")){const k=s.indexOf("\n");if(k<0)throw Error("multiline let projection");s=s.slice(k+1).trim();again=true;}
    }return s;
  };
  const splitAnd=s=>{s=strip(s);let d=0;for(let i=0;i<s.length;i++){if(s[i]==="(")d++;else if(s[i]===")")d--;else if(s[i]==="∧"&&d===0)return[s.slice(0,i).trim(),s.slice(i+1).trim()];}throw Error("not conjunction: "+s.slice(0,160));};
  const project=(s,path)=>{for(const bit of path)s=splitAnd(s)[bit-1];return strip(s);};
  const allNine=project(core.specialized_range_goal,[1,2,2,1]);
  chk("source_pair_projection_has_same_q",allNine.startsWith("u q=9 ∧ T q=9 ∧ R q=9 ∧ Q q=9 ∧"));
  chk("source_pair_Q_projection_is_field_four",project(allNine,[2,2,2,1])==="Q q=9");
  const pairNext=project(allNine,[2,2,2,2]);
  chk("source_pair_preserves_all_six_next_cuts",norm(pairNext)===norm("carry u (L-(q+1))=1 ∧ carry T (L-(q+1))=0 ∧ carry R (L-(q+1))=1 ∧ carry u (q+1)=0 ∧ carry T (q+1)=1 ∧ carry R (q+1)=0"));
  chk("incoming_whole_profile_begins_with_rows",qualify(strip(core.specialized_incoming_goal)).startsWith("ElevenFiveFourMirroredNext.MirroredInletFourRows u L p ∧"));

  const cpRaw=get("context/BaseEightReturn.SOURCE_PACKET.json"),cp=JSON.parse(cpRaw);
  chk("complete_core_packet_exact",hashEq(cpRaw,{bytes:675984,sha256:"4df36f64bc157d5d92911e2f777fa2903ce3da8684128c9fb60a4bbb4feeb1b3",git_blob:"5b46d650f7dde1b786f4f5f3616f8893870b7560"}));
  chk("core_packet_19_files",Object.keys(cp.files).length===19);
  for(const [path,file] of Object.entries(cp.files))chk("core_packet_file_"+path,hashEq(file.content,file));
  chk("core_construction_from_packet",cp.files["CONSTRUCTION.json"].content===get("context/BaseEightReturn.CONSTRUCTION.json"));
  chk("core_source_from_packet",cp.files[core.source.path].content===get("context/BaseEightReturn.lean.txt"));
  chk("core_audit_from_packet",cp.files["ImportedAudit.lean.txt"].content===get("context/BaseEightReturnAudit.lean.txt"));
  chk("core_metadata_from_packet",cp.files["ENDPOINTS.json"].content===get("context/BaseEightReturn.ENDPOINTS.json"));
  const pmRaw=get("context/PARENT_BOUNDED_MANIFEST.json"),pm=JSON.parse(pmRaw);
  chk("parent_bounded_manifest_exact",hashEq(pmRaw,{bytes:9973,sha256:"b387e8238b92f9377afc3abdf4a9f9011128c29c22578a3972e22486b2d34108",git_blob:"0b92cee59051175a2e1c4ab6bf4ac347f41ed62d"}));
  chk("parent_full_packet_identity",equalPin(pm.full_packet,{bytes:14184349,sha256:"36d82d8c1e71e69a6d33100344c11cf7fe582aa0b584151ab1ea437fbfa60f41",git_blob:"e451d75215ac0646b416179ff9d412249df76288"}));
  chk("parent_nine_part_readbacks_recorded",pm.parts.length===9&&pm.parts.every(x=>x.full_raw_readback_exact===true&&x.created_sha===x.git_blob)&&pm.parts.reduce((a,x)=>a+x.bytes,0)===pm.full_packet.bytes);
  const pf=JSON.parse(get("context/PARENT_FILE_MANIFEST.json"));
  chk("parent_26_file_identity_manifest",Object.keys(pf).length===26);
  chk("parent_source_manifest_binding",hashEq(parent,pf[old.source.path]));
  chk("parent_audit_manifest_binding",hashEq(parentAudit,pf["ImportedAudit.lean.txt"]));
  for(const name of copiedNames.slice(0,5))chk("parent_copied_file_pin_"+name,hashEq(get("copied/"+name+".lean.txt"),pf["copied/"+name+".lean.txt"]));
  const balanced=s=>{const stack=[];for(const ch of s){if(ch==="("||ch==="⟨")stack.push(ch);else if(ch===")"||ch==="⟩"){if(stack.pop()!==(ch===")"?"(":"⟨"))return false;}}return stack.length===0;};
  chk("source_delimiter_balance",balanced(source));
  chk("audit_delimiter_balance",balanced(audit));
  chk("no_selected_rebinding",!/\b(let|have)\s+selected\s*(?::|=)/.test(proof));
  chk("no_new_selected_witness",!proof.includes("∃ selected")&&!proof.includes("choose selected"));
  chk("all_current_and_future_cuts_are_actual",!/\b(eta|theta|phi|epsilon)\s*:\s*Nat/.test(c.original_public_arguments));
  chk("source_claims_pending",m.status==="SOURCE_ONLY"&&cp.status.startsWith("SOURCE_ONLY;"));

  const findings=[
    "The entire immediate actual U12 parent and its fully expanded type are literal first conjuncts.",
    "All original 13 actual arguments, selected x/r/n witnesses, guards, and equality exits are preserved.",
    "Both the current U9 field and the current U12 short-exit field remain separate retained consequences.",
    "The new branch starts only under the same current U9 guard at cNext+7.",
    "The earlier U9 following result gives all9 at z=cNext+8 and actual reflected T carry zero at z+1.",
    "The exact original prefix yields T low carry two equal to one; with L=A+2, the unchanged room helper derives z+1<A.",
    "The new p=cNext+9 is initially only at most selected, so the equality-exit branch is retained explicitly.",
    "Only p<selected supplies Q p=9 from the existing selected first-exit certificate.",
    "The physical base8 supplier receives exactly its original 33 arguments, all derived from the same retained rows.",
    "The whole physical supplier result, including the complete base1 input and five correlated U9 successors, is returned.",
    "The regular base8 A frame retains both E8 and E17 possibilities; the exact E8/A9 mismatch stays a separate arm.",
    "The regular strict branch invokes the complete bounded-base incoming endpoint with internally supplied room and Q9.",
    "The incoming result keeps all four U/T/R rows, seven E rows, all A-offset families, and its conditional U9 profile.",
    "The further first-U9 premise at p remains an explicit conclusion-side guard and is never inferred from carry repetition.",
    "Under that guard the incoming point profile supplies the actual next T-back zero, deriving the second room p+1<A.",
    "The complete existing bounded pair is reused with that room and guard; no scalar or transport proof is duplicated.",
    "The pair's second all9 profile is at p+1, and its exact Q field contradicts only equality with the same non9 selected exit.",
    "The resulting p+1<selected is therefore internal; no new future-room or selected-position premise is added.",
    "Relative to i=(x+2)+n, current is i+21, regular frame is i+22, incoming column is i+23, and pair terminal is i+24.",
    "All eight copied helper bodies bind to exact earlier custody; the sole new helper is elementary Nat order.",
    "Both audit renderers produce the complete full1 audit with the same terminal-LF envelope.",
    "This is source construction and executed JavaScript checking only; Lean/native acceptance and recurrence remain unclaimed."
  ];
  return {schema:"p196-author-source-review-v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",kind:"author static/source/API checks; no Lean execution",module:c.module,full_endpoints:1,checks,check_count:checks.length,findings,findings_count:findings.length,source:c.source,audit:c.audit,native_execution:false,assignment_search:false};
}
