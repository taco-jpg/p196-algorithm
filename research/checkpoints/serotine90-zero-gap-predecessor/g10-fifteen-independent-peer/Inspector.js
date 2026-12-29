function inspectG10FifteenIndependent(I,H) {
 const checks=[],ck=(name,pass,detail)=>checks.push({name,pass:!!pass,detail}),B=k=>I.bodies[k].body;
 function header(s,n){const st=s.indexOf("theorem "+n),a=st+("theorem "+n).length,b=s.indexOf(" := by\n",a);if(st<0||b<0)throw Error(n);return s.slice(a,b);}
 function split(h){let d=0;for(let i=0;i<h.length;i++){if("([{".includes(h[i]))d++;if(")]}".includes(h[i]))d--;if(h[i]===":"&&d===0)return{params:h.slice(0,i).trimEnd(),result:h.slice(i+1)};}throw Error("type");}
 function arity(h){const p=split(h).params;let d=0,st=0,n=0;for(let i=0;i<p.length;i++){if(p[i]==="("){if(d===0)st=i+1;d++;}else if(p[i]===")"){d--;if(d===0)n+=p.slice(st,i).split(":")[0].trim().split(/\s+/).length;}}return n;}
 function def(s,n){const st=s.indexOf("def "+n+" "),a=s.indexOf(": Prop :=",st)+": Prop :=".length,b=s.indexOf("\n\n",a);if(st<0||a<9||b<0)throw Error("def "+n);return s.slice(a,b).trim();}
 function examples(s){const ans=[];let p=0;while(true){const st=s.indexOf("\nexample",p);if(st<0)break;const a=st+8,m=/ :=(?: by)?\n/.exec(s.slice(a));if(!m)throw Error("audit");const b=a+m.index;ans.push(s.slice(a,b));p=b+m[0].length;}return ans;}

 function topAnd(s){s=s.trim();let d=0;for(let i=0;i<s.length;i++){if("([{".includes(s[i]))d++;if(")]}".includes(s[i]))d--;if(s[i]==="∧"&&d===0)return[s.slice(0,i).trim(),s.slice(i+1).trim()];}throw Error("top conjunction");}
 function oneOuter(s){s=s.trim();if(!s.startsWith("(")||!s.endsWith(")"))throw Error("outer");return s.slice(1,-1).trim();}
 function proof(s,n){const h=header(s,n),a=s.indexOf("theorem "+n)+("theorem "+n).length+h.length+" := by\n".length,t=s.slice(a),e=t.search(/\n(?:private theorem |theorem |#print axioms|end )/);return e<0?t:t.slice(0,e);}

 ck("whole_inputs_hashes",Object.values(I.bodies).every(x=>{const h=H(x.body);return h.git_blob===x.identity.git_blob&&h.sha256===x.identity.sha256&&h.bytes===x.identity.bytes;}),"Independent exact readbacks.");
 const raw=B("raw"),terminal=B("terminal"),actual=B("actual"),rawAudit=examples(B("raw_audit"));
 const fifth=def(B("ranges"),"TenElevenFifthResult").replace(/\bg3\b/g,"10").replace(/\bg4\b/g,"15");
 ck("four_raw_audit_examples",rawAudit.length===4,"Complete expected imported contracts.");
 for(let i=0;i<I.raw_contracts.length;i++){
  const c=I.raw_contracts[i],h=header(raw,c.name),expanded=h.split("TenElevenFifthResult u L 10 15").join("("+fifth+")");
  ck("full_raw_contract_"+c.name,arity(h)===c.count&&rawAudit[i]===expanded,{inputs:arity(h),expected:c.count});
  ck("raw_public_solver0_"+c.name,!/\bomega\b/.test(proof(raw,c.name)),"Only small private helpers.");
 }
 const tn=I.terminal_contract.name,th=header(terminal,tn),ta=examples(B("terminal_audit"));
 ck("full_terminal12",arity(th)===12&&ta.length===1&&ta[0]===th,"Same G row, physical100 and lowD4.");
 ck("terminal_public_solver0",!/\bomega\b/.test(proof(terminal,tn)),"Existing scalar APIs used directly.");
 const an=I.actual_contract.name,ah=header(actual,an),at=split(ah),pt=split(header(B("parent"),I.parent_contract)),ac=topAnd(at.result);
 ck("original23_inputs_literal",arity(ah)===23&&at.params===pt.params,"Full original header, no addedD4 or age.");
 ck("entire_named_parent_literal",oneOuter(ac[0])===pt.result.trim(),{characters:pt.result.trim().length,expected:5865});
 ck("only_new_G15_implication",ac[1]==="(columnSum g W 3 = 10 → columnSum g W 4 ≠ 15)","No whole G10/P196 closure.");
 const aa=examples(B("actual_audit")),pa=examples(B("parent_audit"));
 ck("full_actual_audit23",aa.length===1&&arity(aa[0])===23&&split(aa[0]).params===at.params,"Complete expanded imported contract.");
 const ae=topAnd(split(aa[0]).result),pe=split(pa[0]).result.trim();
 ck("entire_expanded_parent_literal",oneOuter(ae[0])===pe,{characters:pe.length,expected:28613});
 ck("expanded_new_result_literal",ae[1]===ac[1],"Same final guard.");
 ck("actual_public_solver0",!/\bomega\b/.test(proof(actual,an)),"Derived widths use existing numeric inequalities.");

 const ap=proof(actual,an),tp=proof(terminal,tn);
 ck("same_single_ancestor_tuple",ap.includes("obtain ⟨a, K, e, J, ancestorB, H, hSame, hGrow⟩ := hStrong.2")&&ap.includes("hSame.2 hCase")&&ap.includes("hSame.1.1"),"Original strongest witness only.");
 ck("existing_A8_lower_api",B("lower").includes("theorem physical_eleven_ancestor_sixth_lower")&&arity(header(B("lower"),"physical_eleven_ancestor_sixth_lower"))===11&&ap.includes("hK6 hFifth.2.1"),"Same U4=11 lower, exact full11 order.");
 ck("A8_supplier_peer_bound",JSON.parse(B("lower_peer")).selection.raw===I.bodies.lower.identity.git_blob,"Canonical source/API peer reused, no native acceptance inferred.");
 ck("no_A8_reproof",!raw.includes("theorem physical_eleven_ancestor_sixth_lower")&&ap.includes("hP hLower.2.2"),"Consume the existing lower7 result.");
 ck("same_original_U_to_G",ap.includes("hPrevious.1.1.1.2.1 5 h5W")&&ap.includes("hMapG5.symm.trans hG5Raw")&&ap.includes("have hWL : W = L := hPrevious.1.1.1.1"),"Whole original map and equal widths.");
 ck("same_original_terminal_map",ap.includes("hPrevious.2.1.2.2.1 4 h4Z")&&ap.includes("hIterD")&&ap.includes("hGMode hERaw hBRaw hD4Raw"),"Same G/E/B/D rows, no carry replacement.");
 ck("D4_inherited_output",ap.includes("have hLow4 : columnSum d Z 4 ≤ 9 := hBase.2.2.2.2.1")&&!at.params.includes("hD4"),"No added actual D4 premise.");
 ck("G2_nine_reused",ap.includes("have hG2 : columnSum g W 2 = 9 := hPrevious.2.2"),"Existing exact same-G conclusion.");
 ck("sixth_three_rows_saved",raw.includes("have hSaved := hP")&&raw.includes("exact ⟨hSaved, zero_one_zero_sixth_nines"),"Whole old fifth contract is retained.");
 ck("sixth_R_ordinary_zero",raw.includes("have hRL5 : carry r 5 = 0")&&raw.includes("hCG : g 5 = r 5 % 10 +"),"The G10/R4=7 carry is0, not the G11 mode.");
 ck("original_fifth_numeric_conclusion",raw.includes("a = 11 ∧ b = 3 ∧ c = 7 ∧ x = 0 ∧ y = 1 ∧ z = 0"),"Matched reflected fifth010.");
 ck("exact_sixth_nines_conclusion",raw.includes("a = 9 ∧ b = 9 ∧ c = 9 ∧ x = 0 ∧ y = 1 ∧ z = 0 ∧ g = 18"),"The U5>=7 edge is preserved and excludes a<=8.");
 ck("existing_terminal_low_scalar",tp.includes("ten_six_terminal_low_reverse_zero")&&B("terminal_supplier").includes("theorem ten_six_terminal_low_reverse_zero"),"Existing public b=14+y/D4low scalar.");
 const macros=[...terminal.matchAll(/savedTerminalSix\[([a-z_]+)\]/g)].map(x=>x[1]);
 ck("all_exact_private_helpers_exist",macros.every(n=>B("terminal_supplier").includes("private theorem "+n+" ")),{names:[...new Set(macros)]});
 ck("terminal_E_width_shift",tp.includes("carry e ((N + 1) - 5)")&&tp.includes("folded_carry_transition e (N + 1) 5 h5E"),"Eback5 means(N+1)-5, used at source column5.");
 ck("contradictory_same_E5",tp.includes("hE5Upper : e 5 ≤ 9")&&tp.includes("hE5 : e 5 = 15")&&tp.includes("hE5 ▸ hE5Upper"),"One E row and one active column.");

 let rebuilt=B("original_terminal"),inverse=terminal,patchCounts=[];
 for(const p of I.hygiene_patches){patchCounts.push(rebuilt.split(p.old).length-1);rebuilt=rebuilt.split(p.old).join(p.new);}
 for(const p of I.hygiene_patches.slice().reverse())inverse=inverse.split(p.new).join(p.old);
 ck("three_hygiene_occurrences",patchCounts.length===3&&patchCounts.every(x=>x===1),"Construction cleanup only; no measured compiler failure.");
 ck("exact_hygiene_forward_inverse",rebuilt===terminal&&inverse===B("original_terminal"),"Only duplicate simp-list items removed.");
 ck("terminal_header_unchanged",header(B("original_terminal"),tn)===th,"No public or mathematical premise change.");
 const selectionMap={raw:"raw",raw_audit:"rawAudit",terminal:"terminal",terminal_audit:"terminalAudit",actual:"actual",actual_audit:"actualAudit"};
 ck("selected_author_binding_exact",Object.entries(selectionMap).every(([k,a])=>I.bodies[k].identity.git_blob===I.author_selected_identities[a].computed_git_blob&&I.bodies[k].identity.sha256===I.author_selected_identities[a].sha256),"Independently fetched selected bodies.");
 ck("six_public_endpoints",["raw","terminal","actual"].reduce((n,k)=>n+(B(k).match(/^theorem /gm)||[]).length,0)===6,"4+1+1 endpoints.");
 ck("no_proof_holes_or_new_axioms",Object.keys(selectionMap).every(k=>!/(?:^|\n)\s*(?:axiom |admit\b)|\bsorry\b/.test(B(k))),"No sorry/admit or new axiom.");
 ck("prior_parent_peer_reused",I.prior_parent_peer.git_blob==="fc90d8f553cba251b958d89ef8acb3b2f0ae3dcd","Existing45/45 G12 review is not replayed.");
 ck("no_native_parser_or_author_replay",I.independent_native_calls===0&&I.lean_parser_calls===0&&I.author_inspector_replays===0&&I.enumeration_calls===0,"Source/API only.");
 return{schema:"p196.native-route.g10-fifteen-independent-first.v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_API_COMPARISON_ONLY":"FAIL",checks,passed:checks.filter(x=>x.pass).length,total:checks.length,inputs:H(JSON.stringify(I,null,2)+"\n"),native_calls:0,lean_parser_calls:0,author_inspector_replays:0,enumeration_calls:0};
}
