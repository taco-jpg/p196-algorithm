function decls(t){const ms=[...t.matchAll(/^(?:(private|protected|noncomputable)\s+)?(theorem|lemma|abbrev|def|example)\s*([A-Za-z_][A-Za-z0-9_'.]*)?/gm)];return ms.map((m,i)=>{let end=ms[i+1]?.index??t.length;const other=t.slice(m.index,end).search(/^(?:#print|end\s|namespace\s)/m);if(other>=0)end=m.index+other;const raw=t.slice(m.index,end);return{kind:m[2],name:m[2]==="example"?"example":m[3],start:m.index,end,text:raw,header:raw.split(":=")[0].trimEnd(),body:raw.slice(raw.indexOf(":=")+2).trim()};});}
function binderNames(h){const m=h.match(/^(?:private\s+)?theorem\s+\S+/);if(!m)throw Error("theorem header");let p=m[0].length,out=[];while(p<h.length){while(/\s/.test(h[p])&&p<h.length)p++;if(h[p]!== "(")break;let depth=0,start=p;do{if(h[p]==="(")depth++;if(h[p]===")")depth--;p++;}while(depth&&p<h.length);const inner=h.slice(start+1,p-1),colon=inner.indexOf(":");if(colon<0)throw Error("binder colon");out.push(...inner.slice(0,colon).trim().split(/\s+/));}return out;}
function expandText(text,templates){
 function atomAt(t,p){while(/\s/.test(t[p]||"")&&p<t.length)p++;const start=p;if(t[p]==="("){let depth=0;do{if(t[p]==="(")depth++;if(t[p]===")")depth--;p++;}while(depth&&p<t.length);if(depth)throw Error("Unbalanced term");return{arg:t.slice(start,p),end:p};}const m=t.slice(p).match(/^[A-Za-z_][A-Za-z0-9_'.]*|^[0-9]+/);if(!m)throw Error("Missing atom near "+t.slice(p,p+70));return{arg:m[0],end:p+m[0].length};}
 function one(t,name,def){let out="",at=0,scan=0;for(;;){const ix=t.indexOf(name,scan);if(ix<0)break;const before=t[ix-1]||"",after=t[ix+name.length]||"";if(/[A-Za-z0-9_'.]/.test(before)||/[A-Za-z0-9_'.]/.test(after)){scan=ix+name.length;continue;}let p=ix+name.length;const vals=[];for(const _ of def.args){const a=atomAt(t,p);vals.push(a.arg);p=a.end;}const map=Object.fromEntries(def.args.map((v,j)=>[v,"("+vals[j]+")"]));const body=def.body.replace(/\b[A-Za-z_][A-Za-z0-9_]*\b/g,w=>map[w]??w);out+=t.slice(at,ix)+"("+body+")";at=p;scan=p;}return out+t.slice(at);}
 let t=text;for(const [name,def] of Object.entries(templates))t=one(t,name,def);return t;
}
function verifyMatchedReturnPositiveSource(files,H){
 const records=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),check=(id,ok)=>records.push({id,status:ok?"PASS":"FAIL"});
 const M=JSON.parse(files["SOURCE_SCOPE.json"]),I=JSON.parse(files["PUBLIC_INTERFACES.json"]),C=JSON.parse(files["UNEXECUTED_DRAFT_CORRECTIONS.json"]),copies=JSON.parse(files["EXACT_COPY_BINDINGS.json"]),cone=JSON.parse(files["DECLARED_IMPORT_CONE.json"]),templates=JSON.parse(files["LITERAL_EXPANSION_TEMPLATES.json"]).templates;
 const source=files[M.source.file],audit=files[M.audit.file],ps=files["reference/PARENT_SOURCE.lean.txt"],pa=files["reference/PARENT_AUDIT.lean.txt"];
 const S=decls(source),A=decls(audit),PS=decls(ps),PA=decls(pa),pubs=S.filter(d=>!d.text.startsWith("private "));
 function fp(x){return{bytes:x.bytes,sha256:x.sha256,git_blob_sha1:x.git_blob_sha1,mode:x.mode};}
 function parts(d){const cut=d.header.indexOf(" :\n");if(cut<0)throw Error("result separator");return{binders:d.header.slice(d.header.indexOf("\n"),cut),result:d.header.slice(cut+3).trim()};}
 check("whole_source",eq(H.fingerprint(source),fp(M.source)));check("whole_audit",eq(H.fingerprint(audit),fp(M.audit)));
 check("whole_parent_source",eq(H.fingerprint(ps),fp(M.parent.source)));check("whole_parent_audit",eq(H.fingerprint(pa),fp(M.parent.audit)));
 check("whole_parent_readback",eq(H.fingerprint(files["reference/PARENT_SOURCE_READBACK.json"]),M.parent.readback.source_readback));
 check("source_only_status",M.status==="SOURCE_ONLY_UNCOMPILED"&&!M.compiled&&!M.native_acceptance&&M.new_object===null&&!M.control_approval&&M.native_executions===0);
 check("pending_parent_disclosed",M.parent.status==="SOURCE_ONLY_UNCOMPILED_COMPLETE"&&cone.sole_additional_object===null&&!cone.physical_restoration_for_current_attempt);
 check("no_native_authority",cone.native_authority===null&&M.P196==="UNDECIDED");
 check("sole_direct_parent_import",eq(source.split("\n").filter(x=>x.startsWith("import ")),["import NormalSixteenUpperNineMatchedReturn"]));
 check("declared_cone_only",cone.inherited_declared_inputs===67&&cone.declared_total_if_parent_checks===68);
 check("declaration_scope",S.length===15&&pubs.length===3&&A.length===3);
 check("public_arity_vector",eq(pubs.map(x=>binderNames(x.header).length),[20,31,51]));
 for(let i=0;i<3;i++){const x=I.interfaces[i];
  check("source_type_"+i,x.complete_source_type===pubs[i].header);
  check("literal_type_"+i,x.complete_literal_type===A[i].header);
  check("source_arguments_"+i,eq(x.args,binderNames(pubs[i].header)));
  check("literal_arguments_"+i,binderNames(A[i].header).length===x.arity);
  check("source_print_"+i,source.includes("#print axioms "+x.name));
  check("audit_print_"+i,audit.includes("#print axioms literal_"+x.name));
  check("literal_exact_application_"+i,A[i].body==="by\n  exact P196.Research."+M.module+"."+x.name+" "+x.args.join(" "));
 }
 const pActual=PS.find(d=>d.name==="same_u26_nine_one_nine_upper_matched_returns"),pLiteral=PA.find(d=>d.name==="literal_same_u26_nine_one_nine_upper_matched_returns");
 check("actual_source51_telescope",parts(pubs[2]).binders===parts(pActual).binders);
 check("actual_literal51_telescope",parts(A[2]).binders===parts(pLiteral).binders);
 const sPrefix="("+parts(pActual).result+") ∧",aPrefix="("+parts(pLiteral).result+") ∧";
 check("complete_source_parent",parts(pubs[2]).result.startsWith(sPrefix));
 check("complete_literal_parent",parts(A[2]).result.startsWith(aPrefix));
 check("parent_source_result_fingerprint",eq(H.fingerprint(parts(pActual).result),I.retention.complete_source_parent_result));
 check("parent_literal_result_fingerprint",eq(H.fingerprint(parts(pLiteral).result),I.retention.complete_literal_parent_result));
 const tail=parts(pubs[2]).result.slice(sPrefix.length),literalTail=parts(A[2]).result.slice(aPrefix.length);
 check("new_actual_expanded_tail",expandText(tail,templates)===literalTail);
 for(let i=0;i<2;i++)check("generic_literal_full_expansion_"+i,expandText(pubs[i].header.replace("theorem "+pubs[i].name,"theorem literal_"+pubs[i].name),templates)===A[i].header);
 check("actual_parent51_call",pubs[2].body.includes("NormalSixteenUpperNineMatchedReturn."+pActual.name+" "+binderNames(pActual.header).join(" ")));
 check("actual_complete_parent_join",pubs[2].body.includes("refine ⟨previous,?_⟩"));
 check("actual_same_eight_guards",tail.includes("Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 → U 33 = 12 →\n      Q U L 34 = 18 → Q U L 35 = 5 → U 37 = 4 → U 39 = 9 →"));
 check("actual_same_selected_witness",pubs[2].body.includes("previous.2 q30 u31 q32 u33 q34 q35 u37 u39")&&pubs[2].body.includes("exact ⟨j,base,after,returned,next,run,later⟩"));
 check("no_added_actual_premise",M.boundary.additional_actual_public_premises===0);
 for(const x of copies.copies){const before=ps.slice(x.parent_character_offset,x.parent_character_offset+x.characters),after=source.slice(x.current_character_offset,x.current_character_offset+x.characters);
 check("complete_copy_"+x.name,before===after&&eq(H.fingerprint(after),fp(x)));
 check("header_copy_"+x.name,PS.find(d=>d.name===x.name).header===S.find(d=>d.name===x.name).header);}
 check("five_exact_copies",copies.count===5&&copies.copies.length===5);
 let forward=files["history/UNEXECUTED_SOURCE_PREIMAGE.lean.txt"],inverse=source;
 for(const [i,x]of C.operations.entries()){check("draft_unique_before_"+i,forward.split(x.before).length===2);forward=forward.replace(x.before,x.after);}
 for(const [i,x]of [...C.operations].reverse().entries()){check("draft_unique_after_"+i,inverse.split(x.after).length===2);inverse=inverse.replace(x.after,x.before);}
 check("draft_exact_forward",forward===source);check("draft_exact_inverse",inverse===files["history/UNEXECUTED_SOURCE_PREIMAGE.lean.txt"]);
 check("draft_headers_preserved",eq(decls(files["history/UNEXECUTED_SOURCE_PREIMAGE.lean.txt"]).map(d=>d.header),S.map(d=>d.header)));
 const scalar=S.find(d=>d.name==="zero_next_rows_impossible"),same=S.find(d=>d.name==="same_return_next_predecessor_ne_base");
 for(const [label,t]of [["row_state","rows : UpperFourSixRows u0 t0 r0 q0 ah bh ch"],["positive","positive : 1 ≤ base"],["current","current : u0 = base + 9"],["next_value","nextU : u = 2 * base - 1"],["u_cut","(u + a) / 10 = ah"],["t_cut","(t + b) / 10 = bh"],["r_cut","(r + c) / 10 = ch"],["t_low","(t + (t0 + 1) / 10) % 10"],["r_low","(r + (r0 + 1) / 10) % 10"],["conditional_support","nextSupport : q0 = 9 → 9 ≤ q"]])check("scalar_"+label,scalar.header.includes(t));
 check("scalar_ground_only",scalar.body.includes("simp at uHigh tHigh rHigh nextSupport")&&!scalar.body.includes("simp_all"));
 check("strict_room_from_parent",same.body.includes("roomP : i + 1 < W := by omega")&&same.body.includes("roomL : i + 1 < L := by omega"));
 check("reflected_p_zero_derived",same.body.includes("rw [Nat.div_eq_of_lt smallP] at e"));
 check("same_p_growth",same.body.includes("row_grow P W i hP roomP hGrowP")&&same.body.includes("hPU (i + 1) (by omega)"));
 check("same_next_u_equation",same.body.includes("predecessor_sum_value base (P i) (U (i + 1)) pbase emit"));
 check("three_low_carries_derived",["row_low U i","row_low (T U L) i","row_low (R U L) i"].every(t=>same.body.includes(t)));
 check("three_next_stage_equations",["row_ng U L (i + 1) hU roomL hcU","row_ng (T U L) L (i + 1) hT roomL hcT","row_ng (R U L) L (i + 1) hR roomL hcR"].every(t=>same.body.includes(t)));
 check("conditional_future_entry_reused",same.body.includes("futureNext nine")&&same.body.includes("ports.2.2.2.2.2.2"));
 check("same_next_matched_witness",pubs[0].body.includes("obtain ⟨nextBase,bounded,matched,value⟩ := nextMatched")&&pubs[0].body.includes("exact ⟨nextBase,positive,bounded,matched,value⟩"));
 check("zero_next_eliminated",pubs[0].body.includes("simpa only [zero,Nat.add_zero] using value")&&pubs[0].body.includes("noEqual equal"));
 check("same31_arrival_parent",pubs[1].body.includes("same_upper_matched_arrival_returns "+I.interfaces[1].args.join(" ")));
 for(const [label,t]of [["source",source],["audit",audit]])check(label+"_no_placeholder",!/\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b/.test(t));
 return{schema:1,status:records.every(x=>x.status==="PASS")?"PASS":"FAIL",checks:records.length,passed:records.filter(x=>x.status==="PASS").length,failed:records.filter(x=>x.status==="FAIL").length,native_executions:0,author_parent_suite_reruns:0,finite_exploration_runs:0,records};
}
