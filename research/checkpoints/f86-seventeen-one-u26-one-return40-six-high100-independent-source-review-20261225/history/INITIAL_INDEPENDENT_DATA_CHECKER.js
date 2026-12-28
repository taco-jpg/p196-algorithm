
function norm(s){return s.replace(/\s+/g," ").trim();}
function outer(s){s=s.trim();while(s[0]==="("&&s.at(-1)===")"){let d=0,whole=true;for(let i=0;i<s.length;i++){d+=(s[i]==="(")-(s[i]===")");if(d===0&&i<s.length-1){whole=false;break;}}if(!whole)break;s=s.slice(1,-1).trim();}return s;}
function split(s,sep){let d=0,start=0,a=[];for(let i=0;i<s.length;i++){d+="([{".includes(s[i])-")]}".includes(s[i]);if(d===0&&s[i]===sep){a.push(s.slice(start,i).trim());start=i+1;}}a.push(s.slice(start).trim());return a;}
function header(text,name){let start=text.indexOf("theorem "+name);if(start<0)throw Error("Missing theorem "+name);const end=text.indexOf(" :=",start);if(end<0)throw Error("Missing proof");return text.slice(start,end).trimEnd();}
function parseHeader(text,name){const h=header(text,name),tail=h.slice(("theorem "+name).length);let pos=0,a=[];while(pos<tail.length){while(pos<tail.length&&/\s/.test(tail[pos]))pos++;if(tail[pos]!=="(")break;let start=pos,d=0;do{d+=(tail[pos]==="(")-(tail[pos]===")");pos++;}while(d&&pos<tail.length);const v=tail.slice(start+1,pos-1),k=v.indexOf(":");for(const n of v.slice(0,k).trim().split(/\s+/))a.push([n,v.slice(k+1).trim()]);}return{header:h,args:a,telescope:tail.slice(0,pos),body:tail.slice(pos).trim().slice(1).trim()};}
function canonicalType(s,indexSubstitution=false){
 if(s.trim().startsWith("∀"))s=s.replace(/\b(?:i|j)\b/g,"_bound");
 if(indexSubstitution)s=s.replace(/\bi\b/g,"49");
 s=s.replace(/\bQ\s+U\s+L\b/g,"(nextColumns (nextColumns (nextColumns U L) L) L)").replace(/\bR\s+U\s+L\b/g,"(nextColumns (nextColumns U L) L)").replace(/\bT\s+U\s+L\b/g,"(nextColumns U L)").replace(/\b49\s*\+\s*1\b/g,"50");
 const tok=s.match(/[A-Za-z_][A-Za-z_0-9.]*|[0-9]+|[^\s]/gu)||[];let pos=0;
 function seq(close){const a=[];while(pos<tok.length){const x=tok[pos++];if(x===close)return a.length===1?a[0]:a;if(x==="(")a.push(seq(")"));else a.push(x);}if(close)throw Error("Unbalanced type");return a.length===1?a[0]:a;}return seq(null);
}
function checkActual50Source(F,H){
 const records=[],j=n=>JSON.parse(F[n]),eq=(name,a,b)=>records.push({name,passed:a===b,actual:H.fingerprint(a),expected:H.fingerprint(b)}),ck=(name,a,b=true)=>records.push({name,passed:H.canon(a)===H.canon(b),actual:a,expected:b});
 const name="same_u26_one_return40_six_high100_excluded",pn="same_u26_one_return40_sevenrows49",sn="same_actual_head_six_high100_excluded";
 const s=F["SeventeenOneU26OneReturn40SixHigh100Exclusion.lean"],a=F["SeventeenOneU26OneReturn40SixHigh100ExclusionAudit.lean"],ps=F["reference/ParentSevenRows49.lean"],pa=F["reference/ParentSevenRows49Audit.lean"],supplier=F["reference/SixHigh100SamePredecessorExclusion.lean"];
 const c=parseHeader(s,name),ca=parseHeader(a,"literal_"+name),p=parseHeader(ps,pn),pal=parseHeader(pa,"literal_"+pn),su=parseHeader(supplier,sn);
 const t=j("PUBLIC_TYPES.json"),pt=j("reference/PARENT_PUBLIC_TYPES.json"),scope=j("SOURCE_SCOPE.json"),dep=j("CURRENT_DEPENDENCY_SELECTION.json"),binding=j("ACTUAL_42_ARGUMENT_BINDING.json"),ret=j("PARENT_CONCLUSION_PRESERVATION.json"),native=j("reference/PARENT_LEAN_VERIFICATION.json");
 const cg=split(c.body,"→"),pg=split(p.body,"→"),ag=split(ca.body,"→"),pag=split(pal.body,"→"),cgParts=split(outer(cg.at(-1)),"∧"),agParts=split(outer(ag.at(-1)),"∧"),pParts=split(outer(pg.at(-1)),"∧");
 ck("current.source_pin",H.fingerprint(s),scope.source);ck("current.audit_pin",H.fingerprint(a),scope.literal_audit);
 eq("current.source_header_metadata",c.header,t.complete_source_header.trimEnd());eq("current.audit_header_metadata",ca.header,t.complete_literal_audit_header.trimEnd());
 eq("parent.source_header_metadata",p.header,pt.complete_source_header.trimEnd());eq("parent.audit_header_metadata",pal.header,pt.complete_literal_audit_header.trimEnd());
 ck("boundary.current_arguments",c.args.length,50);ck("boundary.parent_arguments",p.args.length,50);ck("boundary.audit_arguments",ca.args.length,50);
 eq("boundary.parent_telescope_byte_exact",c.telescope,p.telescope);eq("boundary.audit_telescope_byte_exact",ca.telescope,pal.telescope);
 ck("boundary.names_metadata",c.args.map(x=>x[0]),t.actual_parameters);
 for(let i=0;i<c.args.length;i++)ck("boundary.same_parameter_type."+c.args[i][0],c.args[i],p.args[i]);
 ck("boundary.returned_guard_count",cg.length-1,12);ck("boundary.audit_guard_count",ag.length-1,12);
 ck("boundary.source_guards_exact",cg.slice(0,-1),pg.slice(0,-1));ck("boundary.audit_guards_exact",ag.slice(0,-1),pag.slice(0,-1));
 ck("retention.source_two_conjuncts",cgParts.length,2);ck("retention.audit_two_conjuncts",agParts.length,2);
 eq("retention.whole_parent_source_first",outer(cgParts[0]),outer(pg.at(-1)));eq("retention.whole_parent_literal_first",outer(agParts[0]),outer(pag.at(-1)));
 eq("retention.source_declared_parent",outer(cgParts[0]),outer(ret.whole_source_goal));eq("retention.literal_declared_parent",outer(agParts[0]),outer(ret.whole_literal_audit_goal));
 const expectedAppendix="Q U L 42=15 → Q U L 44=15 → U 46=4 → U 49≠7 ∧ (Q U L 48=3 → Q U L 49≠6)";
 eq("result.exact_three_guard_appendix",norm(outer(cgParts[1])),norm(expectedAppendix));eq("result.audit_same_appendix",norm(outer(agParts[1])),norm(expectedAppendix));
 ck("boundary.new_caller_premises",t.new_caller_premises,[]);ck("boundary.scope_new_parameters",scope.new_public_parameters,0);
 ck("imports.current_exact",[...s.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["SeventeenOneU26OneReturn40SevenRows49","SixHigh100SamePredecessorExclusion"]);
 ck("imports.audit_exact",[...a.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["SeventeenOneU26OneReturn40SixHigh100Exclusion"]);
 const proof=s.slice(s.indexOf(" := by",s.indexOf("theorem "+name))+8,s.indexOf("\n#print axioms",s.indexOf("theorem "+name))).trimStart();
 eq("proof.whole_frozen_binding",proof.trim(),binding.source_proof.trim());
 const parentFull="P196.Research.SeventeenOneU26OneReturn40SevenRows49."+pn,call42="P196.Research.SixHigh100SamePredecessorExclusion."+sn;
 const parentArgs=proof.slice(proof.indexOf(parentFull)+parentFull.length,proof.indexOf("\n  refine")).trim().split(/\s+/);
 const guards=["h28","h29","h31","hP31","h32","hQ32","h33","h35","hQ35","hQ36","hQ37","hQ40"];
 ck("proof.complete_parent_application62",parentArgs,p.args.map(x=>x[0]).concat(guards));
 const app42=proof.slice(proof.indexOf(call42)+call42.length,proof.indexOf("\n      · exact",proof.indexOf(call42))).trim().split(/\s+/);
 ck("supplier.actual42_count",app42.length,42);ck("supplier.formal42_count",su.args.length,42);ck("supplier.exact42_actuals",app42,binding.arguments);
 ck("proof.same_witness_prefix",app42.slice(0,7),["A","P","U","V","W","L","49"]);
 const guarded48=split(outer(pParts[0]),"∧")[1],a48=split(outer(split(outer(guarded48),"→").at(-1)),"∧"),a49=split(outer(split(outer(pParts[1]),"→").at(-1)),"∧");
 eq("projection.previous_one_two.width50",norm(a48[0]),"50≤V");
 eq("projection.previous_one_two.lowP49",norm(a48[3]),"carry P 49=0");
 ck("projection.current49_arity",a49.length,8);
 const sides=split(outer(a49[6]),"∨"),left=split(outer(sides[0]),"∧"),right=split(outer(sides[1]),"∧"),lrows=split(outer(left[4]),"∨"),rrows=split(outer(right[4]),"∨"),seven=split(outer(lrows[1]),"∧"),future=split(outer(a49[5]),"∨"),q6future=split(outer(future[1]),"∧");
 ck("rows.two_Q48_branches",sides.length,2);ck("rows.left_four",lrows.length,4);ck("rows.right_three",rrows.length,3);
 ck("rows.left_U_values",lrows.map(x=>norm(split(outer(x),"∧")[0])),["U 49=6","U 49=7","U 49=8","U 49=8"]);
 ck("rows.right_U_values",rrows.map(x=>norm(split(outer(x),"∧")[0])),["U 49=10","U 49=10","U 49=11"]);
 ck("rows.left_Q_values",lrows.map(x=>norm(split(outer(x),"∧")[3])),["Q U L 49=1","Q U L 49=6","Q U L 49=10","Q U L 49=15"]);
 ck("rows.selected_U7_arity",seven.length,8);
 ck("rows.lowUTR50_011",left.slice(1,4).map(norm),["carry U 50=0","carry (T U L) 50=1","carry (R U L) 50=1"]);
 ck("rows.reflectedUTR50_100",seven.slice(5).map(norm),["carry U (L-50)=1","carry (T U L) (L-50)=0","carry (R U L) (L-50)=0"]);
 ck("future.Q49_values",future.map(x=>norm(split(outer(x),"∧")[0])),["Q U L 49=1","Q U L 49=6","Q U L 49=10","Q U L 49=15"]);
 eq("future.Q6_forces_lowB50",norm(q6future[2]),"carry (nextColumns (Q U L) L) 50=1");
 ck("proof.width_derived_from_V50",proof.includes("have hi : 49 + 1 < W := by\n    rw [hWV]\n    exact Nat.lt_succ_of_le v50"));
 ck("proof.exact_row48_projections",proof.includes("previous.1.2 q4215 q4415 u4")&&proof.includes("prior48.2.2.2.1"));
 ck("proof.exact_row49_projection",proof.includes("previous.2 q4215 q4415 u4"));
 ck("proof.future_Q6_projection",proof.includes("· exact h.2.2"));
 ck("proof.conditional_other_branch_contradiction",proof.includes("(by decide : (3 : Nat) ≠ 12) (q3.symm.trans q12)"));
 const context=Object.fromEntries(c.args);Object.assign(context,{hi:"49 + 1 < W",ps:seven[4],pl49:a48[3],q6:seven[3],ul50:left[1],tl50:left[2],rl50:left[3],uh50:seven[5],th50:seven[6],rh50:seven[7],bl50:q6future[2],cl50:a49[2],bh50:a49[3],ch50:a49[4]});
 const interfaceRows=[];
 for(let i=0;i<42;i++){const [formal,type]=su.args[i],actual=app42[i],actualType=actual==="49"?"Nat":context[actual];if(actualType===undefined)throw Error("Missing actual type "+actual);const expected=canonicalType(type,true),actualNorm=canonicalType(actualType,false);ck("supplier42.type."+String(i+1).padStart(2,"0")+"."+formal,actualNorm,expected);interfaceRows.push({position:i+1,formal,formal_type:type,actual,derived_actual_type:actualType,normalizations:["exact T/R/Q abbreviation unfolding","bound-index alpha renaming","49+1=50","redundant singleton parentheses"]});}
 const defs=F["shared/SeventeenOneHistory24.lean"];
 for(const line of ["abbrev T (U : Nat → Nat) (L : Nat) := nextColumns U L","abbrev R (U : Nat → Nat) (L : Nat) := nextColumns (T U L) L","abbrev Q (U : Nat → Nat) (L : Nat) := nextColumns (R U L) L"])ck("shared_definition."+line.slice(7,8),defs.split(line).length-1,1);
 ck("shared_definition.exact_saved_source",H.fingerprint(defs).sha256,"d62ca0f11ab72ae2a5e2339ba539e923dc79cc3b911cee6a7e347877b8f9c288");
 ck("supplier.head_is_derived_internally",supplier.includes("have hP0 : P 0=10 := by")&&!su.args.some(x=>x[0]==="hP0"));
 ck("source.no_new_private_declarations",[...s.matchAll(/^private theorem /gm)].length,0);
 const auditCall=a.slice(a.indexOf(" :=",a.indexOf("theorem literal_"+name))+3,a.indexOf("\n#print axioms")).trim().split(/\s+/);
 ck("audit.complete50_application",auditCall,[t.endpoint,...c.args.map(x=>x[0])]);
 ck("axioms.source_query",s.includes("#print axioms "+name));ck("axioms.literal_query",a.includes("#print axioms literal_"+name));
 for(const[label,text]of[["source",s],["audit",a]])for(const word of ["sorry","admit","axiom"])ck(label+".no_unchecked_"+word,new RegExp("\\b"+word+"\\b").test(text.replaceAll("#print axioms","")),false);
 ck("parent.saved_native_status",native.status,"PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT");
 ck("parent.source_receipt_pin",H.fingerprint(ps),native.source);ck("parent.audit_receipt_pin",H.fingerprint(pa),native.audit);
 ck("parent.saved_stage_returncodes",native.stages.map(x=>x.returncode),[0,0,0]);
 ck("qualification.current_uncompiled",scope.status,"SOURCE_ONLY_UNCOMPILED");ck("qualification.compiler_closure_pending",dep.complete_compiler_closure_ready,false);
 ck("qualification.supplier42_pending",dep.current_source_selections.find(x=>x.module==="SixHigh100SamePredecessorExclusion").status,"SOURCE_ONLY_UNCOMPILED");
 ck("qualification.SixPort_replacement_pending",dep.current_source_selections.find(x=>x.module==="Return40SixPortScalars").status,"NEW_REPLACEMENT_SOURCE_ONLY_UNCOMPILED");
 ck("qualification.SixFifteen_incomplete",dep.current_source_selections.find(x=>x.module==="SixFifteenFutureReturn").status,"COMPILE_PASS_REPLAY_INCOMPLETE");
 ck("qualification.no_source_native",scope.native_executions,0);ck("qualification.no_historical_suite",scope.historical_checker_reruns,0);
 ck("qualification.not_global_closure",scope.full_selected_branch_closure,false);
 const ar=j("AUTHOR_DATA_REPORT.json");ck("saved_author_report.checks",ar.checks,62);ck("saved_author_report.failures",ar.failures,0);
 return {schema:1,status:records.every(x=>x.passed)?"PASS_INDEPENDENT_STATIC_SOURCE_DATA":"FAIL_INDEPENDENT_STATIC_SOURCE_DATA",checks:records.length,failures:records.filter(x=>!x.passed).length,records,interfaceRows,source_header:c.header,literal_header:ca.header,parent_source_header:p.header,parent_literal_header:pal.header,projection_witnesses:{prior48:a48,current49:a49,selected_row7:seven,future_q6:q6future},author_checker_executions:0,Lean_executions:0,scope:"Source-only exact boundary, retained conclusion, same-witness application, and current dependency qualifications."};
}
