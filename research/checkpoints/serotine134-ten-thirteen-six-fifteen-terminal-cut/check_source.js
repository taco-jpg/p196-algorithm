function checkTerminalSource(B,I,H){
 const rows=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pin=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob});
 const add=(id,pass,detail)=>rows.push({id,pass:!!pass,...(detail===undefined?{}:{detail})});
 for(const[k,r]of Object.entries(I.references))add("whole-ordinary-reference/"+k,typeof B[k]==="string"&&eq(H(B[k]),pin(r)));
 const source=B.current_source,audit=B.current_audit,E=JSON.parse(B.extension),D=JSON.parse(B.donors),S=JSON.parse(B.status),P=JSON.parse(B.parent_api),F=JSON.parse(B.cells);
 function declarations(s){
  const a=[...s.matchAll(/^(private )?(theorem|def) ([A-Za-z0-9_']+)/gm)];
  return a.map((m,i)=>{const end=i+1<a.length?a[i+1].index:s.indexOf("\nend ",m.index);let text=s.slice(m.index,end<0?s.length:end);text=text.replace(/\n\/--[\s\S]*$/,"").trimEnd();return{name:m[3],private:!!m[1],kind:m[2],text,raw:text.slice((m[1]||"").length+m[2].length+1+m[3].length,text.indexOf(":="))};});
 }
 function args(t){let p=0,out=[];while(p<t.length&&/\s/.test(t[p]))p++;while(t[p]==="("){let start=++p,depth=1;while(p<t.length&&depth){if(t[p]==="(")depth++;if(t[p]===")")depth--;p++;}if(depth)throw Error("binder imbalance");const inside=t.slice(start,p-1),colon=inside.indexOf(":");if(colon<0)throw Error("binder type");out.push(...inside.slice(0,colon).trim().split(/\s+/));while(p<t.length&&/\s/.test(t[p]))p++;}if(t[p]!==":")throw Error("result separator");return out;}
 const decl=declarations(source),byName=Object.fromEntries(decl.map(d=>[d.name,d])),pub=decl.filter(d=>!d.private);
 add("35-whole-declarations",decl.length===35);add("33-private",decl.filter(d=>d.private).length===33);
 add("exact-two-public",eq(pub.map(d=>I.module+"."+d.name),I.endpoints));
 add("exact-three-imports",eq([...source.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.Foundations.LychrelDigitSums","P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction","P196.Actual196NongrowthAdjacency.TenFourSevenNineReturnFrontier"]));
 add("namespace",source.includes("namespace "+I.module+"\n")&&source.includes("\nend "+I.module+"\n"));
 for(const opt of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"])add("strict-option/"+opt,source.includes(opt)&&audit.includes(opt));
 add("no-proof-holes-or-unavailable-tactic",!/\b(by_contra|sorry|admit|native_decide|unsafe)\b/.test(source));
 add("no-new-axiom",!/^axiom /m.test(source));add("no-hidden-public-abbreviation",! /^(?:abbrev|opaque|constant) /m.test(source));
 const ap=[...audit.matchAll(/^example([\s\S]*?):= by\n  exact ([^\s]+)\n    ([^\n]+)\n/gm)];
 add("exact-two-expanded-audit-examples",ap.length===2);add("audit-import-only",eq([...audit.matchAll(/^import (.+)$/gm)].map(m=>m[1]),[I.module]));
 const raw_public_types={},raw_expanded_types={},argument_order={};
 for(let k=0;k<pub.length;k++){const d=pub[k],e=I.endpoints[k],a=ap[k];raw_public_types[e]=d.raw;raw_expanded_types[e]=a?.[1];argument_order[e]=args(d.raw);
  add("raw-public/"+e,d.raw===I.maps.raw_public_types[e]);add("full-public/"+e,d.raw.trim()===I.maps.full_public_types[e]);
  add("raw-expanded-literal/"+e,a?.[1]===d.raw);add("audit-exact-endpoint/"+e,a?.[2]===e);
  add("complete-explicit-call/"+e,eq(a?.[3]?.split(" "),argument_order[e]));add("caller-count/"+e,argument_order[e].length===I.argument_counts[k]);
  add("raw-char-count/"+e,d.raw.length===I.raw_char_counts[k]);add("raw-utf8-count/"+e,H(d.raw).bytes===I.raw_utf8_bytes[k]);
  add("source-print/"+e,source.split("#print axioms "+e+"\n").length===2);add("audit-print/"+e,audit.split("#print axioms "+e+"\n").length===2);
 }
 add("two-source-prints",[...source.matchAll(/^#print axioms /gm)].length===2);add("two-audit-prints",[...audit.matchAll(/^#print axioms /gm)].length===2);
 add("24-donor-declarations",D.entries.length===24);add("21-byte-literal-donors",D.entries.filter(d=>d.adaptation==="literal").length===21);add("three-visibility-only-donors",D.entries.filter(d=>d.adaptation!=="literal").length===3);
 for(const d of D.entries){
  const original=declarations(B[d.origin_key]).find(x=>x.name===d.name),current=byName[d.name];
  add("whole-donor-origin/"+d.name,eq(d.origin,I.references[d.origin_key]));
  add("whole-donor-original/"+d.name,original?.text===d.original);
  add("whole-donor-current/"+d.name,current?.text===d.emitted);
  add("donor-original-pin/"+d.name,eq(H(d.original),d.original_pin));
  add("donor-current-pin/"+d.name,eq(H(d.emitted),d.emitted_pin));
  add("exact-donor-adaptation/"+d.name,d.adaptation==="literal"?d.emitted===d.original:d.emitted==="private "+d.original);
 }
 for(const [key,reviewKey]of [["task41current","task41genuine"],["task14source","task14genuine"],["task30source","task30genuine"]]){
  const r=JSON.parse(B[reviewKey]);add("retained-review-status/"+key,r.status==="SOURCE_API_PASS_NATIVE_PENDING"&&!r.native_acceptance);
  add("retained-review-source/"+key,eq(r.source,I.references[key]));
 }
 const normHeader=t=>t.replace(/_h[A-Za-z0-9_]*/g,"_h").replace(/\s+/g,"");
 const scalar30=declarations(B.task30source).find(d=>d.name==="one_six_second_scalar");
 const alpha30=scalar30.raw.replace(/\b(hx|hb|hback|hemit)\b/g,n=>({hx:"_hx",hb:"_hb",hback:"_ht",hemit:"_he"})[n]);
 add("shared-scalar-positional-interface",normHeader(alpha30)===normHeader(byName.one_six_second_scalar.raw));
 const parent=declarations(B.parent_source).find(d=>I.parent_endpoint.endsWith("."+d.name));
 add("parent-complete-raw",E.parent_raw_type===parent.raw);
 add("parent-author-api-raw",P.raw_public_types[I.parent_endpoint]===parent.raw);
 add("parent-source-pin",eq(pin(E.parent_source),pin(I.references.parent_source)));
 add("parent-source-origin",E.parent_source.commit===I.references.parent_source.commit&&E.parent_source.path===I.references.parent_source.path);
 add("parent-size",parent.raw.length===4396&&H(parent.raw).bytes===4586);
 add("current-complete-extension",E.current_raw_type===raw_public_types[I.endpoints[1]]);
 add("one-extension-frame",E.frame.count===1&&E.parent_raw_type.split(E.frame.before).length===2&&E.current_raw_type.split(E.frame.after).length===2);
 add("forward-full-parent",E.parent_raw_type.replace(E.frame.before,()=>E.frame.after)===E.current_raw_type);
 add("inverse-full-parent",E.current_raw_type.replace(E.frame.after,()=>E.frame.before)===E.parent_raw_type);
 add("exact-eight-chars-ten-bytes",E.added_chars===8&&E.added_utf8_bytes===10&&E.current_raw_type.length-E.parent_raw_type.length===8&&H(E.current_raw_type).bytes-H(E.parent_raw_type).bytes===10);
 add("only-terminal-conclusion-guard",E.frame.before==="∧ (W = 8 → c = 1)))"&&E.frame.after==="∧ (W = 8 → c = 1) ∧ a = 0))");
 add("same-nine-parent-callers",eq(args(parent.raw),argument_order[I.endpoints[1]])&&argument_order[I.endpoints[1]].length===9);
 const newNames=["ng_zero_one_six_fifteen","ng_one_bit_terminal_fourth","ng_one_zero_thirteen_seventeen","ng_zero_zero_terminal_fourth","ng_zero_one_six_eight","ng_one_zero_terminal_fourth","incoming_ten_thirteen_terminal_profile","incoming_five_six_terminal_profile","incoming_two_thirteen_terminal_profile",...pub.map(d=>d.name)];
 add("exact-eleven-new-declarations",eq(decl.filter(d=>!D.entries.some(x=>x.name===d.name)).map(d=>d.name),newNames));
 const scalarClaims=[
 ["ng_zero_one_six_fifteen","NgCell x 0 1 (6+9*b) a d","x = 13+4*b ∧ a = 1 ∧ d = b",1],
 ["ng_one_bit_terminal_fourth","NgCell x 1 b (5+2*e+9*c) a d","x = 2+10*b+e+4*c ∧ a = b ∧ d = c",3],
 ["ng_one_zero_thirteen_seventeen","NgCell x 1 0 (13+4*b) a d","x = 6+2*b ∧ a = 0 ∧ d = 0",1],
 ["ng_zero_zero_terminal_fourth","NgCell x 0 0 (2+10*b+e+4*c) a d","x = 1+5*b+2*c ∧ a = 0 ∧ d = e",3],
 ["ng_zero_one_six_eight","NgCell x 0 1 (6+2*b) a d","x = 13+b ∧ a = 1 ∧ d = 0",1],
 ["ng_one_zero_terminal_fourth","NgCell x 1 0 (1+5*b+2*c) a d","x = 2*b+c ∧ a = 0 ∧ d = b",2]
 ];
 for(const[n,port,result,bits]of scalarClaims){const t=byName[n].text;add("new-cell-port/"+n,t.includes(port));add("new-cell-result/"+n,t.includes(result));add("abstract-bit-cases/"+n,!/\blet\b/.test(t)&&[...t.matchAll(/Cases :/g)].length===bits);add("all-six-cell-hypotheses/"+n,t.includes("rcases hn with ⟨")&&t.includes("all_goals refine ⟨?_,?_,?_⟩ <;> omega"));}
 const profiles=[
 ["incoming_ten_thirteen_terminal_profile","[5,6,13+4*b,2+10*b+e+4*c]","[0,0,0,1,b]","[0,0,1,b,c]","growing_ten_thirteen_impossible"],
 ["incoming_five_six_terminal_profile","[2,13,6+2*b,1+5*b+2*c]","[0,0,1,0,0]","[0,1,0,0,e]","growing_five_six_high_third_impossible"],
 ["incoming_two_thirteen_terminal_profile","[1,6,13+b,2*b+c]","[0,0,0,1,0]","[0,0,1,0,b]","growing_two_thirteen_impossible"]
 ];
 for(const[n,pre,low,high,grow]of profiles){const t=byName[n].text;add("full-prefix/"+n,t.includes(pre));add("full-low-carries/"+n,t.includes(low));add("full-high-carries/"+n,t.includes(high));add("same-source-four-cells/"+n,[...t.matchAll(/\(ng_cell p L /g)].length===4);add("negative-growing-case/"+n,t.includes("by_cases hn : carry p L = 0")&&t.includes("apply False.elim")&&t.includes(grow+" p L ha hL hg"));add("all-carry-boundaries/"+n,t.includes("hh4")&&t.includes("hl4")&&t.includes("carry p (L-4)")); }
 const cut=byName[pub[0].name].text,attached=byName[pub[1].name].text;
 add("three-actual-predecessors",cut.split("actual_predecessor ").length-1===3);
 for(const c of ["actual_predecessor k W d hk hcanon hW","actual_predecessor (k-1) W p hkP hcanP hW","actual_predecessor ((k-1)-1) W q hkQ hcanQ hW"])add("same-predecessor/"+c,cut.includes(c));
 for(const [n,h]of [["L","P"],["J","Q"],["M","R"]])add("same-width/"+n,cut.includes("simpa only [nextWidth,if_pos hng"+h+"] using hnext"+h)&&cut.includes("subst "+n));
 add("both-final-bits-named",cut.includes("rcases hbCases with hb0 | hb1")&&!cut.includes("rcases hbCases with rfl"));
 for(const bound of ["actual196_one_six_thirteen_fourth_ge_seven","actual196_one_six_fourteen_fourth_ge_eight"])add("same-final-row/"+bound,cut.includes(bound+"\n      (((k-1)-1)-1) W r hcanR hW hr.1 hr.2.1 hr2"));
 add("original-parent-applied",attached.includes(I.parent_endpoint+"\n      k W d hcanon hW h0 h1 h2 h3"));
 add("same-original-e",attached.includes("intro hngP e he h3P")&&attached.includes("hNG hngP e he h3P"));
 add("same-fourth-clock-width",attached.includes("((((k-1)-1)-1)-1) (W-1) s b e c hbb he hcb hcanS (by omega)"));
 add("first-branch-preserved",attached.includes("hjoinP,hcases,?_")&&attached.includes("hjoinP,hcases,hNG"));
 add("same-terminal-boundary-preserved",attached.includes("hpreS,hlowS,hhighS,hboundary,ha0"));
 add("no-extra-public-assumptions",args(pub[1].raw).length===9);
 add("no-parent-proof-body-reproduction",source.split(I.parent_endpoint).length-1===1);
 add("new-evidence-qualification",F.status==="BOUNDED_NEW_SOURCE_DIAGNOSTIC_NOT_LEAN_ACCEPTANCE"&&F.old_arithmetic_suite_replays===0);
 add("26-distinct-new-cases",F.total_distinct_scalar_cases===26&&F.total_distinct_states===1976&&F.failures===0);
 add("saved-first-eight-not-rerun",F.preliminary_fourthP.reused_saved_result&&F.preliminary_fourthP.rows.length===8&&F.remaining_five.rows.length===18);
 for(const r of [...F.preliminary_fourthP.rows,...F.remaining_five.rows])add("saved-new-cell/"+r.name+"/"+JSON.stringify(r.bits),r.pass&&r.states_checked===76&&eq(r.solutions,[r.expected]));
 add("explicit-native-pending",S.status==="SOURCE_ONLY_UNCOMPILED"&&S.native_acceptance===false&&S.independent_review_pending===true);
 const PG=JSON.parse(B.parent_genuine);
 add("current-parent-genuine-status",S.parent.whole_genuine_status==="SOURCE_API_PASS_NATIVE_PENDING"&&PG.status==="SOURCE_API_PASS_NATIVE_PENDING"&&!PG.native_acceptance);
 add("current-parent-genuine-source",eq(PG.source,I.references.parent_source));
 add("current-parent-genuine-audit",eq(PG.audit,I.references.parent_audit));
 add("current-parent-genuine-full-type",PG.raw_public_types[I.parent_endpoint]===parent.raw);
 add("current-parent-genuine-exact-reference",eq(S.parent.genuine_report,I.references.parent_genuine));
 add("no-old-replay",S.old_arithmetic_suite_replays===0&&S.native_compilation_attempts===0);
 add("scope-owned-claim",S.scope_reservation.comment_id===8135955517);
 add("source-status-pin",eq(S.source,H(source)));add("audit-status-pin",eq(S.audit,H(audit)));
 return{schema:"p196-task44-terminal-author-source-checks-v1",status:rows.every(r=>r.pass)?"PASS":"FAIL",source_commit:I.core,checks_passed:rows.filter(r=>r.pass).length,checks_failed:rows.filter(r=>!r.pass).length,rows,raw_public_types,raw_expanded_types,argument_order,source_declarations:35,private_declarations:33,full_type_count:2,explicit_imported_types:2,independent_review:false,native_processes:0,old_arithmetic_suite_replays:0,new_diagnostics_rerun:0};
}
