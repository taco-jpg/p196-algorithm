function verifyD1FollowingSource437(I,U){
 const checks=[];
 const add=(id,pass,evidence)=>checks.push({id,pass:!!pass,evidence});
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const recSame=(a,b)=>!!a&&!!b&&a.bytes===b.bytes&&a.computed_git_blob===b.computed_git_blob&&a.sha256===b.sha256;
 const W=role=>{const w=I.pool[I.roles[role]];if(!w||typeof w.body!=="string")throw Error("Missing whole role "+role);return w;};
 const B=role=>W(role).body,J=role=>JSON.parse(B(role));
 add("input-schema",I.schema==="p196-r179-437-d1-following-guarded-z63-source-input-v1",I.schema);
 for(const [sha,w] of Object.entries(I.pool)){
  const r=U.rawIdentity(U.utf8Encode(w.body,33554432));
  add("whole-body:"+sha,sha===r.computed_git_blob&&recSame(r,w.record),r);
 }
 for(const [role,sha] of Object.entries(I.roles))add("role:"+role,!!I.pool[sha],sha);
 add("selected-source-pin",I.roles.source==="21b076e232f2a96681e16bb64b69149b360102d9",I.roles.source);
 add("selected-audit-pin",I.roles.audit==="cad6497da7c026bfe6ce4b1d411c764d35eac4c3",I.roles.audit);
 add("parser-pin",I.roles.parser==="b0fd4806d162a471dda75f282e739c6cc24b5cb8",I.roles.parser);
 add("lexical-pin",I.roles.lexical==="251952b0ae14fbfcc69f52ffee8d84aa61a7220a",I.roles.lexical);
 add("utility-pin",I.roles.utility==="1d78ea55b85fed2cc301e3a398b0a5569ad07dfa",I.roles.utility);
 const P=Function(B("parser")+";return parseDH16Declaration;")();
 const X=Function("return ("+B("lexical")+")")()();
 const norm=s=>s.replace(/\s+/g,"");
 function canon(s){s=X.strip(s);for(const op of ["→","∨","∧"]){const ps=X.split(s,op);if(ps.length>1)return[op,...ps.map(canon)];}return norm(s);}
 const eq=(a,b)=>same(canon(a),canon(b));
 const E=I.expected,S=B("source"),A=B("audit");
 const d=P(S,I.endpoint),parent=P(B("parent_source"),"three_growing_zero_following_a9_v_nine_exceptional_one_zero_t_seventeen_r8_d_one_strict_room");
 add("original-header-literal",d.header===parent.header,{arguments:d.args.length});
 add("original63",d.args.length===63&&same(d.args,E.original_arguments),d.args);
 add("module-namespace",S.includes("namespace "+I.module+"\n")&&S.endsWith("end "+I.module+"\n"),I.module);
 const imports=[...S.matchAll(/^import (.+)$/gm)].map(m=>m[1]);
 add("exact-imports",same(imports,["P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9VNineExceptionalOneZeroTSeventeenR8DOneStrictRoom","P196.Direct196Nongrowth.GrowingLeadingColumns"]),imports);
 const top=X.split(d.result,"∧");
 add("two-result-conjuncts",top.length===2,top.length);
 add("whole-parent-literal",X.strip(top[0])===X.strip(parent.result),{parent:W("parent_source").record});
 const branch=X.split(top[1],"→");
 add("five-returned-conditions",branch.length===6,branch.length);
 for(let i=0;i<5;i++)add("returned-condition:"+i,eq(branch[i],E.conditions[i]),branch[i]);
 const profile=X.split(branch[5],"∧");
 add("ten-profile-groups",profile.length===10,profile.length);
 for(let i=0;i<10;i++)add("profile:"+i,eq(profile[i],E.profiles[i]),profile[i]);
 add("parent-call63",same(X.call(d.proof,E.parent_callee,"\n  refine"),E.original_arguments),E.parent_callee);
 add("leading-call12",same(X.call(d.proof,E.leading_callee,"\n  have hANotNine"),E.leading_arguments),E.leading_arguments);
 add("strict-parent-projection",d.proof.includes("have hYRoom := hWhole.2 hDT hRT hGuardT hDX"),"hWhole.2");
 add("baseline-profile-projection",d.proof.includes("have hProfile := hWhole.1.2 hDT hRT hGuardT hDX"),"hWhole.1.2");
 add("previous-Q-projections",d.proof.includes("hYNines.2.2.2.1")&&d.proof.includes("hYBack.2.2.2.1"),"Q_Y9 and reflectedQ_Y0");
 add("Q-positive-before-S-lower",d.proof.indexOf("have hQPositive")<d.proof.indexOf("have hSTen")&&d.proof.indexOf("have hSTen")<d.proof.indexOf("have hSBase"),"R inlet precedes S lower bound");
 add("full-R-window-inlet",d.proof.includes("using hRc) hRMap"),"hRc and hRMap");
 add("current-V-reflected-inlet",d.proof.includes("hVc.2.2.2.2.2.2.2.1")&&d.proof.includes("hSTen hVc.2.2.2.2.1 hVLower hSMap"),"V current reflected1 and next bit bound");
 add("both-A-predecessor-phases",d.proof.includes("rcases hAY with hLow | hHigh")&&d.proof.includes("apply d1_follow_a_cancel"),"A4 and A13 normalize separately");
 add("E-cap-before-E-eight",d.proof.indexOf("have hECap")<d.proof.indexOf("have hEEight"),"E<=14 excludes E17");
 add("room-order",d.proof.indexOf("hZLe")<d.proof.indexOf("have hZNotLast")&&d.proof.indexOf("have hZNotLast")<d.proof.indexOf("have hZStrict"),"Z<=L then A_L9 contradiction then strictZ<L");
 add("no-F-column-at-Z",!d.proof.includes("column_constraints f")&&!d.proof.includes("growing_balance f"),"F phases retained through the whole parent");
 add("public-solvers-zero",!/\b(?:omega|aesop|simp_all|decide|native_decide)\b/.test(d.proof),"public proof uses explicit interfaces");
 add("no-proof-holes",!/\b(?:sorry|admit|axiom)\b/.test(S),"selected source");
 add("source-query-not-claimed",!/^#print/m.test(S),"imported audit only");
 const newNames=[...S.matchAll(/^private theorem (d1_follow_[A-Za-z0-9_]+)/gm)].map(m=>m[1]);
 add("sixteen-new-helpers",newNames.length===16&&same(newNames,E.new_helpers),newNames);
 let maxNat=0;
 for(const h of I.helper_assessments){
  const actual=P(S,h.name);
  const values=[...actual.header.matchAll(/\(([^:()]+)\s*:\s*Nat\)/g)].flatMap(m=>m[1].trim().split(/\s+/));
  maxNat=Math.max(maxNat,values.length);
  add("helper-body:"+h.name,actual.declaration===h.body,{Nat_values:values.length});
  add("helper-Nat-values:"+h.name,values.length===h.Nat_values&&values.length<=5,values);
  add("helper-assessment:"+h.name,h.status==="MANUAL_SOURCE_IMPLICATION_REVIEWED_NATIVE_UNRUN"&&typeof h.assessment==="string"&&h.assessment.length>0,h.assessment);
 }
 add("max-five-Nat",maxNat===5&&E.max_new_nat_values===5,maxNat);
 add("eleven-copies",I.copied_declarations.length===11&&same(I.copied_declarations.map(x=>x.name),E.copied_names),E.copied_names);
 for(const c of I.copied_declarations){
  const donor=I.pool[c.donor.computed_git_blob];
  add("copy-donor:"+c.name,!!donor&&recSame(donor.record,c.donor),c.donor);
  add("literal-copy:"+c.name,P(S,c.name).declaration===c.body&&P(donor.body,c.name).declaration===c.body,c.name);
 }
 const examples=[...A.matchAll(/^example\b/gm)].map(x=>x.index);
 add("six-audit-examples",examples.length===6,examples.length);
 for(let n=0;n<examples.length;n++){
  const end=n+1<examples.length?examples[n+1]:A.indexOf("#print",examples[n]);
  const block=A.slice(examples[n],end).replace(/^example\b/,"theorem audit_"+n);
  const ad=P(block,"audit_"+n);
  const expectedHeader=parent.header+(n?"\n"+E.conditions.slice(0,n).map((c,j)=>"    ("+E.condition_names[j]+" : "+c+")").join("\n"):"");
  add("audit-header:"+n,ad.header===expectedHeader,{arity:ad.args.length});
  add("audit-arity:"+n,ad.args.length===63+n&&same(ad.args,E.original_arguments.concat(E.condition_names.slice(0,n))),ad.args);
  const expectedResult=n===0?d.result:E.conditions.slice(n).map(c=>"("+c+") → ").join("")+E.profiles.map(x=>"("+x+")").join(" ∧ ");
  add("audit-result:"+n,eq(ad.result,expectedResult),"full explicit type");
  const fq=I.module+"."+I.endpoint;
  const expectedCall=n===0?fq+" "+E.original_arguments.join(" "):"("+fq+" "+E.original_arguments.join(" ")+").2 "+E.condition_names.slice(0,n).join(" ");
  add("audit-call:"+n,norm(ad.proof.replace(/^by\s+exact\s+/,""))===norm(expectedCall),"ordered complete application");
 }
 const queries=[...A.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);
 add("full-imported-query",same(queries,[I.module+"."+I.endpoint]),queries);
 add("audit-selected-import",A.startsWith("import "+I.module+"\n"),I.module);
 add("audit-no-holes",!/\b(?:sorry|admit)\b/.test(A)&&!/^axiom\b/m.test(A),"six applications, no native execution");
 const M=J("map"),F=J("first_complete"),H=J("preparation_history"),V=J("inverse");
 add("map-selected",recSame(M.selected.source,W("source").record)&&recSame(M.selected.audit,W("audit").record),M.selected);
 add("map-original63",M.original_argument_count===63&&same(M.original_arguments,E.original_arguments),M.original_argument_count);
 add("map-conditions",same(M.returned_conditions,E.conditions)&&same(M.condition_names,E.condition_names),M.condition_names);
 add("map-profiles",same(M.profiles,E.profiles),M.profiles.length);
 add("map-new-helper-counts",M.new_helpers.length===16&&M.max_new_Nat_values===5,M.new_helpers);
 add("first-complete-selected-whole",F.source.body===S&&F.audit.body===A&&recSame(F.source.record,W("source").record)&&recSame(F.audit.record,W("audit").record),"whole first pair unchanged");
 add("first-complete-row-table",same(F.necessary_profile.rows_D_U_R_Q_S,E.rows),E.rows);
 add("first-complete-native-zero",F.operations.native===0&&F.operations.source_comparison===0&&F.qualification.native_not_run,"historical first-pair status retained");
 add("precomparison-history-exact",H.after_map.body===B("map")&&H.before_map.body!==H.after_map.body&&H.selected_source_change===false&&H.comparison_invocations===0,"metadata-only Nat count correction");
 add("history-selected-source",recSame(H.source,W("source").record)&&recSame(H.audit,W("audit").record),H.source);
 add("inverse-counts",same(V.counts,{pairs:2,stages:2,positions:2,complete_bodies:3}),V.counts);
 const vp={};
 for(const w of V.pool){const r=U.rawIdentity(U.utf8Encode(w.body,33554432));vp[r.computed_git_blob]=w;add("inverse-whole:"+r.computed_git_blob,recSame(r,w.record),r);}
 for(const pair of V.pairs){
  const before=vp[pair.before],after=vp[pair.after],selected=W(pair.id);
  add("creation-pair:"+pair.id,!pair.before_exists&&pair.after_exists&&before.body===""&&after.body===selected.body,pair.path);
  add("one-stage:"+pair.id,pair.stages.length===1&&pair.stages[0].spans.length===1,pair.stages.length);
  const stage=pair.stages[0],span=stage.spans[0];
  const transformed=before.body.slice(0,span.position)+span.insert+before.body.slice(span.position+span.remove.length);
  add("forward-whole:"+pair.id,span.position===0&&span.remove===""&&transformed===after.body,pair.after);
  add("inverse-whole:"+pair.id,after.body.slice(span.position,span.position+span.insert.length)===span.insert&&after.body.slice(0,span.position)+span.remove+after.body.slice(span.position+span.insert.length)===before.body,pair.before);
 }
 for(const role of ["strict_author_index","strict_author_review","strict_peer_index","strict_peer_review"]){
  const v=J(role);
  add("parent-selected:"+role,recSame(v.selected.source,W("parent_source").record)&&recSame(v.selected.audit,W("parent_audit").record),v.status);
 }
 for(const role of ["strict_peer_index","strict_peer_review"])add("parent-peer-source-only:"+role,J(role).status==="PASS_INDEPENDENT_SOURCE227_MANUAL10_NATIVE_PENDING",J(role).status);
 for(const role of ["baseline_peer_index","baseline_peer_review"]){
  const v=J(role);add("baseline-selected:"+role,recSame(v.selected.source,W("baseline_source").record)&&recSame(v.selected.audit,W("baseline_audit").record),v.status);
 }
 add("strict-author-not-replayed",J("strict_author_index").source_comparison.first_pass===190&&I.operations.ancestor_gate_replay===0,"190 reused");
 add("baseline-peer-not-replayed",J("baseline_peer_index").source_comparison.check_count===240&&I.operations.ancestor_gate_replay===0,"240 reused");
 add("fifteen-manual-topics",I.manual_topics.length===15&&I.manual_topics.every(x=>x.topic&&x.assessment),I.manual_topics.map(x=>x.topic));
 add("source-only-operations",Object.values(I.operations).every(x=>x===0),I.operations);
 const failed=checks.filter(x=>!x.pass);
 return{schema:"p196-r179-437-d1-following-z63-author-comparison-v1",status:failed.length?"FAIL_SOURCE_COMPARISON_NATIVE_UNRUN":"PASS_SOURCE_ONLY_UNCOMPILED",selected:{source:W("source").record,audit:W("audit").record},original_arguments:63,audit_arities:[63,64,65,66,67,68],new_helpers:16,max_new_Nat_values:maxNat,literal_copies:11,manual_topics:I.manual_topics.length,failed,passed:checks.length-failed.length,checks,operations:{new_source_comparison:1,native:0,finite_search:0,ancestor_gate_replay:0,ref_mutation:0},check_count:checks.length};
}