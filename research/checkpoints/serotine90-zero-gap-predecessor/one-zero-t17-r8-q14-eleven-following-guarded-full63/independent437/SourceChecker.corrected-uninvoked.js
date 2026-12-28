function independentlyReviewS11Following437(I,U){
"use strict";
const observations=[], authenticated=[];
const chk=(name,pass,detail=null)=>{observations.push({name,pass:!!pass,...(detail===null?{}:{detail})});return !!pass;};
const J=x=>JSON.stringify(x), norm=s=>s.replace(/\s+/g,"");
const same=(a,b)=>J(a)===J(b);
const id=r=>({bytes:r.bytes,computed_git_blob:r.computed_git_blob,sha256:r.sha256});
const hash=s=>U.rawIdentity(U.utf8Encode(s,33554432));
const record=(role,w)=>{const r=hash(w.body);chk("identity:"+role,same(id(r),id(w.record)));authenticated.push({role,record:r});return r;};
const value=w=>JSON.parse(w.body);
function stripComments(s){
 let out="",depth=0,line=false,quoted=false,escape=false;
 for(let k=0;k<s.length;k++){
  const c=s[k],n=s[k+1];
  if(line){if(c==="\n"){line=false;out+="\n";}else out+=" ";continue;}
  if(depth){if(c==="/"&&n==="-"){depth++;out+="  ";k++;}else if(c==="-"&&n==="/"){depth--;out+="  ";k++;}else out+=c==="\n"?"\n":" ";continue;}
  if(quoted){out+=c;if(escape)escape=false;else if(c==="\\")escape=true;else if(c==='"')quoted=false;continue;}
  if(c==='"'){quoted=true;out+=c;continue;}
  if(c==="-"&&n==="-"){line=true;out+="  ";k++;continue;}
  if(c==="/"&&n==="-"){depth=1;out+="  ";k++;continue;}
  out+=c;
 }
 if(depth||quoted)throw Error("Unclosed Lean comment or string");return out;
}
function groups(header){
 const a=[];for(let k=0;k<header.length;k++){if(header[k]!=="(")continue;let d=1,e=k+1;for(;e<header.length&&d;e++){if(header[e]==="(")d++;if(header[e]===")")d--;}
  if(d)throw Error("Unclosed binder");const g=header.slice(k+1,e-1),p=g.indexOf(":");if(p<0)throw Error("Binder lacks type");a.push({names:g.slice(0,p).trim().split(/\s+/),type:g.slice(p+1).trim()});k=e-1;}return a;
}
try{
 chk("schema",I.schema==="p196-s11-following-independent437-complete-input-v1");
 chk("reviewer-and-source-author",I.reviewer===437&&I.source_author===179);
 chk("scope-source-only",I.operations.lean===0&&I.operations.native===0&&I.operations.finite_search===0&&I.operations.author_gate_replay===0&&I.operations.ancestor_gate_replay===0);
 record("author_input",I.author_input);const A=value(I.author_input);
 chk("author-input-fixed",I.author_input.record.computed_git_blob==="96605be698348ebe1f53d46b42a3416c19f0d3e2");
 chk("author-pool-count",Object.keys(A.pool).length===20&&A.whole_body_count===20);
 for(const [sha,w] of Object.entries(A.pool)){record("author-pool:"+sha,w);chk("pool-key:"+sha,sha===w.record.computed_git_blob);}
 for(const [role,sha] of Object.entries(A.refs))chk("author-ref:"+role,!!A.pool[sha]&&I.fixed_author_refs[role]===sha);
 for(const [role,w] of Object.entries(I.supplements))record(role,w);
 const B=Object.fromEntries(Object.entries(A.refs).map(([r,s])=>[r,A.pool[s]]));
 const M=value(B.map),FC=value(B.first_complete),INV=value(B.inverse),HC=value(B.helper_correction);
 const AR=value(I.supplements.author_review),AI=value(I.supplements.author_index),AC=value(I.supplements.author_checks),AT=value(I.supplements.author_intent);
 const PR=value(I.supplements.parent_peer_review),PI=value(I.supplements.parent_peer_index);
 chk("selected-source-pin",B.source.record.computed_git_blob==="7f4e68c2aa90a8e80c0497c88d619026e7bea9d5");
 chk("selected-audit-pin",B.audit.record.computed_git_blob==="61ea41cbbc0e8f9e808d281dbe0ba730973c5b57");
 chk("parent-source-pin",B.parent_source.record.computed_git_blob==="f5fbd871690fefe153fa8faa616386beec809e4d");
 chk("parent-audit-pin",B.parent_audit.record.computed_git_blob==="48e69d8abf133fb93d3e5a1928e9f611f7b8c7fd");
 chk("parser-pin",B.parser.record.computed_git_blob==="b0fd4806d162a471dda75f282e739c6cc24b5cb8");
 chk("utility-pin",B.utility.record.computed_git_blob==="1d78ea55b85fed2cc301e3a398b0a5569ad07dfa");
 chk("lexical-pin",I.supplements.lexical.record.computed_git_blob==="251952b0ae14fbfcc69f52ffee8d84aa61a7220a");
 const P=Function(B.parser.body+";return parseDH16Declaration;")();
 const X=Function(I.supplements.lexical.body+";return q14ThreeLexical437;")()();
 const canon=s=>{s=X.strip(s);for(const op of ["→","∨","∧"]){const a=X.split(s,op);if(a.length>1)return[op,...a.map(canon)];}return norm(s);};
 const eq=(a,b)=>same(canon(a),canon(b));
 const project=(s,path)=>{for(const n of path){const a=X.split(s,"∧");if(a.length<2)throw Error("Projection outside conjunction");s=n===1?a[0]:a.slice(1).join(" ∧ ");}return X.strip(s);};
 const cur=P(B.source.body,A.endpoint),par=P(B.parent_source.body,A.parent_endpoint),E=I.expected;
 const fq=A.module+"."+A.endpoint,pfq=A.parent_module+"."+A.parent_endpoint;
 const code=stripComments(B.source.body),auditCode=stripComments(B.audit.body);
 chk("module",A.module===I.module&&M.module===I.module&&FC.module===I.module);
 chk("endpoint",A.endpoint===I.endpoint&&M.endpoint===I.endpoint&&FC.endpoint===I.endpoint);
 chk("single-parent-import",same([...code.matchAll(/^import\s+(\S+)/gm)].map(x=>x[1]),[A.parent_module]));
 chk("namespace",code.includes("namespace "+A.module));
 chk("single-public-endpoint",same([...code.matchAll(/^theorem\s+(\S+)/gm)].map(x=>x[1]),[A.endpoint]));
 chk("no-placeholder-code",!/\b(sorry|admit|axiom|unsafe)\b/.test(code));
 chk("public-proof-no-solver",!/\b(omega|native_decide|decide|simp_all)\b/.test(stripComments(cur.proof)));
 chk("public-original63",cur.args.length===63&&same(cur.args,E.original_arguments));
 chk("literal-parent-header",cur.header===par.header);
 chk("map-header",M.literal_header===cur.header);
 chk("map-order",same(M.ordered_arguments,cur.args));
 chk("map-original-arity",M.original_arity===63);
 const outer=X.split(cur.result,"∧");chk("two-top-level-conjuncts",outer.length===2);
 chk("whole-parent-first-conjunct",eq(outer[0],par.result));
 chk("map-parent-result",eq(M.whole_parent_result,par.result));
 chk("map-complete-result",eq(M.complete_result,cur.result));
 chk("map-complete-proof",M.complete_public_proof===cur.proof);
 const call=X.call(cur.proof,pfq,"  refine");
 chk("single-parent-call-63",same(call,E.original_arguments));
 chk("parent-refine",norm(cur.proof).includes("refine⟨hWhole,?_⟩"));
 chk("returned-intro-order",norm(cur.proof).includes("intro"+E.returned_names.join("")));
 const branch=X.split(outer[1],"→");
 chk("eight-returned-conditions",branch.length===9);
 E.returned_conditions.forEach((s,k)=>chk("returned-type:"+k,eq(branch[k],s)));
 chk("map-returned-types",M.returned_conditions.length===8&&M.returned_conditions.every((s,k)=>eq(s,E.returned_conditions[k])));
 chk("first-returned-labels",same(FC.returned_conditions,["DT17","RT8","guardT","QX14","guardZ","guardK","S_K11","guardM"]));
 chk("no-new-caller-inputs",Array.isArray(M.new_caller_hypotheses)&&M.new_caller_hypotheses.length===0);
 chk("only-two-new-returned-conditions",same(M.new_returned_conditions,["S_K11","guardM"]));
 const output=branch[8], outGroups=X.split(output,"∧");
 chk("fourteen-groups",outGroups.length===14&&M.result_groups.length===14);
 E.result_groups.forEach((s,k)=>chk("output-group:"+k,eq(outGroups[k],s)));
 M.result_groups.forEach((s,k)=>chk("map-group:"+k,eq(outGroups[k],s)));
 chk("map-new-output",eq(M.new_output,output));
 chk("map-conditional",eq(M.conditional,outer[1]));
 const rowTerms=X.split(outGroups[1],"∨");
 chk("twelve-rows",rowTerms.length===12&&same(M.surviving_rows,E.rows));
 rowTerms.forEach((s,k)=>{const want=E.rows[k].map((n,j)=>["d","u","r","q","s"][j]+" (i+12)="+n).join(" ∧ ");chk("correlated-row:"+k,eq(s,want));});
 chk("no-strict-M-room",eq(outGroups[0],"i+12≤L")&&!norm(output).includes("i+12<L"));
 chk("both-A-phases",X.split(outGroups[3],"∨").length===3&&E.a_phases.every((s,k)=>eq(X.split(outGroups[3],"∨")[k],s)));
 chk("free-doubling-bits",eq(outGroups[6],E.result_groups[6]));
 const balances=X.split(outGroups[12],"∧");
 chk("seven-balances",balances.length===7&&M.actual_maps.length===7);
 E.balances.forEach((s,k)=>{chk("balance:"+k,eq(balances[k],s));chk("map-balance:"+k,eq(M.actual_maps[k],s));});
 const current=X.split(outGroups[4],"∧");chk("twelve-current-ports",current.length===12);
 E.current_ports.forEach((s,k)=>chk("current-port:"+k,eq(current[k],s)));
 chk("S-inlet-one-stated",norm(current[10])==="carrys(i+12)=1");
 chk("previous-Q-reflection-retained",norm(current[9])==="backCarryq(L+3)(i+11)=1");
 chk("S-map-plus-one",norm(balances[6]).includes("=2*s(i+12)+1+backCarrys(L+4)(i+13)"));
 chk("guardM-explicit",eq(branch[7],E.returned_conditions[7])&&cur.proof.includes("using hGuardM"));
 chk("guardK-tail-distinct",norm(outGroups[11])==="2*backCarrys(L+4)(i+12)+backCarryv(L+4)(i+12)≤2"&&cur.proof.includes("hGuardTail (Or.inr hSK11)"));
 const sv=X.split(outGroups[8],"∨");chk("seven-SV-phases",sv.length===7);E.sv_phases.forEach((s,k)=>chk("SV-phase:"+k,eq(sv[k],s)));
 const vv=X.split(outGroups[9],"∧");chk("three-V-port-implications",vv.length===3);E.v_phases.forEach((s,k)=>chk("V-port:"+k,eq(vv[k],s)));
 chk("no-S9-V8",!norm(output).includes("s(i+12)=9∧v(i+12)=8"));
 const profileType=project(par.result,[1,1,1,2]),profileArrows=X.split(profileType,"→"),profile=X.split(profileArrows.at(-1),"∧");
 chk("parent-profile-six-conditions",profileArrows.length===7&&profileArrows.slice(0,6).every((s,k)=>eq(s,E.returned_conditions[k])));
 chk("parent-profile-thirteen-groups",profile.length===13);
 chk("profile-K-room",eq(profile[0],"i+11<L"));
 chk("profile-E-ports",eq(profile[2],"e (i+11)=9 ∧ carry e (i+12)=1 ∧ backCarry e (L+2) (i+11)=d (i+11) ∧ backCarry e (L+2) (i+12)=d (i+11)"));
 chk("profile-DU-lows",eq(profile[4],"carry d (i+12)=0 ∧ carry u (i+12)=0"));
 chk("profile-DU-balances",eq(profile[5],"u (i+11)=2*d (i+11)+1+backCarry d (L+3) (i+12) ∧ r (i+11)=2*u (i+11)+backCarry u (L+3) (i+12)"));
 chk("profile-tail",eq(profile[11],"(s (i+11)=6 ∨ s (i+11)=11) → 2*backCarry s (L+4) (i+12)+backCarry v (L+4) (i+12)≤2"));
 const fourType=project(par.result,[1,2]),fourArrows=X.split(fourType,"→"),fourResult=fourArrows.at(-1),fourRows=project(fourResult,[2,1]);
 const fourExpected=[[0,2,4,9,6],[0,2,5,11,9],[0,2,5,12,10],[1,3,6,13,11]].map(row=>"("+row.map((n,j)=>["d","u","r","q","s"][j]+" (i+11)="+n).join(" ∧ ")+")").join(" ∨ ");
 chk("parent-four-condition-types",fourArrows.length===7&&fourArrows.slice(0,6).every((s,k)=>eq(s,E.returned_conditions[k])));
 chk("parent-four-rows",eq(fourRows,fourExpected));
 chk("literal-profile-projection",cur.proof.includes("hWhole.1.1.1.2 hDT hRT hGuardT hQX hGuardZ hGuardK"));
 chk("literal-four-projection",cur.proof.includes("(hWhole.1.2 hDT hRT hGuardT hQX hGuardZ hGuardK).2.1"));
 const proofs=[
 ["K-row-selection","hKRow := q14_eleven_k_row"],
 ["index-supplier","q14_no_fourteen_indices L i hKRoom"],
 ["E-reflection","hE9.2.2.2.trans hKRow.1"],
 ["A-both-phases","rcases hAK with hLow | hHigh"],
 ["A-high-cancel","apply q14_no_fourteen_a_cancel"],
 ["guard-S1-V0","simpa only [hSP.2.1,hVLow.1,Nat.zero_add] using hGuardM"],
 ["S-current-one-map","simpa only [hSP.2.1,Nat.add_assoc] using h"],
 ["V9-source","q14_eleven_v_nine_source"],
 ["V9-next-bit","(hGuardSpecial hSource.1) hSource.2"],
 ["inherited-tail","hGuardTail (Or.inr hSK11)"]
 ];
 proofs.forEach(([name,s])=>chk("proof-join:"+name,norm(cur.proof).includes(norm(s))));
 const domains=[["a","L+1","ha","hM1"],["e","L+2","he","hM2"],["d","L+3","hd","hM3"],["u","L+3","hu","hM3"],["r","L+3","hr","hM3"],["q","L+3","hq","hM3"],["s","L+4","hs","hM4"],["v","L+4","hv","hM4"]];
 domains.forEach(([r,w,h,d])=>chk("column-domain:"+r,norm(cur.proof).includes(norm("column_constraints "+r+" ("+w+") (i+12) "+h+" "+d))));
 chk("no-F-map-at-M",!cur.proof.includes("hFA (i+12)"));
 const mapUses=[["hAE","hM1"],["hED","hM2"],["hDU","hM3"],["hUR","hM3"],["hRQ","hM3"],["hQS","hM3"],["hSV","hM4"]];
 mapUses.forEach(([h,d])=>chk("SAME-map-domain:"+h,norm(cur.proof).includes(norm(h+" (i+12) "+d))));
 chk("twenty-new-helpers",M.new_scalar_helpers.length===20&&same(M.new_scalar_helpers.map(h=>h.name),E.helper_names));
 chk("fifteen-literal-copies",M.copied_declarations.length===15&&same(M.copied_declarations.map(h=>h.name),E.copy_names));
 const actualPrivate=[...code.matchAll(/^private\s+(?:theorem|def)\s+(\S+)/gm)].map(x=>x[1]);
 chk("exact-private-declaration-set",same(actualPrivate,[...E.copy_names,...E.helper_names]));
 for(const h of M.new_scalar_helpers){
  const hd=P(B.source.body,h.name),hg=groups(hd.header),nc=hg.filter(g=>norm(g.type)==="Nat").reduce((s,g)=>s+g.names.length,0);
  chk("helper-body:"+h.name,B.source.body.includes(h.body)&&hd.declaration===h.body);
  chk("helper-hash:"+h.name,same(hash(h.body),id(h.record)));
  chk("helper-Nat-count:"+h.name,nc===h.nat_argument_count&&nc<=5);
  chk("helper-manual:"+h.name,I.manual_helpers.some(x=>x.name===h.name&&x.status==="PASS_MANUAL_SOURCE_ONLY"));
 }
 for(const c of M.copied_declarations){
  const donor=A.pool[c.donor.computed_git_blob];
  chk("copy-donor-held:"+c.name,!!donor);
  chk("copy-selected-literal:"+c.name,B.source.body.includes(c.body));
  chk("copy-donor-literal:"+c.name,!!donor&&donor.body.includes(c.body));
  chk("copy-hash:"+c.name,same(hash(c.body),id(c.record)));
  chk("copy-name:"+c.name,new RegExp("^private (?:def|theorem) "+c.name+"\\b").test(c.body));
 }
 const guardPos=B.double_guard.body.indexOf("def DoubleLowGuard");
 const guardEnd=B.double_guard.body.indexOf("\n\n",guardPos);
 const guardDecl=B.double_guard.body.slice(guardPos,guardEnd);
 chk("exact-guard-definition",norm(guardDecl.split(":=")[1])===norm(E.guard_definition));
 const auditStarts=[...B.audit.body.matchAll(/^example\b/gm)].map(x=>x.index);
 chk("nine-full-audits",auditStarts.length===9);
 const fullBinderGroups=groups(cur.header);
 for(let k=0;k<auditStarts.length;k++){
  const whole=B.audit.body.slice(auditStarts[k],auditStarts[k+1]??B.audit.body.length);
  const a=P(whole.replace(/^example\b/,"theorem audit_"+k),"audit_"+k);
  const ag=groups(a.header),anames=[...E.original_arguments,...E.returned_names.slice(0,k)];
  chk("audit-arity:"+k,a.args.length===63+k&&same(a.args,anames));
  chk("audit-original-binders:"+k,same(ag.slice(0,fullBinderGroups.length).map(g=>({names:g.names,type:norm(g.type)})),fullBinderGroups.map(g=>({names:g.names,type:norm(g.type)}))));
  chk("audit-returned-binders:"+k,ag.slice(fullBinderGroups.length).length===k&&ag.slice(fullBinderGroups.length).every((g,j)=>g.names.length===1&&g.names[0]===E.returned_names[j]&&eq(g.type,E.returned_conditions[j])));
  const wantType=k===0?cur.result:branch.slice(k).join(" → ");
  chk("audit-full-result:"+k,eq(a.result,wantType));
  const wantCall=k===0?"by exact "+fq+" "+E.original_arguments.join(" "):"by exact ("+fq+" "+E.original_arguments.join(" ")+").2 "+E.returned_names.slice(0,k).join(" ");
  chk("audit-exact-call:"+k,norm(a.proof)===norm(wantCall));
  const ma=M.full_audit_applications[k];
  chk("audit-ledger:"+k,ma.arity===63+k&&norm(ma.header)===norm(a.header)&&eq(ma.result,a.result)&&norm(ma.call)===norm(wantCall.replace(/^by exact /,"")));
 }
 chk("full63-to71-ledger",same(M.audit_arities,[63,64,65,66,67,68,69,70,71])&&same(FC.audit_arities,M.audit_arities));
 chk("single-axiom-query",same([...auditCode.matchAll(/^#print\s+axioms\s+(\S+)/gm)].map(x=>x[1]),[fq]));
 chk("audit-import",same([...auditCode.matchAll(/^import\s+(\S+)/gm)].map(x=>x[1]),[A.module]));
 chk("audit-no-placeholder",!/\b(sorry|admit|axiom|unsafe)\b/.test(auditCode));
 chk("first-complete-source-bytes",FC.source_body===B.source.body);
 chk("first-complete-audit-bytes",FC.audit_body===B.audit.body);
 chk("first-complete-selected-source",same(id(FC.selected.source),id(B.source.record)));
 chk("first-complete-selected-audit",same(id(FC.selected.audit),id(B.audit.record)));
 chk("creation-counts",INV.counts.pairs===2&&INV.counts.stages===2&&INV.counts.positions===2&&INV.counts.pooled_bodies===3);
 for(const [sha,w]of Object.entries(INV.pool)){chk("creation-body:"+sha,same(hash(w.body),id(w.record))&&sha===w.record.computed_git_blob);}
 let stageCount=0,posCount=0;
 for(const [pidx,pair]of INV.pairs.entries()){
  const before=INV.pool[pair.before.computed_git_blob],after=INV.pool[pair.after.computed_git_blob];
  chk("creation-pair-record:"+pidx,!!before&&!!after&&same(id(before.record),id(pair.before))&&same(id(after.record),id(pair.after)));
  chk("creation-empty-before:"+pidx,before.body==="");
  let forward=before.body;
  for(const [sidx,st]of pair.stages.entries()){
   stageCount++;chk("creation-stage-before:"+pidx+":"+sidx,INV.pool[st.before].body===forward);
   let delta=0,last=-1;
   for(const [zidx,z]of st.positions.entries()){
    posCount++;chk("creation-position:"+pidx+":"+sidx+":"+zidx,Number.isSafeInteger(z.before_start)&&z.before_start>=last&&z.after_start===z.before_start+delta&&forward.slice(z.after_start,z.after_start+z.removed.length)===z.removed);
    forward=forward.slice(0,z.after_start)+z.inserted+forward.slice(z.after_start+z.removed.length);delta+=z.inserted.length-z.removed.length;last=z.before_start;
   }
   chk("creation-forward:"+pidx+":"+sidx,forward===INV.pool[st.after].body);
   let reverse=INV.pool[st.after].body;
   for(const z of [...st.positions].reverse())reverse=reverse.slice(0,z.after_start)+z.removed+reverse.slice(z.after_start+z.inserted.length);
   chk("creation-reverse:"+pidx+":"+sidx,reverse===INV.pool[st.before].body);
  }
  chk("creation-final:"+pidx,forward===after.body);
 }
 chk("creation-observed-counts",stageCount===2&&posCount===2);
 chk("creation-selected-bodies",same(INV.pairs.map(p=>p.after.computed_git_blob),[B.source.record.computed_git_blob,B.audit.record.computed_git_blob]));
 for(const [sha,w]of Object.entries(HC.pool))chk("correction-body:"+sha,same(hash(w.body),id(w.record))&&sha===w.record.computed_git_blob);
 const cb=HC.pool[HC.before.computed_git_blob],ca=HC.pool[HC.after.computed_git_blob];
 chk("correction-fixed-before-after",cb.body===B.helper_original.body&&ca.body===B.helper_corrected.body);
 let fixed=cb.body,shift=0;
 for(const [k,z]of HC.positions.entries()){
  chk("correction-position:"+k,z.after_start===z.before_start+shift&&fixed.slice(z.after_start,z.after_start+z.removed.length)===z.removed);
  fixed=fixed.slice(0,z.after_start)+z.inserted+fixed.slice(z.after_start+z.removed.length);shift+=z.inserted.length-z.removed.length;
 }
 chk("correction-forward",fixed===ca.body);
 let restored=ca.body;for(const z of [...HC.positions].reverse())restored=restored.slice(0,z.after_start)+z.removed+restored.slice(z.after_start+z.inserted.length);
 chk("correction-reverse",restored===cb.body);
 chk("correction-before-firstpair",HC.source_comparison_invocations===0&&HC.native_invocations===0&&HC.first_complete_pair_created===false);
 chk("corrected-helper-draft-used",M.new_scalar_helpers.every(h=>P(B.helper_corrected.body,h.name).declaration===P(B.source.body,h.name).declaration));
 chk("selected-pair-unchanged",A.source_changes_after_first_pair===0&&INV.selected_pair_changes_after_first_complete===0);
 chk("author-checks-245",AC.count===245&&AC.passed===245&&AC.failed===0&&AC.status==="PASS");
 chk("author-checker-literal-reused",AR.comparison.checker.computed_git_blob===B.checker.record.computed_git_blob&&AR.comparison.dispatches===1&&AR.comparison.corrected_whole_invocations===0);
 chk("author-intent-identity",AR.comparison.intent.computed_git_blob===I.supplements.author_intent.record.computed_git_blob&&AT.complete_input.computed_git_blob===I.author_input.record.computed_git_blob&&AT.entry_count_before===0);
 chk("author-intent-fence2-retained",AT.fence===2&&AR.seal_ownership.previous_fence===2&&AR.seal_ownership.fence===3);
 chk("author-seal-gap-noexecution",AR.seal_ownership.source_comparison_in_gap===0&&AR.seal_ownership.native_in_gap===0);
 chk("author-check-result-join",AR.comparison.checks.computed_git_blob===I.supplements.author_checks.record.computed_git_blob);
 chk("author-index-selected",same(id(AI.selected.source),id(B.source.record))&&same(id(AI.selected.audit),id(B.audit.record)));
 chk("author-index-review",AI.author_review.computed_git_blob===I.supplements.author_review.record.computed_git_blob);
 const held=new Map(authenticated.map(x=>[x.record.computed_git_blob,x.record]));
 for(const row of AI.publication_files)chk("author-publication-held:"+row.role,held.has(row.record.computed_git_blob)&&same(held.get(row.record.computed_git_blob),id(row.record)));
 chk("author-publication-count",AI.publication_files.length===13&&AI.publication_file_count_including_index===14);
 chk("late-parent-selected",same(id(PR.selected.source),id(B.parent_source.record))&&same(id(PR.selected.audit),id(B.parent_audit.record)));
 chk("late-parent-qualified454",PR.source_comparison.effective_observations===454&&PR.source_comparison.passed===454&&Array.isArray(PR.source_comparison.unresolved)&&PR.source_comparison.unresolved.length===0);
 chk("late-parent-firstERROR-retained",PR.source_comparison.first.status==="ERROR"&&PR.source_comparison.first.returned===166&&PR.source_comparison.first.passed===163&&PR.source_comparison.first.failed===3);
 chk("late-parent-focused291-retained",PR.source_comparison.focused.status==="PASS"&&PR.source_comparison.focused.count===291&&PR.source_comparison.whole_replays===0&&PR.source_comparison.corrected_whole_invocations===0);
 chk("late-parent-index-review",PI.independent_review.computed_git_blob===I.supplements.parent_peer_review.record.computed_git_blob);
 chk("late-parent-external-join",AR.closed_dependencies.peer_index.computed_git_blob===I.supplements.parent_peer_index.record.computed_git_blob&&AR.closed_dependencies.peer_review.computed_git_blob===I.supplements.parent_peer_review.record.computed_git_blob);
 chk("frozen-pending-retained",String(M.parent.peer_status).includes("PENDING")&&AR.closed_dependencies.frozen_pending_annotations_retained===true&&AR.closed_dependencies.peer_bound_after_input_freeze===true);
 chk("manual-helper-count",I.manual_helpers.length===20);
 chk("manual-topic-count",I.manual_topics.length===18);
 chk("authorship-disclosed",I.disclosure.raw_D1_following_author===437&&I.disclosure.selected_S11_source_author===179&&I.disclosure.prior_actual_family_roles===true);
 chk("native-fields-null",A.native_result===null&&A.object===null&&A.observed_axioms===null&&AR.native_result===null&&PR.native_result===null);
 const failures=observations.filter(x=>!x.pass);
 return{schema:"p196-s11-following-independent437-checks-v1",status:failures.length?"FAIL":"PASS_SOURCE_ONLY",count:observations.length,passed:observations.length-failures.length,failed:failures.length,observations,failures,authenticated,selected:{source:B.source.record,audit:B.audit.record},original_arity:63,audit_arities:[63,64,65,66,67,68,69,70,71],helpers:20,copies:15,manual_topics:18,rows:12,result_groups:14,operations:{new_source_comparison:1,author_replay:0,ancestor_replay:0,lean:0,native:0,finite_search:0},native_result:null,object:null,observed_axioms:null};
}catch(e){return{schema:"p196-s11-following-independent437-checks-v1",status:"ERROR",count:observations.length,passed:observations.filter(x=>x.pass).length,failed:observations.filter(x=>!x.pass).length,observations,failures:observations.filter(x=>!x.pass),authenticated,error:{name:e.name,message:e.message,stack:String(e.stack)},prefix_returned:true,operations:{new_source_comparison:1,author_replay:0,ancestor_replay:0,lean:0,native:0,finite_search:0},native_result:null,object:null,observed_axioms:null};}
}
