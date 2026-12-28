function checkQ14SixFollowingSource433(I,U){
  "use strict";
  const observations=[];
  function req(name,condition,detail=null){observations.push({name,pass:!!condition,detail});}
  const norm=s=>s.replace(/\s+/g," ").trim();
  const compact=s=>s.replace(/\s+/g,"");
  function body(role){const id=I.roles[role];if(!I.pool[id])throw Error("Missing role "+role);return I.pool[id].body;}
  function identity(s){return U.rawIdentity(U.utf8Encode(s,33554432));}
  function block(s,name){const m=new RegExp("private (?:theorem|def) "+name+"\\b").exec(s);if(!m)throw Error("Missing declaration "+name);const t=s.slice(m.index);const re=/\n(?:private (?:theorem|def)|theorem |\/--)/g;re.lastIndex=1;const e=re.exec(t);return t.slice(0,e?e.index:t.length).trimEnd()+"\n";}
  function stripComments(s){let out="",depth=0;for(let i=0;i<s.length;i++){if(s.slice(i,i+2)==="/-"){depth++;i++;continue;}if(depth&&s.slice(i,i+2)==="-/"){depth--;i++;continue;}if(depth)continue;if(s.slice(i,i+2)==="--"){while(i<s.length&&s[i]!=="\n")i++;out+="\n";continue;}out+=s[i];}if(depth)throw Error("Unclosed comment");return out;}
  const parse=Function(body("declaration_parser")+";return declaration;")();
  const L=Function(body("lexical")+";return q14ThreeLexical437;")()();
  const C=I.selected,source=body("source"),audit=body("audit");
  for(const [id,w] of Object.entries(I.pool)){
    const got=identity(w.body);
    req("whole-body-bytes:"+id,got.bytes===w.record.bytes);
    req("whole-body-sha256:"+id,got.sha256===w.record.sha256);
    req("whole-body-git:"+id,got.computed_git_blob===id&&got.computed_git_blob===w.record.computed_git_blob);
  }
  req("bounded-input-whole-bodies",Object.keys(I.pool).length===21);
  req("complete-input-source-only",I.status==="COMPLETE_BOUNDED_DIRECT_SOURCE_INPUT_UNCOMPILED");
  const parentEndpoint="three_growing_zero_following_a9_v_nine_exceptional_one_zero_t_seventeen_r8_q_fourteen_r_not_nine";
  const P=parse(body("parent_source"),parentEndpoint),D=parse(source,C.endpoint);
  req("literal-original63-header",D.header===P.header);
  req("exact-original63-argument-order",JSON.stringify(D.args)===JSON.stringify(P.args)&&D.args.length===63);
  req("mapped-frame-operands",JSON.stringify(C.frame_arguments)===JSON.stringify(P.args));
  req("one-parent-source-import",source.startsWith("import "+C.parentModule+"\n")&&(source.match(/^import /gm)||[]).length===1);
  req("one-public-endpoint",(source.match(/^theorem /gm)||[]).length===1);
  req("one-own-imported-audit-import",audit.startsWith("import "+C.module+"\n")&&(audit.match(/^import /gm)||[]).length===1);
  const resultParts=L.split(D.result,"∧");
  req("public-two-conjunct-shape",resultParts.length===2);
  req("whole-parent-result-literal",L.strip(resultParts[0])===P.result);
  const conds=C.conditions;
  req("seven-returned-conditions",conds.length===7);
  req("returned-condition-order",JSON.stringify(conds.map(x=>x.name))===JSON.stringify(["hDT","hRT","hGuardT","hQX","hGuardZ","hGuardK","hKSix"]));
  const parentReturn=L.split(L.split(P.result,"∧")[1],"→");
  const currentReturn=L.split(resultParts[1],"→");
  req("parent-six-returned-conditions",parentReturn.length===7);
  req("current-seven-returned-conditions",currentReturn.length===8);
  for(let i=0;i<6;i++)req("literal-parent-returned-condition:"+i,compact(L.strip(currentReturn[i]))===compact(L.strip(parentReturn[i])));
  req("only-added-returned-six",compact(L.strip(currentReturn[6]))==="s(i+11)=6");
  for(let i=0;i<7;i++)req("mapped-returned-condition:"+i,compact(L.strip(currentReturn[i]))===compact(L.strip(conds[i].type)));
  const groups=L.split(currentReturn[7],"∧");
  req("fourteen-output-groups",groups.length===14&&C.groups.length===14);
  for(let i=0;i<14;i++)req("full-output-group:"+i,compact(L.strip(groups[i]))===compact(L.strip(C.groups[i])));
  req("M-equality-boundary-retained",compact(L.strip(groups[0]))==="i+12≤L");
  req("no-new-strict-M-conclusion",!/i\+12<L(?!\+)/.test(compact(currentReturn[7])));
  req("guard-M-not-returned-assumption",!conds.some(x=>compact(x.type).includes("DoubleLowGuard(s(i+12))")));
  req("guard-M-iff-next-S",compact(groups[11]).includes("↔backCarrys(L+4)(i+13)=1"));
  req("guard-M-iff-V9",compact(groups[12]).includes("↔v(i+12)=9"));
  req("free-E-next-bit-retained",compact(groups[7]).includes("backCarrye(L+2)(i+13)≤1"));
  req("free-V-next-bit-retained",compact(groups[7]).includes("backCarryv(L+4)(i+13)≤1"));
  const sv=L.split(groups[10],"∨");
  req("two-S-V-phases",sv.length===2);
  req("V18-next-reflected-V-free",compact(sv[0]).includes("v(i+12)=18")&&!compact(sv[0]).includes("backCarryv(L+4)(i+13)="));
  req("V9-next-reflected-V-zero",compact(sv[1]).includes("v(i+12)=9")&&compact(sv[1]).includes("backCarryv(L+4)(i+13)=0"));
  req("fourteen-groups-whole-assembly",D.proof.includes("exact ⟨hMLe,"));
  req("parent-call-once",(D.proof.match(new RegExp(C.parentModule.replace(/\./g,"\\.")+"\\."+parentEndpoint,"g"))||[]).length===1);
  const callStart=D.proof.indexOf("have hWhole :=");
  const callEnd=D.proof.indexOf("\n  refine",callStart);
  req("exact-ordered-parent-call",norm(D.proof.slice(callStart,callEnd))===norm("have hWhole := "+C.parentModule+"."+parentEndpoint+" "+P.args.join(" ")));
  req("whole-parent-first",D.proof.includes("refine ⟨hWhole, ?_⟩"));
  req("exact-seven-intros",D.proof.includes("intro hDT hRT hGuardT hQX hGuardZ hGuardK hKSix"));
  req("exact-third-profile-projection",D.proof.includes("hWhole.1.1.2 hDT hRT hGuardT hQX hGuardZ hGuardK"));
  req("exact-unique-six-projection",D.proof.includes("(hWhole.2 hDT hRT hGuardT hQX hGuardZ hGuardK).2.2.2 hKSix"));
  req("public-omega-zero",!/\bomega\b/.test(D.proof));
  req("public-unfold-zero",!/\bunfold\b/.test(D.proof));
  req("public-no-finite-decision",!/\b(decide|native_decide|norm_num)\b/.test(D.proof));
  req("no-F-column-at-M",!D.proof.includes("hFA (i+12)")&&!D.proof.includes("column_constraints f L (i+12)"));
  req("literal-enlarged-room-supplier",D.proof.includes("q14_no_fourteen_indices L i hKRoom"));
  req("M-room-has-four-enlarged-widths",D.proof.includes("⟨hMLe,hMPos,hM1,hM2,hM3,hM4,hMPred⟩"));
  const map=JSON.parse(body("operand_map"));
  req("literal-map-header",map.original_header===P.header);
  req("mapped-parent-invocations-one",map.parent.invocations===1);
  req("seven-current-low-maps",map.maps.length===7&&map.maps.filter(x=>x.previous==="i+11").length===3);
  const mapStatements=[
    ["hAMap","e (i+12)+10*carry a (i+13)=a (i+12)+2+backCarry a (L+1) (i+12)"],
    ["hEMap","d (i+12)+10*carry e (i+13)=e (i+12)+10"],
    ["hDMap","u (i+12)+10*(carry d (i+13)+1)=2*d (i+12)+backCarry d (L+3) (i+13)"],
    ["hUMap","r (i+12)+10*carry u (i+13)=2*u (i+12)+backCarry u (L+3) (i+13)"],
    ["hRMap","q (i+12)+10*carry r (i+13)=2*r (i+12)+backCarry r (L+3) (i+13)"],
    ["hQMap","s (i+12)+10*carry q (i+13)=q (i+12)+10"],
    ["hSMap","v (i+12)+10*(carry s (i+13)+backCarry s (L+4) (i+12))=2*s (i+12)+backCarry s (L+4) (i+13)"]
  ];
  for(const [name,statement] of mapStatements){
    const m=new RegExp("have "+name+" :([\\s\\S]*?) := by").exec(D.proof);
    req("exact-normalized-map:"+name,!!m&&compact(m[1])===compact(statement));
  }
  for(const [row,width,admissible,room] of [["a","L+1","ha","hM1"],["e","L+2","he","hM2"],["d","L+3","hd","hM3"],["u","L+3","hu","hM3"],["r","L+3","hr","hM3"],["q","L+3","hq","hM3"],["s","L+4","hs","hM4"],["v","L+4","hv","hM4"]]){
    req("exact-current-column-width:"+row,D.proof.includes("column_constraints "+row+" ("+width+") (i+12) "+admissible+" "+room));
  }
  req("inherited-tail-applied-only-at-K",D.proof.includes("have hTail := hGuardTail (Or.inl hKSix)"));
  req("following-guard-defined-as-iff",D.proof.includes("have hGuard :")&&D.proof.includes("have hGuardNine := hGuard.trans"));
  const copies=map.copied_declarations;
  req("ten-copied-declarations",copies.length===10);
  for(const x of copies){
    req("copied-selected:"+x.name,block(source,x.name)===x.body);
    req("copied-complete-donor:"+x.name,!!I.pool[x.donor.computed_git_blob]&&block(I.pool[x.donor.computed_git_blob].body,x.name)===x.body);
  }
  const grow=block(source,"growing_balance");
  req("growing-current-low-RHS",grow.includes("q i + q (i - 1) + carry q i + backCarry q L i"));
  req("growing-literal-prior-index",grow.includes("backCarry q L (i - 1)"));
  req("nongrowing-literal-adapter",block(source,"nongrowing_balance").includes("2 * q i + carry q i + backCarry q L (i + 1)"));
  req("thirty-four-new-helpers",I.manual_helpers.length===34&&C.new_helpers.length===34);
  for(const h of I.manual_helpers){
    const d=parse(source,h.name),nats=[...d.header.matchAll(/\(([^():]+)\s*:\s*Nat\)/g)].flatMap(m=>m[1].trim().split(/\s+/)).length;
    req("manual-helper-header:"+h.name,d.header===h.header);
    req("manual-helper-conclusion:"+h.name,d.result===h.conclusion);
    req("manual-helper-Nat-count:"+h.name,nats===h.nat_values&&nats<=5);
    req("manual-helper-review:"+h.name,h.status==="MANUAL_LINEAR_IMPLICATION_REVIEW_SOURCE_ONLY"&&h.assessment.trim().length>0);
    req("opaque-helper-local-solver:"+h.name,/\bomega\b/.test(d.proof)&&!/\b(sorry|admit|native_decide)\b/.test(d.proof));
  }
  req("sixteen-manual-topics",I.manual_topics.length===16);
  req("bounded-contribution-disclosed",I.bounded_manual_contribution.contributor==="Zero437"&&I.bounded_manual_contribution.kind==="BOUNDED_MANUAL_ALGEBRA_ONLY");
  const examples=audit.split(/\n\nexample /).slice(1);
  req("eight-full-imported-examples",examples.length===8);
  const fullCall=C.module+"."+C.endpoint+" "+P.args.join(" ");
  for(let k=0;k<examples.length;k++){
    const b=examples[k],j=b.indexOf(" := by\n  exact ");if(j<0)throw Error("Audit delimiter "+k);
    const head=b.slice(0,j),rhs=b.slice(j+" := by\n  exact ".length).split("\n\n#print")[0].trim();
    const binder=k?P.header+"\n    "+conds.slice(0,k).map(x=>"("+x.name+" : "+x.type+")").join("\n    "):P.header;
    const remaining=conds.slice(k).map(x=>"("+x.type+")").join(" →\n    ");
    const result=k?(remaining?remaining+" →\n    ":"")+C.groups.join(" ∧\n    "):D.result;
    req("full-audit-type:"+k,head===binder+" :\n    "+result);
    req("full-audit-application:"+k,rhs===(k?"("+fullCall+").2 "+conds.slice(0,k).map(x=>x.name).join(" "):fullCall));
    req("full-audit-arity:"+k,C.audit_arities[k]===63+k);
    req("full-audit-no-unbound-inlets:"+k,conds.slice(0,k).every(x=>head.includes("("+x.name+" : ")));
  }
  req("source-axiom-query",source.includes("#print axioms "+C.endpoint+"\n"));
  req("imported-qualified-axiom-query",audit.includes("#print axioms "+C.module+"."+C.endpoint+"\n"));
  req("source-no-proof-placeholder",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(stripComments(source)));
  req("audit-no-proof-placeholder",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(stripComments(audit)));
  const inv=JSON.parse(body("inverse")),ip={};
  for(const w of inv.pool){ip[w.record.computed_git_blob]=w;const got=identity(w.body);req("inverse-whole-body:"+w.record.computed_git_blob,got.bytes===w.record.bytes&&got.sha256===w.record.sha256&&got.computed_git_blob===w.record.computed_git_blob);}
  req("inverse-two-pairs-two-stages",inv.pairs.length===2&&inv.counts.pairs===2&&inv.counts.stages===2&&inv.counts.positions===2&&inv.pool.length===3);
  for(const p of inv.pairs){
    req("inverse-new-file:"+p.id,!p.before_exists&&p.after_exists&&p.inverse.restore_absence===true);
    let current=ip[p.before].body;
    for(const s of p.stages){req("inverse-stage-before:"+p.id,identity(current).computed_git_blob===s.before);for(const z of s.spans){req("inverse-forward-span:"+p.id,current.slice(z.position,z.position+z.remove.length)===z.remove);current=current.slice(0,z.position)+z.insert+current.slice(z.position+z.remove.length);}req("inverse-stage-after:"+p.id,identity(current).computed_git_blob===s.after);}
    req("inverse-complete-after:"+p.id,current===body(p.id));
    for(const s of [...p.stages].reverse())for(const z of [...s.spans].reverse()){req("inverse-reverse-span:"+p.id,current.slice(z.position,z.position+z.insert.length)===z.insert);current=current.slice(0,z.position)+z.remove+current.slice(z.position+z.insert.length);}
    req("inverse-complete-before:"+p.id,current===ip[p.before].body&&current==="");
  }
  const first=JSON.parse(body("first_complete"));
  req("first-complete-whole-selected-source",first.source_body===source);
  req("first-complete-whole-selected-audit",first.audit_body===audit);
  req("first-pending-parent-author-retained",first.parent.author_packet==="PENDING_AT_CREATION_ROOT_OWNS_PACKAGING");
  req("first-pending-parent-peer-retained",first.parent.source_peer==="PENDING_AT_CREATION");
  const late=JSON.parse(body("late_parent_author_checks"));
  req("late-parent-author132-closed",late.status==="PASS"&&late.count===132&&late.passed===132&&late.failed===0);
  req("late-parent-author-no-native",late.native_invocations===0&&late.ancestor_gate_replays===0);
  const history=JSON.parse(body("history"));
  req("no-selected-source-correction",history.selected_source_corrections===0&&history.selected_audit_corrections===0);
  req("preparation-history-retained",history.preparation.length===3&&history.preparation.filter(x=>x.kind==="PREPARATION_ABORTED_BEFORE_DISPATCH").length===2);
  req("source-only-operation-boundary",I.operations.native===0&&I.operations.ancestor_gates===0&&I.operations.finite_search===0&&I.operations.provider_originals===0&&I.operations.ref_mutations===0);
  const failed=observations.filter(x=>!x.pass);
  return {schema:"p196-root179-q14-six-following-original63-source-comparison-v1",status:failed.length?"FAIL":"PASS",count:observations.length,passed:observations.length-failed.length,failed:failed.length,failures:failed,observations,selected:{source:I.pool[I.roles.source].record,audit:I.pool[I.roles.audit].record},manual_helper_assessments:I.manual_helpers.length,manual_topics:I.manual_topics.length,source_only:true,lean_invocations:0,native_invocations:0,finite_search_invocations:0,ancestor_gate_replays:0};
}
