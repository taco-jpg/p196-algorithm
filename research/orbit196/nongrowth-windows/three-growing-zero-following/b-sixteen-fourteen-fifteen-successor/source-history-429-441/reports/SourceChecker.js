function checkDH15Source(I,U,D){
 const checks=[],add=(name,pass)=>checks.push({name,pass:!!pass});
 const rec=s=>U.rawIdentity(U.utf8Encode(s)),id=x=>[x.bytes,x.sha256,x.computed_git_blob||x.git_blob].join("/"),same=(a,b)=>id(a)===id(b),get=k=>I.pool[k].body;
 for(const[k,v]of Object.entries(I.pool)){const r=rec(v.body);add("Whole pooled body "+k,r.computed_git_blob===k&&same(r,v.record));}
 const M=JSON.parse(get(I.refs.map)),V=JSON.parse(get(I.refs.inverse)),S=get(I.refs.source),A=get(I.refs.audit),P=get(I.refs.parent_source);
 const n=D(S,I.endpoint),p=D(P,I.parent_endpoint);let ai=0;const aa=A.replace(/^example\b/gm,()=>"theorem audit_"+ai++);const audits=[0,1,2].map(j=>D(aa,"audit_"+j));
 add("Literal original60 header",n.header===p.header&&n.args.length===60&&JSON.stringify(n.args)===JSON.stringify(p.args));
 add("Entire parent and conditional conclusion",n.result===M.complete_result&&n.result.startsWith("("+p.result+") ∧\n    (d (i+4)=15 →"));
 add("DH15 and guard are returned only",!n.header.includes("d (i+4)=15")&&!n.header.includes("hGuardH")&&M.new_caller_hypotheses.length===0);
 add("Literal60 parent application",n.proof.split(I.parent_module+"."+I.parent_endpoint).length===2&&n.proof.includes(M.exact_parent_operand_block)&&M.exact_parent_operand_block.trim().split(/\s+/).join(" ")===p.args.join(" "));
 add("Full public proof bound",n.proof===M.complete_public_proof.trim());
 add("Three complete audit interfaces",ai===3&&audits.map(x=>x.args.length).join(",")==="60,61,62"&&audits[0].type===n.type&&audits[1].result===M.conditional_result&&audits[2].result==="(q (i+4)=10 ∧ s (i+4)=6) ∨ (q (i+4)=13 ∧ s (i+4)=9)");
 const call=I.module+"."+I.endpoint+" "+n.args.join(" ");
 add("Main audit exact application",audits[0].proof.replace(/\s+/g," ").trim()==="exact "+call);
 add("Conditional audit exact application",audits[1].proof==="exact ("+call+").2 hDH");
 add("Guard audit exact twenty-field projection",audits[2].proof==="have hFull := ("+call+").2 hDH\n  exact hFull"+".2".repeat(20)+" hGuardH");
 add("Imports and axiom queries",S.startsWith("import "+I.parent_module+"\n")&&A.startsWith("import "+I.module+"\n")&&S.includes("#print axioms "+I.endpoint)&&A.includes("#print axioms "+I.module+"."+I.endpoint));
 add("No hole or new axiom",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(S+A));
 add("No public solver",!/\b(omega|aesop|unfold|native_decide)\b/.test(n.proof));
 for(const c of M.copied_declarations)add("Literal donor "+c.name,S.includes(c.body)&&get(c.donor.computed_git_blob||c.donor.git_blob).includes(c.body));
 for(const h of M.new_helpers){add("Whole helper "+h.name,S.includes(h.body)&&same(rec(h.body),h.record));add("Bounded helper "+h.name,h.nat_values<=4&&!D(S,h.name).header.includes("Nat → Nat"));}
 add("28 private declarations accounted",M.copied_declarations.length===16&&M.new_helpers.length===12&&(S.match(/^private (?:def|theorem) /gm)||[]).length===28);
 add("Two complete creation pairs",V.pair_count===2&&V.stage_count===2&&V.position_count===2);
 for(let j=0;j<2;j++){const x=V.stages[j],p=V.pairs[j],a=V.pool[p.before.computed_git_blob].body,b=V.pool[p.after.computed_git_blob].body;add("Exact creation and inverse "+j,x.pair===j&&x.start_utf16===0&&a===""&&x.before_text===""&&x.after_text===b&&same(rec(a),p.before)&&same(rec(b),p.after)&&b===(j===0?S:A));}
 for(const t of M.manual_topics)add("Manual inlet "+t.topic,t.anchors.every(a=>S.includes(a)));
 add("First pair unchanged",same(M.selected.source,rec(S))&&same(M.selected.audit,rec(A))&&M.source_edits_after_first_pair===0);
 return {schema:"p196-root179-q14-dh15-author-source-checks-v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_ONLY_NATIVE_PENDING":"FAIL_SOURCE_REVIEW",checks,count:checks.length,failed:checks.filter(x=>!x.pass),audit_arities:[60,61,62],copied_declarations:16,new_helpers:12,max_new_scalar_nat_values:4,manual_topics:M.manual_topics.length,source:rec(S),audit:rec(A),operations:{native:0,parent_gate:0,finite_search:0,source_edits:0},qualification:"Source identities, interfaces and symbolic inlets only; no Lean compilation or kernel admission."};
}
