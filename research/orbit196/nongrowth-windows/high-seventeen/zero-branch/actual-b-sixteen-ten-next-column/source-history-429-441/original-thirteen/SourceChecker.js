function checkActualQ10NextColumn(I,U,splitArgs){
 const out=[],q=(name,pass)=>out.push({name,pass:!!pass}),get=r=>I.pool[I.roles[r]].body;
 const s=get("source"),a=get("audit"),p=get("parent_source"),pa=get("parent_audit"),raw=get("raw_source"),m=I.operand_map;
 const name=m.endpoint,old="actual_high_seventeen_zero_b_sixteen_ten_guard";
 const section=(v,n)=>{const st=v.indexOf("theorem "+n),b=v.indexOf(":= by\n",st),end=v.indexOf("\n#print axioms",b);return{type:v.slice(st,b).trimEnd(),proof:v.slice(b+6,end),start:st,body:b,end};};
 const ss=section(s,name),ps=section(p,old),aa=section(a,"audit_"+name);
 const identity=(body,rec)=>{const x=U.rawIdentity(U.utf8Encode(body));return x.computed_git_blob===(rec.computed_git_blob||rec.git_blob)&&x.sha256===rec.sha256&&x.bytes===rec.bytes;};
 q("Selected source/audit complete identities",identity(s,I.selected.source)&&identity(a,I.selected.audit));
 q("Full selected public type",ss.type===m.full_public_type);
 q("Original13 and returned three branch premises literal",ss.type.startsWith(m.original_header.replace(old,name)));
 q("Whole previous actual result is retained",ss.type.includes("("+m.whole_parent_conclusion+") ∧"));
 q("Raw next consequence specialized exactly",ss.type.endsWith("("+m.instantiated_consequent.trim()+")"));
 const rm="    (q (i+4)=0 →\n",ri=raw.lastIndexOf(rm),rb=raw.indexOf(":= by\n",ri);
 const rawTail=raw.slice(ri+rm.length,rb).trimEnd();
 q("Raw implication source is complete",rawTail.endsWith(")")&&rawTail.slice(0,-1)===m.raw_consequent);
 q("Only declared numerical specialization",m.instantiated_consequent===m.raw_consequent.replace(/\bL\b/g,"W").replace(/\bi\b/g,"10").replace(/\bf\b/g,"ff"));
 q("Six private helper bodies reused literally",m.copied_helpers.length===6&&m.copied_helpers.every(x=>s.includes(x.body)&&p.includes(x.body)));
 q("Whole original actual frame literal",s.includes(m.copied_frame.body)&&p.includes(m.copied_frame.body));
 const cs=s.indexOf(m.raw_callee,ss.body)+m.raw_callee.length,ce=s.indexOf("  rcases hExtended with",cs),ops=splitArgs(s.slice(cs,ce));
 q("All60 raw operands unchanged",ops.length===60&&m.raw_operands.length===60&&ops.every((x,i)=>x===m.raw_operands[i].operand));
 q("Exactly one new raw application",s.split(m.raw_callee).length===2);
 q("Retained parent and next implication destructured",ss.proof.includes("  rcases hExtended with ⟨hResult,hNextColumn⟩"));
 const gs="  rcases scalar_actual_guards_fourteen_fifteen W hRoom12 with\n";
 q("Guard14 and both projections unchanged",ss.proof.slice(ss.proof.indexOf(gs),ss.proof.lastIndexOf("  exact"))===ps.proof.slice(ps.proof.indexOf(gs),ps.proof.lastIndexOf("  exact")));
 q("New implication consumes derived Q14 zero",ss.proof.trimEnd().endsWith("exact ⟨⟨hResult,hQZero,hSOne⟩,hNextColumn hQZero⟩"));
 const ep=ps.proof.replace("  have hResult :=\n    "+m.raw_original_callee,"  have hExtended :=\n    "+m.raw_callee).replace(gs,"  rcases hExtended with ⟨hResult,hNextColumn⟩\n"+gs).replace("  exact ⟨hResult,hQZero,hSOne⟩","  exact ⟨⟨hResult,hQZero,hSOne⟩,hNextColumn hQZero⟩");
 q("Complete public proof is precisely the additive composition",ss.proof===ep);
 q("No new helper or public arithmetic solver",(s.match(/private theorem /g)||[]).length===6&&!/\b(omega|native_decide|decide\s*\+)/.test(ss.proof));
 q("No proof placeholders or custom axioms",!/\b(sorry|admit|axiom|unsafe|implemented_by)\b/.test(s+"\n"+a));
 q("Single public source and imported audit",(s.match(/^theorem /gm)||[]).length===1&&(a.match(/^theorem /gm)||[]).length===1);
 q("Full imported audit repeats statement",aa.type===ss.type.replace("theorem "+name,"theorem audit_"+name));
 const full="P196.Direct196Nongrowth.HighSeventeenZeroActualBSixteenTenNextColumn."+name,ai=aa.proof.indexOf(full)+full.length,aops=splitArgs(aa.proof.slice(ai));
 q("Complete16 audit application",aops.join(" ")==="t W f ht hf hRoom hPrefix hPal hF7 hF8 hF9 hF10 hF11 hQEleven hDSixteen hQTen");
 q("Audit introduces original six arrows then branch three",aa.proof.startsWith("  intro hPal hF7 hF8 hF9 hF10 hF11\n  dsimp only\n  intro hQEleven hDSixteen hQTen\n"));
 q("Both axiom queries present",s.includes("#print axioms "+full)&&a.includes("#print axioms audit_"+name));
 const ci=I.creation_inverse,di=I.donor_inverse;
 q("Creation and donor inverse shapes",ci.pair_count===2&&ci.stage_count===2&&ci.position_count===2&&di.pair_count===2&&di.stage_count===2&&di.position_count===2);
 for(const [inv,label]of[[ci,"creation"],[di,"donor"]])for(let j=0;j<2;j++){const v=inv.stages[j],pair=inv.pairs[j];q(label+" complete reversible pair"+j,v.position_utf16===0&&v.before_text===pair.before.body&&v.after_text===pair.after.body&&identity(v.before_text,v.before_record)&&identity(v.after_text,v.after_record));}
 const bad=[];for(const [sha,v]of Object.entries(I.pool)){if(!identity(v.body,v.record)||(v.record.computed_git_blob||v.record.git_blob)!==sha)bad.push(sha);}
 q("Complete merged body custody",bad.length===0);
 q("Reused closed parent peer exact",I.roles.parent_peer_index==="d5252d91e239311ebb702cde991b81b37644c0c5"&&I.operations.parent_author_replays===0&&I.operations.parent_peer_replays===0);
 q("No native claim or hidden execution",I.native_result===null&&I.observed_axioms===null&&I.object===null&&I.operations.native===0&&I.operations.finite_search===0);
 return{schema:"p196-root179-actual13-q10-next-column-source-observations-v1",status:out.every(x=>x.pass)?"PASS":"FAIL",checks:out,check_count:out.length,failures:out.filter(x=>!x.pass),bad_pool_keys:bad,native:0,parent_replays:0,finite_search:0};
}
