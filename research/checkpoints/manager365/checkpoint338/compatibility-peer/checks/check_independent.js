function check429(I,pins){
 const z=JSON.parse(I.HELPERS),H=Function(z.H)(),E=Function(z.E+";return {apiDecl,binderArgs};")(),R=Function(z.R+";return {topBoundary,maskLeanPreservingLength};")(),X=Function(z.X+";return assertionBlocks;")();
 const api=JSON.parse(I.API),cs=JSON.parse(I.CONTRACTS),iv=JSON.parse(I.INVERSE),sp=JSON.parse(I.SUPPLY),checks=[];
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),norm=s=>R.maskLeanPreservingLength(String(s)).replace(/\s+/g," ").trim();
 function ok(name,pass){checks.push({name,pass:!!pass});}
 const bySha={};for(const[k,b]of Object.entries(I)){if(pins[k]){ok("identity:"+k,eq(H.ident(b),pins[k]));bySha[pins[k].git_blob]=b;}}
 for(const m of JSON.parse(I.AUTHOR_COMPLETE).members)ok("author-member:"+m.path,eq(H.ident(m.body),m.identity));
 for(const d of cs.own){const a=E.apiDecl(I.SOURCE,d.name),b=api.declarations.find(x=>x.name===d.name);
  for(const f of ["header","binders","type","body","declaration"])ok("own:"+d.name+":"+f,a[f]===d[f]&&norm(a[f])===norm(b[f]));
  ok("own:"+d.name+":args",eq(a.args,b.args));}
 for(const d of cs.used){const a=E.apiDecl(bySha[d.owner],d.name),b=api.used_contracts.find(x=>x.qualified===d.qualified);
  ok("owner:"+d.name,eq(H.ident(bySha[d.owner]),d.owner_identity));
  for(const f of ["header","binders","type","body","declaration"])ok("used:"+d.qualified+":"+f,a[f]===d[f]&&norm(a[f])===norm(b[f]));
  ok("used:"+d.qualified+":qualified",a.qualified===b.qualified);ok("used:"+d.qualified+":args",eq(a.args,b.args));}
 for(const d of api.copied_private){const a=E.apiDecl(bySha[d.owner.git_blob],d.name),b=E.apiDecl(I.SOURCE,d.name);ok("copy:owner:"+d.name,a.declaration===d.body);ok("copy:current:"+d.name,b.declaration===d.body);ok("copy:identity:"+d.name,eq(H.ident(d.body),d.declaration_identity));}
 const c=api.primitive_carry;ok("carry:namespace",c.declared_namespace==="DecimalDigits");ok("carry:span",bySha[c.source.git_blob].slice(c.offset_utf16,c.end_utf16)===c.body);ok("carry:qualifier",!/\bFoldedDecimal\.carry\b/.test(I.FULL));
 function audit(s){const bs=X(s),qs=[...s.matchAll(/^#print axioms (\S+)/gm)].map(m=>m[1]);return bs.map((b,i)=>{let t=b.slice(7).trim(),n=R.topBoundary(t,"colon");const binders=t.slice(0,n).trim();t=t.slice(n+1).trim();n=R.topBoundary(t,"assign");return{block:b,query:qs[i],binders,args:E.binderArgs(binders),type:t.slice(0,n).trim(),proof:t.slice(n+2).trim()};});}
 const full=audit(I.FULL),pub=audit(I.PUBLIC),base=audit(I.UV_FULL),one=audit(I.ONE_FULL),expected=[...base,...one.slice(301),...pub];
 ok("full:count",full.length===360&&new Set(full.map(a=>a.query)).size===360);ok("full:args",full.reduce((n,a)=>n+a.args.length,0)===3253);ok("full:bodies",full.filter(a=>/\brfl\b|\bconstructor\b/.test(a.proof)).length===203);
 ok("public:inventory",pub.length===6&&pub.reduce((n,a)=>n+a.args.length,0)===69&&pub.filter(a=>/\brfl\b/.test(a.proof)).length===4);
 ok("retention:counts",base.length===335&&one.length===320&&expected.length===360);
 expected.forEach((a,i)=>{for(const f of ["block","query","binders","type","proof"])ok("retained:"+i+":"+f,full[i][f]===a[f]);});
 for(const d of [...cs.own.filter(d=>!d.private),...cs.used]){const a=full.find(x=>x.query===d.qualified),app=d.qualified+" "+d.args.join(" ");ok("audit:present:"+d.qualified,!!a);if(!a)continue;
  ok("audit:binders:"+d.qualified,norm(a.binders)===norm(d.binders)&&eq(a.args,d.args));
  ok("audit:type:"+d.qualified,norm(a.type)===norm(d.kind==="theorem"?d.type:app+(d.type==="Prop"?" ↔ ":" = ")+"("+d.body+")"));
  ok("audit:proof:"+d.qualified,d.kind==="theorem"?norm(a.proof)===norm("by exact "+(d.name==="nine_band_step"?"@":"")+app):/\brfl\b|\bconstructor\b/.test(a.proof));}
 let s=I.PARTITION_PREDECESSOR;
 for(const[i,st]of iv.stages.entries()){ok("forward:from:"+i,eq(H.ident(s),st.from));for(const[k,[old,next]]of st.spans.entries()){ok("forward:unique:"+i+":"+k,s.split(old).length===2);s=s.replace(old,next);}ok("forward:to:"+i,eq(H.ident(s),st.to));}
 ok("forward:whole",s===I.SOURCE);
 for(let i=iv.stages.length-1;i>=0;i--){const st=iv.stages[i];for(let k=st.spans.length-1;k>=0;k--){const[old,next]=st.spans[k];ok("reverse:unique:"+i+":"+k,s.split(next).length===2);s=s.replace(next,old);}ok("reverse:from:"+i,eq(H.ident(s),st.from));}
 ok("reverse:whole",s===I.PARTITION_PREDECESSOR);
 const fa=iv.full_assembly;ok("full:construction",fa.prefix+I.UV_FULL+fa.separator+fa.supplier_tail+fa.separator+fa.ownRest===I.FULL);ok("full:parent-inverse",I.FULL.slice(fa.prefix.length,fa.prefix.length+I.UV_FULL.length)===I.UV_FULL);ok("full:supplier-tail",I.ONE_FULL.slice(fa.supplier_tail_start_utf16)===fa.supplier_tail);
 const ac=iv.audit_completion;ok("audit-completion:forward",I.PRE_CLOSURE_FULL.replace(ac.before,ac.after)===I.FULL);ok("audit-completion:reverse",I.FULL.replace(ac.after,ac.before)===I.PRE_CLOSURE_FULL);
 const d=n=>cs.own.find(x=>x.name===n);
 ok("old-state:first",norm(d("DirectFlatUVCompatibilityData").body).startsWith("H4NineAt W P q h p g u v i 8 9 9 0 1 0 1 ∧ EightSeventeenUVAt W u v q i ∧"));
 ok("old-return:first",norm(d("DirectFlatUVReturnData").body).startsWith("DirectFlatUVCompatibilityData W P q h p g u v i ∧ GrowingCoupledLowExit W P q h p g j ∧"));
 ok("caller:22",eq(d("direct_flat_uv_return").args,["W","P","q","h","p","g","u","v","i","j","ctx","hu","hv","cu","cv","uv","vq","limit","room","supplied","exited","before"]));
 ok("trigger:two-antecedents",norm(d("DirectFlatUVReturnData").body).includes("((carry u (W - i) = 1 ∧ carry v (W - i) = 1) → q (i + 1) = 10 →"));
 ok("old-one:parameters",d("DirectFlatUVCompatibilityData").body.includes("(1 - carry u (W - i)) (carry u i) (carry v i)"));
 ok("old-ten:parameters",d("DirectFlatUVCompatibilityData").body.includes("TenPhaseMiddleAt W P q h p g u v i (carry u i) (carry v i)"));
 ok("high:Q8-b0",d("HighDirectFlatUVMiddleAt").body.includes("carry v i = 0 ∧ v i = 14 ∧ u i + carry u i = 17"));
 ok("high:Q8-b1",d("HighDirectFlatUVMiddleAt").body.includes("carry v i = 1 ∧ v i = 13 ∧ u i = 16"));
 ok("high:Q17",d("HighDirectFlatUVMiddleAt").body.includes("carry u i = 1 ∧ u i = 18"));
 ok("high:actual-cap",I.SOURCE.includes("have uCap : u i ≤ 18 := inverse.1.1.1"));
 ok("room:before-map",d("next_at").body.indexOf("have nextRoom : i + 1 < W")<d("next_at").body.indexOf("have cells := physical_cells"));
 ok("actual:previous-index",d("direct_flat_uv_return").body.includes("simp only [previous] at qc"));
 for(const t of ["rw [u1] at uc","rw [v1] at vc","rw [hl, hb] at hc","rw [pl, pb] at pc"])ok("actual:cut:"+t,I.SOURCE.includes(t));
 ok("same-j:strict",I.SOURCE.includes("obtain ⟨nextStrict, nextBand⟩ := nineAt g9"));
 ok("next-UV:inner",d("HighDirectFlatUVTenAt").body.endsWith("carry u (W - (i + 1)) = 1 ∧ carry v (W - (i + 1)) = 1"));
 ok("no-old-phase-cast",!/\bTenCarryPhaseAt\b/.test(R.maskLeanPreservingLength(I.SOURCE)));
 ok("no-unavailable-proof",!/\b(by_contra|sorry|admit|native_decide)\b/.test(R.maskLeanPreservingLength(I.SOURCE)));
 ok("pending-history",sp.parent_peer_at_construction==="ROOT_PENDING_AT_CONSTRUCTION");
 const dp=JSON.parse(I.UV_PEER),dr=JSON.parse(I.UV_PEER_RECEIPT),dependency=JSON.parse(I.DEPENDENCY);
 ok("UV-peer:source",JSON.stringify(dp.selected).includes(pins.UV_SOURCE.git_blob));
 ok("UV-peer:receipt",dr.decision.git_blob===pins.UV_PEER.git_blob);
 ok("UV-peer:additive",dependency.later_uv_peer.decision.git_blob===pins.UV_PEER.git_blob&&dependency.later_uv_peer.receipt.git_blob===pins.UV_PEER_RECEIPT.git_blob);
 const correction=JSON.parse(I.CLARIFICATION);
 for(const[k,r]of Object.entries({source_unchanged:"SOURCE",public_unchanged:"PUBLIC",full_unchanged:"FULL",original_supply:"SUPPLY",base_complete:"AUTHOR_COMPLETE",base_receipt:"AUTHOR_RECEIPT"}))ok("clarification:"+k,eq(correction[k],pins[r]));
 ok("clarification:original",correction.original_text===sp.conditional_return.trigger);
 ok("clarification:joint",correction.joint_conditions==="carry u (W - i) = 1 ∧ carry v (W - i) = 1 ∧ q (i + 1) = 10");
 ok("clarification:source-clause",norm(d("DirectFlatUVReturnData").body).includes(norm(correction.complete_source_clause)));
 ok("clarification:no-source-audit-change",correction.source_change===false&&correction.audit_change===false);
 ok("native:zero",Object.values(api.execution).every(x=>x===0));
 const failed=checks.filter(x=>!x.pass);return{schema:"P196.R429.IndependentCheckReport.v1",status:failed.length?"FAIL_SOURCE_DATA_CHECKS":"PASS_SOURCE_DATA_CHECKS_UNCOMPILED",checks:checks.length,passed:checks.length-failed.length,failed:failed.length,failures:failed,results:checks,execution:{native:0,host:0,provider:0,ref:0,enumeration:0,lean_parser:0}};
}
