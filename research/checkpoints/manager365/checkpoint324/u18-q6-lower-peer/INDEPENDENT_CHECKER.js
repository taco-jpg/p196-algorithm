return function(I,H,P,A,F){
 const tests=[];
 const add=(name,pass,detail)=>tests.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
 const eq=(x,y)=>JSON.stringify(x)===JSON.stringify(y),norm=s=>s.replace(/\s+/g," ").trim();
 const ds=s=>P.scan(s).map(d=>{const z=d.declaration.slice(0,P.mask(d.declaration).trimEnd().length).trimEnd();return{...d,declaration:z,body:z.slice(P.top(z,":=")+2).trim()};});
 for(const[k,v]of Object.entries(I)){add("identity."+k,eq(H.ident(v.body),v.identity));add("whole_read."+k,v.whole_readback===true);}
 const C=JSON.parse(I.complete.body),R=JSON.parse(I.receipt.body),api=JSON.parse(I.api.body),inv=JSON.parse(I.inverse.body),author=JSON.parse(I.authorChecks.body);
 add("receipt.complete",eq(R.complete,I.complete.identity));add("receipt.member_count",R.members.length===7);
 for(const m of C.members){add("author_member."+m.name,eq(H.ident(m.body),m.identity));const rm=R.members.find(x=>x.name===m.name);add("receipt.member."+m.name,!!rm&&eq(rm.identity,m.identity)&&rm.verified===true);}
 for(const [k,p]of [["source","source"],["public","publicAudit"],["full","fullAudit"]])add("selected."+k,eq(C.selected[k],I[p].identity));
 for(const[k,p]of [["source","source"],["public_audit","publicAudit"],["full_audit","fullAudit"]])add("api.selected."+k,eq(api[k],I[p].identity));
 const own=ds(I.source.body),parent=ds(I.parent.body),entry=ds(I.entry.body),pub=own.filter(d=>!d.private);
 add("declaration_count",own.length===13);add("public_count",pub.length===4);add("public_arguments",pub.reduce((s,d)=>s+d.args.length,0)===34);
 add("only_expected_public",eq(pub.map(d=>d.name),["EighteenTenUpstreamPorts","EighteenElevenUpstreamPorts","EighteenAncestralSixthData","eighteen_ancestral_sixth"]));
 add("api.own_count",api.own.length===own.length);
 for(const d of own){const m=api.own.find(x=>x.name===d.name);add("api.present."+d.name,!!m);if(!m)continue;
   add("api.header."+d.name,d.header===m.header);add("api.arguments."+d.name,eq(d.args,m.arguments));add("api.result."+d.name,d.type===m.type);
   add("api.body."+d.name,d.body===m.body);add("api.kind."+d.name,d.kind===m.kind);add("api.private."+d.name,d.private===m.private);add("api.qualified."+d.name,d.qualified===m.qualified);
 }
 const copied=["Cell","actual_ng_cell","actual_back","actual_growing_eq","GCell","actual_growing_cell","growing_after_nine","cell_nine_no_carry"];
 for(const n of copied){const d=own.find(x=>x.name===n),p=parent.find(x=>x.name===n),m=api.helper_reuse.find(x=>x.name===n),j=inv.helper_reuse.find(x=>x.name===n);
 add("helper.literal."+n,d.declaration===p.declaration);add("helper.api_identity."+n,eq(H.ident(d.declaration),m.literal_declaration));add("helper.inverse_join."+n,eq(m,j));add("helper.owner."+n,m.owner===I.parent.identity.git_blob);}
 const audits=A(I.publicAudit.body,P),full=A(I.fullAudit.body,P),inherited=A(I.parentFull.body,P);
 const counts=a=>[a.length,a.reduce((s,x)=>s+x.args.length,0),a.filter(x=>/\brfl\b/.test(x.proof)).length];
 add("public.counts",eq(counts(audits),[4,34,3]));add("full.counts",eq(counts(full),[34,221,23]));add("parent.counts",eq(counts(inherited),[30,187,20]));
 add("api.counts",eq(api.counts,{public:[4,34,3],full:[34,221,23]}));
 for(let i=0;i<pub.length;i++){const d=pub[i],a=audits[i],b=full[30+i],want=d.kind==="def"?d.qualified+" "+d.args.join(" ")+" ↔ ("+d.body+")":d.type;
 add("public.binders."+d.name,a.binders===d.binders);add("public.arguments."+d.name,eq(a.args,d.args));add("public.full_result_body."+d.name,norm(a.type)===norm(want));add("public.query."+d.name,a.query===d.qualified);
 add("public.namespace."+d.name,a.opens.includes(d.namespace));add("public.proof."+d.name,norm(a.proof)===(d.kind==="def"?"exact Iff.rfl":"exact "+d.qualified+" "+d.args.join(" ")));
 add("combined.new_block."+d.name,a.block===b.block);add("combined.query."+d.name,a.query===b.query);add("combined.namespace."+d.name,b.opens.includes(d.namespace));
 }
 for(let i=0;i<inherited.length;i++){add("inherited.block."+i,inherited[i].block===full[i].block);add("inherited.query."+i,inherited[i].query===full[i].query);}
 add("full.forward_exact",I.fullAudit.body===inv.full_audit.prefix+I.parentFull.body+inv.full_audit.suffix);
 add("full.inverse_exact",I.fullAudit.body.slice(inv.full_audit.prefix.length,-inv.full_audit.suffix.length)===I.parentFull.body);
 add("full.base_identity",eq(inv.full_audit.base,I.parentFull.identity));add("full.after_identity",eq(inv.full_audit.after,I.fullAudit.identity));
 for(const f of inv.new_files){const v=f.path.startsWith("P196/")?I.source:I.publicAudit;add("creation.body."+f.path,f.body===v.body);add("creation.identity."+f.path,eq(f.after,v.identity));add("creation.absent_before."+f.path,f.before===null);}
 const th=own.find(d=>d.name==="eighteen_ancestral_sixth"),pt=parent.find(d=>d.name==="eight_eighteen_upstream");
 const prefix="(L W P : Nat) (a r u v q h p g b : Nat → Nat)\n    (old : ";
 add("caller.exact_old_binder",th.binders===prefix+pt.type+")");
 add("caller.exact_old_result_first",th.type==="("+pt.type+") ∧\n    EighteenAncestralSixthData L W a r u v q");
 add("caller.exact_args",eq(th.args,["L","W","P","a","r","u","v","q","h","p","g","b","old"]));
 add("api.parent_type",api.parent_result.type===pt.type);add("retained.constructor",th.body.includes("refine ⟨kept, lower, qlow7, qback, ?_, ?_⟩"));
 add("no_new_existential",!/[∃]/.test(P.mask(I.source.body)));add("no_actual_wrapper",pub.filter(d=>d.kind==="theorem").every(d=>d.name==="eighteen_ancestral_sixth"));
 const ownNs="Direct196Nongrowth.TwoEntryTenEighteenAncestralReturnCore";
 add("only_import",eq([...I.source.body.matchAll(/^import\s+(\S+)$/gm)].map(x=>x[1]),["P196.Direct196Nongrowth.TwoEntryTenEightEighteenUpstreamCore"]));
 add("explicit_namespace",I.source.body.includes("namespace "+ownNs+"\n"));
 add("strict_options",I.source.body.includes("set_option autoImplicit false")&&I.source.body.includes("set_option Elab.async false"));
 add("no_axiom_or_placeholder",!/\b(?:sorry|admit|native_decide|unsafe)\b|^\s*axiom\s/m.test(P.mask(I.source.body)));
 add("no_linter_suppression",!/set_option\s+linter\./.test(I.source.body));
 add("no_reserved_prefix_binder",!/\b(?:have|let)\s+prefix\b|\(prefix\s*:/.test(P.mask(I.source.body)));
 add("ground_rewrite_guarded",I.source.body.includes("rw [u718, ul7] <;> decide"));
 add("canonical_carry_audit_owner",!/\bFoldedDecimal\.carry\b/.test(I.fullAudit.body)&&I.fullAudit.body.includes("DecimalDigits.carry q (i + 1)"));
 const publicDefs=pub.filter(d=>d.kind==="def"),expectedSizes=[20,11,5];
 for(let i=0;i<publicDefs.length;i++){const d=publicDefs[i],fields=F(d.body);add("fields."+d.name,fields.length===expectedSizes[i]);
 const allowed=new Set([...d.args,"carry","EighteenTenUpstreamPorts","EighteenElevenUpstreamPorts"]);
 const ids=[...new Set(d.body.match(/\b[A-Za-z_][A-Za-z0-9_]*\b/g)||[])];add("bound_names."+d.name,ids.every(x=>allowed.has(x)),ids);
 for(const n of d.args)add("parameter_use."+d.name+"."+n,new RegExp("\\b"+n+"\\b").test(d.body));
 }
 const data=parent.find(d=>d.name==="EightEighteenUpstreamData"),fields=F(data.body),system=entry.find(d=>d.name==="EightEntrySystem");
 add("parent_data_fields",fields.length===30);add("system_fields",F(system.body).length===16);
 const helper=own.find(d=>d.name==="r_eight_zero_back");
 for(const [n,d]of [["helper",helper],["main",th]]){const m=d.body.match(/rcases data with ⟨([\s\S]*?)⟩/);add("destructure.data."+n,!!m&&m[1].split(",").map(x=>x.trim()).length===30);const s=d.body.match(/rcases system with ⟨([\s\S]*?)⟩/);add("destructure.system."+n,!!s&&s[1].split(",").map(x=>x.trim()).length===16);}
 const exacts=[
 ["true_R_reflection","have rback7 := actual_back W r 7 ar (by omega)"],
 ["true_A_growing","GCell (a 7) (a 6) (r 7) (carry a 7) (carry a (L - 6))\n    (carry a 8) (carry a (L - 7)) (carry a (L - 8))"],
 ["true_R_to_U","Cell (r 7) (u 7) (carry r 7) (carry r (W - 7))\n    (carry r 8) (carry r (W - 8))"],
 ["true_U_to_V","Cell (u 7) (v 7) (carry u 7) (carry u (W - 7))\n    (carry u 8) (carry u (W - 8))"],
 ["true_V_to_Q","Cell (v 7) (q 7) (carry v 7) (carry v (W - 7))\n    (carry v 8) (carry v (W - 8))"],
 ["U_reflection","have uback7 := actual_back W u 7 au (by omega)"],
 ["V_reflection","have vback7 := actual_back W v 7 av (by omega)"],
 ["Q_reflection","have qback6 := actual_back W q 6 aq (by omega)"]
 ];for(const[n,s]of exacts)add("source_join."+n,I.source.body.includes(s));
 add("helper.same_system_data",th.body.split("keptSystem keptData rSix rBack").length-1===2);
 add("whole_parent_first_source",th.body.startsWith("by\n  have kept := old"));
 add("no_q7_caller_assumption",!/\(.*q\s+7\s*=/.test(th.binders));
 const peer=JSON.parse(I.parentPeer.body);add("closed_parent_reuse",peer.status==="PASS_SOURCE_API_SCOPE_ONLY_UNCOMPILED"&&eq(peer.selected_source,I.parent.identity));
 add("closed_parent_full_join",eq(peer.selected_audits.full,I.parentFull.identity));
 add("author_report_counts",eq(author.counts,{total:26,passed:26,failed:0})&&author.checks.length===26&&author.checks.every(x=>x.pass));
 const authorReproduced=[
 ["public counts",eq(counts(audits),[4,34,3])],["full counts",eq(counts(full),[34,221,23])],
 ...pub.flatMap(d=>{const a=audits.find(x=>x.query===d.qualified);const want=d.kind==="def"?d.qualified+" "+d.args.join(" ")+" ↔ ("+d.body+")":d.type;return[[d.name+" ordered binders",eq(a.args,d.args)],[d.name+" full type",norm(a.type)===norm(want)],[d.name+" own namespace",a.opens.includes(d.namespace)]]}),
 ["parent full literal",I.fullAudit.body===inv.full_audit.prefix+I.parentFull.body+inv.full_audit.suffix],
 ["old input literal",th.binders===prefix+pt.type+")"],
 ["old output first",th.type==="("+pt.type+") ∧\n    EighteenAncestralSixthData L W a r u v q"],
 ["body forbidden placeholders",!/\b(?:sorry|admit|native_decide)\b/.test(P.mask(I.source.body))],
 ...copied.map(n=>["literal helper "+n,own.find(d=>d.name===n).declaration===parent.find(d=>d.name===n).declaration])
 ].map(([name,pass])=>({name,pass}));
 add("author26_reproduced",eq(authorReproduced,author.checks));
 return{schema:"p196-390-u18-ancestral-sixth-independent-checks-v1",status:"SOURCE_API_SCOPE_ONLY_UNCOMPILED",selected:{source:I.source.identity,public:I.publicAudit.identity,full:I.fullAudit.identity},counts:{total:tests.length,passed:tests.filter(t=>t.pass).length,failed:tests.filter(t=>!t.pass).length},failed:tests.filter(t=>!t.pass),author26_reproduced:authorReproduced,tests,execution:{javascript_source_data:true,lean_parser:0,native:0,host:0,provider:0,ref:0,enumeration:0}};
};