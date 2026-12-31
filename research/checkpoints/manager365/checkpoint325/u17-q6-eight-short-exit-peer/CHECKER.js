return function(I,H,P,A,F){
 const T=[],add=(name,pass,detail)=>T.push({name,pass:!!pass,...(detail===undefined?{}:{detail})}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),norm=s=>s.replace(/\s+/g," ").trim();
 const ds=s=>P.scan(s).map(d=>{const z=d.declaration.slice(0,P.mask(d.declaration).trimEnd().length).trimEnd();return{...d,declaration:z,body:z.slice(P.top(z,":=")+2).trim()};});
 for(const[k,v]of Object.entries(I)){add("identity."+k,same(H.ident(v.body),v.identity));add("whole_read."+k,v.whole_readback===true);}
 const C=JSON.parse(I.complete.body),receipt=JSON.parse(I.receipt.body),api=JSON.parse(I.API.body),inv=JSON.parse(I.INVERSE.body),supply=JSON.parse(I.SUPPLY.body);
 add("receipt.complete",same(receipt.complete,I.complete.identity));
 add("author.record_count",C.records.length===16);
 for(const m of C.records)add("author_record."+m.path,same(H.ident(m.body),m.identity));
 for(const[k,expected]of [["source","SOURCE"],["public","PUBLIC"],["imported_delta","IMPORTED"],["full","FULL"]])add("selected."+k,same(C.selected[k],I[expected].identity));
 const own=ds(I.SOURCE.body),core=ds(I.CORE.body),outer=ds(I.OUTER.body),entry=ds(I.ENTRY.body),pub=own.filter(d=>!d.private);
 add("own.count",own.length===17);add("public.count",pub.length===2);add("private.count",own.filter(d=>d.private).length===15);
 add("public.names",same(pub.map(d=>d.name),["SeventeenEightExitData","seventeen_older_short_exit"]));
 for(const d of own){const m=(d.private?api.private:api.public).find(x=>x.name===d.name);add("api.present."+d.name,!!m);if(!m)continue;
 for(const k of ["qualified","namespace","kind","header","binders","type","args","arity","body","declaration"])add("api."+d.name+"."+k,same(d[k],m[k]));
 }
 const owners={CORE:core,OUTER:outer,ENTRY:entry,GROWING:ds(I.GROWING.body),COUPLED:ds(I.COUPLED.body),UNIFORM:ds(I.UNIFORM.body)};
 const pb=A(I.PUBLIC.body,P),ib=A(I.IMPORTED.body,P),fb=A(I.FULL.body,P),oldb=A(I.PARENT_FULL.body,P);
 const counts=xs=>({queries:xs.length,arguments:xs.reduce((n,x)=>n+x.args.length,0),bodies:xs.filter(x=>/\brfl\b/.test(x.proof)||x.proof.startsWith("constructor")).length});
 add("public.counts",same(counts(pb),{queries:2,arguments:25,bodies:1}));
 add("delta.counts",same(counts(ib),{queries:1,arguments:8,bodies:0}));
 add("parent.counts",same(counts(oldb),{queries:283,arguments:2237,bodies:157}));
 add("full.counts",same(counts(fb),{queries:286,arguments:2270,bodies:158}));
 for(const [name,xs]of [["public",pb],["imported_delta",ib],["parent",oldb],["full",fb]])add("api.counts."+name,same(counts(xs),api.counts[name]));
 const query=s=>[...s.matchAll(/^#print axioms\s+(\S+)\s*$/gm)].map(m=>m[1]);
 add("full.query_inventory",same(query(I.FULL.body),api.full_query_inventory));add("full.query_order",same(query(I.FULL.body),[...query(I.PARENT_FULL.body),...query(I.IMPORTED.body),...query(I.PUBLIC.body)]));
 add("full.query_unique",new Set(query(I.FULL.body)).size===286);
 const checkContract=(label,d,a)=>{const expect=d.kind==="def"?d.qualified+" "+d.args.join(" ")+" ↔ ("+d.body+")":d.type;add(label+".args",same(d.args,a.args));add(label+".binders",d.binders===a.binders);add(label+".type_body",norm(a.type)===norm(expect));add(label+".query",a.query===d.qualified);add(label+".namespace",a.opens.includes(d.namespace));add(label+".proof",norm(a.proof)===(d.kind==="def"?"exact Iff.rfl":"exact "+d.qualified+" "+d.args.join(" ")));};
 pub.forEach((d,i)=>{checkContract("public."+d.name,d,pb[i]);add("full.public_block."+d.name,pb[i].block===fb[284+i].block);});
 const step=owners.COUPLED.find(d=>d.name==="coupled_nine_step");checkContract("delta.coupled_nine_step",step,ib[0]);add("full.delta_block",ib[0].block===fb[283].block);
 add("full.forward",I.FULL.body===inv.full_audit.prefix+I.PARENT_FULL.body+inv.full_audit.suffix);
 add("full.inverse",I.FULL.body.slice(inv.full_audit.prefix.length,-inv.full_audit.suffix.length)===I.PARENT_FULL.body);
 add("full.before_pin",same(inv.full_audit.before_identity,I.PARENT_FULL.identity));add("full.after_pin",same(inv.full_audit.after_identity,I.FULL.identity));
 add("source.creation_before",inv.source_creation.before==="");add("source.creation_body",inv.source_creation.after===I.SOURCE.body);add("source.creation_identity",same(inv.source_creation.after_identity,I.SOURCE.identity));
 for(const [i,key]of ["PUBLIC","IMPORTED"].entries()){const v=inv.audit_creations[i];add("audit.creation_before."+key,v.before==="");add("audit.creation_body."+key,v.after===I[key].body);add("audit.creation_identity."+key,same(v.after_identity,I[key].identity));}
 for(const u of api.used_public){const d=owners[u.owner_key].find(x=>x.name===u.name);add("used.owner."+u.name,same(I[u.owner_key].identity,u.source));for(const k of ["qualified","namespace","header","binders","type","args","arity","body","declaration"])add("used."+u.name+"."+k,same(d[k],u[k]));const ar=fb.find(x=>x.query===u.qualified);add("used.audit_present."+u.name,!!ar);if(ar){const want=d.kind==="def"?d.qualified+" "+d.args.join(" ")+" ↔ ("+d.body+")":d.type;add("used.audit_type."+u.name,norm(ar.type)===norm(want));add("used.audit_args."+u.name,same(ar.args,d.args));}}
 const bysha=Object.fromEntries(Object.entries(owners).map(([k,d])=>[I[k].identity.git_blob,d]));
 for(const cp of inv.copied_private){const orig=bysha[cp.owner].find(x=>x.name===cp.name),chosen=own.find(x=>x.name===cp.name);add("copy.owner."+cp.name,orig.declaration===cp.original);let text=cp.original;
 for(const x of [...cp.guarded_sequence_edits].reverse()){add("copy.before."+cp.name+"."+x.order,text.slice(x.offset,x.offset+x.before.length)===x.before);text=text.slice(0,x.offset)+x.after+text.slice(x.offset+x.before.length);}
 add("copy.forward."+cp.name,text===chosen.declaration);add("copy.selected."+cp.name,text===(cp.selected||cp.original));let shift=0;const es=cp.guarded_sequence_edits.map(x=>{const e={...x,after_offset:x.offset+shift};shift+=x.after.length-x.before.length;return e;});
 for(const x of es.reverse()){add("copy.inverse_before."+cp.name+"."+x.order,text.slice(x.after_offset,x.after_offset+x.after.length)===x.after);text=text.slice(0,x.after_offset)+x.before+text.slice(x.after_offset+x.after.length);}
 add("copy.inverse."+cp.name,text===cp.original);}
 const data=own.find(d=>d.name==="SeventeenEightExitData"),main=own.find(d=>d.name==="seventeen_older_short_exit"),proof=own.find(d=>d.name==="eight_exit_from_carry"),old=outer.find(d=>d.name==="EightSeventeenOlderData"),carry=core.find(d=>d.name==="EightSeventeenCarryData");
 add("older.fields",F(old.body).length===33);add("carry.fields",F(carry.body).length===37);add("new.fields",F(data.body).length===15);
 add("public.exact_binders",main.binders==="(L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat)\n    (old : EightSeventeenOlderData L W P J a r u v q h p g b c e f)");
 add("public.exact_result",main.type==="EightSeventeenOlderData L W P J a r u v q h p g b c e f ∧\n      (q 6 = 8 → SeventeenEightExitData W P u v q h p g)");
 add("public.parent_first",main.body.includes("refine ⟨old, ?_⟩"));
 add("public.same_carry",main.body.includes("eight_exit_from_carry L W P a r u v q h p g b old.1.1 eight"));
 const getTuple=(s,label)=>{const p=s.indexOf(label),a=s.indexOf("⟨",p),b=s.indexOf("⟩",a);return s.slice(a+1,b).split(",").map(x=>x.trim());};
 const carryNames=getTuple(proof.body,"rcases old with");add("carry.destructure_count",carryNames.length===37);add("carry.destructure_supply",same(carryNames,supply.carry_destructure));
 for(const[i,n]of Object.entries({0:"system",3:"firstExit",4:"u17",22:"h5",23:"p5",24:"g5",27:"_nine5",28:"nine6",29:"h6",30:"p6",31:"g6",36:"modes"}))add("carry.binding."+i,carryNames[Number(i)]===n);
 add("system.destructure_count",getTuple(proof.body,"rcases system with").length===16);add("entry.destructure_count",getTuple(proof.body,"rcases ports with").length===24);
 add("context.destructure_count",getTuple(proof.body,"rcases ctx with").length===5);add("coupled.destructure_count",getTuple(proof.body,"rcases hpCtx with").length===9);
 const allowed=new Set([...data.args,"carry","GrowingCoupledLowExit","GrowingCoupledNineAt","k","n"]);
 const ids=[...new Set(data.body.match(/\b[A-Za-z_][A-Za-z0-9_]*\b/g)||[])];add("data.bound_identifiers",ids.every(x=>allowed.has(x)),ids);
 for(const n of data.args)add("data.parameter_use."+n,new RegExp("\\b"+n+"\\b").test(data.body));
 const physical=[
 "GCell (a 7) (a 6) (r 7) (carry a 7) (carry a (L - 6))",
 "GCell (q 7) (q 6) (h 7) (carry q 7) (carry q (W - 6))",
 "GCell (q 8) (q 7) (h 8) (carry q 8) (carry q (W - 7))",
 "coupled_nine_step P h p g 6 keptHP (by omega) nine6.1",
 "coupled_nine_step P h p g 7 keptHP (by omega) band7",
 "actual_back P h 8 ah (by omega)",
 "firstExit.2.2 k positive exited before",
 "growing_low_exit W P q h p g 7 keptCtx",
 "growing_nine_at W P q h p g 7 keptCtx",
 "growing_low_exit W P q h p g 8 keptCtx",
 "have band := before 4 (by omega)",
 "have band := before 5 (by omega)"
 ];physical.forEach((s,i)=>add("physical.span."+i,I.SOURCE.body.includes(s)));
 add("no_new_existential",!/[∃]/.test(P.mask(I.SOURCE.body)));
 add("no_later_return_selection",!/\b(?:FirstGReturn|FirstReturnColumn|same_post_return)\b/.test(P.mask(I.SOURCE.body)));
 add("whole_complement_retained",main.type.startsWith("EightSeventeenOlderData")&&main.type.includes("(q 6 = 8 →"));
 add("no_placeholder",!/\b(?:sorry|admit|axiom|native_decide|unsafe)\b/.test(P.mask(I.SOURCE.body)));
 add("strict_options",I.SOURCE.body.includes("set_option autoImplicit false")&&I.SOURCE.body.includes("set_option Elab.async false"));
 add("no_linter_suppression",!/set_option\s+linter\./.test(I.SOURCE.body));add("no_reserved_prefix_binder",!/\b(?:have|let)\s+prefix\b|\(prefix\s*:/.test(P.mask(I.SOURCE.body)));
 add("all_decide_sequences_guarded",I.SOURCE.body.split("\n").filter(x=>/\bdecide\b/.test(x)).every(x=>x.includes("<;> decide")));
 add("canonical_carry_owner",!/\bFoldedDecimal\.carry\b/.test(I.FULL.body)&&I.FULL.body.includes("DecimalDigits.carry"));
 const peer=JSON.parse(I.PARENT_PEER.body),pr=JSON.parse(I.PARENT_PEER_RECEIPT.body);add("parent.peer_status",peer.status==="PASS_SOURCE_API_SCOPE_ONLY_UNCOMPILED");add("parent.peer_core",same(peer.selected.core,I.CORE.identity));add("parent.peer_outer",same(peer.selected.outer,I.OUTER.identity));add("parent.peer_full",same(peer.selected.full,I.PARENT_FULL.identity));add("parent.peer_receipt",same(pr.decision,I.PARENT_PEER.identity));
 const rep=JSON.parse(I.authorReproduction.body);add("author468.reproduced",rep.total===468&&rep.passed===468&&rep.failed===0&&rep.whole_report_equal===true);
 return{schema:"p196-390-u17-short-exit-independent-checks-v1",status:"SOURCE_API_SCOPE_ONLY_UNCOMPILED",selected:C.selected,counts:{total:T.length,passed:T.filter(x=>x.pass).length,failed:T.filter(x=>!x.pass).length},failed:T.filter(x=>!x.pass),checks:T,execution:{javascript_source_data:true,lean_parser:0,native:0,host:0,provider:0,ref:0,enumeration:0}};
};