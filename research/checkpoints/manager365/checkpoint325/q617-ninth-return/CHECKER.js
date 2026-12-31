return function(I,H,P,A,F){
 const C=[],add=(name,pass,detail)=>C.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),norm=s=>s.replace(/\s+/g," ").trim();
 const ds=s=>P.scan(s).map(d=>{const z=d.declaration.slice(0,P.mask(d.declaration).trimEnd().length).trimEnd();return{...d,declaration:z,body:z.slice(P.top(z,":=")+2).trim()};});
 for(const [name,x]of Object.entries(I)){add("identity."+name,same(H.ident(x.body),x.identity));add("whole_read."+name,x.whole_readback===true);}
 const source=ds(I.source.body),parent=ds(I.parentSource.body),api=JSON.parse(I.api.body),inv=JSON.parse(I.inverse.body),supply=JSON.parse(I.supply.body);
 const pub=source.filter(d=>!d.private),main=source.find(d=>d.name==="same_seventeen_ninth_return"),data=source.find(d=>d.name==="SeventeenNinthReturnData"),old=parent.find(d=>d.name==="same_seventeen_forced_exit_eight");
 add("source.count14",source.length===14);add("public.count2",pub.length===2);add("private.count12",source.filter(d=>d.private).length===12);
 add("source.module",api.module==="P196.Direct196Nongrowth.TwoEntryTenSeventeenNinthReturn");
 for(const d of source){const a=api.own.find(x=>x.name===d.name);add("api.present."+d.name,!!a);if(a)for(const key of ["name","qualified","namespace","kind","private","header","binders","args","arity","type","body","declaration"])add("api."+d.name+"."+key,same(d[key],a[key]));}
 const count=xs=>({queries:xs.length,arguments:xs.reduce((n,x)=>n+x.args.length,0),bodies:xs.filter(x=>/\brfl\b/.test(x.proof)||x.proof.startsWith("constructor")).length});
 const pa=A(I.publicAudit.body,P),fa=A(I.fullAudit.body,P),oa=A(I.parentFull.body,P);
 add("counts.public",same(count(pa),{queries:2,arguments:26,bodies:1}));add("counts.parent",same(count(oa),{queries:283,arguments:2247,bodies:155}));add("counts.full",same(count(fa),{queries:285,arguments:2273,bodies:156}));
 for(const [label,z]of [["public",pa],["parent",oa],["full",fa]])add("api.counts."+label,same(api.counts[label],count(z)));
 const qs=s=>[...s.matchAll(/^#print axioms\s+(\S+)\s*$/gm)].map(m=>m[1]);
 add("queries.inventory",same(qs(I.fullAudit.body),api.full_query_inventory));add("queries.exact_order",same(qs(I.fullAudit.body),[...qs(I.parentFull.body),...qs(I.publicAudit.body)]));add("queries.unique285",new Set(qs(I.fullAudit.body)).size===285);
 const contract=(label,d,a)=>{add(label+".present",!!a);if(!a)return;add(label+".binders",d.binders===a.binders);add(label+".arguments",same(d.args,a.args));let body=d.body;if(d.qualified==="Direct196Nongrowth.TwoEntryFirstCarryReturnCore.GuardedRColumn"){const start="let R := nextColumns g P\n";add(label+".exact_let_separator",body.startsWith(start)&&a.type.includes("let R := nextColumns g P;\n"));body=body.replace(start,"let R := nextColumns g P;\n");}const exp=d.kind==="def"?d.qualified+" "+d.args.join(" ")+" ↔ ("+body+")":d.type;add(label+".complete_type_body",norm(exp)===norm(a.type));add(label+".query",d.qualified===a.query);};
 pub.forEach((d,i)=>{contract("public."+d.name,d,pa[i]);add("public.namespace."+d.name,pa[i].opens.includes(d.namespace));add("public.proof."+d.name,norm(pa[i].proof)===(d.kind==="def"?"exact Iff.rfl":"exact "+d.qualified+" "+d.args.join(" ")));add("full.new."+d.name,fa[283+i].block===pa[i].block);});
 oa.forEach((a,i)=>add("inherited.assertion."+i,fa[i].block===a.block&&fa[i].query===a.query));
 const ownerInputs={firstOwner:I.firstOwner,parentSource:I.parentSource,growingOwner:I.growingOwner,coupledOwner:I.coupledOwner,bandOwner:I.bandOwner};
 for(const x of api.used_imported){const owner=Object.values(ownerInputs).find(v=>same(v.identity,x.owner));add("import.owner."+x.name,!!owner);if(!owner)continue;const d=ds(owner.body).find(d=>d.name===x.name);add("import.declaration."+x.name,!!d&&d.declaration===x.declaration);if(d){add("import.header."+x.name,d.header===x.header);add("import.body."+x.name,d.body===x.body);contract("import.audit."+x.name,d,fa.find(a=>a.query===d.qualified));}}
 for(const x of api.literal_helpers){const d=source.find(d=>d.name===x.name),o=parent.find(d=>d.name===x.name);add("copied."+x.name,d.declaration===o.declaration&&d.declaration===x.declaration&&same(x.source,I.parentSource.identity));}
 add("old.prior_type",api.prior_result_type===old.type);add("old.input_exact",main.binders.endsWith("(old : "+old.type+")"));add("old.result_first",main.type==="("+old.type+") ∧\n      SeventeenNinthReturnData W P r u v q h p g");
 add("old.argument_names",same(main.args,old.args));add("old.17arguments",main.arity===17);add("old.width_row_binders",main.binders.slice(0,main.binders.indexOf("(old :"))===old.binders.slice(0,old.binders.indexOf("(old :")));
 add("old.retained",main.body.includes("have retained := old")&&main.body.includes("exact ⟨retained, room9, column"));
 add("new.data12fields",F(data.body).length===12);add("old.forced20fields",F(parent.find(d=>d.name==="SeventeenForcedExitEightData").body).length===20);
 const argSet=new Set(data.args.concat(["Nat","Prop","GuardedRColumn","carry","nextColumns","FirstGReturn","returnIndex"]));const unknown=[...new Set(P.mask(data.body).match(/[A-Za-z_][A-Za-z0-9_']*/g)||[])].filter(x=>!argSet.has(x));add("data.bound_identifiers",unknown.length===0,unknown);
 for(const arg of data.args)add("data.used_parameter."+arg,new RegExp("\\b"+arg+"\\b").test(P.mask(data.body)));
 const spans=[
  "have system := inherited.1.1.1.1",
  "have room9 : 9 < W := by omega",
  "actual_ng_cell P h 9 ah endH (by omega)",
  "actual_ng_cell P p 9 ap endP (by omega)",
  "actual_growing_cell W q 9 aq endQ (by omega) room9",
  "actual_ng_cell W v 9 av endV room9",
  "actual_ng_cell W r 9 ar endR room9",
  "actual_ng_cell W u 9 au endU room9",
  "actual_growing_cell P g 9 ag endG (by omega) (by omega)",
  "GCell (q 9) (q 8) (h 9) (carry q 9) (carry q (W - 8))",
  "GCell (g 9) (g 8) (nextColumns g P 9)",
  "rw [g80, gl9, gb8] at gc9",
  "guarded_r_column P g 9 ag endG guard (by omega)",
  "rw [outLow9] at alphabet",
  "have zero := first.2.2.2.2.2 9 (by omega) later",
  "have one := (gHigh high).1",
  "immediate.trans highIff",
  "have qn := qNine q89",
  "high_mode_zero_upstream (r 9) (u 9) (v 9) (q 9)",
  "rw [h94, hl9] <;> decide"
 ];spans.forEach((x,i)=>add("physical.span."+i,I.source.body.includes(x)));
 add("return.exact_first_retained",data.body.includes("∀ returnIndex, FirstGReturn P g 8 returnIndex →\n    FirstGReturn P g 8 returnIndex"));
 add("return.delayed_bound",data.body.includes("(returnIndex ≠ 9 → 10 ≤ returnIndex)"));
 add("return.immediate_interior",data.body.includes("(returnIndex = 9 → returnIndex < W)"));
 add("return.high_q_phase",data.body.includes("(q 9 = 15 ∧ carry p (P - 10) = 1) ∨ q 9 = 16 ∨ q 9 = 17"));
 add("high_q.strict_bound",data.body.includes("carry q (W - 9) = 1 ∧ q 9 ≤ 17"));
 add("high_zero.correlated_rows",data.body.includes("r 9 = 13 ∧ u 9 = 7 ∧ v 9 = 16 ∧ q 9 = 13 ∧\n    h 9 = 4 ∧ p 9 = 9"));
 add("no_new_existential",!/[∃]/.test(P.mask(I.source.body)));add("no_new_actual_wrapper",!/^import .*Actual/m.test(I.source.body));
 add("no_placeholder",!/\b(?:sorry|admit|axiom|native_decide|unsafe)\b/.test(P.mask(I.source.body)));
 add("strict_options",I.source.body.includes("set_option autoImplicit false")&&I.source.body.includes("set_option Elab.async false"));
 add("no_linter_disable",!/set_option\s+linter\./.test(I.source.body));add("no_reserved_prefix",!/\b(?:have|let)\s+prefix\b|\(prefix\s*:/.test(P.mask(I.source.body)));add("guarded_decide",I.source.body.split("\n").filter(x=>/\bdecide\b/.test(x)).every(x=>x.includes("<;> decide")));
 add("no_enumeration_tactic",!/\b(?:fin_cases|interval_cases|native_decide)\b/.test(P.mask(I.source.body)));add("audit.carry_owner",!I.fullAudit.body.includes("FoldedDecimal.carry")&&I.fullAudit.body.includes("DecimalDigits.carry"));
 const ch=inv.partial_to_selected.spans[0],pf=I.partial.body.slice(0,ch.offset)+ch.after+I.partial.body.slice(ch.offset+ch.before.length),pi=I.source.body.slice(0,ch.offset)+ch.before+I.source.body.slice(ch.offset+ch.after.length);
 add("inverse.partial.before_span",I.partial.body.slice(ch.offset,ch.offset+ch.before.length)===ch.before);add("inverse.partial.after_span",I.source.body.slice(ch.offset,ch.offset+ch.after.length)===ch.after);
 add("inverse.partial.forward",pf===I.source.body);add("inverse.partial.reverse",pi===I.partial.body);
 add("inverse.public.literal",inv.public_creation.body===I.publicAudit.body);add("inverse.public.before_empty",same(inv.public_creation.before,H.ident("")));
 add("inverse.full.forward",inv.full_audit.prefix+I.parentFull.body+inv.full_audit.suffix===I.fullAudit.body);
 add("inverse.full.reverse",I.fullAudit.body.slice(inv.full_audit.prefix.length,I.fullAudit.body.length-inv.full_audit.suffix.length)===I.parentFull.body);
 add("inverse.parent_unchanged",same(inv.unchanged_parent_source,I.parentSource.identity)&&same(inv.unchanged_parent_complete,I.parentComplete.identity));add("inverse.module_path",inv.source.path==="P196/Direct196Nongrowth/TwoEntryTenSeventeenNinthReturn.lean");
 add("supply.old_type",supply.current_old_premise===old.type);add("supply.data_body",supply.public_data_body===data.body);add("supply.public_header",supply.public_header===main.header);add("supply.no_added_premise",supply.new_caller_room_age_canonical_membership_or_return_premise===false&&supply.new_actual_wrapper===false&&supply.entire_old_first===true);
 const zero=ds(I.zeroOwner.body).find(d=>d.name==="ZeroBackLowExit"),mixed=ds(I.mixedOwner.body).find(d=>d.name==="MixedLowExitState"),three=ds(I.threeOwner.body).find(d=>d.name==="ThreeLowExitState");
 add("obstruction.zero_q",zero.body.includes("(q i = 7 ∨ q i = 8)"));add("obstruction.zero_pback",zero.body.includes("carry p (P - (i + 1)) = 0"));add("obstruction.mixed",mixed.body.includes("q i = 7 ∧ (g i = 1 ∨ g i = 2)"));add("obstruction.three",three.body.includes("q i = 7 ∧ g i = 3"));
 const forced=parent.find(d=>d.name==="SeventeenForcedExitEightData").body;add("obstruction.actual_g0",forced.includes("g 8 = 0"));add("obstruction.actual_pback1",forced.includes("carry p (P - 9) = 1"));add("obstruction.actual_q_modes",forced.includes("q 8 = 0")&&forced.includes("q 8 = 9"));
 add("new_direct_import_only",same(I.source.body.match(/^import .+$/gm),["import P196.Direct196Nongrowth.TwoEntryTenSeventeenForcedExitEight"]));
 return{schema:"p196-q617-ninth-return-author-checks-v1",status:"SOURCE_ONLY_UNCOMPILED",selected:api.selected,counts:{total:C.length,passed:C.filter(x=>x.pass).length,failed:C.filter(x=>!x.pass).length},failed:C.filter(x=>!x.pass),checks:C,execution:{javascript_source_data:true,lean_parser:0,native:0,host:0,provider:0,ref:0,enumeration:0}};
};