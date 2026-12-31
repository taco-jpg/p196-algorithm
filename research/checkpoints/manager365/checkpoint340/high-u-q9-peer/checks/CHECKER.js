"use strict";
return function review(I) {
 const H=Function(I.HASH)(),S=Function(I.SCANNER)(),P=Function(I.PARSER)();
 const clean=s=>s.slice(0,P.mask(s).trimEnd().length).trimEnd();
 const norm=s=>P.mask(String(s)).replace(/\s+/g," ").trim();
 const scan=s=>S.scan(s).map(d=>({...d,declaration:clean(d.declaration),body:clean(d.body)}));
 const checks=[];const eq=(id,a,b)=>checks.push({id,pass:JSON.stringify(a)===JSON.stringify(b)});
 const check=(id,value)=>checks.push({id,pass:!!value});
 const api=JSON.parse(I.API),iv=JSON.parse(I.INVERSE),sup=JSON.parse(I.SUPPLY);
 const ds=scan(I.SOURCE),own=ds.filter(d=>!d.private),pa=P.blocks(I.PUBLIC),fa=P.blocks(I.FULL),parent=P.blocks(I.PARENT_FULL);
 const owners={};for(const [role,body]of Object.entries(I))if(role.startsWith("OWNER_"))owners[role.slice(6)]=body;
 const stats=a=>[a.length,a.reduce((n,d)=>n+d.args.length,0),a.filter(d=>/\brfl\b|\bconstructor\b/.test(d.proof)).length];
 eq("counts.declarations",ds.length,17);eq("counts.private",ds.filter(d=>d.private).length,11);
 eq("counts.public",stats(pa),[6,87,3]);eq("counts.full",stats(fa),[374,3451,211]);eq("counts.parent",stats(parent),[366,3350,206]);
 for(const [role,key]of [["SOURCE","source"],["PUBLIC","public"],["FULL","full"]])for(const [label,r]of [["api",api],["inverse",iv],["supply",sup]])eq(label+".selected."+key,r.selected[key],H.ident(I[role]));
 const ownFields=["name","qualified","namespace","kind","header","binders","type","args","arity","body","declaration","private","opens"];
 for(const d of ds){
  const a=api.declarations.find(x=>x.qualified===d.qualified);check("own."+d.name+".record",!!a);if(!a)continue;
  for(const f of ownFields)eq("own."+d.name+"."+f,a[f],d[f]);
  eq("own."+d.name+".owner",a.owner,H.ident(I.SOURCE).git_blob);eq("own."+d.name+".offset",a.offset,I.SOURCE.indexOf(d.declaration));
 }
 function assertion(d,a,label){
  check(label+".present",!!a);if(!a)return;
  const expectedType=d.kind==="def"?d.qualified+" "+d.args.join(" ")+(d.type==="Prop"?" ↔\n    (":" =\n    (")+d.body+")":d.type;
  const expectedProof=d.kind==="def"?(d.type==="Prop"?"exact Iff.rfl":"exact rfl"):"exact "+d.qualified+" "+d.args.join(" ");
  eq(label+".query",a.query,d.qualified);eq(label+".binders",a.binders,d.binders);eq(label+".args",a.args,d.args);
  eq(label+".type",a.type,expectedType);eq(label+".proof",a.proof,d.kind==="theorem" && a.proof.startsWith("exact @") ? expectedProof.replace(/^exact /,"exact @") : expectedProof);check(label+".namespace",a.opens.includes(d.namespace));
 }
 for(let n=0;n<parent.length;n++)for(const f of ["query","binders","args","type","proof","block"])eq("parent."+n+"."+f,fa[n][f],parent[n][f]);
 const prior=scan(I.A21_SOURCE).filter(d=>["NineDepartureAt","NineDepartureExitData"].includes(d.name));
 prior.forEach((d,n)=>assertion(d,fa[parent.length+n],"old_added."+d.name));
 own.forEach((d,n)=>{assertion(d,pa[n],"public."+d.name);assertion(d,fa[parent.length+prior.length+n],"full."+d.name);});
 eq("api.query_inventory",api.full_query_inventory,fa.map(x=>x.query));
 eq("api.public_counts",api.counts.public,stats(pa));eq("api.full_counts",api.counts.full,stats(fa));
 eq("api.parent_counts",api.counts.parent,stats(parent));eq("api.owner_count",api.used_contracts.length,29);
 const rootFields=["name","qualified","namespace","kind","header","binders","type","args","arity","body","declaration"];
 for(const a of api.used_contracts){
  const b=owners[a.owner];check("used."+a.qualified+".owner_held",typeof b==="string");if(!b)continue;
  eq("used."+a.qualified+".identity",H.ident(b),a.identity);
  eq("used."+a.qualified+".source_span",b.slice(a.offset,a.offset+a.declaration.length),a.declaration);
  eq("used."+a.qualified+".offset",b.indexOf(a.declaration),a.offset);
  const d=scan("namespace "+a.namespace+"\n\n"+a.declaration+"\n\nend "+a.namespace+"\n")[0];
  for(const f of rootFields)eq("used."+a.qualified+"."+f,d[f],a[f]);
  eq("used."+a.qualified+".opens",a.opens,[...new Set(b.match(/^open .+$/gm)||[])]);
  const aa=fa.filter(x=>x.query===a.qualified);check("used."+a.qualified+".full_assertion_present",aa.length>0);
  aa.forEach((q,n)=>assertion(d,q,"used_assertion."+a.qualified+"."+n));
 }
 const carries=api.primitive_carry,foundation=owners[carries.source.git_blob];
 eq("carry.owner_identity",H.ident(foundation),carries.source);eq("carry.actual_namespace",carries.declared_namespace,"DecimalDigits");
 eq("carry.source_span",foundation.slice(carries.offset_utf16,carries.end_utf16),carries.body);
 eq("carry.body_hash",H.ident(carries.body),carries.identity);
 eq("carry.complete_body",carries.body,"def carry (q : Nat → Nat) : Nat → Nat\n  | 0 => 0\n  | i + 1 => (q i + carry q i) / 10");
 const ca=fa.find(x=>x.query==="DecimalDigits.carry");check("carry.full_definition",!!ca);
 if(ca){eq("carry.full_binders",ca.binders,"(q : Nat → Nat)");eq("carry.full_type",ca.type,"DecimalDigits.carry q = (fun n => match n with\n      | 0 => 0\n      | i + 1 => (q i + DecimalDigits.carry q i) / 10)");eq("carry.full_proof",ca.proof,"funext n\n  cases n <;> rfl");}
 check("carry.no_wrong_owner",!/\bFoldedDecimal\.carry\b/.test(I.FULL));
 for(const a of api.copied_private){
  const b=owners[a.source.git_blob];check("copy."+a.name+".owner",!!b);if(!b)continue;
  eq("copy."+a.name+".owner_identity",H.ident(b),a.source);
  const old=scan(b).find(d=>d.name===a.name),now=ds.find(d=>d.name===a.name);
  eq("copy."+a.name+".old",old.declaration,a.declaration);eq("copy."+a.name+".new",now.declaration,a.declaration);eq("copy."+a.name+".hash",H.ident(a.declaration),a.identity);
  eq("copy."+a.name+".inverse",iv.literal_private.find(x=>x.name===a.name),a);
 }
 eq("copies.nine",api.copied_private.length,9);eq("copies.inverse_nine",iv.literal_private.length,9);
 const am=iv.adapted_middle,donor=scan(I.A21_SOURCE).find(d=>d.name==="middle_nine_departure"),child=ds.find(d=>d.name==="high_middle_nine_departure");
 eq("adapted.donor_pin",am.donor,H.ident(I.A21_SOURCE).git_blob);eq("adapted.before",am.before,donor.declaration);eq("adapted.after",am.after,child.declaration);
 eq("adapted.actual_map_suffix_literal",am.before.slice(am.before.indexOf("  have qc :=")),am.after.slice(am.after.indexOf("  have qc :=")));
 check("adapted.true_high_middle",child.binders.includes("HighDirectFlatUVMiddleAt W P q h p g u v (s - 1)"));
 check("adapted.no_old_phase_input",!/\bTenPhaseMiddleAt\b/.test(child.binders));
 eq("inverse.new_module",iv.new_module,true);eq("inverse.old_edits_zero",iv.existing_source_edits,0);
 const assembly=Object.values(iv.source_assembly);eq("inverse.assembly",assembly.join(""),I.SOURCE);
 let offset=0;for(const [name,body]of Object.entries(iv.source_assembly)){eq("inverse.span."+name,I.SOURCE.slice(offset,offset+body.length),body);offset+=body.length;}eq("inverse.full_coverage",offset,I.SOURCE.length);
 eq("inverse.reverse_empty",I.SOURCE.slice(offset),"");
 eq("audit.inverse_generator",H.ident(I.GENERATOR),iv.audit.generator);
 eq("audit.inverse_parent",H.ident(I.PARENT_FULL),iv.audit.parent_full);
 eq("audit.inverse_forward",iv.audit.prefix+I.PARENT_FULL+iv.audit.supplier_tail+"\n\n"+iv.audit.own_tail,I.FULL);
 eq("audit.inverse_public","import "+api.module+"\n\nset_option autoImplicit false\nset_option Elab.async false\n\n"+iv.audit.own_tail,I.PUBLIC);
 eq("audit.inverse_old_count",iv.audit.parent_assertions_retained,366);eq("audit.inverse_new_count",iv.audit.own_assertions,6);
 eq("audit.inverse_added",iv.audit.added_supplier_definitions,prior.map(d=>d.qualified));
 const imports=I.SOURCE.match(/^import .+$/gm)||[];
 eq("imports.two",imports,api.direct_imports.map(d=>"import "+d.module));
 for(const d of api.direct_imports){const b=owners[d.source.git_blob];eq("imports."+d.module+".identity",H.ident(b),d.source);check("imports."+d.module+".namespace",b.includes("namespace "+d.module.slice(5)+"\n"));}
 const parentDs=scan(I.PARENT_SOURCE);
 for(const [a,b]of [["high_ten_with_nine_gate","high_ten_to_existing_exit"],["direct_flat_high_with_nine_gate","direct_flat_high_to_existing_exit"]]){
  const x=ds.find(d=>d.name===a),y=parentDs.find(d=>d.name===b);
  eq("old22."+a+".binders",x.binders,y.binders);eq("old22."+a+".args",x.args,y.args);eq("old22."+a+".arity",x.arity,22);
  check("old22."+a+".full_parent_first",norm(x.type).startsWith("("+norm(y.type)+") ∧"));
 }
 own.forEach(d=>{const a=sup.public_arguments.find(x=>x.qualified===d.qualified);check("supply."+d.name+".present",!!a);if(a)for(const f of ["name","qualified","arity","args","binders","type"])eq("supply."+d.name+"."+f,a[f],d[f]);});
 eq("supply.zero_new_premises",sup.new_width_age_occurrence_hypotheses,0);eq("supply.zero_new_exit",sup.new_selected_exit,0);eq("supply.zero_new_ancestor",sup.new_ancestor,0);eq("supply.no_old_cast",sup.old_TenCarryPhaseAt_cast,false);
 eq("supply.survivors",sup.survivors,[{previousU:17,currentU:1,followingU:10,previousUordinary:0,currentUout:0},{previousU:16,currentU:11,followingU:9,previousUordinary:1,currentUout:1}]);
 const refine=ds.find(d=>d.name==="refine_high_exit_with_nine_gate"),gate=ds.find(d=>d.name==="high_nine_uv_ports");
 check("flow.full_exit_first",refine.type.startsWith("HighDirectFlatExitData W P q h p g u v i j ∧"));
 check("flow.no_public_zero_premise",!refine.binders.includes("q (s + 1) = 0"));
 check("flow.private_zero_derived",refine.body.includes("nextRoom uIn1 vIn1 nineAt following.2.1"));
 check("flow.original_selected_untouched",refine.body.includes("have retained := data")&&refine.body.includes("⟨_start, exited, before, _selected⟩"));
 check("flow.supplied_count",refine.body.includes("intro count positive bounded walk nine"));
 check("flow.last_selected_step",refine.body.includes("walk (count - 1) (by omega)"));
 check("flow.room_before_following",refine.body.indexOf("have nextRoom")<refine.body.indexOf("nine_departure_following W"));
 check("flow.before_same_exit",refine.body.includes("before (s + 1)")&&refine.body.includes("have exactExit : j = s + 1"));
 check("flow.private_true_both",gate.body.includes("true_uv_at W u v q s")&&gate.body.includes("true_uv_at W u v q (s + 1)"));
 check("flow.zero_helper_once",(gate.body.match(/zero_output_reflected_zero/g)||[]).length===1);
 check("flow.ordinary_one",gate.binders.includes("(ul : carry u s = 1) (vl : carry v s = 1)"));
 const hp=ds.find(d=>d.name==="HighNineUVAt"),hist=ds.find(d=>d.name==="HighNineHistoryData"),restriction=ds.find(d=>d.name==="HighNineDepartureRestriction");
 check("contract.both_true_uv",hp.body.startsWith("TrueUVAt W u v q s ∧ TrueUVAt W u v q (s + 1) ∧"));
 check("contract.history_first",hist.body.startsWith("HighDirectFlatUVMiddleAt W P q h p g u v (s - 1) ∧\n  NineDepartureExitData"));
 check("contract.same_walk",restriction.body.includes("HighDirectFlatWalk W P q h p g u v i j count"));
 check("contract.exact_j",restriction.body.includes("j = i + 2 * count + 1"));
 eq("hazards.selected_forbidden_tokens",(P.mask(I.SOURCE).match(/\b(?:by_contra|native_decide|sorry|admit)\b|\bNat\.find\b/g)||[]),[]);
 eq("options.autoImplicit",(I.SOURCE.match(/^set_option autoImplicit .+$/gm)||[]),["set_option autoImplicit false"]);
 eq("options.async",(I.SOURCE.match(/^set_option Elab.async .+$/gm)||[]),["set_option Elab.async false"]);
 return {schema:"p196.agent295.high-u-q9.independent-source-checks.v1",status:"PASS_SOURCE_API_DATA_ONLY_UNCOMPILED",total:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),checks,scope:"Exact source/API/complete body/argument/namespace/inverse/actual-supply text comparisons. Mathematical review is separate. No Lean parser/elaboration, native, provider, host, ref or enumeration."};
};
