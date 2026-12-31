"use strict";
return function check(I){
 const H=Function(I.HASH)(),S=Function(I.SCANNER)(),P=Function(I.PARSER)();
 const checks=[];
 function ok(id,pass,detail){checks.push({id,pass:!!pass,...(detail===undefined?{}:{detail})});}
 function eq(id,a,b){ok(id,JSON.stringify(a)===JSON.stringify(b));}
 const source=I.SOURCE,ds=S.scan(source),own=ds.filter(d=>!d.private),pub=P.blocks(I.PUBLIC),full=P.blocks(I.FULL),parent=P.blocks(I.PARENT_FULL);
 const api=JSON.parse(I.API),inv=JSON.parse(I.INVERSE),supply=JSON.parse(I.SUPPLY),deps=JSON.parse(I.DEPENDENCIES);
 const moduleName="P196.Direct196Nongrowth.TwoEntryTenNineAIncomingGate";
 const ns="Direct196Nongrowth.TwoEntryTenNineAIncomingGate";
 const stats=b=>({queries:b.length,arguments:b.reduce((n,d)=>n+d.args.length,0),bodies:b.filter(d=>/\b(?:Iff\.)?rfl\b/.test(d.proof)||d.query==="Direct196Nongrowth.KFourUnitFourPreviousImageCore.SameIncomingDigits").length});
 eq("inventory.public",stats(pub),{queries:10,arguments:120,bodies:8});
 eq("inventory.parent",stats(parent),{queries:317,arguments:2685,bodies:177});
 eq("inventory.full",stats(full),{queries:327,arguments:2805,bodies:185});
 eq("api.counts",api.counts,{public:stats(pub),full:stats(full),parent:stats(parent)});
 eq("source.public_count",own.length,10);eq("source.all_declarations",ds.length,20);
 eq("source.imports",[...source.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.Direct196Nongrowth.TwoEntryTenNineRIncomingGate"]);
 ok("source.autoImplicit_false",source.includes("set_option autoImplicit false"));
 ok("source.async_false",source.includes("set_option Elab.async false"));
 ok("source.no_new_axioms_or_holes",!/^\s*(?:axiom|sorry|admit)\b/m.test(source));
 ok("source.no_unavailable_tactics",!/\b(?:by_contra|native_decide|Nat\.find)\b/.test(P.mask(source)));
 ok("source.no_numeric_enumeration",!/\b(?:decide|interval_cases|fin_cases)\b/.test(P.mask(source)));
 eq("source.queries",[...source.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),own.map(d=>d.name));
 for(let n=0;n<own.length;n++){
  const d=own[n],a=api.public[n],b=pub[n],f=full[parent.length+n];
  const expectedType=d.kind==="def"?d.qualified+" "+d.args.join(" ")+" ↔\n    ("+d.body.trimEnd()+")":d.type;
  const expectedProof=d.kind==="def"?"exact Iff.rfl":"exact "+d.qualified+" "+d.args.join(" ");
  for(const [k,v] of Object.entries({name:d.qualified,kind:d.kind,header:d.header,binders:d.binders,args:d.args,arity:d.arity,type:d.type,body:d.body,source_declaration:d.declaration}))eq("api."+d.name+"."+k,a[k],v);
  for(const [label,x] of [["public",b],["full",f]]){
   eq(label+"."+d.name+".query",x.query,d.qualified);
   eq(label+"."+d.name+".binders",x.binders,d.binders);
   eq(label+"."+d.name+".args",x.args,d.args);
   eq(label+"."+d.name+".type",x.type,expectedType);
   eq(label+"."+d.name+".proof",x.proof,expectedProof);
   ok(label+"."+d.name+".own_namespace",x.opens.includes(ns));
  }
 }
 for(let n=0;n<parent.length;n++){
  for(const field of ["query","binders","args","type","proof","block"])eq("inherited."+n+"."+field,full[n][field],parent[n][field]);
 }
 for(let n=0;n<ds.length;n++){
  const a=api.all_source_declarations[n],d=ds[n];
  for(const field of ["name","qualified","kind","private","header","binders","args","arity","type","body","declaration"])eq("all_source."+n+"."+field,a[field],d[field]);
 }
 const parentSource=S.scan(I.PARENT_SOURCE);
 const before=parentSource.find(d=>d.name==="seventeen_fifteen_nine_r_gate");
 const after=ds.find(d=>d.name==="seventeen_fifteen_nine_a_gate");
 eq("endpoint.17_binders",after.binders,before.binders);
 eq("endpoint.17_args",after.args,before.args);
 eq("endpoint.arity",after.arity,17);
 ok("endpoint.parent_result_first",after.type.startsWith("("+before.type+") ∧"));
 ok("endpoint.parent_once",after.body.split("seventeen_fifteen_nine_r_gate").length-1===1);
 ok("endpoint.same_system",after.body.includes("have system := old.1.1.1"));
 ok("endpoint.same_original_words",after.body.includes("L W P J a r u v q h p g b c e f old"));
 ok("endpoint.center_projection",after.body.includes("have center : 3 + k ≤ W / 2 := supplied.1.1.1.1"));
 eq("endpoint.api_parent_type",api.parent_join.original_type,before.type);
 eq("endpoint.api_parent_binders",api.parent_join.original_binders,before.binders);
 const entries=S.scan(I.ENTRY),historical=S.scan(I.HISTORICAL_ENTRY);
 eq("owner.current_entry_sha",H.ident(I.ENTRY).git_blob,"32e190756b755826b57422246af4c528bd66edca");
 eq("owner.historical_entry_sha",H.ident(I.HISTORICAL_ENTRY).git_blob,"d69310daf476c952e87fba3d1a15b2b35293538a");
 eq("owner.defining_System_literal",entries.find(d=>d.name==="EightEntrySystem").declaration,historical.find(d=>d.name==="EightEntrySystem").declaration);
 for(const name of ["actual_growing_eq","GCell","actual_growing_cell"]){
  const donor=entries.find(d=>d.name===name),selected=ds.find(d=>d.name===name),record=api.copied_private_declarations.find(d=>d.name===name);
  eq("donor."+name+".literal",selected.declaration,donor.declaration);
  eq("donor."+name+".record_donor",record.donor_declaration,donor.declaration);
  eq("donor."+name+".record_selected",record.selected_declaration,selected.declaration);
  eq("donor."+name+".owner",record.source,H.ident(I.ENTRY));
 }
 const ownerSources=[I.FOUNDATION,I.ENTRY,I.CARRY,I.OLDER,I.UNIFORM];
 for(const o of api.exact_owner_spans){
  const body=ownerSources.find(s=>H.ident(s).git_blob===o.source.git_blob);
  ok("owner_span."+o.name+".held",typeof body==="string");
  if(body){eq("owner_span."+o.name+".identity",H.ident(body),o.source);eq("owner_span."+o.name+".literal",body.slice(o.offset_utf16,o.offset_utf16+o.declaration.length),o.declaration);}
 }
 for(const c of api.used_imported_contracts){
  const p=parent.find(b=>b.query===c.query);
  ok("import."+c.query+".exists",!!p);
  if(p)for(const field of ["binders","args","type","proof"])eq("import."+c.query+"."+field,c[field],p[field]);
  if(p)eq("import."+c.query+".whole_assertion",c.full_assertion,p.block);
 }
 const system=entries.find(d=>d.name==="EightEntrySystem");
 const carry=S.scan(I.CARRY).find(d=>d.name==="EightSeventeenCarryData");
 const older=S.scan(I.OLDER).find(d=>d.name==="EightSeventeenOlderData");
 eq("supply.old.body",supply.same_record_extraction[0].body,older.body);
 eq("supply.old_1_1.body",supply.same_record_extraction[1].body,carry.body);
 eq("supply.old_1_1_1.body",supply.same_record_extraction[2].body,system.body);
 ok("supply.older_first",older.body.startsWith("(EightSeventeenCarryData"));
 ok("supply.carry_first",carry.body.startsWith("EightEntrySystem"));
 const actual=ds.find(d=>d.name==="actual_a_window"),refine=ds.find(d=>d.name==="refine_supplied_nine_a_gate");
 ok("supply.preceding_folded_recurrence",actual.body.includes("folded_carry_transition a L (s - 1)"));
 ok("supply.actual_current",actual.body.includes("actual_growing_cell L a s ha endA"));
 ok("supply.actual_following",actual.body.includes("actual_growing_cell L a (s + 1) ha endA"));
 ok("supply.map_current",actual.body.includes("mapA s"));
 ok("supply.map_following",actual.body.includes("mapA (s + 1)"));
 ok("supply.room_before_calls",refine.body.indexOf("have nextRoom")<refine.body.indexOf("nine_r_actual_a_window"));
 ok("supply.same_gate",refine.body.includes("old count countPositive bounded walk nine"));
 ok("supply.no_new_witness",!/(?:Classical\.choose|Nat\.find|\bchoose\b)/.test(refine.body));
 const window=ds.find(d=>d.name==="GrowingAWindow");
 for(const literal of ["l = (x + d) / 10","outer = (x + back) / 10","out = (y + l) / 10","back = (y + inner) / 10","nextOut = (z + out) / 10","inner = (z + nextInner) / 10","rs + 10 * (out + outer) = y + x + l + back","rn + 10 * (nextOut + back) = z + y + out + inner"])ok("window."+literal,window.body.includes(literal));
 eq("window.arity",window.arity,13);
 const data=ds.find(d=>d.name==="NineZeroAIncomingData");
 ok("data.r_gate_first",data.body.startsWith("NineZeroRIncomingData"));
 ok("data.actual_window_retained",data.body.includes("ActualAGrowingWindow L W a r s"));
 for(const name of ["OneZeroAProfile","TenNineAProfile","ZeroTenAProfile"])ok("data."+name,data.body.includes(name));
 const input=ds.find(d=>d.name==="nine_r_actual_a_window");
 eq("local_supply.arity",input.arity,19);
 ok("local_supply.keep_old_first",input.body.includes("refine ⟨old, actual, ?_⟩"));
 for(const profile of ["window_one_zero","window_ten_nine","window_zero_ten"])ok("local_supply."+profile,input.body.includes(profile));
 ok("case.ten_nine_regular_guards",ds.find(d=>d.name==="TenNineAProfile").body.startsWith("(y ≠ 0 ∧ y ≠ 9"));
 ok("case.nine_exception_next0",ds.find(d=>d.name==="TenNineAProfile").body.includes("z = 9 * inner ∧ nextOut = 0"));
 ok("case.all_R_profiles_remain",data.body.includes("r s = 1")&&data.body.includes("r s = 10")&&data.body.includes("r s = 0"));
 eq("inverse.source_creation",inv.source_creation.after,source);eq("inverse.source_preimage",inv.source_creation.before,"");
 eq("inverse.public_creation",inv.public_creation.after,I.PUBLIC);
 const [prefix,suffix]=inv.full_audit.spans;
 eq("inverse.full_forward",prefix.after+I.PARENT_FULL+suffix.after,I.FULL);
 eq("inverse.full_reverse",I.FULL.slice(prefix.after.length,I.FULL.length-suffix.after.length),I.PARENT_FULL);
 eq("inverse.full_original_identity",inv.full_audit.before_identity,H.ident(I.PARENT_FULL));
 eq("inverse.full_selected_identity",inv.full_audit.after_identity,H.ident(I.FULL));
 for(const [k,b] of [["source",source],["public_audit",I.PUBLIC],["full_audit",I.FULL]])eq("selected."+k,api.selected[k],H.ident(b));
 const generated=Function(I.GENERATOR)()(source,I.PARENT_FULL,I.SCANNER,I.PARSER);
 eq("generator.public",generated.public,I.PUBLIC);eq("generator.full",generated.full,I.FULL);
 ok("audit.public_top_import",I.PUBLIC.startsWith("import "+moduleName+"\n"));
 ok("audit.full_top_import",I.FULL.startsWith("import "+moduleName+"\n"));
 eq("deps.direct_source",deps.direct_import.source,H.ident(I.PARENT_SOURCE));
 eq("deps.current_entry",deps.current_source_owners.ENTRY,H.ident(I.ENTRY));
 ok("scope.uncompiled",api.status==="SOURCE_ONLY_UNCOMPILED"&&deps.status==="SOURCE_ONLY_UNCOMPILED");
 eq("scope.no_execution",api.execution,{native:0,provider:0,host:0,ref:0,enumeration:0});
 return {schema:"p196.q9-a-incoming.source-data-checks.v1",status:checks.every(c=>c.pass)?"PASS_SOURCE_DATA_ONLY_UNCOMPILED":"SOURCE_DATA_CHECKS_FAILED",scope:"Literal source/API/audit/owner/inverse comparisons. No Lean elaboration, proof execution, scalar enumeration or occurrence test.",total:checks.length,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass),checks};
};