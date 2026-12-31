function check409(I,H,E,R,X,F,rawCheck){
 const checks=[],eq=(id,a,b)=>{const pass=JSON.stringify(a)===JSON.stringify(b);checks.push({id,pass,...(pass?{}:{actual:a,expected:b})});},yes=(id,v)=>checks.push({id,pass:!!v});
 const norm=s=>R.maskLeanPreservingLength(s).replace(/\s+/g," ").trim();
 const dcache=new Map(),decls=s=>{if(dcache.has(s))return dcache.get(s);const pin=H.ident(s).git_blob,out=[...s.matchAll(/^(?:private )?(?:def|theorem) ([A-Za-z_]\w*)/gm)].map(m=>E.apiDecl(s,m[1],pin));dcache.set(s,out);return out;};
 const rd=decls(I.RAW),ad=decls(I.ACTUAL),all=rd.concat(ad),pub=all.filter(d=>!d.declaration.startsWith("private ")),by=(n,ds=all)=>{const d=ds.find(d=>d.name===n);if(!d)throw Error("missing declaration "+n);return d;};
 const parse=b=>{const k=R.topBoundary(b,"assign"),h=b.slice(7,k).trim(),c=R.topBoundary(h,"colon");if(k<0||c<0)throw Error("assertion boundary");return{binders:h.slice(0,c).trim(),type:h.slice(c+1).trim(),args:E.binderArgs(h.slice(0,c)),proof:b.slice(k+2).trim().replace(/^by\s*/,"")};};
 const audit=s=>{const blocks=X(s),records=blocks.map(parse),queries=[...s.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1].trim());return{blocks,records,queries,counts:[blocks.length,records.reduce((n,r)=>n+r.args.length,0),records.filter(r=>/^(?:exact (?:Iff\.rfl|rfl)$|funext\b|constructor\b)/.test(r.proof)).length]};};
 const pins={RAW:"03224d52500566ca0986d624a3dcfe1dfbad8ecd",ACTUAL:"8ace103624ab7036093c8b626a7eb3efe44307a8",RAW_PUBLIC:"82ea4b8a864cd50cbb6a31af931a7ce8c0076afd",ACTUAL_PUBLIC:"3e66071bd3642059950338ce6a3ac4d22489dfe4",PUBLIC:"d0b8b3cbdce300feb96e88f4638192c430484444",FULL:"78832fe9d02ffd2cd89d2a813a6f91cc98b13c62",API:"a6f9ba697729ba24b91cd927831c4a05b1e9f4ce",INVERSE:"1798a307d483f8ee972f59740707a4072eaa5db9",FIELD:"d4bd0bf404dc94ef271bb9999b0e283a9b6e715e",SUPPLY:"58d73b8054fd91b0a1368f7068fb4e23229f17d8",ARGUMENT:"4180a8810e812b333c21d46866fd96ca20d049ab",PARENT_RAW:"b5fa001f9f930c543e4bb0aec2ff7fc62f5142dd",PARENT_ACTUAL:"4e1b6b98f1c3cb9e221af178a9b23ded09effe6f",PARENT_FULL:"6a8b5ac318779439ac0e4df3e82d7afb507a052f",PARENT_API:"46e1e4cad15623c972ec4065dbd0dd2142c687a9",OUTER_RAW:"afaaca96039d6d25d54d6377b4626ec58462df81",B_RAW:"f90ea4c3bc48b689e33df1fa2129472ad7a9f560",C_RAW:"5e0ed504880c9398b8d16c719a08b433d4c9d2b1",C_ACTUAL:"6aecb9f0fee208758b2f78c191f69b868a430557",FIRST_ROWS:"548575a4c343217174f34d8cf4f109daeffe7618",FOUNDATION:"8a865176625283648a8a20dd2411ed77670eb0a2",STEP:"618e22904cdfe5b1c7b977622368ec87ecc10c6d",WORD:"b83c188024b86a4e83c0949b3666bf59699ccc4d",Q68_PORTS:"756988e7c8a31e55ba1504d68dd4301acc6c54d4",HIGH_FIFTH:"ea92e468931fd9d7908256835b60e8335e41ea65",PARTIAL:"48d45c71c6528ca930d9d27fecfed77e125a0373",AUTHOR_COMPLETE:"d4016912c46867c4de1d7b206c92da66684a3059",AUTHOR_RECEIPT:"78a45a5c04d7103ae74532da0866b746dd9fdb29"};
 for(const[k,p]of Object.entries(pins))eq("identity."+k,H.ident(I[k]).git_blob,p);
 const A=JSON.parse(I.API),V=JSON.parse(I.INVERSE),M=JSON.parse(I.FIELD),S=JSON.parse(I.SUPPLY),C=JSON.parse(I.AUTHOR_COMPLETE),T=JSON.parse(I.AUTHOR_RECEIPT);
 const raw=rawCheck({RAW:I.RAW,PUBLIC:I.RAW_PUBLIC,PARENT_RAW:I.PARENT_RAW,OUTER_RAW:I.OUTER_RAW,B_RAW:I.B_RAW,EXPECTED_FIELDS:I.EXPECTED_RAW_FIELDS},H,E,R,X,F);
 eq("raw_precheck.summary",[raw.total,raw.passed,raw.failed],[138,138,0]);
 for(const r of raw.checks)checks.push({...r,id:"raw."+r.id});
 eq("selected.declaration_inventory",[all.length,pub.length,all.length-pub.length],[54,9,45]);
 const am="P196.Direct196Nongrowth.TwoEntryActualTenEightOuterExclusion",rm="P196.Direct196Nongrowth.TwoEntryTenEightOuterNineContinuation";
 eq("actual.imports",[...I.ACTUAL.matchAll(/^import (.+)$/gm)].map(m=>m[1]),[rm,"P196.Direct196Nongrowth.TwoEntryActualTenEightSeventhExcluded"]);
 eq("actual.options",[...I.ACTUAL.matchAll(/^set_option (.+)$/gm)].map(m=>m[1]),["autoImplicit false","Elab.async false"]);
 yes("actual.no_admission_tokens",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(R.maskLeanPreservingLength(I.ACTUAL)));
 for(const d of all){const a=A.public.concat(A.private).find(x=>x.qualified===d.qualified);yes("API."+d.name+".present",!!a);if(!a)continue;
  for(const k of["name","qualified","namespace","kind","header","binders","type","body","declaration","opens","offset"])eq("API."+d.name+"."+k,a[k],d[k]);
  eq("API."+d.name+".args",a.args,d.args);eq("API."+d.name+".arity",a.arity,d.args.length);eq("API."+d.name+".private",a.private,d.declaration.startsWith("private "));
  const source=d.owner===pins.RAW?I.RAW:I.ACTUAL;eq("API."+d.name+".exact_owner_span",source.slice(a.offset,a.end).trimEnd(),d.declaration);
 }
 const inherited=decls(I.PARENT_RAW).concat(decls(I.PARENT_ACTUAL)).filter(d=>!d.declaration.startsWith("private "));
 eq("API.inherited_public_count",A.used_public.length,9);
 for(const a of A.used_public){const d=by(a.name,inherited);for(const k of["header","binders","type","body","declaration","qualified","args","arity"])eq("inherited_api."+a.name+"."+k,a[k],k==="arity"?d.args.length:d[k]);}
 const sourceMap=Object.fromEntries(Object.keys(pins).filter(k=>typeof I[k]==="string").map(k=>[pins[k],I[k]]));
 eq("API.actual_supplier_count",A.used_actual_supplier.length,12);
 for(const a of A.used_actual_supplier){const source=sourceMap[a.source.git_blob];yes("supplier."+a.name+".source_held",typeof source==="string");if(!source)continue;eq("supplier."+a.name+".source_identity",H.ident(source),a.source);const d=E.apiDecl(source,a.name,a.source.git_blob);for(const k of["header","binders","type","body","declaration","qualified","args","arity"])eq("supplier."+a.name+"."+k,a[k],k==="arity"?d.args.length:d[k]);}
 eq("API.primitive_count",A.primitive_owners.length,4);
 for(const a of A.primitive_owners){const source=sourceMap[a.source.git_blob];yes("primitive."+a.name+".source_held",typeof source==="string");eq("primitive."+a.name+".source_identity",H.ident(source),a.source);const at=Number.isInteger(a.offset)?a.offset:source.indexOf(a.declaration);eq("primitive."+a.name+".literal_span",source.slice(at,at+a.declaration.length),a.declaration);eq("primitive."+a.name+".span_identity",H.ident(a.declaration),a.identity===undefined?H.ident(E.apiDecl(source,a.name,a.source.git_blob).declaration):a.identity);}


 const full=audit(I.FULL),oldFull=audit(I.PARENT_FULL),newPublic=audit(I.PUBLIC),rawPub=audit(I.RAW_PUBLIC),actPub=audit(I.ACTUAL_PUBLIC);
 eq("audit.full_inventory",full.counts,[297,2341,164]);eq("audit.parent_inventory",oldFull.counts,[288,2229,160]);eq("audit.new_inventory",newPublic.counts,[9,112,4]);eq("audit.raw_inventory",rawPub.counts,[5,83,2]);eq("audit.actual_inventory",actPub.counts,[4,29,2]);
 eq("audit.all_queries_length",full.queries.length,297);eq("audit.new_query_order",newPublic.queries,pub.map(d=>d.qualified));
 eq("audit.full_new_query_order",full.queries.slice(288),pub.map(d=>d.qualified));
 for(let i=0;i<288;i++){eq("parent_audit."+i+".full_assertion",full.blocks[i],oldFull.blocks[i]);eq("parent_audit."+i+".query",full.queries[i],oldFull.queries[i]);eq("parent_audit."+i+".ordered_binders",full.records[i].args,oldFull.records[i].args);}
 for(let i=0;i<pub.length;i++){const d=pub[i],a=newPublic.records[i],f=full.records[288+i],standalone=i<5?rawPub.records[i]:actPub.records[i-5];
  eq("new_audit."+d.name+".standalone",standalone,a);eq("new_audit."+d.name+".full",f,a);eq("new_audit."+d.name+".binders",norm(a.binders),norm(d.binders));eq("new_audit."+d.name+".args",a.args,d.args);
  if(d.kind==="def"){eq("new_audit."+d.name+".complete_body",norm(a.type),norm(d.qualified+" "+d.args.join(" ")+" ↔ ("+d.body+")"));eq("new_audit."+d.name+".proof",a.proof,"exact Iff.rfl");}
  else{eq("new_audit."+d.name+".type",norm(a.type),norm(d.type));eq("new_audit."+d.name+".application",a.proof,"exact "+d.qualified+" "+d.args.join(" "));}
 }
 const oldDs=decls(I.PARENT_ACTUAL),op=by("TenEightSeventhExcludedAt",oldDs),oa=by("ActualTenEightSeventhExcludedHistory",oldDs),np=by("TenEightOuterExcludedAt"),na=by("ActualTenEightOuterExcludedHistory");
 const pf=F.rightSpineFields(np.body,R.maskLeanPreservingLength),af=F.rightSpineFields(na.body,R.maskLeanPreservingLength),opf=F.rightSpineFields(op.body,R.maskLeanPreservingLength),oaf=F.rightSpineFields(oa.body,R.maskLeanPreservingLength);
 eq("fields.pointwise_counts",[opf.length,pf.length],[99,101]);eq("fields.actual_counts",[oaf.length,af.length],[47,49]);
 eq("fields.pointwise_old_first",pf[0],{kind:"field",text:"TenEightSeventhExcludedAt t W P w d p g"});eq("fields.actual_old_first",af[0],{kind:"field",text:"ActualTenEightSeventhExcludedHistory t P d p g"});
 yes("fields.pointwise_old_whole_body",np.body.includes(op.body));yes("fields.actual_old_whole_body",na.body.includes(oa.body));
 for(let i=0;i<opf.length;i++)eq("pointwise_retained."+i,pf[i+1],opf[i]);
 for(let i=0;i<oaf.length;i++)eq("actual_retained."+i,af[i+1],oaf[i]);
 eq("fields.pointwise_new_tail",norm(pf.at(-1).text),norm("(columnSum w W 4 = 8 → columnSum u U 5 = 15 → columnSum w W 6 ≠ 8)"));
 eq("fields.actual_new_tail",norm(af.at(-1).text),norm("(columnSum w W 3 = 10 → TenEightOuterExcludedAt t W P w d p g)"));
 const MF=x=>x.map(v=>v.kind==="exists"?{exists:v.name}:{field:v.text});
 eq("field_metadata.pointwise_before",M.pointwise.before,op.body);eq("field_metadata.pointwise_after",M.pointwise.after,np.body);eq("field_metadata.pointwise_list",M.pointwise.after_fields,MF(pf));
 eq("field_metadata.actual_before",M.actual.before,oa.body);eq("field_metadata.actual_after",M.actual.after,na.body);eq("field_metadata.actual_list",M.actual.after_fields,MF(af));
 eq("field_metadata.raw_fields",M.raw_data_fields,MF(F.rightSpineFields(by("EightOuterNineData").body,R.maskLeanPreservingLength)));
 const enrich=by("enrich_same_ten_eight_outer_excluded"),endpoint=by("retain_same_ten_eight_outer_excluded"),oldEnd=by("retain_same_ten_eight_seventh_excluded",oldDs);
 eq("Original9.literal_binders",endpoint.binders,oldEnd.binders);eq("Original9.ordered_arguments",endpoint.args,["t","P","d","p","g","ht","old","fourth","start"]);
 eq("Original9.API_binders",A.original_nine_binders,endpoint.binders);eq("Original9.API_arguments",A.original_nine_args,endpoint.args);eq("Original9.supply_before",S.original_nine.before,oldEnd.binders);eq("Original9.supply_after",S.original_nine.after,endpoint.binders);
 const pd=F.proofTupleNames(enrich.body,"rcases history with"),pc=F.proofTupleNames(enrich.body,"⟨retained,",true),hd=F.proofTupleNames(endpoint.body,"rcases selected with"),hc=F.proofTupleNames(endpoint.body,"⟨parent,",true);
 eq("pointwise.destructor_count",pd.length,99);eq("pointwise.destructor_metadata",pd,M.pointwise.input_names);eq("pointwise.constructor_exact",pc,["retained",...pd,"notEight"]);
 eq("actual.destructor_count",hd.length,47);eq("actual.destructor_metadata",hd,M.actual.input_names);eq("actual.constructor_exact",hc,["parent",...hd,"enrich"]);
 for(const name of["w","W","v","V","u","U","r","M","a","L","b","K","c","H"])yes("SAME."+name+".pointwise",name==="w"||name==="W"?enrich.args.includes(name):pd.includes(name)&&pc.includes(name));
 yes("SAME.actual_w_W",hd.includes("w")&&hd.includes("W")&&hc.includes("w")&&hc.includes("W"));
 eq("SAME.parent_application_once",(endpoint.body.match(/\bretain_same_ten_eight_seventh_excluded\b/g)||[]).length,1);
 eq("SAME.enrich_application_once",(endpoint.body.match(/\benrich_same_ten_eight_outer_excluded\b/g)||[]).length,1);
 eq("SAME.raw_application_once",(enrich.body.match(/\beight_outer_input_impossible\b/g)||[]).length,1);
 eq("SAME.second_supply_once",(enrich.body.match(/\bsupply_same_second_incoming\b/g)||[]).length,1);
 eq("SAME.outer_supply_once",(enrich.body.match(/\bsupply_same_outer_history\b/g)||[]).length,1);
 yes("guard.internal_three_inputs",enrich.body.includes("intro q8 u15 q68"));
 yes("guard.no_q7_premise",!endpoint.binders.includes("7 =")&&!pf.at(-1).text.includes(" 7 "));
 yes("guard.SAME_system_and_room",enrich.body.includes("have system := (eight q8).1\n    have room : 8 < L := system.1"));
 yes("guard.exact_complete_input",enrich.body.includes("⟨system, residual q8 u15 q68, allReturns q8 u15 q68,\n        joined, (accepted q8).1, incomingC, physical⟩"));
 yes("guard.exact_C_width",enrich.body.includes("((t - 9) - 1) L K H b c beforeB.2.1 beforeC"));
 yes("guard.exact_outer_C",enrich.body.includes("t L K H b c room beforeB.2.1 beforeC"));
 yes("guard.SAME_12_functions",enrich.body.includes("eight_outer_input_impossible L W P J\n      (columnSum a L) (columnSum r M) (columnSum u U)\n      (columnSum v V) (columnSum w W) (columnSum d P) p g\n      (columnSum b K) (columnSum c H) (columnSum e I) (columnSum f J)\n      completeInput"));


 for(let j=0;j<2;j++){const s=j===0?I.RAW:I.ACTUAL,mod=j===0?rm:am,item=V.files[j];eq("inverse.source."+j+".module",item.module,mod);eq("inverse.source."+j+".before",item.before,"");eq("inverse.source."+j+".after",item.after,s);eq("inverse.source."+j+".before_identity",item.before_identity,H.ident(""));eq("inverse.source."+j+".after_identity",item.after_identity,{module:mod,...H.ident(s)});eq("inverse.source."+j+".forward",item.before+item.after,s);eq("inverse.source."+j+".reverse",s.slice(item.after.length),item.before);}
 eq("inverse.copy_count",V.copied_helpers.length,35);
 for(const x of V.copied_helpers){const source=sourceMap[x.source.git_blob];yes("inverse.copy."+x.name+".donor_held",typeof source==="string");eq("inverse.copy."+x.name+".donor_identity",H.ident(source),x.source);const donor=E.apiDecl(source,x.name,x.source.git_blob),current=by(x.name);eq("inverse.copy."+x.name+".before",x.before,donor.declaration);eq("inverse.copy."+x.name+".after",x.after,current.declaration);eq("inverse.copy."+x.name+".literal",x.before,x.after);}
 const z=V.preserved_partial.span;eq("partial.identity",V.preserved_partial.identity,H.ident(I.PARTIAL));eq("partial.before_span",I.PARTIAL.slice(z.start,z.start+z.before.length),z.before);eq("partial.after_span",I.RAW.slice(z.start,z.start+z.after.length),z.after);eq("partial.forward",I.PARTIAL.slice(0,z.start)+z.after+I.PARTIAL.slice(z.start+z.before.length),I.RAW);eq("partial.inverse",I.RAW.slice(0,z.start)+z.before+I.RAW.slice(z.start+z.after.length),I.PARTIAL);eq("partial.additive_only",z.before,"");
 for(const d of decls(I.PARTIAL)){const child=by(d.name);eq("partial_header."+d.name,d.header,child.header);eq("partial_body."+d.name,d.body,child.body);}
 const views=C.views;eq("complete.one_view",views.length,1);const view=views[0];eq("audit.inverse_view.operation",view.operation,"remove_literal_prefix_suffix");eq("audit.inverse_view.parent",view.identity,H.ident(I.PARENT_FULL));eq("audit.inverse_view.standalone",view.standalone,{git_blob:pins.PARENT_FULL,previously_published:true});
 eq("audit.inverse_prefix",view.prefix,V.audit_construction.prefix);eq("audit.inverse_parent",V.audit_construction.parent,H.ident(I.PARENT_FULL));eq("audit.inverse_new_order",V.audit_construction.new_declarations,pub.map(d=>d.qualified));
 eq("audit.complete_forward",view.prefix+I.PARENT_FULL+view.suffix,I.FULL);eq("audit.complete_reverse",I.FULL.slice(view.prefix.length,I.FULL.length-view.suffix.length),I.PARENT_FULL);
 eq("audit.suffix_marker",view.suffix.slice(0,V.audit_construction.suffix_marker.length),V.audit_construction.suffix_marker);eq("audit.suffix_full_contracts",X(view.suffix),newPublic.blocks);eq("audit.suffix_exact_queries",[...view.suffix.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1].trim()),newPublic.queries);
 const second=by("supply_same_second_incoming"),outer=by("supply_same_outer_history"),oldSecond=by("supply_same_second_incoming",oldDs),oldOuter=by("supply_same_outer_history",oldDs);
 eq("actual.helper_second_literal",second.declaration,oldSecond.declaration);eq("actual.helper_outer_literal",outer.declaration,oldOuter.declaration);
 eq("actual.historical_constructor_once",(outer.body.match(/\bactual_two_fourteen_incoming_history\b/g)||[]).length,1);
 yes("actual.historical_SAME_C",outer.body.includes("actual_two_fourteen_incoming_history\n    (t - 11) H c (by omega) canonicalC prefixC"));
 yes("actual.historical_C_clock",outer.body.includes("have canonicalC : Canonical (orbit 196 (t - 11)) c H := by\n    simpa only [Nat.sub_sub] using hc"));
 yes("actual.historical_E1_clock",outer.body.includes("have canonicalE : Canonical (orbit 196 (t - 12)) e I := by\n    simpa only [Nat.sub_sub] using he"));
 yes("actual.historical_E2_clock",outer.body.includes("have canonicalF : Canonical (orbit 196 (t - 13)) f J := by\n    simpa only [Nat.sub_sub] using hf"));
 yes("actual.historical_no_replacement_C",!I.ACTUAL.includes("canonical_unique")&&!I.ACTUAL.includes("previous_columns"));
 yes("actual.canonical_owner_qualified",(I.ACTUAL.match(/NormalizationBridge\.canonical_admissible/g)||[]).length===3);
 const step=E.apiDecl(I.STEP,"SameNongrowingFourStep",pins.STEP),stepFields=F.rightSpineFields(step.body,R.maskLeanPreservingLength);
 eq("step.canonical_first",norm(stepFields[0].text),norm("Canonical (orbit 196 (t-1)) e K"));eq("step.exact_width_second",stepFields[1].text,"K = L");
 const his=E.apiDecl(I.FIRST_ROWS,"actual_two_fourteen_incoming_history",pins.FIRST_ROWS);
 eq("historical.full_arguments",his.args,["t","L","d","hL","hd","hp"]);eq("historical.no_age_input",his.args.length,6);
 yes("raw.no_new_clock_room_provider",!/(numeric196_width_bounds|canonical100|decimalLength_of_canonical)/.test(I.RAW+I.ACTUAL));
 const hDecl=E.apiDecl(I.HIGH_FIFTH,"eight_entry_accepted_high_fifth",pins.HIGH_FIFTH);eq("high_fifth.full_arity",hDecl.args.length,15);
 yes("high_fifth.full_scope",hDecl.binders.includes("(system : EightEntrySystem L W P a r u v q h p g)")&&hDecl.binders.includes("(joined : GrowingTenJoin L 0 a r u)")&&hDecl.binders.includes("(incoming : EightAcceptedIncoming L a b)"));
 const ports=E.apiDecl(I.Q68_PORTS,"EightFifteenEightPorts",pins.Q68_PORTS),portsFields=F.rightSpineFields(ports.body,R.maskLeanPreservingLength);
 eq("q68.complete_fields",portsFields.length,36);
 for(const [i,v]of [[0,"u 5 = 15"],[1,"q 6 = 8"],[2,"a 5 = 16"],[9,"carry r 7 = 1"],[10,"carry r (W - 7) = 1"],[12,"carry u 7 = 0"],[13,"carry u (W - 7) = 0"],[15,"carry v 7 = 0"],[16,"carry v (W - 7) = 1"],[23,"11 ≤ r 7"],[25,"4 ≤ u 7"],[27,"9 ≤ v 7"]])eq("q68.used_field."+i,portsFields[i].text,v);
 yes("q68.nine_phase_exact",ports.body.includes("(q 7 = 9 ∧ h 7 = 17 ∧ p 7 = 14 ∧ g 7 = 9 ∧"));
 eq("same_supply.full_raw_input",S.raw_input,by("EightOuterNineInput").body);
 eq("same_supply.guards",S.guard,["columnSum w W 4=8","columnSum u U 5=15","columnSum w W 6=8"]);
 eq("same_supply.no_new_clock_or_width",Object.values(S.execution).every(x=>x===0),true);
 yes("same_supply.endpoint_room_record",S.room.derived.includes("carry f8=0")&&S.room.derived.includes("carry fJ=1")&&S.room.shared_1377.includes("Not invoked"));


 eq("custody.author_record_count",C.records.length,35);eq("custody.readback_count",I.READBACKS.length,35);eq("custody.author_record_number",C.record_count,35);
 for(let i=0;i<C.records.length;i++){const r=C.records[i],z=I.READBACKS[i];eq("custody.embedded."+i,H.ident(r.body),r.identity);eq("custody.remote."+i,z.body,r.body);eq("custody.remote_identity."+i,H.ident(z.body),r.identity);const recorded=T.custody.records[i];eq("custody.receipt."+i,recorded,{path:r.path,...r.identity,pass:true});}
 eq("custody.receipt_view",T.custody.records[35],{path:view.path,...view.identity,pass:true,view:true});
 eq("custody.receipt_complete",T.complete,{...H.ident(I.AUTHOR_COMPLETE),created:true,whole_read:true});
 eq("custody.selected_raw",C.selected.raw,H.ident(I.RAW));eq("custody.selected_actual",C.selected.actual,H.ident(I.ACTUAL));eq("custody.selected_full",C.selected.full,H.ident(I.FULL));eq("custody.selected_api",C.selected.api,H.ident(I.API));eq("custody.selected_inverse",C.selected.inverse,H.ident(I.INVERSE));
 eq("custody.receipt_selected",T.selected,C.selected);eq("custody.receipt_counts",T.full_audit_counts,C.counts);
 eq("custody.current_source_only",C.status,"SOURCE_ONLY_UNCOMPILED");eq("custody.current_receipt_source_only",T.status,"SOURCE_ONLY_UNCOMPILED");
 yes("custody.author_no_native",Object.values(C.execution).every(x=>x===0)&&Object.values(T.execution).every(x=>x===0));
 eq("custody.parent_complete",C.external_immutable_parents[0].complete.git_blob,"7a551d3c93e4e2aa4f76eed56be4664dd893efa7");
 eq("custody.later_parent_decision",C.external_immutable_parents[1].decision.git_blob,"a25d5eb1f693624ac1bc0a338e4ee77df2f7517d");
 eq("custody.later_parent_complete",C.external_immutable_parents[1].complete.git_blob,"b7b70747876c36e0dbdfe85219f4834eaf2ffeae");
 eq("custody.later_parent_receipt",C.external_immutable_parents[1].receipt.git_blob,"0a7f2aa8ef1bedb55dfc14324e9a212bfc881bda");
 const recordMap=Object.fromEntries(C.records.map(r=>[r.path,r.body]));
 const add=JSON.parse(recordMap["PARENT_PEER_ADDENDUM.json"]);
 eq("custody.parent_addendum_pin",H.ident(recordMap["PARENT_PEER_ADDENDUM.json"]).git_blob,"7877f72dbb35e1a0f87d807f832a962731e00041");
 yes("custody.historical_pending_API_preserved",A.dependency_scope.immediate_L.includes("pending at this author construction"));
 eq("custody.author_checker_reproduction",I.AUTHOR_REPRODUCTION.exact,true);
 eq("custody.author_checker_counts",[I.AUTHOR_REPRODUCTION.result.total,I.AUTHOR_REPRODUCTION.result.passed,I.AUTHOR_REPRODUCTION.result.failed],[654,654,0]);
 eq("custody.author_checker_original",H.ident(recordMap["CHECKS.json"]),I.AUTHOR_REPRODUCTION.identity);
 const initial=JSON.parse(recordMap["history/INITIAL_CHECKS.json"]);eq("custody.author_initial_counts",[initial.total,initial.passed,initial.failed],[654,653,1]);
 eq("custody.author_initial_finding",initial.checks.filter(x=>!x.pass).map(x=>x.name),["selected_data_constructor"]);
 const history=JSON.parse(recordMap["HISTORY.json"]);
 yes("custody.author_moreRoom_correction_preserved",history.entries.some(e=>e.kind==="observer_only_correction"&&e.source_unchanged===true&&e.native_event===false));
 const newEnd=by("retain_same_ten_eight_outer_excluded"),parentEnd=by("retain_same_ten_eight_seventh_excluded",decls(I.PARENT_ACTUAL));
 eq("conclusion.original_nine_final_literal",newEnd.binders,parentEnd.binders);
 eq("conclusion.only_new_pointwise_guard",norm(F.rightSpineFields(by("TenEightOuterExcludedAt").body,R.maskLeanPreservingLength).at(-1).text),norm(M.new_tail));
 yes("scope.q6_17_not_claimed",T.remaining.some(s=>s.includes("q6=17")));
 yes("scope.other_u_values_not_claimed",T.remaining.some(s=>s.includes("u5=16/17/18")));
 yes("scope.no_global_or_native",T.remaining.some(s=>s.includes("No global P196")&&s.includes("native")));
 return {schema:"p196.392.outer-nine.independent-checks.v1",status:checks.every(c=>c.pass)?"PASS_TEXT_SOURCE_API_ONLY_UNCOMPILED":"REVIEW_COMPARISON_FINDINGS",total:checks.length,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length,checks,execution:{cloud_JS_DATA:true,Lean_parser:0,host:0,native:0,provider:0,enumeration:0,ref:0}};
}
