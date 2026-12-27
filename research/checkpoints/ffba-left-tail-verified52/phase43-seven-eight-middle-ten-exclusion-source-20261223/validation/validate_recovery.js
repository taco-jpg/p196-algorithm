function validateRecoveredB66(files){
const H=eval("("+files["validation/hash_factory.js"]+")")(),D=eval("("+files["validation/declaration_tools.js"]+")")(),P=x=>typeof x==="string"?JSON.parse(x):x;
const checks=[],check=(id,ok,detail)=>{checks.push({id,pass:!!ok,detail});if(!ok)throw Error(id);};
function resolve(loc){const a=loc.split("#/");let v=files[a[0]];for(const p of a.slice(1)){v=P(v);v=p.startsWith("files/")?v.files[p.slice(6)]:v[p];}return typeof v==="string"?v:(v?.text??v?.content??v);}
function pinCheck(id,s,p){const z=H.pin(s);for(const k of ["bytes","sha256"])check(id+"."+k,z[k]===p[k]);const g=p.git_blob_computed??p.git_blob??p.actual_git;if(g)check(id+".git",z.git_blob_computed===g);}
const sourcePath="RootEightPhaseFortyThreeSevenEightElevenOneMiddleTenExclusion.lean",source=files[sourcePath],sid=P(files["source_identity.json"]),plain=source.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
pinCheck("subject",source,sid);
check("subject.original_b66",sid.sha256==="b66cf60027c80174b47aaedbf432ca141da59c0eabc61009c0927ba9778cb6f7"&&sid.bytes===16286);
check("subject.no_holes",!/\b(sorry|admit|axiom|unsafe)\b/.test(plain));
check("subject.nine_bodies",(plain.match(/^(?:private )?theorem /gm)||[]).length===9);
check("subject.eight_audits",(plain.match(/^#print axioms /gm)||[]).length===8);
check("subject.one_definition",(plain.match(/^def /gm)||[]).length===1);
check("subject.one_omega",(plain.match(/\bomega\b/g)||[]).length===1&&D.decl(source,"fourteen_pad_remainder").includes("omega"));
check("subject.no_new_induction",!/\binduction\b/.test(plain));
for(const line of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 10000","set_option maxHeartbeats 4000000"])check("subject.option."+line,source.includes(line));
const parent=P(files["inherited/5cac_complete_author_map.json"]),pf=parent.files;
pinCheck("parent.full_map",files["inherited/5cac_complete_author_map.json"],{bytes:3994528,sha256:"85f74e091140d664e7c3eaf765cbbcb098a44145c705c7eae2b1a1d4ccb3ef53",git_blob:"4784b5e1d45a5bcd04024a9f83f1a97913a7886c"});
check("parent.full36",Object.keys(pf).length===36);
const pb=P(pf["BYTE_BINDING.json"]);for(const row of pb.files)pinCheck("parent.file."+row.path,pf[row.path],row);
pinCheck("parent.binding",pf["BYTE_BINDING.json"],parent.binding_identity);
const report=P(files["adopted_peers/Root789_review.json"]),adopt=P(files["adopted_peers/Root789_adoption.json"]);
pinCheck("root789.report",files["adopted_peers/Root789_review.json"],{bytes:8246,sha256:"d8a0c5bbc7a7ca794f50a17526f47741fb9cf1d2293bdec2dc8bf8034b9c42d5",git_blob:"18df3849a3dd51a043efacfcabb0cf01b9361658"});
pinCheck("root789.binding",files["adopted_peers/Root789_BYTE_BINDING.json"],{bytes:4803,sha256:"4abe5c0990b2126a8f8de6313649450a6f7e481931d4ed901d0efcf0e7785cdd",git_blob:"c9996629dd83e6314869a2ed822489c0d1b0c961"});
check("root789.same_subject",report.subject.sha256===parent.source.sha256);
check("root789.full789",report.validation.passed===789&&report.validation.failed===0&&report.subject.source_changes===0);
check("root789.actual_adoption60",adopt.check_count===60&&adopt.checks.every(c=>c.pass)&&adopt.all_current_files===19);
const core=P(files["authority/core655.json"]);
pinCheck("core655",files["authority/core655.json"],{bytes:281394,sha256:"fb12b2426194e3acd582ffbdf53dde524badb3cda09d8e21db46153ae7318e90",git_blob:"fba88f993fa7c587435a52eca48f25ceb06e8a9c"});
check("core655.count",core.accepted_count===655&&core.pairs.length===655);
const oldCore=P(pf["authority/core654.json"]);check("core655.literal_prefix654",oldCore.pairs.every((x,i)=>JSON.stringify(x)===JSON.stringify(core.pairs[i])));
const contracts=P(files["project_contracts.json"]);check("project.count19",contracts.length===19);
for(const c of contracts){const s=resolve(c.full_source_locator);pinCheck("project.source."+c.name,s,c.full_source_identity);pinCheck("project.contract."+c.name,c.complete_contract,c.contract_identity);check("project.full_text."+c.name,s.includes(c.complete_contract));check("project.offset."+c.name,s.indexOf(c.complete_contract)===c.source_offset);const d=D.decl(s,c.name),e=c.kind==="theorem"?d.slice(0,d.indexOf(":=")).trimEnd():d;check("project.exact_header."+c.name,e===c.complete_contract);}
const std=P(files["standard_contracts.json"]);check("standard.count32",std.length===32);
for(const c of std){const s=resolve(c.full_source_locator);pinCheck("standard.source."+c.qualified_name,s,c.full_source_identity);pinCheck("standard.text."+c.qualified_name,c.complete_text,c.identity);check("standard.actual_text."+c.qualified_name,s.includes(c.complete_text));}
const suppliers=P(files["supplier_bindings.json"]);check("suppliers.count12",suppliers.length===12);check("suppliers.accepted8",suppliers.filter(x=>x.accepted655_exact).length===8);
for(const x of suppliers){const s=resolve(x.full_source_locator);pinCheck("supplier."+x.module,s,x.identity);if(x.accepted655_exact){const tuple=core.pairs[x.accepted_ordinal-1];check("supplier.accepted_source."+x.module,tuple.source_sha256===x.identity.sha256);check("supplier.accepted_tuple."+x.module,JSON.stringify(tuple)===JSON.stringify(x.accepted_tuple));}}
check("accepted154.source_exact",core.pairs[153].source_sha256===H.sha256(files["support/ShiftedZeroPrefix.lean"]));
check("accepted161.source_exact",core.pairs[160].source_sha256===H.sha256(files["support/ShiftedPrefixCarryLifts.lean"]));
const aliases=P(files["pure_aliases.json"]);check("aliases.one",aliases.length===1);for(const a of aliases){const ds=resolve(a.full_defining_source_locator),ts=resolve(a.full_target_source_locator);pinCheck("alias.defining_source",ds,a.defining_source_identity);pinCheck("alias.target_source",ts,a.target_source_identity);check("alias.literal",ds.includes(a.complete_macro));check("alias.complete_target",ts.includes(a.complete_target_header));check("alias.pure",/pure \(Lean.mkIdent \(Lean.mkPrivateNameCore/.test(a.complete_macro));check("alias.accepted445",H.sha256(ts)===core.pairs[444].source_sha256);}
const parentSource=pf["RootEightPhaseFortyThreeSevenEightElevenOneMiddleTenEleven.lean"];
for(const x of P(files["physical_parent_preservation.json"])){const r=D.result(source,x.new_endpoint),old=D.result(parentSource,x.old_endpoint),parts=D.topAnd(r);check("physical.old_complete."+x.new_endpoint,old===x.complete_old_result);check("physical.literal_first."+x.new_endpoint,D.norm(parts[0])===D.norm(old));check("physical.exact_substring."+x.new_endpoint,r.includes(old));check("physical.projection."+x.new_endpoint,D.decl(source,x.new_endpoint).includes("(hKeep.2 h11 hone hTargets ho).2"));}
const layout=P(files["trace_obtain_mapping.json"]),def=D.decl(parentSource,"MiddleTenElevenTrace");check("trace.complete_definition",def===layout.complete_definition);check("trace.counts",layout.witnesses.length===5&&layout.fields.length===30);
const rhs=def.slice(def.indexOf(":=")+2),aft=rhs.slice(rhs.indexOf(",")+1).trim(),flat=t=>{try{const[a,b]=D.topAnd(t);return[...flat(a),...flat(b)]}catch{return[D.strip(t)]}},fields=flat(aft);
check("trace.thirty_fields",fields.length===30);for(let i=0;i<30;i++)check("trace.field."+i,D.norm(fields[i])===D.norm(layout.fields[i].complete_type));
const traceBody=D.decl(source,"middle_ten_eleven_trace_impossible"),mt=/obtain ⟨([\s\S]*?)⟩ := hTrace/.exec(traceBody),vars=mt[1].split(",").map(t=>t.trim());
check("trace.obtain35",vars.length===35);for(let i=0;i<5;i++)check("trace.witness."+i,vars[i]===layout.witnesses[i]);for(let i=0;i<30;i++)check("trace.obtain."+i,vars[i+5]===layout.fields[i].variable);
const decls=P(files["complete_new_declarations.json"]);check("decls.ten",decls.length===10);for(const x of decls){const d=D.decl(source,x.name);pinCheck("decl."+x.name,d,x.full_declaration_identity);if(x.kind==="definition")check("decl.definition."+x.name,d===x.complete_definition);else{check("decl.header."+x.name,d.slice(0,d.indexOf(":=")).trimEnd()===x.complete_header);check("decl.body."+x.name,d.slice(d.indexOf(":=")+2).trimStart()===x.complete_body);}}
const findings=P(files["body_findings.json"]);check("findings.nine",findings.length===9);for(const x of findings)pinCheck("finding."+x.name,D.decl(source,x.name),x.complete_declaration_identity);
const middle=P(pf["inherited/middle_complete_author_map.json"]),constructors=P(files["constructor_bindings.json"]);
check("constructors.four",constructors.length===4);for(const c of constructors){const found=Object.entries(middle.files).find(([path,text])=>path.startsWith("standard/")&&typeof text==="string"&&H.sha256(text)===c.source.sha256&&text.includes(c.text));check("constructor.source."+c.name,!!found);pinCheck("constructor.text."+c.name,c.text,c.identity);}
check("lift.source14_pad6",D.decl(source,"one_inlet_four_pad_source_one_target_zero").includes("ShiftedZeroPrefix.source_one_target_zero (14::P) 6"));
check("residual.complete_pad",D.decl(source,"middleZeroPhase46Tail").includes("(digits C 0++[4+exitCarry C 0])\n    (0::(digits C.reverse 1).reverse)"));
const z=D.decl(source,"middle_zero_phase46_reverse_carry_zero"),zh=z.slice(0,z.indexOf(":="));check("residual.same_C_J_bounds",zh.includes("(C J : List Nat) (hC : bounded C) (hJ : bounded J)"));check("residual.no_nonempty_premise",!zh.includes("≠[]"));check("contradiction.same_J",traceBody.includes("hJr.symm.trans hZero"));
check("recovery.not_old_map",P(files["history/pre_reset_unpublished_packet.json"]).original_map_bytes_recovered===false);
return{schema:"p196-b66-author-recovery-static-validation/v1",status:"PASS_STATIC_ONLY",check_count:checks.length,checks,limits:"No Lean elaboration, kernel verification, proof execution or runtime-effectiveness claim."};
}
