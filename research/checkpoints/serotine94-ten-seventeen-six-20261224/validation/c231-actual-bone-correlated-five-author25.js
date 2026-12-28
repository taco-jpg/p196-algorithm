function validate(I,U) {
 const checks=[];const add=(id,pass,evidence)=>{checks.push({id,pass:!!pass,evidence});if(!pass)throw Error(id);};
 const eq=(a,b)=>U.canonical(a)===U.canonical(b),pin=(s,p)=>U.bytes(s)===p.bytes&&U.git(s)===p.blob&&U.sha256(s)===p.sha256;
 const C=I.conservation,P=I.parent,G=I.generic,S=I.source,A=I.audit,B=I.parts;
 add("source-identity",pin(S,C.selected_source),C.selected_source);
 add("audit-identity",pin(A,C.selected_audit),C.selected_audit);
 add("whole-parent-identity",pin(P.new_module.complete_source,P.new_module.source),P.new_module.source);
 add("whole-generic-identity",pin(G.complete_source,G.source),G.source);
 let src=P.new_module.complete_source;
 for(const x of C.source_operations){if(src.split(x.before).length!==2)throw Error("nonunique forward");src=src.replace(x.before,x.after);}
 add("whole-source-three-operation-forward",src===S,3);
 for(const x of [...C.source_operations].reverse()){if(src.split(x.after).length!==2)throw Error("nonunique inverse");src=src.replace(x.after,x.before);}
 add("whole-source-three-operation-inverse",src===P.new_module.complete_source,U.bytes(src));
 const restored=B.newDef.slice(0,-B.appended.length).replace(B.newParent,B.oldParent).replace("def "+B.defName+"\n","def ActualBOneSecondTenHistory\n");
 add("complete-definition-inverse",restored===B.oldDef&&P.new_module.complete_source.includes(B.oldDef),U.bytes(B.oldDef));
 add("all83-constructor-entries-retained",C.old_outer_entries.length===83&&C.new_outer_entries.length===84&&eq(C.new_outer_entries.slice(0,83),C.old_outer_entries)&&eq(C.old_outer_entries,P.new_module.components.entries),83);
 add("one-appended-guard",C.new_guarded_entry===1&&B.newDef.endsWith(B.appended)&&C.new_outer_entries[83]==="bOneCorrelatedFive",1);
 add("whole-existing-five-older-guard-retained",B.guard===B.literal_guard82+B.new_family_suffix&&B.literal_guard82===I.guard82,"same width, clocks, maps and admissibilities");
 add("same-carry-parameter",B.new_family_suffix.includes("LC LE LF LG LH LI (carry (columnSum c LC) 3)")&&S.includes("haE haF haG haH haI ec fe gf hg ih cLowThreeBound prefixC"),"existing low3 bit and existing target prefix");
 add("same-canonical-witnesses",S.includes("have olderKeep := boneFiveOlder highTwoOne")&&S.includes("gClock, hClock, iClock, gf, hg, ih, haG, haH, haI, family"),"unchanged g/h/i and all fields");
 add("no-new-choice-or-edge",!B.body.includes("canonical_exists")&&!B.body.includes("physical_step_of_orbit")&&C.new_canonical_choices===0&&C.new_physical_maps===0,0);
 add("full6-public-interface",I.interfaces.length===1&&I.interfaces[0].explicit_inputs===6,6);
 add("same-public-caller-inputs",eq(I.interfaces[0].ordered_inputs,P.new_module.public_interface.ordered_inputs),I.interfaces[0].ordered_inputs);
 add("audit-exact-three-renames",P.new_module.complete_audit.replaceAll("Direct196Nongrowth.NineNineElevenActualBOneSecondTen",B.ns).replaceAll("actual196_nine_nine_eleven_bone_second_ten",B.thm).replaceAll("ActualBOneSecondTenHistory",B.defName)===A,"complete audit");
 add("qualified-axiom-query",A.includes("#print axioms "+I.interfaces[0].name),"full public statement");
 add("96-complete-source-identities",I.context.length===96&&I.context.every(x=>pin(x.complete_text,x.pin)),96);
 add("94-parent-records-literal",eq(I.context.slice(0,P.complete_source_context.length),P.complete_source_context),94);
 add("157-parent-edges-literal",eq(I.edges.slice(0,P.literal_import_graph.length),P.literal_import_graph),157);
 const mods=I.context.map(x=>x.module);
 add("160-edges-topological",I.edges.length===160&&I.edges.every(([a,b])=>mods.indexOf(b)>=0&&mods.indexOf(b)<mods.indexOf(a)),160);
 add("literal-project-imports",eq(I.edges,I.context.flatMap(x=>[...x.complete_text.matchAll(/^import ([A-Za-z0-9_.]+)$/gm)].map(m=>m[1]).filter(x=>x!=="Std"&&x!=="Lean").map(y=>[x.module,y]))),"whole graph");
 add("no-holes-or-custom-axioms",!/\b(sorry|admit|axiom|native_decide)\b/.test(S+"\n"+A),"new source and audit");
 add("strict-options",S.includes("set_option autoImplicit false")&&S.includes("set_option Elab.async false"),"unchanged strict options");
 add("source-only-boundary",C.native==="NOT_RUN"&&C.new_public_inputs===0,"no native acceptance");
 return {status:"AUTHOR_GRAFT_SOURCE_CHECKS_ONLY",checks,check_count:checks.length,all_checks_pass:true,native:"NOT_RUN"};
}