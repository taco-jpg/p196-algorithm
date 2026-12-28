function check(p,h) {
 const checks=[],add=(name,pass)=>checks.push({name,pass:Boolean(pass)}),norm=s=>s.replace(/\s+/g," ").trim();
 const id=(s,pin)=>h.git(s)===pin.blob&&h.bytes(s)===pin.bytes&&h.sha256(s)===pin.sha256;
 const gs=p.generic.complete_source,ga=p.generic.complete_audit,as=p.actual.complete_source,aa=p.actual.complete_audit,c=p.actual.components;
 add("generic source identity",id(gs,p.generic.source));add("generic audit identity",id(ga,p.generic.audit));
 add("actual source identity",id(as,p.actual.source));add("actual audit identity",id(aa,p.actual.audit));
 const genericName="nine_nine_eleven_bzero_fourth_nine_forward_ports";
 const gh=gs.slice(gs.indexOf("theorem "+genericName)+("theorem "+genericName).length,gs.indexOf(" := by",gs.indexOf("theorem "+genericName))).trim();
 const gah=ga.slice(ga.indexOf("example")+7,ga.indexOf(" :=",ga.indexOf("example"))).trim();
 const ah=as.slice(as.indexOf("theorem "+c.thm)+("theorem "+c.thm).length,as.indexOf(" := by",as.indexOf("theorem "+c.thm))).trim();
 const aah=aa.slice(aa.indexOf("example")+7,aa.indexOf(" :=",aa.indexOf("example"))).trim();
 add("generic full type literal",gh===gah);
 add("actual full type normalized literal",norm(ah)===norm(aah));
 const beforeResult=gh.slice(0,gh.indexOf(") :")+1);
 const ordered=[...beforeResult.matchAll(/\(([^():]+)\s*:\s*[^)]*\)/g)].flatMap(m=>m[1].trim().split(/\s+/));
 const expected=["c","b","a","u","v","w","q","r","LC","LB","LA","LU","LV","LW","L","N","data"];
 add("generic exact17 ordered inputs",JSON.stringify(ordered)===JSON.stringify(expected));
 add("generic ordered full application",ga.includes("    "+expected.join(" ")));
 add("generic qualified axiom query",ga.includes("#print axioms Direct196Nongrowth.NineNineElevenBZeroFourthNineForwardPorts."+genericName));
 add("actual original6 application",aa.includes("    k d L hcan prefixData fourth"));
 add("actual qualified axiom query",aa.includes("#print axioms Direct196Nongrowth."+c.module+"."+c.thm));
 add("one generic public theorem",[...gs.matchAll(/^theorem /gm)].length===1);
 add("five private helpers",[...gs.matchAll(/^private theorem /gm)].length===5);
 add("one actual public theorem",[...as.matchAll(/^theorem /gm)].length===1);
 add("whole generic data retained",gs.includes("  refine ⟨data, ?_⟩"));
 add("all four conclusion guards retained",gh.includes("q 3 = 9 → carry v (LV - 2) = 0 → c 3 = 9 → c 4 = 9 →"));
 add("same fifth maps",gs.includes("rw [ba.2 4 aFit]")&&gs.includes("folded_emission_no_overflow b LB 4 bFit haB.2.2.2.1 bStays"));
 add("source target fits precede fifth use",gs.indexOf("have cFit")<gs.indexOf("have cStep")&&gs.indexOf("have bFit")<gs.indexOf("have aEmission")&&gs.indexOf("have aFit")<gs.indexOf("have aEmission"));
 add("exact8 retained data projection",gs.includes("data.1.1.1.1.1.1.1.1"));
 add("retained source admissibility",gs.includes("have haU : Admissible LU u := earlier.1.1.1"));
 add("both remaining bit bounds retained",gs.includes("carry b (LB - 5) ≤ 1 ∧ carry u (LU - 5) ≤ 1"));
 add("conditional high-four one",gs.includes("carry v (LV - 4) = 1 ∧ carry v 5 = 1"));
 add("complete parent actual first",c.selectedDef.includes("  ActualBZeroFourthNineFifthHistory k d L ∧"));
 add("all75 old entries literal",c.oldEntries.length===75&&JSON.stringify(c.entries.slice(0,75))===JSON.stringify(c.oldEntries));
 add("77 final entries",c.entries.length===77&&c.entries.slice(-2).join(",")==="oldestFifth,forwardFifth");
 add("one actual parent call",c.proof.split("have parent := actual196_nine_nine_eleven_bzero_fourth_nine_fifth").length===2);
 add("one original full23 call",c.proof.split("have oldestFifth := nine_nine_eleven_middle_nine_bzero_oldest_fifth").length===2&&c.proof.includes("history haC haB haA cb ba au"));
 add("one new full17 call",c.proof.split("have result := nine_nine_eleven_bzero_fourth_nine_forward_ports").length===2);
 add("exact guarded derived fifth",c.proof.includes("fourthNineFifth highTwoZero fourthNine"));
 add("no new actual choice or generic reproving",!/\b(canonical_exists|previous_columns|physical_step_of_orbit|omega|decide|carry_bounded)\b/.test(c.proof));
 for(const [label,s] of [["generic",gs],["actual",as]]){
 add(label+" literal options",JSON.stringify(s.match(/^set_option .*$/gm))===JSON.stringify(["set_option autoImplicit false","set_option Elab.async false"]));
 add(label+" no trust or budget widening",!/\b(sorry|admit|native_decide|by_contra)\b|^axiom |maxHeartbeats|maxRecDepth/m.test(s));
 }
 const v=p.actual.complete_conservation;
 let f=v.source.complete_before;for(const o of v.source.operations){if(f.slice(o.offset_utf16,o.offset_utf16+o.before.length)!==o.before)throw Error(o.purpose);f=f.slice(0,o.offset_utf16)+o.after+f.slice(o.offset_utf16+o.before.length);}
 add("eight source spans exact forward",v.source.operations.length===8&&f===as);
 for(const o of [...v.source.operations].reverse()){if(f.slice(o.offset_utf16,o.offset_utf16+o.after.length)!==o.after)throw Error(o.purpose+" inverse");f=f.slice(0,o.offset_utf16)+o.before+f.slice(o.offset_utf16+o.after.length);}
 add("whole source inverse",f===v.source.complete_before);
 let d=v.predicate.complete_before;for(const o of v.predicate.operations){if(o.offset===undefined)d=d.replace(o.before,o.after);else d=d.slice(0,o.offset)+o.after+d.slice(o.offset+o.before.length);}
 add("three predicate spans exact",v.predicate.operations.length===3&&d===c.selectedDef);
 for(const o of [...v.predicate.operations].reverse()){if(o.offset===undefined)d=d.replace(o.after,o.before);else d=d.slice(0,o.offset)+o.before+d.slice(o.offset+o.after.length);}
 add("whole predicate inverse",d===v.predicate.complete_before);
 let a=v.audit.complete_before;for(const o of v.audit.operations)a=a.split(o.before).join(o.after);
 add("three audit replacements exact",v.audit.operations.length===3&&a===aa);
 for(const o of [...v.audit.operations].reverse())a=a.split(o.after).join(o.before);
 add("whole audit inverse",a===v.audit.complete_before);
 const ctx=p.complete_source_context,names=new Set(ctx.map(x=>x.module));
 add("83 unique context nodes",ctx.length===83&&names.size===83);
 add("all source identities",ctx.every(x=>id(x.complete_text,x.pin)));
 const edges=ctx.flatMap(x=>x.direct_imports.filter(y=>y!=="Std").map(y=>[x.module,y]));
 add("137 closed import edges",edges.length===137&&edges.every(x=>names.has(x[1])));
 add("literal graph",JSON.stringify(edges)===JSON.stringify(p.literal_import_graph));
 add("81 literal parent records",p.parent_context_fingerprints.length===81&&p.parent_context_fingerprints.every(x=>h.sha256(JSON.stringify(ctx.find(y=>y.module===x.module)))===x.sha256));
 add("35 literal generic parent records",p.generic.parent_context_fingerprints.length===35&&p.generic.parent_context_fingerprints.every(x=>h.sha256(JSON.stringify(ctx.find(y=>y.module===x.module)))===x.sha256));
 add("no new original rows",p.scope.new_original_rows===0);
 add("all four artifact readbacks",p.artifact_readbacks.length===4&&p.artifact_readbacks.every(x=>x.created&&x.readback_verified));
 add("native and independent pending",p.native==="NOT_RUN"&&p.independent_review==="PENDING");
 return {checks,count:checks.length,all_pass:checks.every(x=>x.pass)};
}