function check(p,h) {
 const checks=[],add=(name,ok)=>checks.push({name,pass:Boolean(ok)}),norm=s=>s.replace(/\s+/g," ").trim();
 const id=(s,pin)=>h.git(s)===pin.blob&&h.bytes(s)===pin.bytes&&h.sha256(s)===pin.sha256;
 const gs=p.generic.complete_source,ga=p.generic.complete_audit,as=p.actual.complete_source,aa=p.actual.complete_audit,c=p.actual.components,v=p.actual.complete_conservation;
 for(const [label,s,pin] of [["generic source",gs,p.generic.source],["generic audit",ga,p.generic.audit],["actual source",as,p.actual.source],["actual audit",aa,p.actual.audit]])add(label+" identity",id(s,pin));
 const gn="physical_sixteen_ten_zero_fourth_eighteen_ports",gq="Direct196Nongrowth.SixteenTenZeroFourthEighteenPorts."+gn;
 const gh=gs.slice(gs.indexOf("theorem "+gn)+("theorem "+gn).length,gs.indexOf(" := by",gs.indexOf("theorem "+gn))).trim();
 const gah=ga.slice(ga.indexOf("example")+7,ga.indexOf(" :=",ga.indexOf("example"))).trim();
 const ah=as.slice(as.indexOf("theorem "+c.thm)+("theorem "+c.thm).length,as.indexOf(" := by",as.indexOf("theorem "+c.thm))).trim();
 const aah=aa.slice(aa.indexOf("example")+7,aa.indexOf(" :=",aa.indexOf("example"))).trim();
 add("generic full13 literal type",gh===gah);
 add("actual full6 normalized type",norm(ah)===norm(aah));
 const ordered=[...gh.slice(0,gh.indexOf(") :")+1).matchAll(/\(([^():]+)\s*:\s*[^)]*\)/g)].flatMap(m=>m[1].trim().split(/\s+/));
 const expected=["c","e","f","g","h","i","LC","LE","LF","LG","LH","LI","data"];
 add("generic13 order",JSON.stringify(ordered)===JSON.stringify(expected));
 add("generic complete application",norm(ga).includes(gq+" "+expected.join(" ")));
 add("generic qualified query",ga.includes("#print axioms "+gq));
 add("actual original6 application",aa.includes("    k d L hcan prefixData fourth"));
 add("actual qualified query",aa.includes("#print axioms Direct196Nongrowth."+c.module+"."+c.thm));
 add("one generic public theorem",[...gs.matchAll(/^theorem /gm)].length===1);
 add("nine private helpers",[...gs.matchAll(/^private theorem /gm)].length===9);
 add("two explicit row predicates",[...gs.matchAll(/^def /gm)].length===2);
 add("two accepted even inverse calls",gs.split("have eEven := even_no_overflow_inverse").length===2&&gs.split("have gEven := even_no_overflow_inverse").length===2);
 add("first even inversion exact input",gs.includes("even_no_overflow_inverse e LE 3 9 haE eThreeFit"));
 add("second even inversion exact input",gs.includes("even_no_overflow_inverse g LG 3 2 haG gThreeFit"));
 add("whole parent conclusion retained",gs.includes("exact ⟨data, fourth_eighteen_ports c e f g h i LC LE LF LG LH LI data⟩"));
 add("conclusion-only eighteen guard",gh.includes("(c 3 = 18 → FourthEighteenData"));
 add("fourth fits before map use",gs.indexOf("have cThreeFit")<gs.indexOf("have eEven"));
 add("fifth fits before fifth transition",gs.indexOf("have iFitFive")<gs.indexOf("have iFifth :=")&&gs.indexOf("have iFourFit")<gs.indexOf("have iFifth :="));
 add("target fifth fit before same map",gs.indexOf("have hFourFit")<gs.indexOf("← ih.2 4 hFourFit"));
 add("eight and seventeen branch",gs.includes("i 3 = 8 ∧ carry i 4 = 0 ∧ carry i (LI - 3) = 0")&&gs.includes("i 3 = 17 ∧ carry i 4 = 1 ∧ carry i (LI - 3) = 1"));
 add("nine and eighteen branch",gs.includes("i 3 = 9 ∧ carry i 4 = 0 ∧ carry i (LI - 3) = 0 ∧")&&gs.includes("i 3 = 18 ∧ carry i 4 = 1 ∧ carry i (LI - 3) = 1"));
 add("free oldest reflected ports retained",gs.includes("carry i (LI - 4) ≤ 1 ∧ carry i (LI - 5) ≤ 1"));
 add("exact next growing emission retained",gs.includes("h 4 = (i 4 + carry i 4) % 10 + (i 3 + carry i (LI - 4)) % 10"));
 add("three literal helper blocks",p.literal_helper_reuse.blocks.length===3&&p.literal_helper_reuse.blocks.every(x=>gs.split(x.complete_text).length===2&&p.literal_helper_reuse.complete_donor_source.includes(x.complete_text)));
 add("helper donor source identity",id(p.literal_helper_reuse.complete_donor_source,p.literal_helper_reuse.source));
 add("whole actual parent first",c.selectedDef.includes("  ActualBZeroFourthNineForwardHistory k d L ∧"));
 add("77 old outer entries literal",c.oldEntries.length===77&&JSON.stringify(c.entries.slice(0,77))===JSON.stringify(c.oldEntries));
 add("78 final outer entries",c.entries.length===78&&c.entries[77]==="bothOldestFourth");
 add("23 old inner entries literal",c.oldInner.length===23&&JSON.stringify(c.inner.slice(0,23))===JSON.stringify(c.oldInner));
 add("24 final inner entries",c.inner.length===24);
 add("one retained growing witness opening",c.proof.split("growingFifth highTwoZero").length===2);
 add("one new generic call",c.proof.split("have result := physical_sixteen_ten_zero_fourth_eighteen_ports").length===2&&c.proof.includes("LC LE LF LG LH LI chain"));
 add("no new actual canonical or map",!/\b(canonical_exists|previous_columns|physical_step_of_orbit|omega|decide|carry_bounded)\b/.test(c.proof));
 for(const [label,s] of [["generic",gs],["actual",as]]){
 add(label+" literal options",JSON.stringify(s.match(/^set_option .*$/gm))===JSON.stringify(["set_option autoImplicit false","set_option Elab.async false"]));
 add(label+" no trust or resource widening",!/\b(sorry|admit|native_decide|by_contra)\b|^axiom |maxHeartbeats|maxRecDepth/m.test(s));
 }
 let x=v.source.complete_before;for(const o of v.source.operations){if(x.slice(o.offset_utf16,o.offset_utf16+o.before.length)!==o.before)throw Error(o.purpose);x=x.slice(0,o.offset_utf16)+o.after+x.slice(o.offset_utf16+o.before.length);}
 add("eight source operations",v.source.operations.length===8&&x===as);
 for(const o of [...v.source.operations].reverse()){if(x.slice(o.offset_utf16,o.offset_utf16+o.after.length)!==o.after)throw Error("inverse");x=x.slice(0,o.offset_utf16)+o.before+x.slice(o.offset_utf16+o.after.length);}
 add("whole source inverse",x===v.source.complete_before);
 let d=v.predicate.complete_before;for(const o of v.predicate.operations){if(o.offset===undefined)d=d.replace(o.before,o.after);else d=d.slice(0,o.offset)+o.after+d.slice(o.offset+o.before.length);}
 add("three predicate operations",v.predicate.operations.length===3&&d===c.selectedDef);
 for(const o of [...v.predicate.operations].reverse()){if(o.offset===undefined)d=d.replace(o.after,o.before);else d=d.slice(0,o.offset)+o.before+d.slice(o.offset+o.after.length);}
 add("whole predicate inverse",d===v.predicate.complete_before);
 let a=v.audit.complete_before;for(const o of v.audit.operations)a=a.split(o.before).join(o.after);
 add("three audit replacements",v.audit.operations.length===3&&a===aa);
 for(const o of [...v.audit.operations].reverse())a=a.split(o.after).join(o.before);
 add("whole audit inverse",a===v.audit.complete_before);
 const ctx=p.complete_source_context,names=new Set(ctx.map(x=>x.module));
 add("85 unique context nodes",ctx.length===85&&names.size===85);
 add("all source identities",ctx.every(x=>id(x.complete_text,x.pin)));
 const edges=ctx.flatMap(x=>x.direct_imports.filter(y=>y!=="Std").map(y=>[x.module,y]));
 add("140 closed edges",edges.length===140&&edges.every(x=>names.has(x[1])));
 add("literal graph exact",JSON.stringify(edges)===JSON.stringify(p.literal_import_graph));
 add("83 literal parent records",p.parent_context_fingerprints.length===83&&p.parent_context_fingerprints.every(x=>h.sha256(JSON.stringify(ctx.find(y=>y.module===x.module)))===x.sha256));
 add("four literal generic basis records",p.generic.parent_context_fingerprints.length===4&&p.generic.parent_context_fingerprints.every(x=>h.sha256(JSON.stringify(ctx.find(y=>y.module===x.module)))===x.sha256));
 add("four exact new readbacks",p.artifact_readbacks.length===4&&p.artifact_readbacks.every(x=>x.created&&x.readback_verified));
 add("no new original rows",p.scope.new_original_rows===0);
 add("review and native pending",p.independent_review==="PENDING"&&p.native==="NOT_RUN");
 return {checks,count:checks.length,all_pass:checks.every(x=>x.pass)};
}