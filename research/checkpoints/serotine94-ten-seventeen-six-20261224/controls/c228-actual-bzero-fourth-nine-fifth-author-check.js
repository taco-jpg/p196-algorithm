function check(packet, helper) {
 const checks=[],add=(name,ok)=>checks.push({name,pass:Boolean(ok)});
 const id=(s,p)=>helper.git(s)===p.blob&&helper.bytes(s)===p.bytes&&helper.sha256(s)===p.sha256;
 const s=packet.complete_source,a=packet.complete_audit,c=packet.components,v=packet.complete_construction_conservation;
 const norm=x=>x.replace(/\s+/g," ").trim();
 add("source identity",id(s,packet.source));add("audit identity",id(a,packet.audit));
 add("exact one full6 declaration",[...s.matchAll(/^theorem /gm)].length===1);
 const sh=s.slice(s.indexOf("theorem "+c.thm)+("theorem "+c.thm).length,s.indexOf(" := by",s.indexOf("theorem "+c.thm)));
 const ah=a.slice(a.indexOf("example")+"example".length,a.indexOf(" :=",a.indexOf("example")));
 add("source/audit complete types match",norm(sh)===norm(ah));
 add("six original ordered inputs",a.includes("    k d L hcan prefixData fourth"));
 add("qualified axiom query",a.includes("#print axioms Direct196Nongrowth."+c.module+"."+c.thm));
 add("whole parent full6 once",c.proof.split("have parent := actual196_nine_nine_eleven_bzero_oldest_growth_forced").length===2);
 add("one exact generic full13 call",c.proof.split("have result := physical_sixteen_ten_zero_fourth_nine_fifth").length===2&&c.proof.includes("LC LE LF LG LH LI chain"));
 add("same derived growing guard",c.proof.includes("have growth := cGrows highTwoZero")&&c.proof.includes(":= growingIncoming highTwoZero growth"));
 add("no new canonical or physical constructors",!/\b(canonical_exists|previous_columns|physical_step_of_orbit)\b/.test(c.proof));
 add("no generic carry reproof",!/\b(omega|decide|carry_bounded|folded_carry_transition|next_column_no_overflow)\b/.test(c.proof));
 add("whole parent first",c.entries[0]==="parent"&&c.selectedDef.includes("  ActualBZeroOldestGrowthForcedHistory k d L ∧"));
 add("73 old entries retained",c.oldEntries.length===73&&JSON.stringify(c.entries.slice(0,73))===JSON.stringify(c.oldEntries));
 add("75 final entries",c.entries.length===75&&c.entries.slice(-2).join(",")==="growingFifth,fourthNineFifth");
 add("22 guarded entries retained",c.oldInner.length===22&&JSON.stringify(c.inner.slice(0,22))===JSON.stringify(c.oldInner));
 add("23 guarded entries",c.inner.length===23);
 add("conditional fifth projection",c.proof.includes("exact (ninthFifth fourthNine).2.2.1"));
 add("caller fourth disjunction unchanged",sh.includes("columnSum d L 3 = 9 ∨ columnSum d L 3 = 8 ∨\n      columnSum d L 3 = 17"));
 add("options literal",JSON.stringify(s.match(/^set_option .*$/gm))===JSON.stringify(["set_option autoImplicit false","set_option Elab.async false"]));
 add("no trust/resource widening",!/\b(sorry|admit|native_decide|by_contra)\b|^axiom |maxHeartbeats|maxRecDepth/m.test(s));
 let f=v.source.complete_before;for(const o of v.source.operations){if(f.slice(o.offset_utf16,o.offset_utf16+o.before.length)!==o.before)throw Error(o.purpose);f=f.slice(0,o.offset_utf16)+o.after+f.slice(o.offset_utf16+o.before.length);}
 add("nine source operations exact forward",v.source.operations.length===9&&f===s);
 let r=s;for(const o of [...v.source.operations].reverse()){if(r.slice(o.offset_utf16,o.offset_utf16+o.after.length)!==o.after)throw Error("inverse "+o.purpose);r=r.slice(0,o.offset_utf16)+o.before+r.slice(o.offset_utf16+o.after.length);}
 add("whole source inverse",r===v.source.complete_before);
 let d=v.predicate.complete_before;for(const o of v.predicate.operations){if(o.offset!==undefined){if(d.slice(o.offset,o.offset+o.before.length)!==o.before)throw Error("pred span");d=d.slice(0,o.offset)+o.after+d.slice(o.offset+o.before.length);}else {if(d.split(o.before).length!==2)throw Error("pred replacement");d=d.replace(o.before,o.after);}}
 add("three predicate operations exact",v.predicate.operations.length===3&&d===c.selectedDef);
 for(const o of [...v.predicate.operations].reverse()){if(o.offset!==undefined)d=d.slice(0,o.offset)+o.before+d.slice(o.offset+o.after.length);else d=d.replace(o.after,o.before);}
 add("whole predicate inverse",d===c.oldDef);
 let aa=v.audit.complete_before;for(const o of v.audit.operations)aa=aa.split(o.before).join(o.after);
 add("three audit operations exact",v.audit.operations.length===3&&aa===a);
 for(const o of [...v.audit.operations].reverse())aa=aa.split(o.after).join(o.before);
 add("whole audit inverse",aa===v.audit.complete_before);
 const ctx=packet.complete_source_context,names=new Set(ctx.map(x=>x.module));
 add("81 unique records",ctx.length===81&&names.size===81);
 add("all source identities",ctx.every(x=>id(x.complete_text,x.pin)));
 add("79 literal parent records",packet.complete_parent_context.every(x=>JSON.stringify(ctx.find(y=>y.module===x.module))===JSON.stringify(x))&&packet.complete_parent_context.length===79);
 const edges=ctx.flatMap(x=>x.direct_imports.filter(y=>y!=="Std").map(y=>[x.module,y]));
 add("134 closed edges",edges.length===134&&edges.every(x=>names.has(x[1])));
 add("literal graph exact",JSON.stringify(edges)===JSON.stringify(packet.literal_import_graph));
 add("generic shared four records literal",packet.generic_shared_records.every(x=>JSON.stringify(ctx.find(y=>y.module===x.module))===JSON.stringify(x)));
 add("old root peer qualification",packet.parent_peer42.status==="REPORTED_BY_ROOT_COMPLETE_READBACK_NOT_REACQUIRED_DURING_API_LIMIT");
 add("no native/remote credit",packet.native==="NOT_RUN"&&packet.remote.status==="NOT_CREATED_API_LIMIT");
 return {checks,count:checks.length,all_pass:checks.every(x=>x.pass)};
}