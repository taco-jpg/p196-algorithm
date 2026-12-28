function check(api,projection,inverse,H,baseCheck){
 const c=baseCheck(api,H),checks=c.checks.slice(),ck=(id,v)=>checks.push({id,pass:!!v});
 const map=projection.complete_import_map,ord=projection.dependency_order,pos=new Map(ord.map((m,i)=>[m,i]));
 ck("scope2-28-30-6",JSON.stringify(projection.counts)===JSON.stringify({new_sources:2,accepted_import_modules:28,total_modules:30,prints:6}));
 ck("order-unique",new Set(ord).size===ord.length);
 for(const m of ord){ck("import-map:"+m,Array.isArray(map[m]));for(const d of map[m]??[])if(d!=="Std")ck("dependency-before:"+m+":"+d,pos.has(d)&&pos.get(d)<pos.get(m));}
 for(const s of api.whole_sources.slice(0,2))ck("exact-direct-imports:"+s.module,JSON.stringify([...s.source_text.matchAll(/^import (\S+)/gm)].map(x=>x[1]))===JSON.stringify(map[s.module]));
 ck("old-imports25",projection.selected_old_rows.length===25);
 ck("old-imports-unique",new Set(projection.selected_old_rows.map(r=>r.module)).size===25);
 ck("late-current-source",projection.late_original.subject.source.git_blob==="38c226ac2c25589206660c9cc8fd6ff851f64afc");
 ck("late-raw-gate",projection.late_original.raw_before_install_mandatory===true&&projection.late_original.raw_verification_by_this_agent===false);
 ck("no-accepted-recompile",projection.accepted_source_recompilation===0);
 ck("no-native-query",api.qualification.native_invocations===0&&api.qualification.predicate_or_query_invocations===0&&projection.new_native_invocations===0);
 const b=inverse.before_source,a=inverse.after_source,e=inverse.edit;
 ck("inverse-before-pin",JSON.stringify(H.pin(b.source_text))===JSON.stringify(b.pin));
 ck("inverse-after-pin",JSON.stringify(H.pin(a.source_text))===JSON.stringify(a.pin));
 ck("inverse-forward",b.source_text.replace(e.before,e.after)===a.source_text);
 ck("inverse-backward",a.source_text.replace(e.after,e.before)===b.source_text);
 ck("only-direct-import-added",e.after===e.before+"import P196.W20ScalarT240.LatePrefixTransport\n");
 const transport=api.whole_sources[1].source_text,actual=api.whole_sources[2].source_text;
 ck("same-caps-transport",transport.includes("(hc : capsB width rows=true)"));
 ck("same-base-transport",transport.includes("(hb : base=0 ∨ base=80 ∨ base=160)"));
 ck("actual-width7",transport.includes("(hw : 7≤width)")&&actual.includes("(hw : 7≤width)"));
 ck("exact-entry",transport.includes("take 7=[1,2,0,4,1,3,18]")&&actual.includes("take 7=[1,2,0,4,1,3,18]"));
 ck("distinct-source76-cut7",transport.includes("let c76 := highCarryAt (rows.getD (base+76) []) (scalarCarry (base+76)) 7"));
 ck("distinct-source77-cut6",transport.includes("let c77 := highCarryAt (rows.getD (base+77) []) (scalarCarry (base+77)) 6"));
 ck("distinct-source78-cut6",transport.includes("let c78 := highCarryAt (rows.getD (base+78) []) (scalarCarry (base+78)) 6"));
 ck("required-one-from-existing",actual.includes("3=1 := late.2.2.1"));
 ck("contradict-same-cut",actual.includes("caps_phase76_12041318_cut_zero width rows hc base hb hw hentry"));
 ck("actual-wrapper-excluded",projection.excluded_subjects.some(s=>s.module===api.whole_sources[2].module));
 return {schema:"p196-phase76-fifth-one-three-static-comparison-v1",count:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),checks};
}
