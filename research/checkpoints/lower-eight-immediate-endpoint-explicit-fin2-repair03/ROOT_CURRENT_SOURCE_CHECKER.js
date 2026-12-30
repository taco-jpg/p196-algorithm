function reviewLower8Repair03(d,H){
 const checks=[],ck=(name,p)=>{checks.push({name,pass:!!p});if(!p)throw Error(name);},same=(a,b)=>H.canon(a)===H.canon(b),delta=JSON.parse(d.delta);
 ck("exact baseline",same(H.fingerprint(d.old),delta.baseline));
 ck("exact changed source",same(H.fingerprint(d.source),delta.current));
 ck("unchanged complete literal bytes",same(H.fingerprint(d.audit),delta.full_audit));
 ck("single proof replacement",delta.groups.length===1&&delta.groups[0].occurrences===1);
 const g=delta.groups[0];ck("old span unique",d.old.split(g.old_text).length===2);
 ck("new span unique",d.source.split(g.new_text).length===2);
 ck("whole forward exact",d.old.replace(g.old_text,g.new_text)===d.source);
 ck("whole inverse exact",d.source.replace(g.new_text,g.old_text)===d.old);
 const decl=s=>{const ms=[...s.matchAll(/^(?:private )?(?:def|theorem) ([A-Za-z0-9_]+)/gm)];return ms.map((m,i)=>{const seg=s.slice(m.index,ms[i+1]?.index??s.length);return{name:m[1],header:seg.slice(0,seg.indexOf(":=")),body:seg};});};
 const a=decl(d.old),b=decl(d.source);ck("44 declaration inventory exact",a.length===44&&same(a.map(x=>x.name),b.map(x=>x.name)));
 ck("all44 headers unchanged",same(a.map(x=>x.header),b.map(x=>x.header)));
 const changed=a.filter((x,i)=>x.body!==b[i].body).map(x=>x.name);ck("only closed proof body differs",same(changed,["immediate_endpoint_closed"]));
 ck("full source public API unchanged",same(a.filter(x=>x.body.startsWith("theorem ")).map(x=>x.header),b.filter(x=>x.body.startsWith("theorem ")).map(x=>x.header)));
 ck("old helper exact and bounded",d.source.includes("private theorem bit_cases (a : Nat) (_bound : a≤1) : a=0 ∨ a=1 := by omega"));
 ck("all seven Fin2 binders introduced",g.new_text.startsWith("  intro tag a b c e beta gamma\n"));
 for(const n of["tag","a","b","c","e","beta","gamma"])ck("destructure and split "+n,g.new_text.includes("rcases "+n+" with ⟨"+n+","+n+"Bound⟩")&&g.new_text.includes("rcases bit_cases "+n+" (by omega) with rfl | rfl"));
 ck("only closed leaves use decide",g.new_text.endsWith("    unfold ImmediateEndpointPattern <;>\n    decide\n"));
 ck("no forbidden shortcut",!/\b(sorry|admit|native_decide|axiom)\b/.test(d.source));
 ck("instance/resource options unchanged",same(d.old.match(/^set_option .+$/gm),d.source.match(/^set_option .+$/gm))&&!g.new_text.includes("set_option"));
 ck("all fixed markers and source queries unchanged",same(d.old.match(/^#.+$/gm),d.source.match(/^#.+$/gm)));
 ck("actual measured failure bound",d.failure.run===52862951680&&d.failure.job===163648836897&&d.failure.mathematical_admission===false);
 ck("exact compiler failure preserved",d.log.includes(".lean:798:2: error: failed to synthesize")&&d.log.includes("tag a b c e beta gamma : Fin 2"));
 return{schema:"P196_ROOT_LOWER8_REPAIR03_FOCUSED_SOURCE_CHECKS_V1",status:"PASS_SOURCE_ONLY_NATIVE_REQUIRED",checks,count:checks.length,finite128_cases_rerun:0,old_source_suites_rerun:0,native_execution:0,source:H.fingerprint(d.source),full_literal:H.fingerprint(d.audit)};
}