(function(H,api,sources){
const checks=[];const check=(label,ok)=>checks.push({label,ok:!!ok});
const samePin=(a,b)=>a&&b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
const bytesEqual=(a,b)=>a.length===b.length&&a.every((x,i)=>x===b[i]);
const whole=new Map(api.whole_sources.map(s=>[s.module,s]));
check("two exact subject modules",api.subjects.length===2);
check("fourteen complete owned declarations",api.own.length===14);
check("one hundred seventy-six called declarations",api.called.length===176);
check("thirty-two whole pinned suppliers",api.whole_sources.length===32);
check("eleven axiom audit directives",api.prints.length===11);
for(const s of api.whole_sources){
 const v=sources[s.pin.git_blob];check("whole identity "+s.module,!!v&&samePin(H.pin(v.text),s.pin));
}
for(const [kind,records] of [["own",api.own],["called",api.called]]){
 for(const r of records){
  const label=kind+" "+r.qualified_name+"@"+r.module;const s=sources[r.source.git_blob];
  check(label+" complete source",!!s&&samePin(H.pin(s.text),r.source));
  check(label+" full declaration pin",samePin(H.pin(r.full),r.full_pin));
  check(label+" complete type pin",samePin(H.pin(r.type),r.type_pin));
  check(label+" complete body pin",samePin(H.pin(r.body),r.body_pin));
  check(label+" type separator body join",r.type+r.separator+r.body===r.full);
  const all=s?H.utf8(s.text):[];const fragment=all.slice(r.span.start_byte ?? r.span.byte_start,r.span.end_byte ?? r.span.byte_end);
  check(label+" exact UTF8 byte span",bytesEqual(fragment,H.utf8(r.full)));
 }
}
for(const subject of api.subjects){
 const s=sources[subject.pin.git_blob].text;const names=[...s.matchAll(/^#print axioms ([A-Za-z0-9_.]+)/gm)].map(m=>m[1]);
 const expected=api.prints.filter(p=>p.module===subject.module).map(p=>p.name);
 check("audit directives "+subject.module,JSON.stringify(names)===JSON.stringify(expected));
 check("no placeholders or declared axioms "+subject.module,!/\b(?:sorry|admit|axiom)\b/.test(s));
 const imports=[...s.matchAll(/^import ([A-Za-z0-9_.]+)/gm)].map(m=>m[1]);
 for(const m of imports)check("direct import pinned "+subject.module+" -> "+m,whole.has(m));
}
const core=sources["28660ac9a017b09c3bb7d1eb8ff8be32c3cbf719"].text;
const closure=sources["a94545088a921caed9f4cf90974c5ff898fa677d"].text;
check("same incoming canonical state5 to cut4",core.includes("Terminal73WholeIncoming.actualState")&&core.includes("(s 5).hiC = 0"));
check("same outgoing canonical cut4 retained",core.includes("(hin : (s 4).hiA = 0)")&&core.includes("Terminal73WholeSuffix.actualState"));
check("true boundary target modulo240",closure.includes("rows.getD ((b+80)%240)")&&closure.includes("LatePrefixBoundary.caps_phase79_partial_edge"));
check("exact contradiction and retained inlet",closure.includes("caps_next_base_second width rows hc b hb")&&closure.includes("refine ⟨?_,prior.2⟩"));
return {schema:"p196-terminal73-fifteen-seventeen-root-comparison-v1",checks,passed:checks.filter(x=>x.ok).length,failed:checks.filter(x=>!x.ok).length};
})