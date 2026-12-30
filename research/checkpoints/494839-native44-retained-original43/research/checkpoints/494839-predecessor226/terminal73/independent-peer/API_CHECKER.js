function checkTerminal73ThreeCellAPI(ctx,H){
 const checks=[],add=(id,pass,detail)=>checks.push({id,pass:!!pass,...(detail===undefined?{}:{detail})}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pe=(a,b)=>a&&b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
 const api=ctx.api.value,refs=ctx.refs,subjects=api.subjects,paths=new Map([...subjects,...api.source_map].map(x=>[x.module,x.path]));
 add("43own21called",api.own.length===43&&api.called.length===21);
 for(const s of [...subjects,...api.source_map]){const t=refs[s.module];add(s.module+":whole_source",!!t&&pe(H.pin(t.text),s));add(s.module+":declared_binding",!!t&&pe(t.pin,s));}
 for(const r of [...api.own,...api.called]){
  const key=r.qualified_name,t=refs[r.module];add(key+":source",!!t&&pe(t.pin,r.source));add(key+":full_pin",pe(H.pin(r.full),r.full_pin));add(key+":type_pin",pe(H.pin(r.type),r.type_pin));add(key+":body_pin",pe(H.pin(r.body),r.body_pin));add(key+":decomposition",r.type+r.separator+r.body===r.full);
  const i=t?.text.indexOf(r.full),b0=r.span.start_byte,b1=r.span.end_byte;add(key+":span",i>=0&&H.utf8(t.text.slice(0,i)).length===b0&&b1-b0===r.full_pin.bytes);
  const pathEntry=ctx.index.files.find(x=>x.path===r.source_file);add(key+":source_path",!!pathEntry&&pe(pathEntry,r.source),{actual:r.source_file,primary:paths.get(r.module),exact_indexed_alias:r.source_file!==paths.get(r.module)});
  add(key+":name_present",new RegExp("^(?:private )?(?:def|theorem|abbrev|structure) "+r.name+"(?:\\s|\\()").test(r.full));
 }
 for(const s of subjects){const t=refs[s.module],names=[...t.text.matchAll(/^(?:private )?(?:def|theorem|abbrev|structure) ([A-Za-z0-9_]+)/gm)].map(x=>x[1]);add(s.module+":whole_own_coverage",eq(names,api.own.filter(x=>x.module===s.module).map(x=>x.name)));add(s.module+":imports",eq([...t.text.matchAll(/^import (.+)$/gm)].map(x=>x[1]),s.imports));}
 const fin=refs[subjects[0].module].text,act=refs[subjects[1].module].text;add("12_exact_prints",(fin+act).match(/^#print axioms /gm).length===12);
 add("no_unsafe_axiom_escape",!/(?:^|\s)(sorry|admit|axiom|unsafe|native_decide)(?:\s|$)/m.test(fin+act));
 const allowed=["source73","surviving73","dead73","dead74","dead75","dead76","dead77","nextPrefix","stepClaim"];
 for(const n of allowed)add("required_definition:"+n,api.own.some(x=>x.name===n&&x.kind==="def"));
 for(const n of ["caps_source73","caps_dead73_excluded","caps_surviving73_cover","caps_third73_restriction"]){const r=api.own.find(x=>x.name===n);add(n+":same_caps_base_width3",r.type.includes("(hc : capsB width rows = true)")&&r.type.includes("(hb : b = 0 ∨ b = 80 ∨ b = 160) (hw : 3 ≤ width)"));add(n+":no_code_seed_premise",!/(CaseFacts|Fin 8|retained53|ProviderCertificate|code)/.test(r.type));}
 add("current_finite",subjects[0].git_blob==="1265db024a22af3023c4859caf840691060b726e");add("unchanged_actual",subjects[1].git_blob==="792bd392a135c979212bfd5581c689fae54965fa");
 return{schema:"p196-terminal73-threecell-independent-full-api-v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_ONLY_NATIVE_PENDING":"FAIL",api:ctx.api.pin,checks,summary:{total:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length},physical_evaluations:0,native_invocations:0};
}
