function verifyActualComposition(I, H, extract) {
  const checks = [], ck = (name, pass, detail) => { checks.push({name, pass, ...(detail === undefined ? {} : {detail})}); if (!pass) throw Error(name); };
  const same = (a,b) => JSON.stringify(a) === JSON.stringify(b);
  const pin = r => ({git_blob:r.git_blob, bytes:r.bytes, sha256:r.sha256});
  const sources = [...I.current, ...I.history, ...I.references];
  const byPin = new Map(sources.map(r => [r.pin.git_blob,r]));
  const byModule = new Map(I.references.map(r => [r.module,r]));
  const imports = text => [...text.matchAll(/^import (\S+)$/gm)].map(m=>m[1]);
  const prints = text => [...text.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);
  for (const r of sources) {
    ck("source.pin."+r.module+"."+r.pin.git_blob, same(H.pin(r.text),pin(r.pin)));
  }
  const own = I.current.flatMap(r=>extract(r.text,r.module,r.path,ck));
  const currentMap = new Map(own.map(r=>[r.qualified_name,r]));
  const history = I.history.flatMap(r=>extract(r.text,r.module,"history/"+r.module.split(".").at(-1)+".lean.txt",ck));
  const preserved = [];
  for (const old of history) {
    const now=currentMap.get(old.qualified_name);
    ck("public.preserved.exists."+old.qualified_name,!!now);
    for(const field of ["full","type","separator","body","kind","name","namespace"])
      ck("public.preserved."+field+"."+old.qualified_name,old[field]===now[field]);
    preserved.push({qualified_name:old.qualified_name,before:old,after:now});
  }
  function validateRecord(r, label) {
    const src=byPin.get(r.source.git_blob);
    ck(label+".source.exists",!!src);
    ck(label+".source.pin",same(H.pin(src.text),pin(r.source)));
    ck(label+".reconstruction",r.type+r.separator+r.body===r.full);
    for(const field of ["full","type","body"])ck(label+"."+field+".pin",same(H.pin(r[field]),pin(r[field+"_pin"])));
    const a=H.utf8(src.text).slice(r.start_byte,r.end_byte), b=H.utf8(r.full);
    ck(label+".byte.interval",a.length===b.length&&a.every((v,i)=>v===b[i]));
    ck(label+".qualified.name",r.qualified_name===r.namespace+"."+r.name);
  }
  function canonical(r) {
    const x=byPin.get(r.source.git_blob);return {...r,source:pin(r.source),source_file:x.path};
  }
  function pick(module,name) {
    const s=byModule.get(module);ck("called.source."+module,!!s);
    const all=extract(s.text,module,s.path,ck), r=all.find(r=>r.name===name);
    ck("called.declaration."+module+"."+name,!!r);return r;
  }
  const calledMap=new Map();
  function add(r) {
    r=canonical(r);const old=calledMap.get(r.qualified_name);
    if(old){ck("called.duplicate.identity."+r.qualified_name,old.full===r.full&&same(old.source,r.source));return;}
    calledMap.set(r.qualified_name,r);
  }
  const oldSuffix=I.inherited_suffix_api.called;
  for (const r of oldSuffix) {
    if(["empty_one_53","caps_phase36_provider_or_remaining","remainingRows"].includes(r.name))continue;
    if(r.name==="caps_shorter_guards") {
      const n=pick("P196.W20ScalarT240.Terminal22Selected16ShorterGuardSupport",r.name);
      for(const f of ["full","type","body"])ck("moved.guard."+f,n[f]===r[f]);
      add(n);
    } else if(r.name==="oneGuard") {
      const n=pick("P196.W20ScalarT240.Terminal22Preimage171EarlierGuards",r.name);
      for(const f of ["full","type","body"])ck("moved.oneGuard."+f,n[f]===r[f]);
      add(n);
    } else add(r);
  }
  for(const r of I.inherited_initial_api.called)add(r);
  add(I.inherited_initial_api.own.find(r=>r.name==="caps_original_selected16_initial_cover"));
  for(const [module,names] of I.called_additions)for(const name of names)add(pick(module,name));
  for(const r of own)validateRecord(r,"own."+r.qualified_name);
  for(const r of history)validateRecord(r,"history."+r.qualified_name);
  const called=[...calledMap.values()];
  for(const r of called)validateRecord(r,"called."+r.qualified_name);
  ck("count.current.sources",I.current.length===5);
  ck("count.own",own.length===15);
  ck("count.preserved.public",preserved.length===10);
  const current= suffix => I.current.find(r=>r.module.endsWith("."+suffix));
  const core=current("Terminal22Selected16ResidualThrough36ProviderLookupCore");
  const compatibility=current("Terminal22Selected16ResidualThrough36ProviderLookup");
  const suffix=current("Terminal22Selected16ResidualPhase36Reuse");
  const cut=current("Terminal22Selected16ResidualOriginalCut");
  const cover=current("Terminal22Selected16InitialNoResidual");
  const oldLookup=I.history.find(r=>r.module===compatibility.module);
  const oldSuffixSource=I.history.find(r=>r.module===suffix.module);
  ck("core.no.stop.import",!core.text.includes("import P196.W20ScalarT240.Terminal22Selected16Free65Stops"));
  ck("core.no.stop.theorem",!core.text.includes("theorem terminal_not_free65_stop"));
  ck("core.no.print",prints(core.text).length===0);
  ck("compatibility.all.old.prints",same(prints(compatibility.text),prints(oldLookup.text)));
  ck("suffix.all.old.prints",same(prints(suffix.text),prints(oldSuffixSource.text)));
  ck("print.total",I.current.reduce((n,r)=>n+prints(r.text).length,0)===11);
  ck("core.exact.imports",same(imports(core.text),[
    "P196.W20ScalarT240.Terminal22Selected16ResidualThrough36Consequences",
    "P196.W20ScalarT240.Terminal22Preimage171EarlierTree36"]));
  const suffixImports=[
    core.module,"P196.W20ScalarT240.Terminal22Selected16ShorterGuardSupport",
    ...Array.from({length:17},(_,i)=>"P196.W20ScalarT240.Terminal22Preimage171EarlierStep"+(36+i))];
  ck("suffix.exact.imports",same(imports(suffix.text),suffixImports));
  const privateEmpty=own.find(r=>r.private);
  const oldEmpty=oldSuffix.find(r=>r.name==="empty_one_53");
  ck("private.empty.only.one",own.filter(r=>r.private).length===1&&privateEmpty.name==="empty_one_53");
  ck("private.empty.type",privateEmpty.type.replace(/^private /,"")===oldEmpty.type);
  ck("private.empty.body",privateEmpty.body===oldEmpty.body);
  ck("private.empty.full",privateEmpty.full.replace(/^private /,"")===oldEmpty.full);
  const newFinal=own.find(r=>r.name==="caps_original_selected16_initial_provider_cover");
  const oldFinal=I.inherited_initial_api.own.find(r=>r.name==="caps_original_selected16_initial_cover");
  const expectedType=oldFinal.type.replace("caps_original_selected16_initial_cover","caps_original_selected16_initial_provider_cover")
    .replace(/InitialCover rows b code.val\s*$/,"InitialProviderCover rows b code.val");
  ck("original.final.type.only.cover",newFinal.type.trimEnd()===expectedType.trimEnd());
  const oldCoverTail="InitialCover rows b code.val ";
  const newCoverTail="InitialProviderCover rows b code.val  ";
  const exactType=oldFinal.type.replace("caps_original_selected16_initial_cover","caps_original_selected16_initial_provider_cover").replace(oldCoverTail,newCoverTail);
  ck("original.final.type.exact.two.edits",newFinal.type===exactType);
  ck("original.final.type.exact.inverse",newFinal.type.replace("caps_original_selected16_initial_provider_cover","caps_original_selected16_initial_cover").replace(newCoverTail,oldCoverTail)===oldFinal.type);
  ck("original.binders.cut",cut.text.includes(I.original_binders));
  ck("original.binders.cover",cover.text.includes(I.original_binders));
  ck("phase27.derived",cut.text.includes("have h27 := (Terminal20TwelvePhase27Guard.caps_phase20_low_twelve_phase27_prefix"));
  ck("phase27.same.arguments",cut.text.includes("width rows hc b hb (by omega) h20 hA hB hC hD h18 hN h21).1"));
  ck("cut.same.actual.arguments",cut.text.includes("width rows hc b hb hw15 h27 h36 hhead"));
  ck("cut.no.code.premise",!own.find(r=>r.name==="caps_original_residual_heads_excluded").type.includes("code"));
  ck("cover.same.actual.witnesses",cover.text.includes("exact ⟨i,code,facts,member,code_eq,correlated,"));
  ck("cover.same.actual.call",cover.text.includes("width rows hc b hb hw12 h20 hA hB hC hD h18 hN h21 h36\n      hw15 hV hK hxy"));
  const definition=own.find(r=>r.name==="InitialProviderCover").full;
  ck("cover.same.row.depth",definition.includes("ActualThreeForestSequence.Cover rows b 22 15"));
  ck("cover.old.one.provider",definition.includes("Terminal22Preimage171Earlier.oneTree22"));
  ck("cover.same.two",definition.includes("(Terminal22Selected16InitialFresh.initialTwoForest code)"));
  ck("cover.same.third",definition.includes("(Terminal22Selected16InitialReduced.three22 code)"));
  ck("cover.only.actual.residual.rejection",cover.text.includes("exact False.elim (hnot rejected)"));
  ck("cover.two.preserved",cover.text.includes("exact Or.inr (Or.inl hTwo)"));
  ck("cover.third.preserved",cover.text.includes("exact Or.inr (Or.inr hThree)"));
  for(const r of I.current)ck("no.escape."+r.module,!/^\s*(?:axiom |opaque |unsafe |partial )|\bsorry\b|\badmit\b|native_decide/gm.test(r.text));
  const ops=I.current.map(r=>{const old=I.history.find(x=>x.module===r.module);return{
    operation:old?"replace_complete_source":"create_complete_source",module:r.module,path:r.path,
    before:old?{pin:pin(old.pin),text:old.text}:null,after:{pin:pin(r.pin),text:r.text}};});
  const restored=new Map(I.current.map(r=>[r.module,r.text]));
  for(const op of [...ops].reverse()){ck("inverse.after."+op.module,restored.get(op.module)===op.after.text);if(op.before)restored.set(op.module,op.before.text);else restored.delete(op.module);}
  ck("inverse.history.count",restored.size===I.history.length);
  for(const r of I.history)ck("inverse.before."+r.module,restored.get(r.module)===r.text);
  const rebuilt=new Map(restored);for(const op of ops){if(op.before)ck("forward.before."+op.module,rebuilt.get(op.module)===op.before.text);else ck("forward.absent."+op.module,!rebuilt.has(op.module));rebuilt.set(op.module,op.after.text);}
  for(const r of I.current)ck("forward.after."+r.module,rebuilt.get(r.module)===r.text);
  const sourceIndex={schema:"p196-through45-actual-composition-source-index-v1",status:"SOURCE_ONLY_NOT_INVOKED",records:I.current.map(r=>{
    const declarations=own.filter(d=>d.module===r.module),ns=r.text.match(/^namespace (\S+)/m)[1];return{
      module:r.module,path:r.path,pin:pin(r.pin),imports:imports(r.text),
      declarations:declarations.map(d=>({name:d.qualified_name,kind:d.kind,private:d.private,full_pin:d.full_pin,type_pin:d.type_pin,body_pin:d.body_pin})),
      source_prints:prints(r.text),printed_declarations:prints(r.text).map(n=>n.includes(".")?n:ns+"."+n),
      status:"SOURCE_ONLY_NOT_INVOKED"};}),
    counts:{sources:5,own_declarations:own.length,preserved_old_public_declarations:10,prints:11,new_actual_prints:3,native_invocations:0},
    qualification:I.qualifications};
  const api={schema:"p196-through45-actual-composition-complete-api-v1",status:"COMPLETE_SOURCE_API_NATIVE_PENDING",
    own,called,prior_public:preserved,source_map:sources.map(r=>({module:r.module,path:r.path,pin:pin(r.pin)})),
    private_name_qualification:"The single private endpoint is identified by its exact source namespace/name. No generated Lean private kernel name is asserted before invocation.",
    standard_library_uses:["List.mem_append.mp","List.mem_append.mpr","List.all_eq_true.mp","of_decide_eq_true","Or.inl","Or.inr","False.elim","Nat inequalities via omega","definitional equality via rfl"],
    counts:{own:own.length,called:called.length,prior_public:preserved.length,full_sources:sources.length},
    final_statement_delta:{before:oldFinal.type,after:newFinal.type,operations:[
      {before:"caps_original_selected16_initial_cover",after:"caps_original_selected16_initial_provider_cover"},
      {before:oldCoverTail,after:newCoverTail}],
      qualification:"The final cover is strengthened. One additional trailing definition-boundary space is retained literally; all premise and pre-cover conclusion bytes are exact."},
    qualifications:I.qualifications};
  const inverse={schema:"p196-through45-actual-composition-whole-inverse-v1",status:"EXACT_FORWARD_AND_INVERSE_SOURCE_ONLY",
    operations:ops,preserved_old_public:preserved.map(r=>({name:r.qualified_name,before_source:r.before.source,after_source:r.after.source,full_pin:r.before.full_pin,type_pin:r.before.type_pin,body_pin:r.before.body_pin})),
    scope:"Two exact prior source replacements plus three new modules; all old public types, proof bodies and eight source print commands are retained.",
    native_invocations:0};
  return {api,inverse,source_index:sourceIndex,comparison:{schema:"p196-through45-actual-composition-static-comparison-v1",status:"ALL_STATIC_CHECKS_PASS",checks,counts:{checks:checks.length,passed:checks.filter(r=>r.pass).length,own:own.length,called:called.length,preserved_public:preserved.length,full_sources:sources.length},subject_execution:false,finite_evaluation:false}};
}
