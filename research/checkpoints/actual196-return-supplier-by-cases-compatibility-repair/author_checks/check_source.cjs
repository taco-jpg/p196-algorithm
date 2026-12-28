"use strict";
function check(input, H) {
  const results = [];
  function ck(id, pass, detail) {
    results.push({id, pass:!!pass, ...(detail === undefined ? {} : {detail})});
  }
  const eq = (a,b) => JSON.stringify(a) === JSON.stringify(b);
  const pinEq = (a,b) => a.bytes===b.bytes && a.sha256===b.sha256 && a.git_blob===b.git_blob;
  const refs = Object.fromEntries(input.references.map(r=>[r.role,r]));
  const get = role => { if(!refs[role]) throw Error("Missing complete reference: "+role); return refs[role]; };
  const txt = role => get(role).text;
  const json = role => JSON.parse(txt(role));
  const cfg=input.config;
  ck("input-schema",input.schema==="p196-three-supplier-fresh-author-inputs-v1");
  ck("unique-reference-roles",Object.keys(refs).length===input.references.length);
  for(const r of input.references) {
    ck("ref-pin:"+r.role,pinEq(H(r.text),r));
    ck("ref-locator:"+r.role,/^[a-f0-9]{40}$/.test(r.commit)&&r.path.startsWith("research/checkpoints/"));
  }
  const delta=json("core:REPAIR_DELTA.json");
  const inventory=json("core:PUBLIC_API_INVENTORY.json");
  const authority=json("core:ORIGINAL_AUTHORITY.json");
  const binding=json("binding:binding/ACTUAL_SOURCE_BINDING.json");
  ck("module-scope",input.module_specs.length===3&&inventory.module_count===3);
  ck("ten-site-scope",delta.frame_count===10&&delta.frames.length===10);
  ck("eleven-api-scope",inventory.full_endpoint_count===11&&binding.public_endpoint_count===11);
  ck("source-only-status",delta.status==="SOURCE_ONLY_UNCOMPILED"&&authority.status==="SOURCE_ONLY_UNCOMPILED");
  ck("no-author-native-claim",delta.native_acceptance===false&&authority.native_acceptance===false);
  ck("current-review-pending",delta.independent_review==="PENDING"&&authority.independent_source_approval==="PENDING");
  ck("actual-core-identity",binding.source_commit===cfg.source_core&&binding.source_tree===cfg.source_tree&&binding.source_subtree===cfg.source_subtree);
  ck("actual-parent",binding.sole_parent===cfg.parent&&binding.actual_commit.parents.length===1&&binding.actual_commit.parents[0].sha===cfg.parent);
  ck("actual-commit-tree",binding.actual_commit.sha===cfg.source_core&&binding.actual_commit.tree.sha===cfg.source_tree);
  ck("actual-subtree-complete",binding.actual_subtree.sha===cfg.source_subtree&&!binding.actual_subtree.truncated);
  const coreRefs=input.references.filter(r=>r.role.startsWith("core:"));
  ck("eleven-core-texts",coreRefs.length===11&&binding.complete_source_files.length===11);
  for(const r of coreRefs) {
    const relative=r.path.slice(cfg.prefix.length+1);
    const leaf=binding.actual_subtree.tree.find(e=>e.path===relative);
    ck("actual-leaf:"+relative,!!leaf&&leaf.mode==="100644"&&leaf.type==="blob"&&leaf.sha===r.git_blob&&leaf.size===r.bytes);
  }
  const manifest=json("core:CORE_MANIFEST.json");
  ck("core-manifest-count",manifest.files.length===10);
  for(const p of manifest.files) ck("manifest:"+p.path,pinEq(p,get("core:"+p.path)));
  ck("author-action-counters-zero",Object.values(binding.actions).every(x=>x===0));
  ck("historical-closure-authority",delta.closure_map.commit===cfg.closure_final);
  const closure=json("historical_closure:CLOSURE.json");
  ck("historical-seven-module-map",closure.source_addition_count===7&&closure.total_source_endpoint_count===21);
  ck("no-cohort-from-map",closure.no_native_cohort_authorized_by_this_map===true);
  let totalDecl=0,literalBodies=0,totalEndpoints=0,totalChanged=0;
  for(const m of input.module_specs) {
    const beforeRef=get(m.original_source_role),auditRef=get(m.original_audit_role);
    const before=beforeRef.text,after=txt(m.current_source_role),audit=auditRef.text;
    const copy=txt(m.audit_copy_role),oldApi=json(m.original_api_role),api=json(m.current_api_role);
    const own=delta.frames.filter(f=>f.module===m.module);
    const label=m.short+":";
    ck(label+"exact-frame-count",own.length===m.frame_count);
    ck(label+"original-source-pin",pinEq(H(before),beforeRef));
    ck(label+"literal-original-audit",copy===audit&&pinEq(H(copy),auditRef));
    ck(label+"source-origin",api.source_origin===cfg.source_core&&api.source_origin_commit===cfg.source_core&&api.source_origin_path===m.source_path);
    ck(label+"source-entry",api.source.path===m.source_path&&pinEq(api.source,get(m.current_source_role)));
    ck(label+"audit-origin",api.audit_origin===auditRef.commit&&api.audit_origin_commit===auditRef.commit&&api.audit_origin_path===auditRef.path);
    ck(label+"audit-entry",api.audit.path===auditRef.path&&pinEq(api.audit,auditRef));
    ck(label+"audit-copy-entry",api.audit_copy.commit===cfg.source_core&&api.audit_copy.path===m.audit_copy_path&&pinEq(api.audit_copy,auditRef));
    ck(label+"pending-status",api.native_acceptance===false&&api.independent_source_review==="PENDING"&&api.source_status==="SOURCE_ONLY_UNCOMPILED");
    ck(label+"historical-review-kept",api.historical_genuine.commit===get(m.historical_genuine_role).commit&&api.historical_genuine.git_blob===get(m.historical_genuine_role).git_blob);
    let forward=before,shift=0;
    for(const f of own) {
      const prefix=before.slice(0,f.start_utf16_before);
      const line=prefix.split("\n").length;
      const prev=prefix.slice(0,-1).split("\n").at(-1);
      const indent=f.before.match(/^ */)[0];
      const expected=indent+"by_cases "+f.hypothesis+" : "+f.goal+"\n"+indent+"· exact "+f.hypothesis+"\n"+indent+"apply False.elim\n";
      ck(label+f.proof+":opening",f.before===indent+"by_contra "+f.hypothesis+"\n"&&before.slice(f.start_utf16_before,f.start_utf16_before+f.before.length)===f.before);
      ck(label+f.proof+":same-goal",prev.includes(f.goal+" := by")&&f.after===expected);
      ck(label+f.proof+":line",line===f.original_line);
      ck(label+f.proof+":frame-pins",pinEq(H(f.before),f.before_pin)&&pinEq(H(f.after),f.after_pin));
      const names=[...prefix.matchAll(/^(?:private )?(?:theorem|lemma)\s+([A-Za-z0-9_]+)/gm)];
      ck(label+f.proof+":declaration",names.at(-1)[1]===f.proof);
      const at=f.start_utf16_before+shift;
      ck(label+f.proof+":position",at===f.start_utf16_after&&forward.slice(at,at+f.before.length)===f.before);
      forward=forward.slice(0,at)+f.after+forward.slice(at+f.before.length);
      shift+=f.after.length-f.before.length;
    }
    ck(label+"whole-forward",forward===after);
    let reverse=after;
    for(const f of own.slice().reverse()) {
      const at=f.start_utf16_after;
      ck(label+f.proof+":inverse-window",reverse.slice(at,at+f.after.length)===f.after);
      reverse=reverse.slice(0,at)+f.before+reverse.slice(at+f.after.length);
    }
    ck(label+"whole-inverse",reverse===before);
    ck(label+"old-sites-count",(before.match(/\bby_contra\b/g)||[]).length===m.frame_count);
    ck(label+"current-no-by-contra",!/\bby_contra\b/.test(after));
    ck(label+"new-by-cases-count",(after.match(/\bby_cases\b/g)||[]).length-(before.match(/\bby_cases\b/g)||[]).length===m.frame_count);
    ck(label+"new-false-elim-count",(after.match(/\bFalse\.elim\b/g)||[]).length-(before.match(/\bFalse\.elim\b/g)||[]).length===m.frame_count);
    ck(label+"imports-literal",eq(before.match(/^import .+$/gm)||[],after.match(/^import .+$/gm)||[]));
    ck(label+"options-literal",eq(before.match(/^set_option .+$/gm)||[],after.match(/^set_option .+$/gm)||[]));
    ck(label+"prints-literal",eq(before.match(/^#print axioms .+$/gm)||[],after.match(/^#print axioms .+$/gm)||[]));
    ck(label+"namespace-literal",eq(before.match(/^(?:namespace|end) .+$/gm)||[],after.match(/^(?:namespace|end) .+$/gm)||[]));
    ck(label+"no-new-imports-or-evaluation",!/^import Mathlib|^#eval|^#reduce|^\s*(?:axiom|unsafe|opaque)\s|\b(?:sorry|admit|native_decide|run_tac)\b/m.test(after));
    ck(label+"source-uncompiled-marker",after.includes("SOURCE_ONLY_UNCOMPILED"));
    function declarations(s) {
      const starts=[...s.matchAll(/^(?:private )?(?:theorem|lemma|def|abbrev)\s+([A-Za-z0-9_]+)/gm)];
      return starts.map((r,i)=>{
        const end=i+1<starts.length?starts[i+1].index:s.length;
        const block=s.slice(r.index,end),cut=block.indexOf(":=");
        if(cut<0)throw Error("Missing declaration boundary "+r[1]);
        return {name:r[1],header:block.slice(0,cut),block};
      });
    }
    const bd=declarations(before),ad=declarations(after),changed=new Set(own.map(f=>f.proof));
    ck(label+"declaration-order",eq(bd.map(d=>d.name),ad.map(d=>d.name)));
    for(let i=0;i<bd.length;i++){
      totalDecl++;
      ck(label+bd[i].name+":header-literal",bd[i].header===ad[i].header);
      if(!changed.has(bd[i].name)) {literalBodies++;ck(label+bd[i].name+":body-literal",bd[i].block===ad[i].block);}
      else totalChanged++;
    }
    const names=Object.keys(oldApi.raw_public_types);
    totalEndpoints+=names.length;
    ck(label+"numeric-endpoint-count",api.full_endpoint_count===m.endpoint_count&&api.explicit_imported_types===m.endpoint_count&&names.length===m.endpoint_count);
    for(const map of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"])ck(label+map+"-literal",eq(api[map],oldApi[map]));
    for(const ep of names){
      const short=ep.slice(ep.lastIndexOf(".")+1),needle="theorem "+short;
      const start=after.indexOf(needle)+needle.length,end=after.indexOf(":=",start);
      const raw=api.raw_public_types[ep],expanded=api.raw_expanded_types[ep];
      ck(label+short+":raw-source",start>=needle.length&&after.slice(start,end)===raw);
      ck(label+short+":trimmed-types",raw.trim()===api.full_public_types[ep]&&expanded.trim()===api.full_expanded_types[ep]);
      const ex="example"+expanded+":=",ei=audit.indexOf(ex);
      ck(label+short+":raw-audit",ei>=0);
      const ci=audit.indexOf(ep,ei+ex.length);
      const callers=audit.slice(ci+ep.length).split("\n\n")[0].trim().split(/\s+/);
      ck(label+short+":exact-callers",ci>=0&&eq(callers,api.argument_order[ep])&&callers.length===api.explicit_argument_counts[ep]);
      ck(label+short+":raw-type-pins",pinEq(H(raw),api.public_type_pins[ep])&&pinEq(H(expanded),api.expanded_type_pins[ep]));
      ck(label+short+":both-axiom-commands",after.includes("#print axioms "+ep)&&audit.includes("#print axioms "+ep));
    }
    ck(label+"source-print-count",(after.match(/^#print axioms /gm)||[]).length===m.endpoint_count);
    ck(label+"audit-print-count",(audit.match(/^#print axioms /gm)||[]).length===m.endpoint_count);
  }
  ck("total-declarations",totalDecl===73);
  ck("total-literal-other-bodies",literalBodies===63);
  ck("total-changed-proof-declarations",totalChanged===10);
  ck("total-public-types",totalEndpoints===11);
  const first=json(input.module_specs[0].current_api_role),chain=json(input.module_specs[1].current_api_role);
  ck("same-core-internal-dependency",chain.current_internal_supplier.module===first.module&&chain.current_internal_supplier.source_origin===cfg.source_core&&chain.current_internal_supplier.path===first.source.path&&pinEq(chain.current_internal_supplier,first.source));
  ck("style-reference-retained",txt("compatibility_style_reference").includes("by_cases hnot : carry p L = 0\n    · exact hnot\n    apply False.elim"));
  const failed=results.filter(r=>!r.pass);
  return {schema:"p196-three-supplier-fresh-author-results-v1",status:failed.length?"FAIL":"SOURCE_AUTHOR_PASS_NATIVE_PENDING",checks:results.length,failed:failed.length,source_core:cfg.source_core,module_count:3,frame_count:10,full_endpoint_count:11,declaration_count:totalDecl,literal_other_body_count:literalBodies,results,failures:failed,qualification:"Fresh source-only author checks; no Lean or historical-suite execution and no independent approval."};
}
module.exports={check};
