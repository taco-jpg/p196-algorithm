function runNative63StaticChecks(ctx,H){
 const checks=[];function canonical(x){if(Array.isArray(x))return x.map(canonical);if(x&&typeof x==="object")return Object.fromEntries(Object.keys(x).sort().map(k=>[k,canonical(x[k])]));return x;}
 const eq=(a,b)=>JSON.stringify(canonical(a))===JSON.stringify(canonical(b));
 const ck=(name,ok)=>checks.push({name,ok});
 const read=Function(ctx.read_assignment+";return readAssignment;")();
 const fx=Function(ctx.function_extractor+";return functionText;")();
 const old=ctx.parent,newSource=ctx.current;
 ck("current full pin",eq(H.textPin(newSource),ctx.current_pin));
 ck("parent full pin",eq(H.textPin(old),ctx.parent_pin));
 for(const m of old.matchAll(/^def ([A-Za-z0-9_]+)\(/gm))ck("historical function "+m[1],fx(old,m[1])===fx(newSource,m[1]));
 for(const m of old.matchAll(/^([A-Z][A-Z0-9_]+)\s*=.+$/gm))ck("historical global "+m[1],newSource.includes(m[0]+"\n"));
 let back=newSource;for(const e of ctx.binding_edits.slice().reverse()){ck("binding inverse site "+e.offset,back.slice(e.offset,e.offset+e.after.length)===e.after);back=back.slice(0,e.offset)+e.before+back.slice(e.offset+e.after.length);}
 ck("binding whole inverse",back===ctx.structural);
 for(const e of ctx.structural_edits.slice().reverse()){ck("structural inverse site "+e.offset,back.slice(e.offset,e.offset+e.after.length)===e.after);back=back.slice(0,e.offset)+e.before+back.slice(e.offset+e.after.length);}
 ck("whole exact parent inverse",back===old);
 ck("same71 sources",eq(ctx.manifest.subjects,ctx.previous_manifest.subjects)&&ctx.manifest.subjects.length===71);
 ck("same1073 providers",eq(ctx.manifest.providers,ctx.previous_manifest.providers)&&ctx.manifest.providers.length===1073);
 for(let i=0;i<71;i++){const a=ctx.manifest.subjects[i],b=ctx.previous_manifest.subjects[i];ck("whole source metadata "+i,eq(a,b));ck("explicit original62 uninvoked "+i,eq(ctx.preentry.source_dispositions[i],{index:i,module:a.module,source:a.source,status:"EXPLICIT_UNINVOKED_PREENTRY",original_invocations:0}));}
 ck("audit542",ctx.manifest.subjects.reduce((n,x)=>n+x.audits.length,0)===542);
 ck("sourcebytes1131729",ctx.manifest.subjects.reduce((n,x)=>n+x.source.bytes,0)===1131729);
 ck("limits unchanged",eq(ctx.manifest.limits,{timeout_seconds:1200,address_space_bytes:6442450944,jobs:1}));
 for(const k of ["subjects","runtime","partial_artifact","providers","provider_count","provider_raw_bytes","stdlib_provider","limits","native_owner","execution_order","source_revision_qualification","activation_owner","retained_foundation","legacy_checkout_archive"])ck("manifest inherited "+k,eq(ctx.manifest[k],ctx.previous_manifest[k]));
 ck("exact62 history append",eq(ctx.history.workflow_runs.slice(0,-1),ctx.prior_history.workflow_runs)&&eq(ctx.history.workflow_runs.at(-1),ctx.original62_run));
 ck("history all62 terminal",ctx.history.total_count===62&&ctx.history.workflow_runs.length===62&&ctx.history.workflow_runs.every(x=>x.workflow_id===472486473&&x.status==="completed"&&x.run_attempt===1));
 ck("all631 old records preserved",eq(ctx.ancestry.records.slice(-631),ctx.prior_ancestry.records));
 ck("all638 captured records preserved",eq(ctx.ancestry.records,ctx.root_capture.records));
 ck("exact unchanged suffix",eq(ctx.ancestry.original47_ancestry,ctx.prior_ancestry.original47_ancestry)&&ctx.ancestry.suffix_record_count===119);
 ck("measured limits explicit",ctx.ancestry.records.length===638&&ctx.ancestry.full_record_count===757);
 ck("failed62 role preserved",ctx.prior_ancestry.native61_evidence_commit==="0cb91b07205c8733d4381b64dae7c2926854925c");
 ck("future raw role",ctx.ancestry.native61_evidence_commit==="307c5cbef01d4efb87a55c9acfbe9dadad518b53");
 ck("future adoption role",ctx.ancestry.native61_canonical_adoption_commit==="0cb91b07205c8733d4381b64dae7c2926854925c");
 for(const c of ctx.direct_bindings)ck("current "+c.scope+"."+c.field+"="+c.global,c.ok);
 const data={m:ctx.previous_manifest,selection:ctx.previous_selection,plan:ctx.previous_plan,inventory:ctx.previous_inventory,admission:ctx.previous_admission,revision:ctx.previous_revision,source_approval:ctx.source_approval,facts:read(old,"NATIVE62_FROZEN_COHORT_FACTS")};
 const admission=fx(old,"continuation62_guard");
 for(const [label,obj]of Object.entries(data)){
  const re=new RegExp("\\b"+label+'\\["([^"]+)"\\]==(NATIVE\\d+_[A-Z0-9_]+)((?:\\["[^"]+"\\])*)',"g");
  for(const m of admission.matchAll(re)){let expected=read(old,m[2]);for(const sub of m[3].matchAll(/\["([^"]+)"\]/g))expected=expected[sub[1]];ck("archived62 admission "+label+"."+m[1]+"="+m[2]+m[3],eq(obj[m[1]],expected));}
 }
 ck("old continuation routed to archived62",newSource.includes("counts62=continuation62_guard(archived62,archived61,record61,rows61,registry1073,consumed756)"));
 ck("zero62 routed before new63",newSource.indexOf("dispositions62=original62_preentry_evidence_guard")<newSource.indexOf("counts63=continuation63_guard"));
 ck("new main only freezes current63",newSource.endsWith(ctx.parent_tail.replace("sys.exit(main62())","sys.exit(main63())")));
 return {checks,counts:{checks:checks.length,findings:checks.filter(x=>!x.ok).length},findings:checks.filter(x=>!x.ok),reviewed_source_execution:false};
}
