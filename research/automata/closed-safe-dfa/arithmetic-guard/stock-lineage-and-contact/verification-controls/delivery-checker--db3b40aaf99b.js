function reviewPre37Delivery(input,H){
 const findings=[],groups={},subjects=[];let comparisons=0;
 const check=(g,id,ok)=>{comparisons++;groups[g]=(groups[g]||0)+1;if(!ok)findings.push({group:g,id});};
 const pinEq=(a,b)=>!!a&&!!b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
 const eq=(a,b)=>H.canonical(a)===H.canonical(b);
 const raw=p=>{const r=input.texts[p.git_blob];if(typeof r!=="string")throw Error("Missing "+p.git_blob);return r;};
 const doc=p=>JSON.parse(raw(p));
 for(const [k,p]of Object.entries(input.refs))check("identity",k,pinEq(H.textPin(raw(p)),p));
 const map=doc(input.refs.map),append=doc(input.refs.append),index=doc(input.refs.index),binding=doc(input.refs.API_table),table=doc(input.refs.source_table),checks=doc(input.refs.author_checks);
 const files=[...map.files,...append.files],paths=new Set();
 for(const r of files){const p=r.pin||r;check("delivery",r.path,pinEq(H.textPin(raw(p)),p)&&!paths.has(r.path)&&r.path.startsWith("research/checkpoints/494839-original36-preventive-transport/")&&!r.path.includes(".."));paths.add(r.path);}
 check("delivery","sixty-two-paths",files.length===62&&paths.size===62);
 check("delivery","six-subjects",index.subjects.length===6&&binding.subjects.length===6);
 check("delivery","author-checks",checks.total===3169&&checks.failures===0&&pinEq(index.checks,input.refs.author_checks));
 const sourceRows=[...table.fixed37_proposed_changes,...table.future_only_changes];
 const adoption=doc(input.refs.adoption36),context=doc(input.refs.current962),pool=doc(input.refs.actual59),oldPool=doc(input.refs.actual58),oldContext=doc(input.refs.current960);
 check("boundary","sole-admission",adoption.source_and_type_admissions.length===1&&adoption.source_and_type_admissions[0].index===0);
 check("boundary","one-rejection",adoption.rejected_sources.length===1&&adoption.rejected_sources[0].index===1);
 check("boundary","seventeen-uninvoked",adoption.uninvoked.length===17&&adoption.uninvoked.every(r=>r.status==="EXPLICIT_UNINVOKED"));
 check("boundary","Root-closed",adoption.findings.length===0&&adoption.comparisons===2957&&adoption.status==="VERIFIED_ORIGINAL_PARTITION_ONE_SOURCE_AND_TYPE_ADMISSION");
 check("boundary","same-prior58",pinEq(adoption.prior_actual58,input.refs.actual58));
 check("boundary","prior58-literal",eq(pool.providers.slice(0,58),oldPool.providers));
 check("boundary","one-appended-provider",pool.providers.length===59&&eq(pool.providers[58],adoption.source_and_type_admissions[0]));
 check("boundary","pool-authority",pinEq(pool.adoption,input.refs.adoption36)&&pinEq(pool.current962,input.refs.current962)&&pinEq(pool.prior58,input.refs.actual58));
 check("boundary","pool-count-bytes",pool.counts.providers===59&&pool.counts.object_bytes===38932776&&pool.providers.reduce((n,r)=>n+r.object.bytes,0)===38932776);
 check("boundary","new-five-types-four-audits",pool.providers[58].public_types===5&&pool.providers[58].ordered_source_audits.length===4&&eq(pool.providers[58].ordered_source_audits,pool.providers[58].ordered_type_audits));
 check("boundary","new-source",pool.providers[58].source.git_blob==="bd6d8860e8b86784565a99b833cb8af6aa680ccb"&&pool.providers[58].object.git_blob==="9f56c1b34d0a9565b5b51e8a31898dbce283b428");
 check("boundary","context-authority",pinEq(context.prior_context,input.refs.current960)&&pinEq(context.guard36_adoption,input.refs.adoption36)&&context.status==="CURRENT_AFTER_COMPLETE_ORIGINAL36_PARTITION");
 check("boundary","entered-exact",eq(context.entered_guard36,adoption.consumed)&&context.entered_guard36_count===2&&adoption.consumed.every(r=>r.reentry_allowed===false));
 check("boundary","uninvoked-exact",eq(context.guard36_uninvoked,adoption.uninvoked));
 const before=oldContext.excluded_source_ids,after=context.excluded_source_ids,extra=adoption.consumed.map(r=>r.source.git_blob),expected=new Set([...before,...extra]);
 check("boundary","exact962union",before.length===960&&after.length===962&&new Set(after).size===962&&expected.size===962&&after.every(x=>expected.has(x)));
 check("boundary","no-Root-source-replay",adoption.provider_recompilations===0&&adoption.new_external_archive_acquisitions===0);
 for(const s of input.subjects){
   const a=doc(s.API),idx=index.subjects.find(r=>r.module===s.module),bind=binding.subjects.find(r=>r.module===s.module),row=sourceRows.find(r=>r.module===s.module),l=s.label;
   for(const [key,p]of Object.entries({source:s.source,driver:s.driver,API:s.API,prior_source:s.prior_source,prior_API:s.prior_API,whole_source_inverse:s.inverse})){
     check("binding",l+"-index-"+key,pinEq(idx[key],p));
     check("binding",l+"-table-"+key,pinEq(bind[key],p));
   }
   check("binding",l+"-source-table",pinEq(row.source,s.source)&&pinEq(row.driver,s.driver)&&pinEq(row.source_inverse,s.inverse));
   for(const [key,p]of Object.entries({source:s.source,driver:s.driver,API:s.API,inverse:s.inverse})){
     check("binding",l+"-mapped-"+key,files.some(r=>pinEq(r.pin||r,p)));
   }
   check("binding",l+"-current-artifact-docs",pinEq(idx.declarations,a.declaration_document)&&pinEq(idx.public_types,a.public_type_document)&&pinEq(idx.closure,a.complete_source_closure_document));
   check("binding",l+"-counts",idx.own_declarations===s.expected_counts.declarations&&idx.public_type_count===s.expected_counts.types&&idx.audit_count===s.expected_counts.audits);
   check("boundary",l+"-fresh-not-consumed",!after.includes(s.source.git_blob));
   check("boundary",l+"-prior-unconsumed",!after.includes(s.prior_source.git_blob));
   const pos=adoption.uninvoked.findIndex(r=>r.module===s.module&&pinEq(r.source,s.prior_source));
   if(s.scope!=="OUTSIDE_FIXED37")check("boundary",l+"-actual-uninvoked-locator",pos>=0&&adoption.uninvoked[pos].index===row.index);
   else check("boundary",l+"-future-only",pos===-1&&bind.scope==="OUTSIDE_FIXED37");
   const inherited=a.complete_source_closure.modules,loss=inherited.find(r=>r.module===pool.providers[58].module);
   check("boundary",l+"-new-provider-source-matches",!!loss&&!loss.object&&pinEq(loss.source,pool.providers[58].source));
   const oldQualified=inherited.filter(r=>r.object).length;
   const effectiveCounts={modules:inherited.length,qualified_providers:oldQualified+1,pending_parent_sources:inherited.length-oldQualified-2,own_uncompiled:1};
   subjects.push({module:s.module,source:s.source,API:s.API,original36_prior_status:s.scope==="OUTSIDE_FIXED37"?"NOT_SELECTED_FUTURE_ONLY":"EXPLICIT_UNINVOKED",original36_uninvoked:pos>=0?{document:input.refs.adoption36,path:["uninvoked",pos]}:null,new_provider_qualification:{document:input.refs.adoption36,path:["source_and_type_admissions",0],pool:input.refs.actual59,pool_path:["providers",58],source:pool.providers[58].source,object:pool.providers[58].object},effective_current_closure:effectiveCounts,API_snapshot_status:"Immutable author API remains the earlier58/960 snapshot with pending36 authority; this additive qualification supplies the later Root59/962 authority without rewriting any source, driver, API, historical scope or prior object."});
 }
 return{schema:"P196_PRE37_SIX_DELIVERY_AND_ORIGINAL36_BOUNDARY_CHECKS_V1",comparisons,groups,findings,subjects,author_placements:files.length,actual_boundary:{adoption:input.refs.adoption36,context:input.refs.current962,pool:input.refs.actual59,providers:59,object_bytes:38932776,excluded_source_ids:962},execution:{source:0,type:0,provider:0,observer:0,original_endpoint:0,ref:0}};
}
