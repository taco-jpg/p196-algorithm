function verifyGuardedFifth(I,U,G){
 const source=I.source,audit=I.audit,module=I.module,names=I.names;
 const pin=t=>{const b=U.utf8encode(t),h=G.gitCreate(b.length);G.update(h,b);return{bytes:b.length,sha256:U.sha256(b),git_blob:G.finish(h)};};
 const decl=new Function(I.declaration_extractor+"\nreturn declarations;")();
 const binderNames=new Function(I.binder_extractor+"\nreturn binderNames;")();
 const ds=decl(source),pub=ds.filter(d=>!d.private),ex=[...audit.matchAll(/^example\b/gm)],checks=[];
 function need(id,v){checks.push({id,status:v?"PASS":"FAIL"});if(!v)throw Error(id);}
 need("foundation_only",JSON.stringify([...source.matchAll(/^import (.+)$/gm)].map(x=>x[1]))==='["P196.Foundations.LychrelDigitSums"]');
 need("paired_full_module_import",audit.startsWith("import "+module+"\n"));
 need("two_public_theorems",JSON.stringify(pub.map(d=>d.name))===JSON.stringify(names));
 need("two_explicit_audits",ex.length===2);
 const rawTypes={},expanded={},args={},types={};
 for(let i=0;i<2;i++){const p=pub[i],n=module+"."+p.name,raw=audit.slice(ex[i].index+7,audit.indexOf(":=",ex[i].index+7));rawTypes[n]=p.raw_type;expanded[n]=raw;types[n]=p.raw_type.trim();args[n]=binderNames(p.raw_type);need("full_type_"+i,raw.trim()===p.raw_type.trim());need("full_arguments_"+i,args[n].length===[24,15][i]);need("exact_audit_application_"+i,audit.includes("exact "+n+" "+args[n].join(" ")));need("source_print_"+i,source.includes("#print axioms "+n+"\n"));need("audit_print_"+i,audit.includes("#print axioms "+n+"\n"));}
 need("exact_folded_step_donor",ds.find(d=>d.name==="folded_step").text===decl(I.donor_source).find(d=>d.name==="folded_step").text);
 need("no_placeholders_or_custom_axioms",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(source+"\n"+audit));
 need("strict_source_options",source.includes("set_option autoImplicit false\nset_option Elab.async false"));
 need("no_resource_or_linter_override",!/set_option (max|linter|warning)/.test(source));
 need("locations_same_physical_line",source.includes("at hr hxlow hxback hxe hs hylow hyback hye ht hzlow hzback hze\n"));
 need("source_prints_within_namespace",source.indexOf("#print axioms ")<source.indexOf("end "+module));
 need("explicit_scalar_conjunctions",source.includes("refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> omega")&&source.includes("all_goals refine ⟨?_,?_⟩ <;> omega"));
 need("explicit_last_output_guard",types[module+"."+names[0]].includes("hzq : nextColumns z W 4=e+9*H"));
 need("explicit_last_clock_guard",types[module+"."+names[0]].includes("hzng : carry z W=0"));
 need("explicit_last_reflected_cut_guard",types[module+"."+names[0]].includes("hzh : carry z (W-4)=0"));
 need("explicit_bit_correlation",types[module+"."+names[0]].includes("hHe : H ≤ e"));
 return{checks_passed:checks.length,checks_failed:0,checks,pins:{source:pin(source),audit:pin(audit),donor:pin(I.donor_source)},api:{module,endpoints:names.map(n=>module+"."+n),full_public_types:types,raw_public_types:rawTypes,raw_expanded_types:expanded,argument_names:args,argument_counts:Object.fromEntries(Object.entries(args).map(([n,a])=>[n,a.length]))},native_execution:false};
}