function(source,audit,api,bindings,closure,oldSource,oldApi,oldClosure,delta,accepted,H){
 const checks=[];const c=(name,condition)=>{checks.push({name,passed:!!condition});};
 const same=(a,b)=>a&&b&&["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
 const clean=s=>s.replace(/\s+/g," ").trim();
 c("whole candidate source pin",same(H(source),api.source));c("whole audit pin",same(H(audit),api.audit));
 c("source-only status retained",api.status==="SOURCE_ONLY_UNCOMPILED");
 c("no unverified proof escape",!/\b(?:sorry|admit|native_decide|axiom|unsafe)\b/.test(source));
 c("strict options",source.includes("set_option autoImplicit false")&&source.includes("set_option Elab.async false"));
 c("one public type",api.public_types.length===1);
 for(const e of api.public_types){const n=e.name.split(".").at(-1);c("complete public type "+n,source.includes("theorem "+n+e.raw_type+" := by"));c("audit full type "+n,audit.includes(e.raw_type));c("audit ordered caller "+n,clean(audit).includes(n+" "+e.ordered_callers.join(" ")));c("axiom query "+n,audit.includes("#print axioms "+e.name));}
 c("public type and all thirteen callers unchanged",JSON.stringify(api.public_types)===JSON.stringify(oldApi.public_types));
 c("complete predicate unchanged",JSON.stringify(api.new_definitions)===JSON.stringify(oldApi.new_definitions));
 c("one predicate no new private proofs",api.new_definitions.length===1&&api.private_helpers.length===0&&!source.includes("private theorem"));
 for(const d of api.new_definitions){const n=d.name.split(".").at(-1);c("new definition header "+n,source.includes("def "+n+d.raw_type+" :="));c("new definition full body "+n,source.includes(d.complete_body));c("predicate expansion audited "+n,clean(audit).includes(clean(d.complete_body)));}
 let changed=oldSource;for(const [i,f]of delta.frames.entries()){c("unique reuse frame "+i,changed.split(f.before).length===2);changed=changed.replace(f.before,f.after);}c("only three reuse frames changed",changed===source);
 c("old source preserved",same(H(oldSource),delta.original_source));c("new source exactly reuse successor",same(H(source),delta.current_source));
 const byModule=new Map(bindings.suppliers.map(x=>[x.module,x]));
 for(const s of bindings.suppliers){c("whole supplier "+s.module,same(H(s.whole_source),s.source));const provider=closure.accepted_providers.find(x=>x.module===s.module);c("accepted source pin "+s.module,provider&&same(provider.source,s.source));}
 for(const d of bindings.inherited_definitions){const s=byModule.get(d.module);c("whole definition "+d.owner+"."+d.name,s&&s.whole_source.includes(d.whole_declaration));}
 for(const d of bindings.used_contracts){const s=byModule.get(d.module);c("full contract type "+d.name,s&&s.whole_source.includes("theorem "+d.name+d.raw_type+" := by"));c("whole contract body "+d.name,s&&s.whole_source.includes(d.complete_body));c("ordered supplier callers "+d.name,Array.isArray(d.ordered_callers)&&d.ordered_callers.length>0);}
 c("old accepted provider count",oldClosure.accepted_providers.length===130);
 c("current accepted provider count",closure.accepted_providers.length===131);
 for(const old of oldClosure.accepted_providers)c("unchanged original provider "+old.module,JSON.stringify(closure.accepted_providers.find(x=>x.module===old.module))===JSON.stringify(old));
 const n173=closure.accepted_providers.find(x=>x.module===accepted.module);
 c("Native173 source authority",n173&&same(n173.source,accepted.source));c("Native173 object authority",n173&&same(n173.object,accepted.object));c("Native173 original receipt",n173&&same(n173.authority.receipt,accepted.receipt));
 c("original adapter referenced",source.includes("twoEightPrior[zero_low_one_from_cell] _ _ _ impossibleCell"));
 c("private owner module literal",source.includes("let supplier := `"+accepted.module)&&source.includes("let owner := `"+accepted.module));
 c("new width and map stay supplied",!/\bprevious_columns\b|\bClassical.choose\b|\bCanonical\b/.test(source));
 c("all lower and reverse carries retained",source.includes("[0,0,0,0,a,1-a]")&&source.includes("[0,0,0,a,1-a,((10*b+(1+a+9*c)/2-(1-a))/2-a)%2]"));
 c("new guard explicitly retained",source.includes("(b=0 → c=1)")&&source.includes("have guard : b=0 → c=1 := by"));
 c("zero and nine original boundary suppliers used",source.includes("twoEightCell[ng_zero_one_zero]")&&source.includes("twoEightCell[ng_zero_zero_nine_bit]"));
 c("no pending provider",closure.pending_suppliers.length===0);
 return{schema:"root95-two-eight-independent-whole-source-checks-v1",checks,passed:checks.filter(x=>x.passed).length,failed:checks.filter(x=>!x.passed).length};
}
