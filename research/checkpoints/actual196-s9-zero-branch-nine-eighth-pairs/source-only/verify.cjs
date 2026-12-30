module.exports=function(x,H){
 const checks=[],failures=[],add=(name,ok)=>{const r={name,ok:!!ok};checks.push(r);if(!ok)failures.push(r);},eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pin=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob,clean=s=>s.replace(/\/\-[\s\S]*?\-\//g,"").replace(/--[^\n]*/g,"");
 const{source,audit,api,closure}=x;
 add("whole source",pin(H(source),api.source));add("whole imported audit",pin(H(audit),api.audit));
 add("no placeholders custom axioms unsafe native_decide",[source,audit].every(s=>!(/\b(sorry|admit|axiom|unsafe|native_decide|by_contra)\b/.test(clean(s)))));
 for(const e of api.endpoints){const m="theorem "+e.name,j=source.indexOf(m),r=source.slice(j+m.length,source.indexOf(" := by",j));add("complete375byte public type",r===e.raw_type&&pin(H(r),e.raw_type_pin)&&H(r).bytes===375);add("all19 callers",e.explicit_callers.length===19&&audit.includes("example"+r+" := by\n  exact "+e.qualified_name+" "+e.explicit_callers.join(" ")));add("public axiom prints",source.includes("#print axioms "+e.name)&&audit.includes("#print axioms "+e.qualified_name));}
 for(const a of api.inherited_audits)add("literal whole inherited audit "+a.module,audit.includes(a.full_body_without_import));
 for(const s of x.supplier_sources)add("whole supplier "+s.module,pin(H(s.body),s.pin));
 for(const d of x.inherited_definitions)add("literal full inherited definition "+d.qualified_name,audit.includes(d.body));
 add("same original complete witness retained",source.includes("have original := history")&&source.includes("exact ⟨original,retained,retained_profiles i a retained⟩")&&source.includes("ConvergedSevenWitness k K f j z q r v L M h e u vv dd cc N i ∧"));
 add("same cStep canonical source",source.includes("rcases cStep with ⟨can,ad,_room,_width,_join,_mode,_dWord,cWord⟩")&&source.includes("actual_dead_eighth_impossible (k-9-1) N cc (by omega) can actualDead"));
 add("same bounded coefficient",source.includes("have upper := ad.2.2.1 7 (by omega)")&&source.includes("let a : Fin 19 := ⟨columnSum cc N 7,by omega⟩"));
 add("exact seven to eight projection",source.includes("rw [←cWord]\n        rfl")&&source.includes("(convergenceProfile i).c++[columnSum cc N 7]"));
 const dead=new Set(x.dead_words.map(w=>w.join(",")));let before=0,after=0,eliminated=0;
 for(const row of x.before){const out=x.after.find(z=>z.profile===row.profile),p=x.profiles[row.profile];before+=row.allowed.length;after+=out.allowed.length;
  add("literal retained table "+row.profile,source.includes("| "+(row.profile===8?"_":row.profile)+" => ["+out.allowed.join(",")+"]"));
  for(let a=0;a<19;a++){const b=row.allowed.includes(a),d=dead.has([...p.c,a].join(",")),r=out.allowed.includes(a);add("exact split "+row.profile+":"+a,r===(b&&!d)&&(!b||d||r));if(b&&d)eliminated++;}
  add("profile implication "+row.profile,!out.allowed.length||[3,4,6,7].includes(row.profile));
 }
 add("twentyone minus twelve equals nine",before===21&&eliminated===12&&after===9&&dead.size===12);
 const records=[...closure.accepted_providers,...closure.pending_dependencies],by=new Map(records.map(r=>[r.module,r]));
 add("107accepted12pending119nodes191edges",closure.accepted_provider_count===107&&closure.pending_dependency_count===12&&by.size===119&&closure.graph.nodes.length===119&&closure.graph.edges.length===191);
 add("closed dependency imports",records.every(r=>(r.imports||[]).every(im=>!im.startsWith("P196.")||by.has(im))));
 add("source-only no native invocation",x.status==="SOURCE_ONLY_UNCOMPILED"&&api.native_invocations===0&&closure.native_invocations===0);
 return{status:failures.length?"AUTHOR_PREPARATION_FAIL":"AUTHOR_PREPARATION_PASS_SOURCE_ONLY",passed:checks.length-failures.length,failed:failures.length,checks,failures,scope:{before,eliminated,retained:after,profiles:[3,4,6,7]},native_invocations:0};
};