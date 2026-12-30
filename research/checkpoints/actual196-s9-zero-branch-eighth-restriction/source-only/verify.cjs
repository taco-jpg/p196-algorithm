module.exports=function(x,H){
 const checks=[],failures=[],add=(name,ok)=>{const r={name,ok:!!ok};checks.push(r);if(!ok)failures.push(r);},eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pin=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
 const clean=s=>s.replace(/\/\-[\s\S]*?\-\//g,"").replace(/--[^\n]*/g,"");
 const {source,audit,generic,api,profiles,projection,closure}=x;
 add("main whole source identity",pin(H(source),api.source));
 add("imported audit whole identity",pin(H(audit),api.audit));
 add("generic whole source exact M193",H(generic).git_blob==="05a9aecfcdfecf8cff6856ca8b47a2daf451d6a5"&&pin(H(generic),api.generic.source));
 add("original ActualPrefix unchanged",H(x.original_actual_prefix.body).git_blob==="bcdcd5c2d41de5dc14e9edb7ae10ab5f63494647");
 add("no placeholders custom axioms unsafe or native_decide",[source,audit,generic].every(s=>!(/\b(sorry|admit|axiom|unsafe|native_decide|by_contra)\b/.test(clean(s)))));
 for(const e of api.endpoints){const m="theorem "+e.name,j=source.indexOf(m),raw=source.slice(j+m.length,source.indexOf(" := by",j));add("full public type "+e.name,raw===e.raw_type&&pin(H(raw),e.raw_type_pin));add("full imported callers "+e.name,audit.includes("example"+raw+" := by\n  exact "+e.qualified_name+(e.explicit_callers.length?" "+e.explicit_callers.join(" "):"")));add("public axiom print "+e.name,audit.includes("#print axioms "+e.qualified_name));}
 for(const s of x.supplier_sources)add("whole supplier "+s.module,pin(H(s.body),s.pin));
 for(const d of api.inherited_definitions){const s=x.supplier_sources.find(s=>s.module===d.module);add("whole inherited definition "+d.qualified_name,!!s&&s.body.includes(d.declaration)&&pin(H(d.declaration),d.declaration_pin)&&audit.includes(d.body));}
 add("same complete supplied witness retained",source.includes("refine ⟨history,?_⟩")&&source.includes("ConvergedSevenWitness k K f j z q r v L M h e u vv dd cc N i ∧"));
 const expectedEdges=[
 ["(k-9) N N dd cc 0","cStep","cd"],["(k-8) N N vv dd 0","dStep","dv"],
 ["(k-7) N N u vv 0","vStep","vu"],["(k-6) M N e u 1","uStep","ue"],
 ["(k-5) M M v e 0","eStep","eb"],["(k-4) L M r v 1","bStep","ba"],
 ["(k-3) L L q r 0","rStep","aq"],["(k-2) K L z q 1","qStep","qz"],
 ["(k-1) K K j z 0","zStep","zj"]];
 for(const [args,step,n]of expectedEdges)add("same actual edge "+n,source.includes("have "+n+" := same_step_eight "+args)&&source.includes("(by omega) "+step)&&source.includes(n+".1,"+n+".2"));
 add("source width supplied to original theorem",source.includes("actual_forward_admitted (columnSum earlier K) K 8 ad earlierRoom"));
 add("target whole-map equality restricted to eight actual columns",[0,1,2,3,4,5,6,7].every(i=>source.includes("join "+i+" (by omega)")));
 add("same actual C coefficient bounded",source.includes("have bound := ad.2.2.1 7 (by omega)")&&source.includes("let a : Fin 19 := ⟨columnSum cc N 7,by omega⟩"));
 function lo(s,c){if(!s.length)return[];const t=s[0]+c;return[t%10,...lo(s.slice(1),Math.floor(t/10))];}
 function hi(s,e){if(!s.length)return[e,[]];const t=hi(s.slice(1),e),v=s[0]+t[0];return[Math.floor(v/10),[v%10,...t[1]]];}
 function recursive(s,e){const l=lo(s,0),h=hi(s,e),r=h[0]===0?h[1]:[1,...h[1]];return l.map((a,i)=>a+r[i]);}
 function iterative(s,e){let c=0;const l=s.map(a=>{const v=a+c;c=Math.floor(v/10);return v%10;});const r=[];c=e;for(let i=s.length-1;i>=0;i--){const v=s[i]+c;r[i]=v%10;c=Math.floor(v/10);}return l.map((a,i)=>a+(c===0?r[i]:i===0?1:r[i-1]));}
 let calls=0,maxStates=0,pairs=0,allAgreement=true;const replay=[];
 for(const row of projection){const p=profiles[row.profile],h=p.h;
  const targets=[p.d,p.v,p.u,[7,10,7,5,4+4*h,6+10*h,9-h],[15,0,15,10,8+9*h,12,18],[6,6,6,7,9,11,12],[12,12,12,15,9,3,6],[3,6,6,9,5,13,9],[6,12,12,18,11,7,0]];
  add("nine SAME target rows "+row.profile,eq(targets,row.targets.slice(0,9)));
  const allowed=[];
  for(let a=0;a<19;a++){let states=[[...p.c,a]];for(const t of targets){const next=[];for(const w of states)for(const e of[0,1]){const q=recursive(w,e);allAgreement=allAgreement&&eq(q,iterative(w,e));calls++;if(eq(q.slice(0,7),t))next.push(q);}states=next;maxStates=Math.max(maxStates,states.length);}if(states.length)allowed.push(a);}
  add("original forward survivor table "+row.profile,eq(allowed,row.allowed));
  add("literal Lean allowed row "+row.profile,source.includes("| "+(row.profile===8?"_":row.profile)+" => ["+allowed.join(",")+"]"));
  pairs+=allowed.length;replay.push({profile:row.profile,allowed});
 }
 add("two original scan implementations agree",allAgreement);
 add("171 candidates reduced to21",projection.length===9&&pairs===21);
 add("saved undeduplicated replay metrics",calls===x.nine_stage_report.calls&&maxStates===x.nine_stage_report.maxstates&&eq(replay,x.nine_stage_report.profiles));
 const records=[...closure.accepted_providers,...closure.pending_dependencies],by=new Map(records.map(r=>[r.module,r]));
 add("exact accepted and pending counts",closure.accepted_provider_count===107&&closure.pending_dependency_count===9&&by.size===116);
 let holes=[];for(const r of records)for(const im of r.imports||[])if(im.startsWith("P196.")&&!by.has(im))holes.push([r.module,im]);
 add("dependency graph has no holes",holes.length===0&&closure.graph.holes.length===0);
 add("generic only imports original ActualPrefix",eq(by.get(api.generic.module).imports,["P196.Agent104P620Witness.ActualPrefix"]));
 add("source-only status and zero native invocation",x.status==="SOURCE_ONLY_UNCOMPILED"&&api.native_invocations===0&&closure.native_invocations===0);
 return{status:failures.length?"AUTHOR_PREPARATION_FAIL":"AUTHOR_PREPARATION_PASS_SOURCE_ONLY",passed:checks.length-failures.length,failed:failures.length,checks,failures,computational_replay:{calls,maxStates,candidate_pairs:171,retained_pairs:pairs,profiles:replay},native_invocations:0};
};