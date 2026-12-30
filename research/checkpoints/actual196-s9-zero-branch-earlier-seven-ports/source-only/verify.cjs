module.exports=function(x,H){
 const checks=[],failures=[],add=(name,ok)=>{const r={name,ok:!!ok};checks.push(r);if(!ok)failures.push(r);},eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pin=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
 const{source,audit,api,closure,suppliers,port_cases,cached_rows,projection_sources,projection_probe,projection_rows}=x,by=new Map(suppliers.map(s=>[s.module,s])),clean=s=>s.replace(/\/\-[\s\S]*?\-\//g,"").replace(/--[^\n]*/g,"");
 add("whole source",pin(H(source),api.source));add("whole audit",pin(H(audit),api.audit));add("no placeholders custom axioms or unsupported by_contra",[source,audit,projection_probe].every(s=>!/\b(sorry|admit|native_decide|axiom|unsafe|by_contra)\b/.test(clean(s))));
 add("exact direct import",eq(source.split("\n").filter(s=>s.startsWith("import P196.")).map(s=>s.slice(7)),closure.direct_imports));
 for(const e of api.endpoints){const mark="theorem "+e.name,i=source.indexOf(mark),raw=source.slice(i+mark.length,source.indexOf(" := by",i));add("whole187-byte public type",raw===e.raw_type&&pin(H(raw),e.raw_type_pin)&&H(raw).bytes===187);add("all12 public callers",e.explicit_callers.length===12&&audit.includes("example"+raw+" := by\n  exact "+e.qualified_name+" "+e.explicit_callers.join(" ")));add("axiom prints",source.includes("#print axioms "+e.name)&&audit.includes("#print axioms "+e.qualified_name));}
 for(const s of suppliers)add("supplier "+s.module,pin(H(s.body),s.pin));
 for(const d of api.definitions){const s=d.module===api.module?source:by.get(d.module)?.body;add("whole definition "+d.qualified_name,!!s&&d.declaration.slice(4).split(String.fromCharCode(10)).join(" ").split(" ")[0]===d.name&&s.includes(d.declaration)&&pin(H(d.declaration),d.declaration_pin)&&pin(H(d.body),d.body_pin));add("definition audit "+d.qualified_name,audit.includes("example"+(d.parameters?" "+d.parameters:"")+" :\n    "+d.application+" "+(d.kind==="DATA"?"=":"↔")+"\n"+d.body+" := by\n  rfl"));}
 for(const r of api.private_imported_interfaces){const s=by.get(r.module).body,m=new RegExp("^(?:private )?theorem "+r.name+"\\b","m").exec(s),i=m.index+m[0].length,raw=s.slice(i,s.indexOf(" := by",i)).replace("NgCell","zeroUpper[NgCell]");add("full private interface "+r.name,raw===r.raw_type&&pin(H(raw),r.raw_type_pin)&&audit.includes("example"+raw+" := by\n  exact "+r.macro+"["+r.name+"] "+r.callers.join(" ")));}
 const cell=api.private_cell_definition;add("complete original NgCell",by.get(cell.module).body.includes(cell.declaration)&&pin(H(cell.declaration),cell.pin)&&pin(H(cell.body),cell.body_pin)&&audit.includes("zeroUpper[NgCell] x lo hi y a b ↔\n"+cell.body));
 for(const h of [0,1]){
  const qs=[7,10,7,5,4+4*h,6+10*h,9-h],ys=[15,0,15,10,8+9*h,12,18],low=[0];for(const q of qs)low.push(Math.floor((q+low[low.length-1])/10));
  let paths=[[0]];for(let i=0;i<7;i++)paths=paths.flatMap(path=>[0,1].filter(b=>Math.floor((qs[i]+b)/10)===path[i]&&ys[i]+10*(low[i+1]+path[i])===2*qs[i]+low[i]+b).map(b=>[...path,b]));
  add("complete scalar carry system h"+h,eq(port_cases.find(c=>c.h===h),{h,source:qs,target:ys,low,high_paths:paths})&&eq(low,[0,0,1,0,0,0,h,0])&&eq(paths,[[0,1,0,0,0,h,0,h]]));
  const r=cached_rows.find(r=>r.index===[2121,2124][h]),e=cached_rows.find(r=>r.index===[4110,4113][h]);
  add("existing complete singleton inverse h"+h,eq(r.word,ys)&&eq(e.word,qs)&&eq(r.raw[2],[[4110,4113][h]])&&r.raw[3].length===0&&r.raw[1]===2);
 }
 add("seven original NgCell invocations",(source.match(/have cell := zeroUpper\[ng_cell\]/g)||[]).length===7);
 add("fourteen scalar port identities",(source.match(/have low[1-7] :/g)||[]).length===7&&(source.match(/have high[1-7] :/g)||[]).length===7);
 add("original two-case prefix checker",source.includes("∀ h : Fin 2,")&&source.includes("SevenColumn.prefixPredecessors [15,0,15,10,8+9*h.val,12,18]=")&&source.includes("rw [vWord,predecessors ⟨h,hBit⟩] at eMember"));
 add("entire supplied history retained",source.includes("have kept := history")&&source.includes("exact ⟨e,kept,eStep,ports.1,ports.2,relation,lowWide,clock⟩")&&source.includes("ZeroAncestryWitness k K f j z q r v L M h ∧"));
 add("only the older e is selected",(source.match(/zeroSeven\[actual_seven_predecessor\]/g)||[]).length===1&&source.includes("zeroSeven[actual_seven_predecessor] (k-5) M v"));
 add("original NoOverflow7 retained",source.includes("Actual196FourteenSourceEighteenZeroReturn.nongrowing_prefix")&&source.includes("rw [eWord] at relation"));
 add("full SAME maps and mode",source.includes("⟨eCan,eAd,eRoom,eNext,eJoin,eMode,vWord,eWord⟩")&&source.includes("have eWidth : E=M"));
 add("low-arm odd actual center",source.includes("change e 6+e 6=9 at center")&&source.includes("(h=0 → 14≤M) ∧ 7≤k"));
 add("correct old bit provenance",source.includes("hBit,_jStep,_zStep,_qStep,_rStep,vStep")&&!source.includes("h=a")&&!source.includes("h=b")&&!source.includes("h=c"));
 add("private inverse namespace available in audit",audit.includes("open SevenColumn (prefixPredecessors)"));
 const rows=[...closure.accepted_providers,...closure.pending_dependencies],map=new Map(rows.map(r=>[r.module,r])),nodes=new Set(),edges=[],active=new Set(),done=new Set(),holes=[],cycles=[];
 function walk(n){if(["Lean","Std"].includes(n))return;if(active.has(n)){cycles.push(n);return;}if(done.has(n))return;nodes.add(n);const r=map.get(n);if(!r){holes.push(n);return;}active.add(n);for(const m of r.imports??[])if(!["Lean","Std"].includes(m)){edges.push([n,m]);walk(m);}active.delete(n);done.add(n);}
 closure.direct_imports.forEach(walk);
 add("exact107 accepted plus5 pending DAG",closure.accepted_providers.length===107&&closure.pending_dependencies.length===5&&nodes.size===112&&edges.length===181&&!holes.length&&!cycles.length&&eq([...nodes].sort(),closure.graph.nodes.slice().sort())&&eq(edges.map(e=>e.join("|")).sort(),closure.graph.edges.map(e=>e.join("|")).sort()));
 add("repaired b1d31 parent",map.get(closure.direct_imports[0]).source.git_blob==="b1d31e0a945c8a3e5dee99cd4b8f761c5b508cb1");
 add("pending providers explicit",closure.pending_dependencies.every(r=>r.status==="SOURCE_ONLY_UNCOMPILED"&&!r.object&&r.native_status==="NOT_RUN"));
 const keys=new Set();for(const s of projection_sources){add("original projection source "+s.module,pin(H(s.body),s.pin));for(const m of s.body.matchAll(/\.node (\d+)/g))keys.add(Number(m[1]));}
 add("exact fset4194 keys",keys.size===4194);for(const r of projection_rows)add("existing projection lookup "+r.word.join(","),r.word.reduce((n,d)=>19*n+d,1)===r.code&&keys.has(r.code)===r.in_keys&&projection_probe.includes("lookupC fset (wordCode ["+r.word.join(",")+"])="+(r.in_keys?"some 0":"none")));
 add("diagnostic is not orbit occurrence",projection_probe.includes("Presence in fset does not establish\nactual occurrence")&&projection_rows.some(r=>eq(r.word,[8,6,2])&&r.in_keys));
 add("no native host ref action or provider replay",api.native_invocations===0&&closure.native_invocations===0&&closure.accepted_provider_replays===0&&closure.host_probes===0&&closure.ref_mutations===0);
 return{schema:"root95-s9-zero-earlier-source-checks-v1",status:failures.length?"SOURCE_CHECK_FAILURE":"SOURCE_CHECKS_PASS_NOT_NATIVE",checks,failures,check_count:checks.length,failure_count:failures.length,native_invocations:0};
};
