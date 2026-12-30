module.exports = function(x,H,inverse){
 const checks=[],failures=[],add=(name,ok,detail={})=>{const r={name,ok:!!ok,...detail};checks.push(r);if(!ok)failures.push(r);},eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pin=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&(a.git_blob??a.blob)===(b.git_blob??b.blob),clean=s=>s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
 const{source,audit,api,closure,suppliers,original_closure,parent_definition}=x;
 add("whole source identity",pin(H(source),api.source));add("whole audit identity",pin(H(audit),api.audit));
 add("no forbidden proof placeholders/custom axioms",![source,audit].some(s=>/\b(sorry|admit|native_decide|axiom|unsafe)\b/.test(clean(s))));
 add("single original accepted adapter import",eq(source.split("\n").filter(s=>s.startsWith("import ")).map(s=>s.slice(7)),closure.direct_imports));
 const e=api.endpoints[0],mark="theorem "+e.short_name,start=source.indexOf(mark),end=source.indexOf(" := by",start),raw=source.slice(start+mark.length,end);
 add("complete174-byte public type and6 callers",raw===e.raw_type&&pin(H(raw),e.raw_type_pin)&&H(raw).bytes===174&&e.explicit_callers.length===6,{callers:e.explicit_callers});
 add("literal full imported application",audit.includes("example"+raw+" := by\n  exact "+e.name+" "+e.explicit_callers.join(" ")));
 add("full imported axiom query",audit.includes("#print axioms "+e.name));
 const maps=new Map(suppliers.map(r=>[r.module,r.body]));maps.set(api.module,source);
 for(const s of suppliers)add("whole original supplier "+s.module,pin(H(s.body),s.pin));
 for(const d of api.complete_definitions){add("complete predicate "+d.name,maps.get(d.namespace==="Actual196FourteenSourceEighteenZeroReturn"?"P196.Actual196FourteenSourceEighteenZeroReturnStructure":d.namespace)?.includes(d.declaration)&&pin(H(d.declaration),d.pin));add("full predicate audit "+d.name,audit.includes("example "+d.parameters+" :\n    "+d.application+" ↔\n"+d.body+" := by\n  rfl"));}
 add("original SAME4 parent preserved",parent_definition===api.complete_definitions[2].declaration&&source.includes("SameNongrowingFourStep k W d e K (p.take 4) (s.take 4)")&&source.includes("⟨⟨earlier,rfl,width,join,mode,current4,source4,relation4⟩"));
 for(const a of api.complete_imported_interfaces)add("complete imported API "+a.name,maps.get(a.module)?.includes(a.declaration)&&pin(H(a.declaration),a.pin));
 add("actual predecessor adapter reused directly",source.includes("actual_nongrowing_four_relation k W 18 18 7 4 d\n      (by omega) can current4 mode_R")&&!source.includes("previous_columns k W"));
 const target=[18,18,7,4,12,9],v=inverse(target),wanted=[[9,9,3,12,5,9],[9,9,3,12,5,14]];
 add("complete original inverse has exactly two NG rows",eq(v.nongrowing,wanted)&&eq(v.growing,[])&&eq(v,x.saved_inverse));
 const ports=[];
 for(let b=0;b<2;b++){const q=[9,9,3,12,5,9+5*b],low=[0];for(const a of q)low.push(Math.floor((a+low.at(-1))/10));for(let terminal=0;terminal<2;terminal++){const high=Array(7);high[6]=terminal;for(let i=5;i>=0;i--)high[i]=Math.floor((q[i]+high[i+1])/10);const emitted=q.map((a,i)=>(a+low[i])%10+(a+high[i+1])%10);if(high[0]===0&&eq(emitted,target))ports.push({b,source:q,low,high});}}
 add("both complete physical carry vectors",ports.length===2&&ports.every(r=>eq(r.low,[0,0,0,0,1,0,r.b])&&eq(r.high,[0,0,0,1,0,1,1])),{ports});
 const currentLow=[0];for(const a of target)currentLow.push(Math.floor((a+currentLow.at(-1))/10));
 add("current low6 exactly1",currentLow[6]===1&&source.includes("DecimalDigits.carry (columnSum d W) 6=1"));
 const widths=[];for(let W=7;W<=10;W++){const i=W-6;widths.push({W,i,reflected:W-1-i,first:target[i],second:target[5],different:target[i]!==target[5]});}
 add("width7..10 explicit reflection exclusions",widths.every(r=>r.reflected===5&&r.different),{widths});
 add("width11 center parity excludes9",target[5]%2===1&&source.includes("have even := ad.2.2.2.2 5 (by omega) (by omega)"));
 add("zero current upper6 excludes width12",source.includes("by_cases boundary : W=12\n    · rw [show W-6=6 by omega,currentLow] at cut"));
 const seventh=[];for(let b=0;b<2;b++)for(let q=0;q<=18;q++)for(let upper=0;upper<2;upper++){const high=Math.floor((q+upper)/10),current=(q+b)%10+(q+upper)%10;if(high===1&&current<=9)seventh.push({b,source:q,upper,current});}
 add("complete scalar seventh bound under actual cut",seventh.length===21&&seventh.every(r=>r.source>=9&&r.source<=14),{assignments:seventh.length});
 add("same physical seventh equations used",source.includes("folded_carry_transition q W 6")&&source.includes("folded_carry_transition current W 6")&&source.includes("folded_emission_no_overflow q W 6")&&source.includes("join 6 (by omega),low"));
 add("zero-cut remains conditional",api.complete_definitions[1].body.includes("(DecimalDigits.carry (columnSum d W) (W-6)=0 →\n      13≤W ∧ 9≤columnSum e K 6 ∧ columnSum e K 6≤14)")&&!raw.includes("cut"));
 add("original source witnesses returned unchanged",source.includes("refine ⟨can,word,wide,e,W,b.val,b.isLt,step6,currentLow,lows,highs,?_⟩")&&source.includes("subst K"));
 const known=new Map(original_closure.map(r=>[r.module,r])),map=new Map(closure.providers.map(r=>[r.module,r]));
 add("106 exact accepted provider identities",map.size===106&&closure.providers.every(r=>{const o=known.get(r.module);return o&&pin(r.source,o.source)&&pin(r.object,o.object)&&eq(r.imports,o.imports);}));
 const seen=new Set(),active=new Set(),holes=[],cycles=[];function dfs(m){if(active.has(m)){cycles.push(m);return;}if(seen.has(m))return;const r=map.get(m);if(!r){holes.push(m);return;}active.add(m);for(const i of r.imports)if(i!=="Std"&&i!=="Lean")dfs(i);active.delete(m);seen.add(m);}closure.direct_imports.forEach(dfs);
 add("complete reachable original closure without pending proofs",seen.size===106&&!holes.length&&!cycles.length&&closure.pending_dependency_count===0,{nodes:seen.size,holes,cycles});
 return{schema:"root95-r6-incoming-preparation-v1",status:failures.length?"SOURCE_API_OBJECTION":"SOURCE_ONLY_UNCOMPILED_PREPARATION_PASS",passed:checks.filter(x=>x.ok).length,failed:failures.length,checks,failures,ports,seventh_cases:seventh,width_cases:widths,source:H(source),audit:H(audit),native_invocations:0,accepted_provider_replays:0,host_probes:0,p196_resolved:false};
};
