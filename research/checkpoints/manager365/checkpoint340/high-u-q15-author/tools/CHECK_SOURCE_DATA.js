function checkHighFifteen(raws,H,P,manifest){
 const checks=[];const add=(name,ok,detail=null)=>checks.push({name,ok:!!ok,...(detail===null?{}:{detail})});
 const eq=(name,a,b)=>add(name,JSON.stringify(a)===JSON.stringify(b));
 const norm=s=>P.scanLean(s).replace(/exact @/g,"exact ").replace(/\s+/g," ").trim();
 const clean=d=>d.declaration.slice(0,P.scanLean(d.declaration).trimEnd().length).trimEnd();
 const byPin=new Map();
 for(const m of manifest){const raw=raws[m.role];if(typeof raw!=="string")throw Error("missing "+m.role);const got=H.ident(raw);for(const k of["bytes","sha256","git_blob"])eq("input:"+m.role+":"+k,got[k],m.identity[k]);byPin.set(m.identity.git_blob,raw);}
 const src=raws.SOURCE,api=JSON.parse(raws.API),inv=JSON.parse(raws.INVERSE),supply=JSON.parse(raws.SUPPLY),topics=JSON.parse(raws.TOPICS);
 const declNames=[...src.matchAll(/^(?:private )?(?:def|theorem)\s+(\w+)/gm)].map(m=>m[1]);
 const ds=declNames.map(n=>({...P.apiDecl(src,n,H.ident(src).git_blob),private:src.includes("private def "+n+" ")||src.includes("private theorem "+n+"\n")||src.includes("private theorem "+n+" ")}));
 const own=ds.filter(d=>!d.private),blocks=P.assertionBlocks(raws.FULL),queries=[...raws.FULL.matchAll(/^#print axioms\s+(\S+)/gm)].map(m=>m[1]);
 eq("declaration-count",ds.length,16);eq("public-count",own.length,6);eq("private-count",ds.filter(d=>d.private).length,10);
 add("forbidden-tokens-absent",! /\b(?:sorry|admit|axiom|native_decide|unsafe)\b/.test(P.scanLean(src)));
 eq("direct-imports",src.match(/^import .+$/gm),["import P196.Direct196Nongrowth.TwoEntryDirectFlatHighTransport","import P196.Direct196Nongrowth.TwoEntryReversedClusterCertificate"]);
 for(const d of ds){const stored=api.declarations.find(x=>x.name===d.name);add("api-own-present:"+d.name,!!stored);if(!stored)continue;for(const k of["name","qualified","namespace","kind","header","binders","type","args","arity","body","declaration","offset","owner","private"])eq("api-own:"+d.name+":"+k,stored[k],d[k]);}
 const generated=Function("return ("+raws.GENERATOR+")")()(P,src,raws.HIGH_FULL,raws.CLUSTER_FULL);eq("public-generator-byte-exact",generated.public,raws.PUBLIC);eq("full-generator-byte-exact",generated.full,raws.FULL);
 const publicBlocks=P.assertionBlocks(raws.PUBLIC),publicQueries=[...raws.PUBLIC.matchAll(/^#print axioms\s+(\S+)/gm)].map(m=>m[1]);
 for(let i=0;i<own.length;i++){eq("own-public:"+i,norm(publicBlocks[i]),norm(P.publicExample(own[i])));eq("own-public-query:"+i,publicQueries[i],own[i].qualified);}
 const parentBlocks=P.assertionBlocks(raws.HIGH_FULL);eq("parent-assertion-count",parentBlocks.length,366);
 for(let i=0;i<parentBlocks.length;i++)eq("literal-parent-assertion:"+i,blocks[i],parentBlocks[i]);
 eq("full-query-count",queries.length,426);eq("full-assertion-count",blocks.length,426);eq("full-query-unique",new Set(queries).size,426);eq("api-full-inventory",api.full_query_inventory,queries);
 const geometry="constructor · intro h exact ⟨h.width, h.columns, h.carry_bounds, h.digits⟩ · rintro ⟨width, columns, carry_bounds, digits⟩ exact ⟨width, columns, carry_bounds, digits⟩";
 function counts(raw){const bs=P.assertionBlocks(raw);return[bs.length,bs.reduce((n,s)=>{const x=P.scanLean(s).split(":=")[0].replace(/^example\b/,"");return n+P.binderArgs(x.slice(0,P.topColon(x))).length},0),bs.filter(s=>{const b=s.slice(s.indexOf(":= by")+5);return/\b(?:Iff\.)?rfl\b/.test(b)||(s.includes("KFourUnitFourPreviousImageCore.SameIncomingDigits")&&b.replace(/\s+/g," ").trim()===geometry)}).length];}
 eq("public-argument-body-counts",counts(raws.PUBLIC),[6,93,3]);eq("full-argument-body-counts",counts(raws.FULL),[426,4221,242]);eq("parent-argument-body-counts",counts(raws.HIGH_FULL),[366,3350,206]);
 eq("used-contract-count",api.used_contracts.length,29);
 for(const d of api.used_contracts){const body=byPin.get(d.owner);add("owner-available:"+d.qualified,typeof body==="string");if(typeof body!=="string")continue;const actual=P.apiDecl(body,d.name,d.owner);for(const k of["qualified","kind","header","binders","type","args","arity","body","declaration","offset","owner"])eq("owner:"+d.qualified+":"+k,d[k],actual[k]);const at=queries.indexOf(d.qualified);add("owner-full-query:"+d.qualified,at>=0);if(at>=0)eq("owner-full-assertion:"+d.qualified,norm(blocks[at]),norm(P.publicExample(actual)));}
 eq("literal-copy-count",api.copied_private.length,9);
 for(const c of api.copied_private){const donor=P.apiDecl(byPin.get(c.source.git_blob),c.name,c.source.git_blob),ownDecl=P.apiDecl(src,c.name,H.ident(src).git_blob);eq("copy-donor:"+c.name,clean(donor),c.declaration);eq("copy-own:"+c.name,clean(ownDecl),c.declaration);eq("copy-hash:"+c.name,H.ident(c.declaration),c.identity);}

 const clusterBlocks=P.assertionBlocks(raws.CLUSTER_FULL),clusterQueries=[...raws.CLUSTER_FULL.matchAll(/^#print axioms\s+(\S+)/gm)].map(m=>m[1]);
 eq("cluster-assertions",clusterBlocks.length,386);eq("shared-inherited",generated.duplicate_qualified.length,332);eq("added-cluster",generated.added_qualified.length,54);
 for(let i=0;i<clusterQueries.length;i++){const at=queries.indexOf(clusterQueries[i]);add("cluster-present:"+i,at>=0);if(at>=0)eq("cluster-literal:"+i,P.scanLean(blocks[at]).trim(),P.scanLean(clusterBlocks[i]).trim());}
 eq("source-exact-assembly",inv.source_parts.join("\n\n")+"\n",src);
 eq("api-source",api.selected,H.ident(src));eq("inverse-source",inv.source,H.ident(src));eq("supply-source",supply.source,H.ident(src));
 eq("inverse-public",inv.public_audit,H.ident(raws.PUBLIC));eq("inverse-full",inv.full_audit,H.ident(raws.FULL));eq("inverse-generator",inv.audit_generator,H.ident(raws.GENERATOR));
 const primitive=api.primitive_carry,prim=byPin.get(primitive.source.git_blob).slice(primitive.offset_utf16,primitive.end_utf16);
 eq("canonical-carry-body",prim,primitive.body);eq("canonical-carry-identity",H.ident(prim),primitive.identity);eq("canonical-carry-namespace",primitive.declared_namespace,"DecimalDigits");
 for(const[newName,oldName]of[["high_ten_with_fifteen_cluster","high_ten_to_existing_exit"],["direct_flat_high_with_fifteen_cluster","direct_flat_high_to_existing_exit"]]){
 const n=P.apiDecl(src,newName,H.ident(src).git_blob),o=P.apiDecl(raws.PARENT_SOURCE,oldName,H.ident(raws.PARENT_SOURCE).git_blob);
 eq("original-adapter-args:"+newName,n.args,o.args);eq("original-adapter-binders:"+newName,norm(n.binders),norm(o.binders));eq("original-adapter-arity:"+newName,n.arity,22);
 }

 const local=clean(P.apiDecl(src,"high_fifteen_local",H.ident(src).git_blob));
 const refine=clean(P.apiDecl(src,"refine_high_exit_with_fifteen_cluster",H.ident(src).git_blob));
 add("room-before-following-cells",local.indexOf("have nextRoom : s + 1 < W")<local.indexOf("have nextCells := physical_cells"));
 add("room-before-following-q",local.indexOf("have nextRoom : s + 1 < W")<local.indexOf("have qc2 := actual_growing_cell"));
 eq("cluster-call-once",(refine.match(/:= cluster_to_classified_terminal/g)||[]).length,1);
 eq("separate-rh-calls",(P.scanLean(src).match(/reversed_h_to_existing_exit/g)||[]).length,0);
 add("no-old-phase-cast",! /\b(?:FifteenFollowingAt|TenPhaseMiddleAt|fifteen_uv_ports|following_fifteen_uv)\b/.test(P.scanLean(src)));
 add("complete-result-first",src.includes("exact ⟨retained, refined.2⟩")&&refine.includes("refine ⟨retained, ?_⟩"));
 eq("same-count-and-exit",supply.selection.no_new_count_or_exit,true);eq("actual-uv",supply.actual_uv.complete_cells_retained,true);eq("old-ports",supply.actual_uv.old_phase_ports_used,false);eq("cluster-count",supply.cluster.calls,1);
 eq("topic-count",topics.topics.length,35);for(const t of topics.topics)add("source-topic:"+t.name,src.includes(t.source_anchor));
 for(const [role,obj]of [["API",api],["INVERSE",inv],["SUPPLY",supply]])for(const k of["native","host","provider","ref","enumeration"])eq("zero-execution:"+role+":"+k,obj.execution[k],0);
 const peer=JSON.parse(raws.HIGH_PEER_RECEIPT);eq("high-peer-source",peer.selected_source,H.ident(raws.PARENT_SOURCE));eq("high-peer-scope",peer.status,"PASS_SOURCE_API_SCOPE_ONLY_UNCOMPILED");eq("high-peer-checks",peer.independent.checks,3199);
 const failed=checks.filter(x=>!x.ok);return{schema:"p196.high-u-q15.source-check-report.v1",status:failed.length?"FAIL_SOURCE_DATA":"PASS_SOURCE_DATA_ONLY_UNCOMPILED",source:H.ident(src),counts:{checks:checks.length,passed:checks.length-failed.length,failed:failed.length},checks,failures:failed,manual_topics:topics.topics.length,qualification:"JavaScript source/data/contract comparisons only; no Lean elaboration,kernel replay,evaluated axiom evidence,actual occurrence or exclusion.",execution:{native:0,host:0,provider:0,ref:0,enumeration:0}};
}