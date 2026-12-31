function checkHighNine(raws,H,P,manifest){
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
 eq("declaration-count",ds.length,17);eq("public-count",own.length,6);eq("private-count",ds.filter(d=>d.private).length,11);
 add("forbidden-tokens-absent",! /\b(?:sorry|admit|axiom|native_decide|unsafe)\b/.test(P.scanLean(src)));
 eq("direct-imports",src.match(/^import .+$/gm),["import P196.Direct196Nongrowth.TwoEntryDirectFlatHighTransport","import P196.Direct196Nongrowth.TwoEntryTenNineDepartureExit"]);
 for(const d of ds){const stored=api.declarations.find(x=>x.name===d.name);add("api-own-present:"+d.name,!!stored);if(!stored)continue;for(const k of["name","qualified","namespace","kind","header","binders","type","args","arity","body","declaration","offset","owner","private"])eq("api-own:"+d.name+":"+k,stored[k],d[k]);}
 const generated=Function("return ("+raws.GENERATOR+")")()(P,src,raws.PARENT_FULL,raws.DEPARTURE_SOURCE);eq("public-generator-byte-exact",generated.public,raws.PUBLIC);eq("full-generator-byte-exact",generated.full,raws.FULL);
 const publicBlocks=P.assertionBlocks(raws.PUBLIC),publicQueries=[...raws.PUBLIC.matchAll(/^#print axioms\s+(\S+)/gm)].map(m=>m[1]);
 for(let i=0;i<own.length;i++){eq("own-public:"+i,norm(publicBlocks[i]),norm(P.publicExample(own[i])));eq("own-public-query:"+i,publicQueries[i],own[i].qualified);}
 const parentBlocks=P.assertionBlocks(raws.PARENT_FULL);eq("parent-assertion-count",parentBlocks.length,366);
 for(let i=0;i<parentBlocks.length;i++)eq("literal-parent-assertion:"+i,blocks[i],parentBlocks[i]);
 eq("full-query-count",queries.length,374);eq("full-assertion-count",blocks.length,374);eq("full-query-unique",new Set(queries).size,374);eq("api-full-inventory",api.full_query_inventory,queries);
 const geometry="constructor · intro h exact ⟨h.width, h.columns, h.carry_bounds, h.digits⟩ · rintro ⟨width, columns, carry_bounds, digits⟩ exact ⟨width, columns, carry_bounds, digits⟩";
 function counts(raw){const bs=P.assertionBlocks(raw);return[bs.length,bs.reduce((n,s)=>{const x=P.scanLean(s).split(":=")[0].replace(/^example\b/,"");return n+P.binderArgs(x.slice(0,P.topColon(x))).length},0),bs.filter(s=>{const b=s.slice(s.indexOf(":= by")+5);return/\b(?:Iff\.)?rfl\b/.test(b)||(s.includes("KFourUnitFourPreviousImageCore.SameIncomingDigits")&&b.replace(/\s+/g," ").trim()===geometry)}).length];}
 eq("public-argument-body-counts",counts(raws.PUBLIC),[6,87,3]);eq("full-argument-body-counts",counts(raws.FULL),[374,3451,211]);eq("parent-argument-body-counts",counts(raws.PARENT_FULL),[366,3350,206]);
 eq("used-contract-count",api.used_contracts.length,29);
 for(const d of api.used_contracts){const body=byPin.get(d.owner);add("owner-available:"+d.qualified,typeof body==="string");if(typeof body!=="string")continue;const actual=P.apiDecl(body,d.name,d.owner);for(const k of["qualified","kind","header","binders","type","args","arity","body","declaration","offset","owner"])eq("owner:"+d.qualified+":"+k,d[k],actual[k]);const at=queries.indexOf(d.qualified);add("owner-full-query:"+d.qualified,at>=0);if(at>=0)eq("owner-full-assertion:"+d.qualified,norm(blocks[at]),norm(P.publicExample(actual)));}
 eq("literal-copy-count",api.copied_private.length,9);
 for(const c of api.copied_private){const donor=P.apiDecl(byPin.get(c.source.git_blob),c.name,c.source.git_blob),ownDecl=P.apiDecl(src,c.name,H.ident(src).git_blob);eq("copy-donor:"+c.name,clean(donor),c.declaration);eq("copy-own:"+c.name,clean(ownDecl),c.declaration);eq("copy-hash:"+c.name,H.ident(c.declaration),c.identity);}
 const mid=P.apiDecl(src,"high_middle_nine_departure",H.ident(src).git_blob);eq("adapted-middle-after",clean(mid),inv.adapted_middle.after);eq("adapted-middle-before",clean(P.apiDecl(raws.DEPARTURE_SOURCE,"middle_nine_departure",H.ident(raws.DEPARTURE_SOURCE).git_blob)),inv.adapted_middle.before);
 eq("source-exact-assembly",Object.values(inv.source_assembly).join(""),src);
 for(const[k,role]of[["source","SOURCE"],["public","PUBLIC"],["full","FULL"]]){eq("api-selected:"+k,api.selected[k],H.ident(raws[role]));eq("inverse-selected:"+k,inv.selected[k],H.ident(raws[role]));eq("supply-selected:"+k,supply.selected[k],H.ident(raws[role]));}
 const primitive=api.primitive_carry,prim=byPin.get(primitive.source.git_blob).slice(primitive.offset_utf16,primitive.end_utf16);eq("canonical-carry-body",prim,primitive.body);eq("canonical-carry-identity",H.ident(prim),primitive.identity);eq("canonical-carry-namespace",primitive.declared_namespace,"DecimalDigits");
 for(const[newName,oldName]of[["high_ten_with_nine_gate","high_ten_to_existing_exit"],["direct_flat_high_with_nine_gate","direct_flat_high_to_existing_exit"]]){const n=P.apiDecl(src,newName,H.ident(src).git_blob),o=P.apiDecl(raws.PARENT_SOURCE,oldName,H.ident(raws.PARENT_SOURCE).git_blob);eq("original-adapter-args:"+newName,n.args,o.args);eq("original-adapter-binders:"+newName,norm(n.binders),norm(o.binders));eq("original-adapter-arity:"+newName,n.arity,22);}
 eq("source-axiom-queries",src.match(/^#print axioms .+$/gm)?.length,6);
 add("selected-count-walk-used",src.includes("have last := walk (count - 1) (by omega)"));add("original-result-first",src.includes("exact ⟨retained, refined.2⟩"));
 add("following-Q0-derived",src.includes("nextRoom uIn1 vIn1 nineAt following.2.1"));add("following-room-before-map",src.indexOf("have nextRoom : s + 1 < W")<src.indexOf("have following := nine_departure_following"));
 add("same-before-exit-used",src.includes("have selected := before (s + 1)"));add("both-triples-retained",src.includes("u (s - 1) = 17")&&src.includes("u (s - 1) = 16"));
 add("no-old-phase-cast",!P.scanLean(src).includes("TenCarryPhaseAt"));
 eq("no-new-occurrence-premises",supply.new_width_age_occurrence_hypotheses,0);eq("no-new-exit",supply.new_selected_exit,0);eq("no-new-ancestor",supply.new_ancestor,0);eq("topics",topics.topics.length,34);
 const peer=JSON.parse(raws.PARENT_PEER_RECEIPT);eq("parent-peer-source",peer.selected_source,H.ident(raws.PARENT_SOURCE));eq("parent-peer-qualified-scope",peer.status,"PASS_SOURCE_API_SCOPE_ONLY_UNCOMPILED");eq("parent-peer-checks",peer.independent.checks,3199);eq("parent-peer-findings",peer.independent.candidate_findings,0);
 const failed=checks.filter(x=>!x.ok);return{schema:"p196.manager365.high-nine.source-check-report.v1",status:failed.length?"FAIL_SOURCE_DATA":"PASS_SOURCE_DATA_ONLY_UNCOMPILED",source:H.ident(src),counts:{checks:checks.length,passed:checks.length-failed.length,failed:failed.length},checks,failures:failed,manual_topics:topics.topics.length,qualification:"JavaScript source/data/contract comparisons only. No Lean elaboration,kernel replay,evaluated axiom proof,occurrence or exclusion.",execution:{native:0,host:0,provider:0,enumeration:0}};
}