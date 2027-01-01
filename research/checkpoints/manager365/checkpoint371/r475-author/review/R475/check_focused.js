"use strict";
return function checkR475(I){
 const req=k=>{if(typeof I[k]!=="string")throw Error("Missing named input "+k);return I[k];};
 const helpers=JSON.parse(req("HELPERS")),H=Function(helpers.H)(),E=Function(helpers.E+";return {apiDecl};")(),R=Function(helpers.R+";return {maskLeanPreservingLength};")(),P=Function(req("PARSER"))();
 const clean=x=>x.slice(0,R.maskLeanPreservingLength(x).trimEnd().length).trimEnd(),checks=[];
 const add=(name,passed)=>checks.push({name,passed:!!passed});
 const eq=(name,a,b)=>add(name,a===b);
 function one(xs,p,label){const a=xs.filter(p);if(a.length!==1)throw Error("Named lookup "+label+" matches "+a.length);return a[0];}
 const manifest=JSON.parse(req("INPUTS")),src=req("SOURCE"),api=JSON.parse(req("API")),pa=JSON.parse(req("PARENT_API")),supply=JSON.parse(req("SUPPLY")),inv=JSON.parse(req("INVERSE")),arg=JSON.parse(req("ARGUMENT"));
 for(const x of manifest.inputs){const id=H.ident(req(x.role));for(const k of ["bytes","sha256","git_blob"])eq("identity."+x.role+"."+k,id[k],x.identity[k]);}
 const ds=[...src.matchAll(/^(?:private )?(?:def|theorem)\s+([A-Za-z0-9_]+)/gm)].map(m=>{const d=E.apiDecl(src,m[1],api.source.git_blob);d.body=clean(d.body);d.declaration=d.declaration.trimEnd();return d;});
 eq("own.count",ds.length,9);eq("own.private",ds.filter(x=>x.declaration.startsWith("private ")).length,5);
 for(const d of ds){const a=one(api.declarations,x=>x.qualified===d.qualified,d.qualified);for(const k of ["name","qualified","namespace","kind","header","binders","type","body","declaration","owner"])eq("own."+d.name+"."+k,d[k],a[k]);eq("own."+d.name+".args",JSON.stringify(d.args),JSON.stringify(a.args));}
 for(let n=0;n<5;n++){eq("donor."+n,ds[n].declaration,pa.declarations[n].declaration.trimEnd());eq("donor.metadata."+n,api.copied_private[n].declaration_literal,true);}
 const point=one(ds,x=>x.name==="EighteenExceptionalTwelveRFourAt","point"),local=one(ds,x=>x.name==="actual_exceptional_twelve_r_four","local"),quant=one(ds,x=>x.name==="SeventeenHighEighteenExceptionalTwelveRFourData","quant"),raw=one(ds,x=>x.name==="seventeen_high_eighteen_exceptional_twelve_r_four","raw");
 const pl=one(pa.declarations,x=>x.name==="actual_exceptional_twelve_predecessor","parent local"),pq=one(pa.declarations,x=>x.name==="SeventeenHighEighteenExceptionalTwelvePredecessorData","parent quant"),pr=one(pa.declarations,x=>x.name==="seventeen_high_eighteen_exceptional_twelve_predecessor","parent raw");
 eq("raw.original17",raw.binders,pr.binders);eq("raw.arity",raw.arity,17);eq("local.arity",local.arity,20);eq("point.arity",point.arity,19);eq("quant.arity",quant.arity,16);
 eq("raw.parent_first",raw.type,"("+pr.type+") ∧\n    SeventeenHighEighteenExceptionalTwelveRFourData L W P J a r u v q h p g b c e f");
 eq("raw.adapter",raw.body,pr.body.replace("seventeen_high_eighteen_prior_eight_one_physical_middle",pr.name).replace("actual_exceptional_twelve_predecessor",local.name));
 eq("quant.guards",quant.body,pq.body.replaceAll("EighteenExceptionalTwelvePredecessorAt","EighteenExceptionalTwelveRFourAt"));
 eq("local.only_parent",local.binders,pl.binders.replace("EighteenPriorEightOnePhysicalMiddleAt","EighteenExceptionalTwelvePredecessorAt"));
 eq("supply.local",supply.local_header,local.header);eq("supply.raw",supply.raw17_header,raw.header);eq("fields.count",supply.fields.length,26);
 supply.fields.forEach((x,n)=>{eq("fields.index."+n,x.index,n+1);add("fields.literal."+n,point.body.includes(x.field));});
 eq("point.body",point.body,"EighteenExceptionalTwelvePredecessorAt L W P J a r u v q h p g b c e f i s j ∧\n  (q (s - 8) = 1 → a (s - 9) = 12 →\n    "+supply.fields.map(x=>x.field).join(" ∧\n    ")+")");
 const prefix=pl.body.slice(0,pl.body.indexOf("  refine ⟨saved, ?_⟩")).replace("  rcases old with ⟨parent, physicalSupply⟩","  rcases old with ⟨middle, predecessorSupply⟩\n  rcases middle with ⟨parent, physicalSupply⟩");
 add("local.parent_extraction",local.body.startsWith(prefix));
 const markers=[
 "rcases predecessorSupply qOneHere aTwelveHere with",
 "have bcV := actual_ng_cell L b (s - 12)",
 "have ccV := actual_ng_cell L c (s - 12)",
 "have ecV := actual_ng_cell L e (s - 12)",
 "have fcV := actual_growing_cell J f (s - 12)",
 "rw [mapF (s - 12) (by omega), lastNext, deepPrevious] at fcV",
 "have fTTransition := folded_carry_transition f J (s - 13)",
 "rw [deepNext, fRefDeep] at fTTransition",
 "have eVUpper : e (s - 12) ≤ 9",
 "have outerModes :",
 "have rcV := actual_ng_cell W r (s - 12)",
 "have ucV := actual_ng_cell W u (s - 12)",
 "have vcV := actual_ng_cell W v (s - 12)",
 "have uVSmall : u (s - 12) ≤ 4",
 "have vVSmall : v (s - 12) ≤ 9",
 "have acV := actual_growing_cell L a (s - 12)",
 "rw [mapA (s - 12) (by omega), lastNext, deepPrevious] at acV",
 "have aTTransition := folded_carry_transition a L (s - 13)",
 "rw [deepNext, aRefDeep] at aTTransition",
 "have rVUpperOne : r (s - 12) ≤ 1",
 "have rVLowerFive : 5 ≤ r (s - 12)",
 "have rVLowerFour : 4 ≤ r (s - 12)",
 "rcases five with ⟨aVFive, aWLowZero, aVBackZero⟩",
 "rcases fourteen with ⟨aVFourteen, aWLowOne, aVBackOne⟩",
 "have selectedOuter :",
 "have seventeen : 17 ≤ s",
 "rw [atThree, fThree] at fTFourteen",
 "have rVSmall : r (s - 12) ≤ 2",
 "have trueUVV := true_uv_at W u v q (s - 12)"
 ];markers.forEach((m,n)=>add("stage."+n,local.body.includes(m)));
 for(const[a,b]of [["sixteen,","have bcV"],["have fcV","have eVUpper"],["have outerModes","have rcV"],["have aTTransition","have rWFour"],["have rVUpperOne","have rVLowerFive"],["have selectedOuter","have seventeen"],["have rWFour","have selectedA"]])add("order."+a+"."+b,local.body.indexOf(a)>=0&&local.body.indexOf(a)<local.body.indexOf(b));
 add("source.no_transport",!/(?:reversed_h_to_existing_exit|one_ten_to_existing_exit|ten_phase_to_existing_exit)\s/.test(local.body));
 add("source.no_phase_cast",!local.body.includes("TenCarryPhaseAt"));add("source.no_forbidden",!(/\b(?:sorry|admit|axiom|native_decide|by_contra)\b|Nat\.find/.test(src)));
 add("source.autoImplicit",src.includes("set_option autoImplicit false"));add("source.async",src.includes("set_option Elab.async false"));
 eq("api.inherited421",JSON.stringify(api.used_contracts),JSON.stringify([...pa.used_contracts,...pa.declarations]));eq("api.total430",api.declarations.length+api.used_contracts.length,430);
 eq("api.counts",JSON.stringify(api.counts),JSON.stringify({own_declarations:9,public_declarations:4,private_declarations:5,imported_complete_declarations:421,total_complete_declarations:430,public:[4,72,2],full:[651,7589,372],body_partition:{terminal_rfl:366,recursive:5,constructor:1}}));
 for(const[role,name]of [["FOUNDATION","Admissible"],["FOUNDATION","carry_bounded"],["FOUNDATION","folded_carry_transition"],["FOUNDATION","next_column_no_overflow"],["FOUNDATION","next_column_overflow_interior"],["RH_OWNER","TrueUVAt"],["RH_OWNER","true_uv_at"]]){
 const sha=one(manifest.inputs,x=>x.role===role,role).identity.git_blob,d=E.apiDecl(req(role),name,sha);d.body=clean(d.body);const a=one(api.used_contracts,x=>x.qualified===d.qualified&&x.owner===sha,role+" "+name);for(const k of ["header","binders","type","body","qualified","kind","owner"])eq("owner."+name+"."+k,d[k],a[k]);}
 const generated=Function(req("AUDIT_GENERATOR"))()({HELPERS:req("HELPERS"),SOURCE:src,PARENT_FULL:req("PARENT_FULL")});
 eq("audit.public_generator",req("PUBLIC"),generated.public);eq("audit.full_generator",req("FULL"),generated.full);
 const pb=P.blocks(req("PUBLIC")),fb=P.blocks(req("FULL")),old=P.blocks(req("PARENT_FULL"));
 eq("audit.public4",pb.length,4);eq("audit.public72",pb.reduce((s,x)=>s+x.args.length,0),72);eq("audit.public2",pb.filter(x=>x.proof==="exact Iff.rfl").length,2);
 eq("audit.full651",fb.length,651);eq("audit.full7589",fb.reduce((s,x)=>s+x.args.length,0),7589);eq("audit.terminal366",fb.filter(x=>/^exact (?:Iff\.rfl|rfl)$/.test(x.proof)).length,366);
 eq("audit.parent647",old.length,647);eq("audit.all_parent_blocks",JSON.stringify(fb.slice(0,647).map(x=>x.block)),JSON.stringify(old.map(x=>x.block)));
 for(let n=0;n<4;n++){const d=ds.filter(x=>!x.declaration.startsWith("private "))[n],b=pb[n];eq("audit."+n+".query",b.query,d.qualified);eq("audit."+n+".binders",b.binders,d.binders);eq("audit."+n+".args",JSON.stringify(b.args),JSON.stringify(d.args));eq("audit."+n+".type",b.type,d.kind==="def"?d.qualified+" "+d.args.join(" ")+" ↔\n  ("+d.body+")":d.type);eq("audit."+n+".proof",b.proof,d.kind==="def"?"exact Iff.rfl":"exact "+d.qualified+" "+d.args.join(" "));eq("audit."+n+".full",fb[647+n].block,b.block);}
 for(const role of ["PUBLIC","FULL"]){const s=req(role),m=R.maskLeanPreservingLength(s),indices=[...m.matchAll(/^import /gm)].map(x=>x.index),first=m.search(/^(?:open |set_option |example|#print)/m);add("audit."+role+".leading_header",indices.length>0&&indices.every(x=>x<first));add("audit."+role+".autoImplicit",s.includes("set_option autoImplicit false"));add("audit."+role+".async",s.includes("set_option Elab.async false"));eq("audit."+role+".axiom_queries",[...s.matchAll(/^#print axioms /gm)].length,role==="PUBLIC"?4:651);}
 eq("inverse.source",inv.source_operation.body,src);eq("inverse.pieces",inv.source_operation.pieces.map(x=>x.body).join(""),src);eq("inverse.public",inv.public_body,req("PUBLIC"));
 add("inverse.suffix",req("FULL").endsWith(inv.full_inverse.suffix));const stripped=req("FULL").slice(0,-inv.full_inverse.suffix.length);eq("inverse.parent_full",inv.full_inverse.parent_import+stripped.slice(inv.full_inverse.selected_import.length),req("PARENT_FULL"));
 eq("scope.parent_pending",api.scope.parent_peer,"R474_PENDING_AT_CONSTRUCTION");eq("scope.new_binder",api.scope.new_caller_binder,false);eq("scope.full_arm_open",api.scope.exceptional_arm_excluded,false);eq("scope.no_transport",api.scope.new_transport,false);eq("scope.topics24",arg.topics.length,24);eq("scope.guard_count",supply.conditional_guard.length,2);eq("scope.no_input",supply.new_caller_input,false);eq("scope.native",api.execution.native,0);eq("scope.enumeration",api.execution.enumeration,0);
 const failed=checks.filter(x=>!x.passed);
 return{schema:"R475_FOCUSED_SOURCE_API_REPORT_V1",status:failed.length?"CHECKS_FAILED_SOURCE_ONLY":"PASS_SOURCE_DATA_ONLY_UNCOMPILED",checks:checks.length,passed:checks.length-failed.length,failed:failed.length,failures:failed,records:checks,mathematical_topics:24,source:api.source,public:api.public,full:api.full,counts:api.counts,execution:{native:0,host:0,provider:0,ref:0,branch:0,workflow:0,enumeration:0},qualification:"Source/DATA checks and source inspection are not Lean compilation or an independent proof verdict. Inherited source/API/audit text is retained literally."};
};